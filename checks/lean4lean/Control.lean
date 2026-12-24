import Lean4Lean.Environment
import Lean.Replay

/- OpenAI Codex. Synthetic controls in empty test environments.
   No project import and no .olean output. The same proof term proves
   ∀ P Q : Prop, P → P and must be rejected for ∀ P Q : Prop, P → Q. -/
open Lean

def trial (good : Bool) : Declaration :=
  let ty := mkForall `P .default (mkSort .zero)
    (mkForall `Q .default (mkSort .zero)
      (mkForall `h .default (mkBVar 1) (mkBVar (if good then 2 else 1))))
  let term := mkLambda `P .default (mkSort .zero)
    (mkLambda `Q .default (mkSort .zero) (mkLambda `h .default (mkBVar 1) (mkBVar 0)))
  .thmDecl {name := `Trial, type := ty, levelParams := [], value := term}

def main : IO Unit := do
  let k := (← mkEmptyEnvironment).toKernelEnv
  let a := Lean.Kernel.Environment.empty `Control (stage₁ := false)
  for good in [true, false] do
    match k.addDeclCore 0 0 (trial good) (cancelTk? := none) with
    | .ok _ => if !good then throw <| IO.userError "kernel accepted invalid proof"
    | .error (.declTypeMismatch ..) => if good then throw <| IO.userError "kernel rejected valid proof"
    | .error _ => throw <| IO.userError "unexpected Lean error"
    match Lean4Lean.addDecl a (trial good) true with
    | .ok _ => if !good then throw <| IO.userError "alternate accepted invalid proof"
    | .error (.declTypeMismatch ..) => if good then throw <| IO.userError "alternate rejected valid proof"
    | .error _ => throw <| IO.userError "unexpected alternate error"
    IO.println (if good then "BOTH ACCEPT P -> P" else "BOTH REJECT P -> Q (declTypeMismatch)")
