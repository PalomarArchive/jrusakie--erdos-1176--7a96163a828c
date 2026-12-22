# Erdős problem 1176 · Simultaneous chromatic number

[Research draft (PDF)](1176.pdf) · [LaTeX source](1176.tex) · [Lean conclusions](lean/Check.lean) · [Verification runs](https://github.com/jrusakie/erdos-1176/actions/workflows/lean.yml)

**Result under review.** Write $Q$ for the assertion that every graph of chromatic number $\aleph_1$ has an $\omega_1$-edge colouring such that every countable vertex colouring has one class spanning all edge colours. The vertex set may be arbitrarily large.

The paper constructs a countably closed set forcing that adds a graph on $\omega_1$ of uncountable chromatic number such that **every binary colouring of its edges has a countable partition of the vertices into homogeneous sets**. This implies $\neg Q$ in the extension. For any proposed edge colouring, mark only its edges of colour zero. Each piece of the resulting partition misses either zero or one.

The positive consistency implication is [Hajnal and Komjáth, Theorem 1, pp. 91–92](https://kope.web.elte.hu/html/hajkosimult.pdf). [Howe, Huffman, Kohlmeyer and Kruer, Theorem 1.1](https://hexagonmath.org/pdf/2611.00585v1) previously announced the negative direction assuming a Woodin cardinal. The contribution here is a different construction over ZFC alone, together with a formal proof of the negative direction. We make no claim of priority for the earlier conditional result.

## What to check first

A short review can start with the semantic conclusion, which avoids any choice of proof calculus.

1. [The statement](lean/Erdos1176/Statement.lean) uses the [Formal Conjectures proposition](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1176.lean). [The comparison](checks/compare.py) checks its text and the chromatic cardinal definition against pinned snapshots. The original snapshots are text fixtures outside the Lean build.
2. [Sentence](lean/Erdos1176/Proof/Sentence.lean) encodes $Q$ in the language of membership and equality. [Reading](lean/Erdos1176/Proof/Reading.lean) and [Bridge](lean/Erdos1176/Proof/Bridge.lean) identify its interpretation in the universe of sets with the graph statement. In particular, the witness vertex colour comes **before** the universal edge colour.
3. [Main](lean/Erdos1176/Proof/Main.lean) proves `exists_model`. A nonempty countable structure satisfies every axiom in `SetLanguage.ZF ∪ {SetLanguage.AC}` and falsifies $Q$. The membership relation need not be externally well founded. Inspect [satisfaction and proof rules](lean/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean) and [the axioms](lean/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean), including both full schemas.
4. [The root theorem](lean/Erdos1176.lean) gives an explicit forcing in `Type 0` with top forcing ZFC and $\neg Q$. The vertices and the stages are in the same Lean universe.

### Scope

| Statement | Justification |
|---|---|
| A countable model of ZFC with $\neg Q$ exists in Lean's metatheory | `Erdos1176.Main.exists_model` |
| The first-order theory ZFC does not derive $Q$ | `Erdos1176.Main.not_provable` |
| The graph sentence has the intended meaning | `Erdos1176.Main.faithful` |
| Set-sized forcing with the required top condition | `Erdos1176.Main.small_forcing` |
| Relative consistency of $\neg Q$ over ZFC | Paper §§2–7 and the ordinary set forcing theorem |
| Relative consistency of $Q$ over ZFC | Hajnal–Komjáth, with $\kappa=\aleph_0$, reviewed in §8 |

The formal result is a metatheorem in Lean. The relative independence implication over the usual weak metatheory uses the paper argument. The Cohen-real direction and the finite-palette observation are given on paper.

## Reproduce the checks

Use a working [Lean toolchain manager](https://lean-lang.org/install/), Git, Bash and Python 3. Lean and Mathlib are pinned to 4.34.1. The manifest fixes the dependency revisions. From a fresh checkout run

```sh
cd lean
lake exe cache get
cd ..
bash verify.sh
```

This checks the two upstream texts, builds the project, prints the theorem types, checks the five axiom lists and replays the project and vendored modules with Lean's kernel. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The [GitHub job](.github/workflows/lean.yml) additionally fetches the two upstream source files from the pinned revision and runs the Lean axiom audit on the project namespace.

For a second, more expensive check, `bash verify.sh --fresh` also asks `leanchecker` to replay the full transitive dependency closure, including Mathlib, into an empty environment. Kernel replay uses Lean's own kernel. It cannot certify novelty, attribution or the choice of mathematical definitions.

## Proof map

| Paper | Lean modules | Key question |
|---|---|---|
| §2 | [Flat](lean/Erdos1176/Proof/Flat.lean), [Fusion](lean/Erdos1176/Proof/Fusion.lean) | How can a restriction be extended without losing the tail? |
| §§3–5 | [Good](lean/Erdos1176/Proof/Good.lean), [Succ](lean/Erdos1176/Proof/Succ.lean), [Steps](lean/Erdos1176/Proof/Steps.lean), [Closed](lean/Erdos1176/Proof/Closed.lean) | Why must a countable vertex colouring produce a monochromatic edge? |
| §6 | [Stage](lean/Erdos1176/Proof/Stage.lean), [Capacity](lean/Erdos1176/Proof/Capacity.lean), [Coord](lean/Erdos1176/Proof/Coord.lean) | How does one schedule all names without a large cardinal? |
| §7 | [Omega1](lean/Erdos1176/Proof/Omega1.lean), [NotQ](lean/Erdos1176/Proof/NotQ.lean), [Final](lean/Erdos1176/Proof/Final.lean) | Why does the forcing negate the original sentence? |

The argument in §6 uses $\lambda=2^{2^{\aleph_1}}$ and the initial ordinal of size $2^\lambda$. Countably many tests separate the elements of a support. They give a uniform cover by $\lambda$ linked classes. For each pair and class, a single candidate condition suffices. All the selected conditions have supports below one stage by König's theorem. For bit zero use compatibility, and for bit one use amalgamation. This avoids any assumption on the continuum function.

## Authorship and sources

Juan Rusakiewicz Serna, December 2026. Claude Opus 5.6 produced the initial forcing proof and formal development. OpenAI Codex (GPT-6) checked and revised the proof, developed the set-sized bookkeeping argument and its formalization, and prepared this exposition. This is AI-assisted research awaiting external mathematical review.

See [NOTICE](NOTICE) for the upstream projects, the scope of the adaptations and the third-party terms. Use [CITATION.cff](CITATION.cff) and identify the revision when citing the draft.
