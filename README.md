# Erdős 1176 · Relative independence with GCH

**Juan Rusakiewicz Serna** · *Independent Researcher, Spain*<br>
[juan@rusakiewicz.com](mailto:juan@rusakiewicz.com) · [ORCID 0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000081.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000081)

This branch ports the [joint Lean development](https://github.com/jrusakie/erdos-1176/tree/aebbeadb3e40f85d37f23c5462c4382b608ce089)
to Lean 4.36.0 and adds a standalone specification and three targets for Palomar.
The [paper](1176.pdf) and [source](1176.tex) present revision III-C3c.
This edition updates the author details and article metadata. The Lean files
and verification configuration are identical to the [v1 sources](https://github.com/jrusakie/erdos-1176/tree/9d1155ba7234311733b1338f9c63381654b9f416).
The technical supplement describes the earlier Lean 4.34.1 revision. Its
[checks](https://github.com/jrusakie/erdos-1176/tree/aebbeadb3e40f85d37f23c5462c4382b608ce089/checks)
and [verification script](https://github.com/jrusakie/erdos-1176/blob/aebbeadb3e40f85d37f23c5462c4382b608ce089/verify.sh)
remain available at that revision.

## What to check

For every graph of chromatic number ℵ₁, can the edges be coloured with ℵ₁ colours so
that every countable vertex colouring has a single class seeing all edge colours?

Start at the end of [Challenge.lean](lean/Challenge.lean). It imports only Mathlib.
Its length comes from spelling out the syntax, proof calculus, ZFC schemes and
sentences in the specification itself. Its three deliberate proof holes are
isolated from [Solution.lean](lean/Solution.lean). The solution provides proofs
under the same names without importing the challenge.

On the proof side, [Specification.lean](lean/Erdos1176/Specification.lean)
groups ZFC, Q and GCH in the same order as in the challenge. Lean shares
auxiliary proofs for finite indices within each module. This grouping keeps
their generated names stable for the structural comparison. The graph statement
and the proof calculus come from the separate statement and logic modules.
The two entry points have independent import graphs above Mathlib.

| Target in Erdos1176Registry | Meaning |
| --- | --- |
| faithful | Interpreting Q by membership on ZFSet gives the graph proposition adapted from Formal Conjectures. |
| both | From consistency of ZFC, each of ZFC + GCH + Q and ZFC + GCH + ¬Q is consistent separately. |
| independence | Under the same hypothesis, neither ZFC nor ZFC + GCH proves Q or its negation. |

Consistency is syntactic. The hypothesis rules out a finite derivation of
contradiction. The result leaves consistency of ZFC as an assumption and
does not decide the graph question in Lean. The interpretation theorem
uses ZFSet and makes no claim of external absoluteness for arbitrary models.
See [Conjunta](lean/Conjunta.lean), [the negative translation](lean/Puente/Godel.lean),
[the positive translation](lean/Positiva/Final.lean) and [the semantic bridge](lean/Erdos1176/Proof/Bridge.lean).

## Reproduction

Use the pinned toolchain and Lake manifest. From the repository root, run

```sh
(cd lean && lake exe cache get)
bash verify-port.sh
```

The script verifies the file inventory, builds both entry points and checks
the three axiom reports. The separate [full mechanical workflow](.github/workflows/palomar.yml)
uses [comparator.json](lean/comparator.json) in the Lean project. A local
build alone does not establish a Comparator result or a Palomar decision.

## Provenance

The positive argument specializes Hajnal and Komjáth, Theorem 1 (2003).
Howe, Huffman, Kohlmeyer and Kruer previously announced a negative consistency
result assuming a Woodin cardinal. The draft uses a different forcing argument
under consistency of ZFC alone. No priority claim or external endorsement is made.

Juan Rusakiewicz Serna directed the project and maintains this repository.
AI systems performed substantial mathematical work, programming and checking.
See section 8 of the draft and [formalization.yaml](lean/formalization.yaml) for
roles, earlier work and scope. GPT-6.3-Astra prepared this port. The repository
uses the [Apache 2.0 licence](LICENSE). See [NOTICE](NOTICE) for adapted sources.
