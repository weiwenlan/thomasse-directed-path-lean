# Thomassé's directed path conjecture in Lean 4

A Lean 4 / Mathlib formalization of

> Jake Brukhman, *An elementary proof of Thomassé's directed path conjecture*,
> [arXiv:2612.09406](https://arxiv.org/abs/2612.09406) (v1), licensed
> [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Theorem (Thomassé's conjecture for oriented graphs).** Every finite nonempty oriented graph
in which every vertex has outdegree at least `d` contains a directed path of length at least
`2d` (on at least `2d + 1` vertices), and in fact one of length exactly `2d`. The bound is best
possible: the rotational tournament on `ℤ/(2d+1)` is `d`-out-regular and has no directed path
of length `2d + 1`.

This repository is prepared for the [Palomar registry](https://palomar-registry.org/). It is the
development of pull request
[google-deepmind/formal-papers-2026#35](https://github.com/google-deepmind/formal-papers-2026/pull/35)
(branch `formalize/arxiv-2612.09406`, commit `145d0d3ea83a8ec61721a0a6d8bdf310b5bd60b0`),
packaged as a standalone Lake project with a Mathlib-only statement file.

## Repository map

| File | Role |
| :--- | :--- |
| `Challenge.lean` | The statement to audit (about 90 lines, imports Mathlib only). |
| `Solution.lean` | Repeats the Challenge definitions verbatim and proves the three theorems from the vendored development, via bridge lemmas identifying the Challenge definitions with PaperLib's. |
| `Papers/arxiv_2612_09406/` | The full proof development (22 modules), vendored unchanged from formal-papers-2026 PR #35. |
| `PaperLib/` | The 24 PaperLib modules the proof imports (the import closure of `PaperLib.Combinatorics.Digraph.DirectedPathCycle`), vendored byte-for-byte from [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at `73c76b4ba5589d4214cc55baeacc7d3984d29c86` (Apache-2.0). |
| `comparator.json` | The declarations `lake comparator` checks. |
| `formalization.yaml` | Provenance, automation and review metadata (formalization.yaml v0.4). |
| `scripts/` | Palomar template checks: `check-lean-sources.py`, `verify-comparator.sh`. |

Dependencies: Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
and, for the vendored PaperLib modules only,
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) `v4.36.0`
(`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`). These are the revisions formal-papers@73c76b4
itself resolves. PaperLib is vendored rather than required because Palomar's verifier builds
every Tau Ceti and CSLib module imported anywhere in a required repository from source; with
the whole of formal-papers as a dependency, that build exceeded the verification deadline.

## Statement (`Challenge.lean`)

| Paper | Lean |
| :--- | :--- |
| Theorem 1.1 | `Thomasse.thomasse` |
| Theorem 1.1, exact length `2d` | `Thomasse.thomasse_length_eq` |
| Sharpness (introduction) | `Thomasse.thomasse_sharp` |

The statement uses three short definitions, stated with Mathlib alone:

- `IsOrientedGraph G`: `G : Digraph V` never has arcs in both directions (so no loops);
- `IsDirectedPath G P`: the vertex list `P` is nonempty, duplicate-free, and consecutive
  vertices are joined by arcs (`List.IsChain G.Adj`); its length is `P.length - 1`;
- `outDegree G v`: the cardinality (`Set.ncard`) of `{w | G.Adj v w}`.

All compared theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Checking

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh      # Linux with bubblewrap (bwrap), as in Palomar's CI
```

To submit a commit of this repository to Palomar, use the
[submission form](https://submit.palomar-registry.org/) with the full 40-character commit SHA.

## Formalization notes

The main theorem is stated as in the paper and proved without additional hypotheses; no gap was
found in the argument. Representation choices and minor reorganizations (none changes a result
of the paper):

- **Oriented graphs and paths.** An oriented graph is a Mathlib `Digraph` with
  `Adj u v → ¬ Adj v u` (excluding loops and opposite arcs; a `Digraph` has no parallel arcs). A
  directed path is a list of vertices, so "length at least `2d`" is `2 * d + 1 ≤ P.length`.
- **`d = 0`.** The paper assumes `d ≥ 1`; the Challenge statement drops this hypothesis since a
  single vertex is a path of length `0`.
- **Systems as a list and a permutation.** A system is a duplicate-free path list together with
  a permutation whose nontrivial cycles are the spare cycles; every cycle of an oriented graph has
  at least three vertices, matching the paper's cycles.
- **Section interfaces as structures.** The proof by contradiction is split along the paper's
  sections; each section's outcome is a `Prop`-valued structure (`Setting`, `Threshold`,
  `Prefix`, `CommonDeg`, `Spares`), proved by one theorem per section and refuted by
  `spares_false`.
- **The reserved set `F`.** As in the paper, `F` is the union of the order-`a` cycles of a
  minimizing system; the remark that `F` is a single cycle is not needed and not formalized.
- **Lemma 2.1 in abstract form**, for an arbitrary family of configurations, applied to the
  concrete families of Sections 3, 4 and 6.
- **Extremal choices** are made with `Nat.find`/finite maxima; tie-breaking may differ in
  inessential ways.
- **Sharpness.** The rotational tournament appears in the paper's introduction as an
  explanation rather than a numbered result; it is formalized (`rot_not_long`) and also serves
  as a non-vacuity witness.
- The historical survey of the introduction is outside the scope.

## Provenance, licence and attribution

- Formalization by WEIWENLAN, **AI-generated** with the GitHub Copilot CLI agent running Claude
  Opus 5.5 (`claude-opus-5.5`). Not human-refereed: Lean and Comparator check the proofs, but
  neither the preprint nor this formalization has had independent expert review.
- The mathematics is due to the cited paper and its author, Jake Brukhman; this is not original
  mathematics. The Lean modules are an adaptation (translation into Lean 4) of the paper, which
  is © 2026 Jake Brukhman under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without
  warranties. No endorsement by or affiliation with the author is implied.
- The Lean code in this repository is licensed under the Apache License 2.0 (`LICENSE`).
  Dependencies retain their own licences.
