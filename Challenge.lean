module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card

/-!
# Thomassé's directed path conjecture for oriented graphs

This file is the statement a reader should audit. It imports only Mathlib.

It states the main theorem of

* Jake Brukhman, *An elementary proof of Thomassé's directed path conjecture*,
  arXiv:2612.09406 (v1), <https://arxiv.org/abs/2612.09406>,

namely Thomassé's conjecture: **every finite nonempty oriented graph of minimum outdegree at
least `d` contains a directed path of length at least `2d`**, together with the fact, recorded
in the paper's introduction, that the bound is best possible.

## Conventions

* A digraph on a vertex type `V` is Mathlib's `Digraph V`, an arbitrary relation
  `G.Adj : V → V → Prop` ("there is an arc from `u` to `v`"). There are no multiple arcs.
* An *oriented graph* (`IsOrientedGraph`) is a digraph with no loop and no pair of opposite arcs.
* A *directed path* (`IsDirectedPath`) is recorded by its list of vertices `[v₀, …, vₖ]`:
  nonempty, without repeated vertices, with an arc `vᵢ → vᵢ₊₁` for each `i < k`. Its length is
  its number of arcs, `k = P.length - 1`; so "a path of length at least `2d`" is written
  `2 * d + 1 ≤ P.length`, i.e. a path on at least `2d + 1` vertices.
* `outDegree G v` is the number of out-neighbours of `v`.

The paper states the theorem for positive integers `d`; for `d = 0` it holds trivially (a single
vertex is a path of length `0`), so the hypothesis `0 < d` is not needed below.
-/

public section

namespace Thomasse

variable {V : Type*}

/-- A digraph `G` is an *oriented graph* if it never has arcs in both directions between two
vertices: `G.Adj u v → ¬ G.Adj v u`. Taking `u = v` shows that an oriented graph has no loops. -/
@[expose] def IsOrientedGraph (G : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.Adj v u

/-- `P = [v₀, v₁, …, vₖ]` is a *directed path* in `G`: the list is nonempty, has no repeated
vertex, and `G.Adj vᵢ vᵢ₊₁` holds for every `i < k` (`List.IsChain`). Its length (number of arcs)
is `P.length - 1`. -/
@[expose] def IsDirectedPath (G : Digraph V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj

/-- The *outdegree* of `v` in `G`: the number of vertices `w` with an arc `v → w`. (`Set.ncard`
is the cardinality of a finite set; all vertex types below are finite.) -/
@[expose] noncomputable def outDegree (G : Digraph V) (v : V) : ℕ :=
  {w : V | G.Adj v w}.ncard

/-- **Theorem 1.1 of arXiv:2612.09406 (Thomassé's conjecture for oriented graphs).**
Every finite nonempty oriented graph in which every vertex has outdegree at least `d` contains a
directed path of length at least `2d`, i.e. a directed path on at least `2d + 1` vertices. -/
theorem thomasse [Finite V] [Nonempty V] (G : Digraph V) (hG : IsOrientedGraph G) (d : ℕ)
    (hdeg : ∀ v, d ≤ outDegree G v) :
    ∃ P : List V, IsDirectedPath G P ∧ 2 * d + 1 ≤ P.length := by
  sorry

/-- Theorem 1.1, exact form: under the same hypotheses there is a directed path of length exactly
`2d`, i.e. on exactly `2d + 1` vertices. -/
theorem thomasse_length_eq [Finite V] [Nonempty V] (G : Digraph V) (hG : IsOrientedGraph G)
    (d : ℕ) (hdeg : ∀ v, d ≤ outDegree G v) :
    ∃ P : List V, IsDirectedPath G P ∧ P.length = 2 * d + 1 := by
  sorry

/-- **Sharpness** (introduction of arXiv:2612.09406). For every `d` the bound `2d` cannot be
improved: there is an oriented graph on `2d + 1` vertices that is a tournament (any two distinct
vertices are joined by an arc) and in which every vertex has outdegree exactly `d`, but which has
no directed path of length `2d + 1`, i.e. on `2d + 2` vertices. (The witness in the proof is the
rotational tournament on `ℤ/(2d+1)`, with an arc `x → x + i` for `1 ≤ i ≤ d`.) -/
theorem thomasse_sharp (d : ℕ) :
    ∃ (W : Type) (G : Digraph W), Finite W ∧ Nat.card W = 2 * d + 1 ∧ IsOrientedGraph G ∧
      (∀ x y : W, x ≠ y → G.Adj x y ∨ G.Adj y x) ∧ (∀ v, outDegree G v = d) ∧
      ¬ ∃ P : List W, IsDirectedPath G P ∧ 2 * d + 2 ≤ P.length := by
  sorry

end Thomasse
