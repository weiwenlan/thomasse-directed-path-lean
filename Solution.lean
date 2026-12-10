module

public import Papers.arxiv_2612_09406.Sharpness

/-!
# Solution: proofs of the statements in `Challenge.lean`

The definitions below are copied verbatim from `Challenge.lean`. The proofs bridge them to the
formalization of arXiv:2612.09406 vendored under `Papers/arxiv_2612_09406/` (originally
google-deepmind/formal-papers-2026, pull request #35), which is stated with the `PaperLib`
notions `Digraph.IsOriented`, `Digraph.IsDirectedPath` and `Digraph.outDegree`. The bridging
lemmas `isOrientedGraph_iff`, `isDirectedPath_iff` and `outDegree_eq` show that these agree with
the Mathlib-only definitions of the Challenge.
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

/-! ### Bridges to the `PaperLib` definitions used by the proof development -/

theorem isOrientedGraph_iff (G : Digraph V) : IsOrientedGraph G ↔ G.IsOriented :=
  Digraph.isOriented_iff.symm

theorem isDirectedPath_iff (G : Digraph V) (P : List V) :
    IsDirectedPath G P ↔ G.IsDirectedPath P :=
  Digraph.isDirectedPath_iff.symm

theorem outDegree_eq [Fintype V] (G : Digraph V) (v : V) : outDegree G v = G.outDegree v := by
  rw [Digraph.outDegree_def, Digraph.outNeighborSet_def, outDegree]

/-! ### The compared theorems -/

theorem thomasse [Finite V] [Nonempty V] (G : Digraph V) (hG : IsOrientedGraph G) (d : ℕ)
    (hdeg : ∀ v, d ≤ outDegree G v) :
    ∃ P : List V, IsDirectedPath G P ∧ 2 * d + 1 ≤ P.length := by
  let := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨[v], (isDirectedPath_iff G _).2 (Digraph.isDirectedPath_singleton G v), by simp⟩
  · obtain ⟨P, hP, hlen⟩ := Papers.arxiv_2612_09406.thomasse G ((isOrientedGraph_iff G).1 hG)
      hd (fun v => (outDegree_eq G v) ▸ hdeg v)
    exact ⟨P, (isDirectedPath_iff G P).2 hP, hlen⟩

theorem thomasse_length_eq [Finite V] [Nonempty V] (G : Digraph V) (hG : IsOrientedGraph G)
    (d : ℕ) (hdeg : ∀ v, d ≤ outDegree G v) :
    ∃ P : List V, IsDirectedPath G P ∧ P.length = 2 * d + 1 := by
  let := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨[v], (isDirectedPath_iff G _).2 (Digraph.isDirectedPath_singleton G v), by simp⟩
  · obtain ⟨P, hP, hlen⟩ := Papers.arxiv_2612_09406.thomasse_length_eq G
      ((isOrientedGraph_iff G).1 hG) hd (fun v => (outDegree_eq G v) ▸ hdeg v)
    exact ⟨P, (isDirectedPath_iff G P).2 hP, hlen⟩

theorem thomasse_sharp (d : ℕ) :
    ∃ (W : Type) (G : Digraph W), Finite W ∧ Nat.card W = 2 * d + 1 ∧ IsOrientedGraph G ∧
      (∀ x y : W, x ≠ y → G.Adj x y ∨ G.Adj y x) ∧ (∀ v, outDegree G v = d) ∧
      ¬ ∃ P : List W, IsDirectedPath G P ∧ 2 * d + 2 ≤ P.length := by
  refine ⟨ZMod (2 * d + 1), Papers.arxiv_2612_09406.rot d, inferInstance, ?_,
    (isOrientedGraph_iff _).2 (Papers.arxiv_2612_09406.rot_isOriented d),
    fun x y hxy => Papers.arxiv_2612_09406.rot_adj_or_adj d hxy, fun v => ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
  · rw [outDegree_eq]
    exact Papers.arxiv_2612_09406.rot_outDegree d v
  · rintro ⟨P, hP, hlen⟩
    exact Papers.arxiv_2612_09406.rot_not_long d ⟨P, (isDirectedPath_iff _ _).1 hP, hlen⟩

end Thomasse
