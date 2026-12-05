import OMAReductions.R_Green18_green_18_R1

/-!
Counting form of the corners theorem for finite groups whose multiplication commutes.

Given `A ⊆ G × G` of density `α`, we take the triangle indices `(x, y, x * y)` for `(x, y) ∈ A`
and build Mathlib's tripartite graph on `G ⊕ G ⊕ G`. Its explicit triangles are edge-disjoint, so
the graph is `α / 9`-far from triangle-free, and the triangle removal lemma gives at least
`δ * (3|G|)^3` triangles. Every triangle `(a, b, c)` gives a triple `(a, b, c * (a * b)⁻¹)` with
`(x, y), (g x, y), (x, g y) ∈ A`, injectively; at most `|G|^2` of these have `g = 1`.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles SimpleGraph.TripartiteFromTriangles.Graph
  Sum3

namespace OMAGreen18H2

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Triangle indices `(x, y, x * y)` for `(x, y) ∈ A`. -/
def tri (A : Finset (G × G)) : Finset (G × G × G) :=
  A.map ⟨fun p => (p.1, p.2, p.1 * p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

lemma mem_tri {A : Finset (G × G)} {a b c : G} :
    (a, b, c) ∈ tri A ↔ (a, b) ∈ A ∧ c = a * b := by
  simp only [tri, mem_map, Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨x, y, h, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨a, b, h, rfl⟩

lemma card_tri (A : Finset (G × G)) : #(tri A) = #A := card_map _

instance explicitDisjoint (A : Finset (G × G)) : ExplicitDisjoint (tri A) := by
  constructor
  · intro a b c a' h h'
    rw [mem_tri] at h h'
    exact mul_right_cancel (h.2.symm.trans h'.2)
  · intro a b c b' h h'
    rw [mem_tri] at h h'
    exact mul_left_cancel (h.2.symm.trans h'.2)
  · intro a b c c' h h'
    rw [mem_tri] at h h'
    exact h.2.trans h'.2.symm

/-- Triples `(a, b, c)` spanning a triangle of the tripartite graph. -/
def adjTriples (A : Finset (G × G)) : Finset (G × G × G) :=
  univ.filter fun p => (graph (tri A)).Adj (in₀ p.1) (in₁ p.2.1) ∧
    (graph (tri A)).Adj (in₀ p.1) (in₂ p.2.2) ∧ (graph (tri A)).Adj (in₁ p.2.1) (in₂ p.2.2)

lemma card_cliques_le (A : Finset (G × G)) :
    #((graph (tri A)).cliqueFinset 3) ≤ #(adjTriples A) := by
  have hsub : (graph (tri A)).cliqueFinset 3 ⊆ (adjTriples A).image toTriangle := by
    intro s hs
    rw [mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
    obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    rw [mem_image]
    exact ⟨(a, b, c), by
      simp only [adjTriples, mem_filter, mem_univ, true_and]; exact ⟨hab, hac, hbc⟩, by rw [toTriangle_apply]; exact habc⟩
  exact (card_le_card hsub).trans card_image_le

/-- Triples `(x, y, g)` with `(x, y), (g x, y), (x, g y) ∈ A` (trivial `g` allowed). -/
def cornerTriples (A : Finset (G × G)) : Finset (G × G × G) :=
  univ.filter fun p => (p.1, p.2.1) ∈ A ∧ (p.2.2 * p.1, p.2.1) ∈ A ∧ (p.1, p.2.2 * p.2.1) ∈ A

lemma card_adj_le (A : Finset (G × G)) (hcomm : ∀ a b : G, a * b = b * a) :
    #(adjTriples A) ≤ #(cornerTriples A) := by
  refine card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2 * (p.1 * p.2.1)⁻¹)) ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [adjTriples, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, in₀₁_iff,
      in₀₂_iff, in₁₂_iff, mem_tri] at h
    obtain ⟨⟨_, hab, -⟩, ⟨b', hab', rfl⟩, ⟨a', ha'b, hc'⟩⟩ := h
    simp only [cornerTriples, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨hab, ?_, ?_⟩
    · have : a * b' * (a * b)⁻¹ * a = a' := by rw [hc']; group
      rw [this]; exact ha'b
    · have : a * b' * (a * b)⁻¹ * b = b' := by rw [hcomm a b, hcomm a b']; group
      rw [this]; exact hab'
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simp only [mul_left_inj] at h
    rw [h]

lemma card_corner_le (A : Finset (G × G)) :
    #(cornerTriples A) ≤ Green18.numNaiveCorners A + Fintype.card G ^ 2 := by
  unfold Green18.numNaiveCorners
  have hsub : cornerTriples A ⊆ ((univ : Finset (G × G × G)).filter
      fun q : G × G × G => match q with
        | ⟨x, y, g⟩ => g ≠ 1 ∧ (x, y) ∈ A ∧ (g * x, y) ∈ A ∧ (x, g * y) ∈ A) ∪
      ((univ : Finset G) ×ˢ (univ : Finset G) ×ˢ ({1} : Finset G)) := by
    rintro ⟨x, y, g⟩ h
    simp only [cornerTriples, mem_filter, mem_univ, true_and] at h
    by_cases hg : g = 1
    · simp [hg]
    · simp [hg, h]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp [sq]

end OMAGreen18H2

theorem OMA.solution : OMA.R_Green18_green_18_R1.H2 := by
  intro α hα
  have hδ : 0 < triangleRemovalBound (α / 9) := triangleRemovalBound_pos (by positivity)
  set δ := triangleRemovalBound (α / 9) with hδdef
  refine ⟨27 * δ / 2, by positivity, ⌈2 / (27 * δ)⌉₊ + 1, ?_⟩
  intro G _ _ _ A hcomm hn hA
  have hfar : (graph (OMAGreen18H2.tri A)).FarFromTriangleFree (α / 9) := by
    refine farFromTriangleFree (t := OMAGreen18H2.tri A) (𝕜 := ℝ) ?_
    rw [OMAGreen18H2.card_tri]
    push_cast
    have : α / 9 * ((Fintype.card G : ℝ) + Fintype.card G + Fintype.card G) ^ 2 =
        α * (Fintype.card G : ℝ) ^ 2 := by ring
    rw [this]; exact hA
  have h1 := hfar.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum] at h1
  push_cast at h1
  have h2 := (OMAGreen18H2.card_cliques_le A).trans
    ((OMAGreen18H2.card_adj_le A hcomm).trans (OMAGreen18H2.card_corner_le A))
  have h2' : ((#((graph (OMAGreen18H2.tri A)).cliqueFinset 3) : ℕ) : ℝ) ≤
      (Green18.numNaiveCorners A : ℝ) + (Fintype.card G : ℝ) ^ 2 := by exact_mod_cast h2
  have hn' : 2 ≤ 27 * δ * (Fintype.card G : ℝ) := by
    have hlt : 2 / (27 * δ) < (Fintype.card G : ℝ) := by
      exact Nat.lt_of_ceil_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  have hsq : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by positivity
  have hkey : (Fintype.card G : ℝ) ^ 2 * 2 ≤ 27 * δ * (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hn' hsq |>.trans_eq' (by ring) |>.trans_eq (by ring)
  have hcube : δ * ((Fintype.card G : ℝ) + ((Fintype.card G : ℝ) + Fintype.card G)) ^ 3 =
      27 * δ * (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ 2 := by ring
  rw [hcube] at h1
  show (Green18.numNaiveCorners A : ℝ) ≥ 27 * δ / 2 * (Fintype.card G : ℝ) ^ 3
  have : 27 * δ / 2 * (Fintype.card G : ℝ) ^ 3 =
      27 * δ * (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ 2 / 2 := by ring
  rw [this]
  linarith
