import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R2_H2_R1

-- Credit: @NathanNT
open EuclideanGeometry Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open SimpleGraph.TripartiteFromTriangles.Graph
open scoped Classical

namespace PackedTriples

variable {α : Type} [Fintype α] {m : ℕ}

-- All three images have the same ambient size, after adjoining isolated
-- vertices. This keeps the normalization in triangle removal uniform.
private def triangles (w : α → Fin 4 → Fin m) :=
  univ.image (fun x => (w x 0, w x 1, w x 2))

private lemma mem_triangles {w : α → Fin 4 → Fin m} {a b c : Fin m} :
    (a,b,c) ∈ triangles w ↔ ∃ x, w x 0 = a ∧ w x 1 = b ∧ w x 2 = c := by
  simp [triangles]

private lemma packed (w : α → Fin 4 → Fin m)
    (hinj : ∀ x y i j, i ≠ j → w x i = w y i → w x j = w y j → x = y) :
    ExplicitDisjoint (triangles w) := by
  constructor
  · intro a b c a' h h'
    obtain ⟨x, hx, hy, hz⟩ := mem_triangles.mp h
    obtain ⟨y, hx', hy', hz'⟩ := mem_triangles.mp h'
    have hxy := hinj x y 1 2 (by decide) (hy.trans hy'.symm) (hz.trans hz'.symm)
    exact hx.symm.trans (hxy ▸ hx' : w x 0 = a')
  · intro a b c b' h h'
    obtain ⟨x, hx, hy, hz⟩ := mem_triangles.mp h
    obtain ⟨y, hx', hy', hz'⟩ := mem_triangles.mp h'
    have hxy := hinj x y 0 2 (by decide) (hx.trans hx'.symm) (hz.trans hz'.symm)
    exact hy.symm.trans (hxy ▸ hy' : w x 1 = b')
  · intro a b c c' h h'
    obtain ⟨x, hx, hy, hz⟩ := mem_triangles.mp h
    obtain ⟨y, hx', hy', hz'⟩ := mem_triangles.mp h'
    have hxy := hinj x y 0 1 (by decide) (hx.trans hx'.symm) (hy.trans hy'.symm)
    exact hz.symm.trans (hxy ▸ hz' : w x 2 = c')

-- An arbitrary triangle, possibly accidental, is recovered from the
-- owners of its 01, 12 and 02 edges in exactly that order.
private lemma count_cliques (v : α → Fin 4 → ℝ²) (w : α → Fin 4 → Fin m)
    (he : ∀ x y i, w x i = w y i ↔ v x i = v y i) :
    ((graph (triangles w)).cliqueFinset 3).card ≤
      (univ.filter (fun t : α × α × α =>
        v t.1 0 = v t.2.2 0 ∧ v t.1 1 = v t.2.1 1 ∧ v t.2.1 2 = v t.2.2 2)).card := by
  let f := fun t : α × α × α => toTriangle (w t.1 0, w t.1 1, w t.2.1 2)
  refine (card_le_card ?_).trans (card_image_le (f := f))
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
    SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
  obtain ⟨a,b,c,habc,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
  obtain ⟨_, hx⟩ := in₀₁_iff.mp hab
  obtain ⟨_, hy⟩ := in₁₂_iff.mp hbc
  obtain ⟨_, hz⟩ := in₀₂_iff.mp hac
  obtain ⟨i, hi₀, hi₁, _⟩ := mem_triangles.mp hx
  obtain ⟨j, _, hj₁, hj₂⟩ := mem_triangles.mp hy
  obtain ⟨k, hk₀, _, hk₂⟩ := mem_triangles.mp hz
  refine mem_image.mpr ⟨(i,j,k), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · exact ⟨(he i k 0).mp (hi₀.trans hk₀.symm), (he i j 1).mp (hi₁.trans hj₁.symm),
      (he j k 2).mp (hj₂.trans hk₂.symm)⟩
  · change toTriangle (w i 0, w i 1, w j 2) = _
    rw [hi₀,hi₁,hj₂]
    exact habc

end PackedTriples

open PackedTriples

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2_H2_R1.H1 := by
  intro r hr
  let ε := 1 / (9 * (r : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hδ := triangleRemovalBound_pos hε
  obtain ⟨q,hq⟩ := exists_nat_gt (2 / triangleRemovalBound ε)
  have hq0 : 0 < q := by
    exact_mod_cast (show (0 : ℝ) < q from lt_trans (by positivity) hq)
  have hqδ := (div_lt_iff₀ hδ).mp hq
  refine ⟨q,hq0,?_⟩
  intro C
  refine ⟨r * C, ?_⟩
  intro α inst v n hv hinj hupper
  by_cases hsmall : r * Fintype.card α ≤ n ^ 4
  · exact hsmall.trans (Nat.le_add_right _ _)
  let A (i : Fin 4) := univ.image (fun x => v x i)
  have hex (i : Fin 4) : Nonempty (↥(A i) ↪ Fin (n ^ 2)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hv i
  let f (i : Fin 4) := Classical.choice (hex i)
  let w (x : α) (i : Fin 4) := f i ⟨v x i, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  have he (x y : α) (i : Fin 4) : w x i = w y i ↔ v x i = v y i := by
    simp only [w, (f i).injective.eq_iff, Subtype.mk.injEq]
  have hw (x y : α) (i j : Fin 4) (hij : i ≠ j)
      (hi : w x i = w y i) (hj : w x j = w y j) : x = y :=
    hinj x y i j hij ((he x y i).mp hi) ((he x y j).mp hj)
  have hi : Function.Injective (fun x => (w x 0, w x 1)) := by
    intro x y h
    exact hw x y 0 1 (by decide) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hα : Fintype.card α ≤ n ^ 4 := by
    have hu := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_add] at hu
    exact hu
  have ht : (triangles w).card = Fintype.card α := by
    unfold triangles
    rw [card_image_of_injective, card_univ]
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact hw x y 0 1 (by decide) h.1 h.2.1
  let _ : ExplicitDisjoint (triangles w) := packed w hw
  have hfar : (graph (triangles w)).FarFromTriangleFree ε := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [ht, Fintype.card_fin]
    push_cast
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hbig : (n : ℝ) ^ 4 < r * (Fintype.card α : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge hsmall
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have htri := hfar.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at htri
  push_cast at htri
  have hcount := count_cliques v w he
  have hqtri := (Nat.mul_le_mul_left q hcount).trans hupper
  have hreal : (q : ℝ) * ((graph (triangles w)).cliqueFinset 3).card ≤ (n : ℝ)^6 + C := by
    exact_mod_cast hqtri
  -- In the dense case the coefficient q forces n⁶ to be bounded by C.
  have hsize : (n : ℝ)^6 ≤ C := by
    have h := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) q)
    have h' := mul_le_mul_of_nonneg_right hqδ.le (show 0 ≤ (n : ℝ) ^ 6 by positivity)
    linarith
  have hn : n ^ 6 ≤ C := by exact_mod_cast hsize
  have h46 : n ^ 4 ≤ n ^ 6 := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.mul_le_mul_left r (hα.trans (h46.trans hn))).trans (Nat.le_add_left _ _)
