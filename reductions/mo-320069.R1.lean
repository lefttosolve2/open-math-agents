import OMAStatements.S_mo_320069

-- Credit: @para1lel
-- Spectral realizations of edge-transitive polytopes: Winter, arXiv:2009.02179.

namespace OMA.R_mo_320069_R1

open OMA.S_mo_320069 RealInnerProductSpace
open scoped BigOperators

/- The finite search uses a centered orthogonal projection. An edge is a pair
   of columns simultaneously exposed by a coefficient vector. -/
def H1 : Prop :=
  ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    let preserves (p : Equiv.Perm (Fin n)) := ∀ i j, M (p i) (p j) = M i j
    let edge (i j : Fin n) := i ≠ j ∧ ∃ a : Fin n → ℝ,
      (∑ k, a k * M k i) = (∑ k, a k * M k j) ∧
      ∀ l, l ≠ i → l ≠ j → (∑ k, a k * M k l) < (∑ k, a k * M k i)
    M.transpose = M ∧ M * M = M ∧ (∀ i, ∑ j, M i j = 0) ∧
    Function.Injective (fun i j => M j i) ∧
    (∀ i j, ∃ p, preserves p ∧ p i = j) ∧
    (∀ i j k l, edge i j → edge k l →
      ∃ p, preserves p ∧ ((p i = k ∧ p j = l) ∨ (p i = l ∧ p j = k))) ∧
    (∃ i j, edge i j ∧ ∀ p, preserves p → ¬ (p i = j ∧ p j = i))

def H2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.transpose = M → M * M = M →
    ∀ i j, ⟪(WithLp.toLp 2 (fun k => M k i) : E n),
      (WithLp.toLp 2 (fun k => M k j) : E n)⟫ = M i j

theorem projection_is_gram : H2 := by
  intro n M hs hm i j
  have h := inner_matrix_col_col M M i j
  change ⟪(WithLp.toLp 2 (M.transpose i) : E n),
    (WithLp.toLp 2 (M.transpose j) : E n)⟫ = M i j
  exact h.trans (by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs, hm])

private theorem inner_coordinates {n : ℕ} (x y : E n) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private theorem all_vertices_exposed {n : ℕ} {V : Finset (E n)}
    (hNorm : ∀ v ∈ V, ∀ w ∈ V, ‖v‖ ^ 2 = ‖w‖ ^ 2) :
    ∀ v ∈ V, ∃ c : E n, ∀ w ∈ V, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫ := by
  intro v hv
  refine ⟨v, fun w hw hne => ?_⟩
  have hp : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have heq := norm_sub_sq_real v w
  rw [hNorm w hw v hv] at heq
  rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_pos_of_pos hp]

theorem main : H1 → H2 → type_of% @OMA.S_mo_320069.main := by
  classical
  intro h hGram
  obtain ⟨n, M, hsym, hproj, hzero, hcols, hvtrans, hetrans, hnonreverse⟩ := h
  let v (i : Fin n) : E n := WithLp.toLp 2 (fun k => M k i)
  let V := Finset.univ.image v
  let preserves (p : Equiv.Perm (Fin n)) := ∀ i j, M (p i) (p j) = M i j
  let edge (i j : Fin n) := i ≠ j ∧ ∃ a : Fin n → ℝ,
    (∑ k, a k * M k i) = (∑ k, a k * M k j) ∧
    ∀ l, l ≠ i → l ≠ j → (∑ k, a k * M k l) < (∑ k, a k * M k i)
  have hv : Function.Injective v := fun _ _ h => hcols (congrArg WithLp.ofLp h)
  have hV (x : E n) : x ∈ V ↔ ∃ i, v i = x := by simp [V]
  have hvi (i : Fin n) : v i ∈ V := (hV _).mpr ⟨i, rfl⟩
  have hInner (i j : Fin n) : ⟪v i, v j⟫ = M i j := hGram n M hsym hproj i j
  have hd (i j : Fin n) : M i i = M j j := by
    obtain ⟨p, hp, hpij⟩ := hvtrans j i
    simpa only [hpij] using hp j j
  have hNorm : ∀ x ∈ V, ∀ y ∈ V, ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (hV x).mp hx
    obtain ⟨j, rfl⟩ := (hV y).mp hy
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hInner, hInner, hd i j]
  have hsum : ∑ x ∈ V, x = 0 := by
    change (∑ x ∈ Finset.univ.image v, x) = 0
    rw [Finset.sum_image hv.injOn]
    ext k
    change EuclideanSpace.projₗ k (∑ i, v i) = EuclideanSpace.projₗ k 0
    rw [map_sum, map_zero]
    exact hzero k
  have he (i j : Fin n) : IsEdge V (v i) (v j) ↔ edge i j := by
    have hCoord (a : E n) (t : Fin n) : ⟪a, v t⟫ = ∑ k, a k * M k t := inner_coordinates a (v t)
    constructor
    · rintro ⟨_, _, hne, a, heq, hlt⟩
      refine ⟨fun hh => hne (congrArg v hh), WithLp.ofLp a, ?_, ?_⟩
      · exact (hCoord a i).symm.trans (heq.trans (hCoord a j))
      · intro l hli hlj
        rw [← hCoord a l, ← hCoord a i]
        exact hlt (v l) (hvi l) (fun hz => hli (hv hz)) (fun hz => hlj (hv hz))
    · rintro ⟨hne, a, heq, hlt⟩
      let c : E n := WithLp.toLp 2 a
      refine ⟨hvi i, hvi j, fun hz => hne (hv hz), c, ?_, ?_⟩
      · rw [hCoord, hCoord]
        exact heq
      · intro x hx hxi hxj
        obtain ⟨l, rfl⟩ := (hV x).mp hx
        rw [hCoord, hCoord]
        exact hlt l (fun hz => hxi (congrArg v hz)) (fun hz => hxj (congrArg v hz))
  have realize (p : Equiv.Perm (Fin n)) (hp : preserves p) :
      ∃ g, IsSym V g ∧ ∀ i, g (v i) = v (p i) := by
    let g : E n ≃ₗᵢ[ℝ] E n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    have hg (i : Fin n) : g (v i) = v (p i) := by
      ext k
      change M (p.symm k) i = M k (p i)
      simpa only [Equiv.apply_symm_apply] using (hp (p.symm k) i).symm
    refine ⟨g, fun x => ⟨?_, ?_⟩, hg⟩
    · intro hx
      obtain ⟨i, rfl⟩ := (hV x).mp hx
      rw [hg]
      exact hvi (p i)
    · intro hx
      obtain ⟨i, hi⟩ := (hV (g x)).mp hx
      refine (hV x).mpr ⟨p.symm i, g.injective ?_⟩
      rw [hg, Equiv.apply_symm_apply]
      exact hi
  have represent (g : E n ≃ₗᵢ[ℝ] E n) (hg : IsSym V g) :
      ∃ p, preserves p ∧ ∀ i, g (v i) = v (p i) := by
    have hF (i : Fin n) : ∃ j, v j = g (v i) := (hV _).mp ((hg _).mp (hvi i))
    let f (i : Fin n) := (hF i).choose
    have hf (i : Fin n) : v (f i) = g (v i) := (hF i).choose_spec
    have hinj : Function.Injective f := by
      intro i j hEq
      apply hv
      apply g.injective
      rw [← hf i, ← hf j, hEq]
    let p := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
    have hp (i : Fin n) : g (v i) = v (p i) := (hf i).symm
    refine ⟨p, fun i j => ?_, hp⟩
    rw [← hInner (p i) (p j), ← hp i, ← hp j, g.inner_map_map, hInner]
  refine ⟨n, V, hsum, all_vertices_exposed hNorm, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := (hV x).mp hx
    obtain ⟨j, rfl⟩ := (hV y).mp hy
    obtain ⟨p, hp, hpij⟩ := hvtrans i j
    obtain ⟨g, hg, hgv⟩ := realize p hp
    exact ⟨g, hg, (hgv i).trans (congrArg v hpij)⟩
  · intro x y z t hxy hzt
    obtain ⟨i, rfl⟩ := (hV x).mp hxy.1
    obtain ⟨j, rfl⟩ := (hV y).mp hxy.2.1
    obtain ⟨k, rfl⟩ := (hV z).mp hzt.1
    obtain ⟨l, rfl⟩ := (hV t).mp hzt.2.1
    obtain ⟨p, hp, heq⟩ := hetrans i j k l ((he _ _).mp hxy) ((he _ _).mp hzt)
    obtain ⟨g, hg, hgv⟩ := realize p hp
    refine ⟨g, hg, ?_⟩
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨(hgv i).trans (congrArg v h₁), (hgv j).trans (congrArg v h₂)⟩
    · exact Or.inr ⟨(hgv i).trans (congrArg v h₁), (hgv j).trans (congrArg v h₂)⟩
  · obtain ⟨i, j, hij, hnr⟩ := hnonreverse
    have hij' := (he i j).mpr hij
    have hs : IsEdge V (v j) (v i) := by
      obtain ⟨hi, hj, hne, c, hEq, hlt⟩ := hij'
      refine ⟨hj, hi, hne.symm, c, hEq.symm, fun x hx hxj hxi => ?_⟩
      exact (hlt x hx hxi hxj).trans_eq hEq
    refine ⟨v i, v j, v j, v i, hij', hs, fun g hg hRev => ?_⟩
    obtain ⟨p, hp, hgv⟩ := represent g hg
    exact hnr p hp ⟨hv ((hgv i).symm.trans hRev.1), hv ((hgv j).symm.trans hRev.2)⟩

end OMA.R_mo_320069_R1
