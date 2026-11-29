import OMAStatements.S_mo_412654

-- Problem: mo-412654
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_412654.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO412654

open OMA.S_mo_412654

variable {m n k : ℕ}

private theorem range_dim (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (Matrix.toEuclideanLin A).range = A.rank := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (A.rank_eq_finrank_range_toLin _ _).symm

private theorem tail_zero (A : Matrix (Fin m) (Fin n) ℝ) (h : A.rank ≤ k) :
    tailNorm k A = 0 := by
  unfold tailNorm
  have hz (i : ℕ) (hi : i ∈ Finset.Ico k m) :
      (Matrix.toEuclideanLin A).singularValues i ^ 2 = 0 := by
    have hr := h.trans (Finset.mem_Ico.mp hi).1
    rw [(Matrix.toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mpr
      (by rwa [range_dim]), zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_eq_zero hz, Real.sqrt_zero]

private theorem tail_pos (A : Matrix (Fin m) (Fin n) ℝ) (h : k < A.rank) :
    0 < tailNorm k A := by
  have hm : k < m := h.trans_le A.rank_le_height
  have hs : 0 < (Matrix.toEuclideanLin A).singularValues k :=
    (Matrix.toEuclideanLin A).singularValues_pos_iff_lt_finrank_range.mpr (by rwa [range_dim])
  apply Real.sqrt_pos.2
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, sq_pos_of_pos hs⟩

private def masked (s : Finset (Fin m)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ s ∧ i.val = j.val then 2 else 0

private theorem masked_rank (s : Finset (Fin m)) :
    (masked (n := n) s).rank ≤ s.card := by
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  change i ∉ s at hi
  funext j
  change (if i ∈ s ∧ i.val = j.val then (2 : ℝ) else 0) = 0
  simp [hi]

private theorem no_convex (hk : 0 < k) (hm : k < m) (hn : k < n) :
    ¬ ConvexOn ℝ Set.univ (tailNorm (m := m) (n := n) k) := by
  intro hc
  let p : Fin m := ⟨k, hm⟩
  let A : Matrix (Fin m) (Fin n) ℝ := masked (Finset.Iio p)
  let B : Matrix (Fin m) (Fin n) ℝ := masked {p}
  have hA : tailNorm k A = 0 := tail_zero A (by
    simpa [A, Fin.card_Iio, p] using (masked_rank (n := n) (Finset.Iio p)))
  have hB : tailNorm k B = 0 := tail_zero B (by
    have hb : B.rank ≤ 1 := by simpa [B] using (masked_rank (n := n) {p})
    exact hb.trans hk)
  let C := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  let r : Fin (k + 1) → Fin m := Fin.castLE hm
  let c : Fin (k + 1) → Fin n := Fin.castLE hn
  have hminor : C.submatrix r c = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i.val < k
      · have hr : r i < p := hi
        have he : r i ≠ p := ne_of_lt hr
        simp only [C, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, A, B, masked,
          Matrix.of_apply, Finset.mem_Iio, Finset.mem_singleton, hr, he, true_and, false_and,
          if_false, Matrix.one_apply_eq, smul_eq_mul]
        change (1 / 2 : ℝ) * (if i.val = i.val then 2 else 0) + 1 / 2 * 0 = 1
        norm_num
      · have he : r i = p := Fin.ext (by change i.val = k; omega)
        simp only [C, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, A, B, masked,
          Matrix.of_apply, Finset.mem_Iio, Finset.mem_singleton, he, lt_irrefl, true_and,
          false_and, if_false, Matrix.one_apply_eq, smul_eq_mul]
        have hv : p.val = (c i).val := congrArg Fin.val he.symm
        norm_num [hv]
    · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      norm_num [C, A, B, masked, Matrix.submatrix_apply, Matrix.one_apply, r, c, hv, h]
  have hrank := C.rank_submatrix_le r c
  rw [hminor, Matrix.rank_one, Fintype.card_fin] at hrank
  have hp : 0 < tailNorm k C := tail_pos C hrank
  have hc' : tailNorm k C ≤ (1 / 2 : ℝ) • tailNorm k A + (1 / 2 : ℝ) • tailNorm k B :=
    hc.2 (Set.mem_univ A) (Set.mem_univ B) (by norm_num) (by norm_num) (by norm_num)
  rw [hA, hB] at hc'
  exact (not_lt_of_ge (by simpa [C] using hc' : tailNorm k C ≤ 0)) hp

end MO412654

theorem OMA.solution : type_of% @OMA.S_mo_412654.main := by
  intro m n k hk
  constructor
  · intro hc
    by_contra! h
    exact MO412654.no_convex hk (lt_min_iff.mp h).1 (lt_min_iff.mp h).2 hc
  · intro h
    have hz (A : Matrix (Fin m) (Fin n) ℝ) : OMA.S_mo_412654.tailNorm k A = 0 :=
      MO412654.tail_zero A ((le_min A.rank_le_height A.rank_le_width).trans h)
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [hz, smul_zero, add_zero, le_refl]

