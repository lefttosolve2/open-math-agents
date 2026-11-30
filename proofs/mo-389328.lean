import OMAStatements.S_mo_389328

-- Problem: mo-389328 (statement written in this run, statements/mo-389328.lean)
-- Credit: @julianibarz

open scoped Matrix.Norms.Operator
open Matrix OMA.S_mo_389328

private theorem blockTridiag_mulVec_row {n : ℕ} (m : Fin n → ℕ)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (A C : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) ℝ)
    (x : (Σ i, Fin (m i)) → ℝ) (i : Fin n) :
    (fun r => (blockTridiag m B A C *ᵥ x) ⟨i, r⟩) =
      B i *ᵥ (fun c => x ⟨i, c⟩) +
        (∑ j : Fin n, if i.val = j.val + 1 then A i j *ᵥ (fun c => x ⟨j, c⟩) else 0) +
        (∑ j : Fin n, if j.val = i.val + 1 then C i j *ᵥ (fun c => x ⟨j, c⟩) else 0) := by
  classical
  funext r
  change (∑ p : (Σ j, Fin (m j)), blockTridiag m B A C ⟨i, r⟩ p * x p) = _
  rw [Fintype.sum_sigma]
  simp only [Pi.add_apply, Finset.sum_apply]
  have h (j : Fin n) :
      (∑ c : Fin (m j), blockTridiag m B A C ⟨i, r⟩ ⟨j, c⟩ * x ⟨j, c⟩) =
        (if j = i then (B i *ᵥ (fun c => x ⟨i, c⟩)) r else 0) +
        (if i.val = j.val + 1 then A i j *ᵥ (fun c => x ⟨j, c⟩) else 0) r +
        (if j.val = i.val + 1 then C i j *ᵥ (fun c => x ⟨j, c⟩) else 0) r := by
    by_cases hji : j = i
    · subst j
      simp [blockTridiag, Matrix.mulVec, dotProduct]
    · have hij : i ≠ j := Ne.symm hji
      by_cases hA : i.val = j.val + 1
      · have hC : ¬ j.val = i.val + 1 := by omega
        simp only [blockTridiag, dif_neg hij, if_neg hji, if_pos hA, if_neg hC,
          Matrix.mulVec, dotProduct, Pi.zero_apply, zero_add, add_zero]
      · by_cases hC : j.val = i.val + 1
        · simp only [blockTridiag, dif_neg hij, if_neg hji, if_neg hA, if_pos hC,
            Matrix.mulVec, dotProduct, Pi.zero_apply, add_zero, zero_add]
        · simp [blockTridiag, hij, hji, hA, hC]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private theorem norm_sum_block_mulVec_le {n d : ℕ} {m : Fin n → ℕ}
    (P : Fin n → Prop) [DecidablePred P]
    (D : ∀ j, Matrix (Fin d) (Fin (m j)) ℝ) (v : ∀ j, Fin (m j) → ℝ)
    (bound : ℝ) (hv : ∀ j, ‖v j‖ ≤ bound) :
    ‖∑ j : Fin n, if P j then D j *ᵥ v j else 0‖ ≤
      (∑ j : Fin n, if P j then ‖D j‖ else 0) * bound := by
  calc
    _ ≤ ∑ j : Fin n, ‖if P j then D j *ᵥ v j else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, (if P j then ‖D j‖ else 0) * bound := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : P j
      · simp only [if_pos hj]
        exact (linfty_opNorm_mulVec (D j) (v j)).trans
          (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
      · simp [hj]
    _ = _ := (Finset.sum_mul ..).symm

theorem OMA.solution : type_of% @OMA.S_mo_389328.main := by
  classical
  intro n m B A C hB hdom
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (blockTridiag m B A C).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change blockTridiag m B A C *ᵥ x = 0 at hx
  by_contra hxne
  let v (j : Fin n) (c : Fin (m j)) := x ⟨j, c⟩
  obtain ⟨j, hvj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hall
    apply hxne
    funext p
    exact congrFun (hall p.1) p.2
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨j, Finset.mem_univ j⟩
  have hle (k : Fin n) : ‖v k‖ ≤ ‖v i‖ := hmax k (Finset.mem_univ k)
  have hpos : 0 < ‖v i‖ := (norm_pos_iff.mpr hvj).trans_le (hle j)
  have hrow : B i *ᵥ v i +
      (∑ j : Fin n, if i.val = j.val + 1 then A i j *ᵥ v j else 0) +
      (∑ j : Fin n, if j.val = i.val + 1 then C i j *ᵥ v j else 0) = 0 := by
    rw [← blockTridiag_mulVec_row m B A C x i]
    exact funext fun r => congrFun hx ⟨i, r⟩
  let L : Fin n → Fin (m i) → ℝ := fun j =>
    if i.val = j.val + 1 then ((B i)⁻¹ * A i j) *ᵥ v j else 0
  let U : Fin n → Fin (m i) → ℝ := fun j =>
    if j.val = i.val + 1 then ((B i)⁻¹ * C i j) *ᵥ v j else 0
  have hnormalized : v i + (∑ j, L j) + (∑ j, U j) = 0 := by
    have h := congrArg (fun y => (B i)⁻¹ *ᵥ y) hrow
    simpa only [mulVec_add, mulVec_sum, mulVec_mulVec, nonsing_inv_mul _ (hB i), one_mulVec,
      apply_ite (fun y => (B i)⁻¹ *ᵥ y), mulVec_zero, L, U] using h
  have hL := norm_sum_block_mulVec_le (fun j => i.val = j.val + 1)
    (fun j => (B i)⁻¹ * A i j) v ‖v i‖ hle
  have hU := norm_sum_block_mulVec_le (fun j => j.val = i.val + 1)
    (fun j => (B i)⁻¹ * C i j) v ‖v i‖ hle
  have hsum := (norm_add_le (∑ j, L j) (∑ j, U j)).trans (add_le_add hL hU)
  have hvi : v i = -((∑ j, L j) + (∑ j, U j)) :=
    eq_neg_of_add_eq_zero_left (by simpa only [← add_assoc] using hnormalized)
  have hbound := mul_lt_mul_of_pos_right (hdom i) hpos
  rw [one_mul, add_mul] at hbound
  have hnorm : ‖v i‖ = ‖(∑ j, L j) + (∑ j, U j)‖ := by rw [hvi, norm_neg]
  exact (not_lt_of_ge ((le_of_eq hnorm).trans hsum)) hbound
