import OMAStatements.S_mo_137321

open Matrix OMA.S_mo_137321

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [search, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨latticePoint B w, hw⟩
    · rintro ⟨x, hx⟩
      let xR : Fin n → ℝ := fun i => x i
      have hxR : xR ∈ realPoints A b := by
        intro i
        have he : (A.map (Int.cast : ℤ → ℝ) *ᵥ xR) i = ((A *ᵥ x) i : ℝ) := by
          simp [Matrix.mulVec, dotProduct, xR, Int.cast_sum]
        rw [he]
        exact_mod_cast hx i
      have hb (i : Fin n) : -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ) := by
        have h := abs_le.mp (hB xR hxR i)
        change -(B : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (B : ℝ) at h
        exact_mod_cast h
      let w (i : Fin n) : Fin (2 * B + 1) := ⟨(x i + (B : ℤ)).toNat, by
        have h := hb i
        omega⟩
      have hw : latticePoint B w = x := by
        funext i
        change ((x i + (B : ℤ)).toNat : ℤ) - (B : ℤ) = x i
        have h := hb i
        omega
      exact ⟨w, hw.symm ▸ hx⟩
  · intro hs
    obtain ⟨C, hC⟩ := hs.exists_norm_le
    obtain ⟨B, hB⟩ := exists_nat_gt C
    exact ⟨B, fun x hx i =>
      (show |x i| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i).trans
        ((hC x hx).trans hB.le)⟩
  · intro B U V hUV hU hV hB x hx i
    let R := A.map (Int.cast : ℤ → ℝ)
    let bR : Fin m → ℝ := fun j => b j
    have combination (W : Matrix (Fin n) (Fin m) ℝ) (hW : ∀ j, 0 ≤ W i j) :
        (W *ᵥ (R *ᵥ x)) i ≤ (W *ᵥ bR) i := by
      change (∑ j : Fin m, W i j * (R *ᵥ x) j) ≤ ∑ j : Fin m, W i j * bR j
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hW j)
    have hu := combination U fun j => (hUV i j).1
    have hv := combination V fun j => (hUV i j).2
    change U * R = 1 at hU
    change V * R = -1 at hV
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at hu
    rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hv
    apply abs_le.mpr
    exact ⟨by linarith [hv.trans (hB i).2], hu.trans (hB i).1⟩
