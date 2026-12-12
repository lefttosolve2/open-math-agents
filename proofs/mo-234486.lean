import OMAStatements.S_mo_234486
import Mathlib
/-- Direct algebra for the twists; explicit 2x2 conjugation; for n ≥ 3 apply the hypothesis to E01, E10, E00 and compare diagonal entries. -/
theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  open OMA.S_mo_234486 in
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U V hUV hVU
      have hm : ∀ P Q : A, U * P * V * (U * Q * V) = U * (P * Q) * V := by
        intro P Q
        calc U * P * V * (U * Q * V) = U * P * (V * U) * Q * V := by noncomm_ring
          _ = _ := by rw [hVU]; noncomm_ring
      refine ⟨fun X Y => by simp only [lieBr]; rw [hm, hm, mul_sub, sub_mul], ?_⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨fun X => V * X * U, fun X => ?_, fun X => ?_⟩
      · calc V * (U * X * V) * U = (V * U) * X * (V * U) := by noncomm_ring
          _ = X := by rw [hVU]; noncomm_ring
      · calc U * (V * X * U) * V = (U * V) * X * (U * V) := by noncomm_ring
          _ = X := by rw [hUV]; noncomm_ring
    · intro τ hτ hτ1 hbij
      refine ⟨fun X Y => ?_, ?_, fun _ h => ?_⟩
      · simp only [lieBr, map_sub, hτ]; noncomm_ring
      · exact neg_involutive.bijective.comp hbij
      · rw [hτ1] at h
        have h2 : (2 : K) • (1 : A) = 0 := by
          rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel 1
        rcases smul_eq_zero.mp h2 with h | h
        · exact two_ne_zero h
        · exact one_ne_zero h
    · intro lam hlam hne
      have hbr : ∀ X Y : A, lieBr (centralTwist lam X) (centralTwist lam Y) =
          centralTwist lam (lieBr X Y) := by
        intro X Y
        have hl := hlam X Y
        simp only [lieBr] at hl
        simp only [centralTwist, lieBr, hl, zero_smul, add_zero, add_mul, mul_add,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
        module
      have i1 : ∀ X : A, centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X := by
        intro X
        simp only [centralTwist, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
        rw [add_assoc, ← add_smul]
        convert add_zero X using 2
        convert zero_smul K (1 : A) using 2
        field_simp; ring
      have i2 : ∀ X : A, centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X := by
        intro X
        simp only [centralTwist, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
        rw [add_assoc, ← add_smul]
        convert add_zero X using 2
        convert zero_smul K (1 : A) using 2
        field_simp; ring
      exact ⟨hbr, fun X => ⟨i1 X, i2 X⟩,
        Function.bijective_iff_has_inverse.mpr ⟨_, i1, i2⟩⟩
    · intro l1 l2 X
      simp only [centralTwist, map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
        LinearMap.smul_apply]
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    · intro hsp lam hlam
      have h0 : lam = 0 := by
        ext a
        obtain ⟨l, rfl⟩ := hsp a
        rw [map_list_sum, List.map_map]
        simp [Function.comp_def, hlam]
      refine ⟨h0, fun X => ?_⟩
      simp [centralTwist, h0]
    · intro σ hσ
      refine ⟨fun X Y hX hY => ?_, fun U V X hU hV hX => ?_⟩
      · simp only [lieBr, map_sub, hσ, hX, hY]; noncomm_ring
      · rw [hσ, hσ, hU, hV, hX]; noncomm_ring
  · intro K _ _ n hn
    refine ⟨fun c hc => ?_, ?_, fun h3 U V c hUV hVU h => ?_⟩
    · have htr1 : (1 : Matrix (Fin n) (Fin n) K).trace = n := by simp
      refine ⟨fun X Y => ?_, ?_, ?_⟩
      · simp only [traceTwist, lieBr, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self,
          mul_zero, zero_smul, add_zero, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        module
      · set d : K := c / (1 + n * c)
        refine Function.bijective_iff_has_inverse.mpr
          ⟨fun X => X - (d * X.trace) • 1, fun X => ?_, fun X => ?_⟩
        · simp only [traceTwist, Matrix.trace_add, Matrix.trace_smul, htr1, smul_eq_mul]
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
          convert add_zero X using 2
          convert zero_smul K (1 : Matrix (Fin n) (Fin n) K) using 2
          simp only [d, div_eq_mul_inv]
          linear_combination (-(c * X.trace)) * mul_inv_cancel₀ hc
        · simp only [traceTwist, Matrix.trace_sub, Matrix.trace_smul, htr1, smul_eq_mul]
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
          convert add_zero X using 2
          convert zero_smul K (1 : Matrix (Fin n) (Fin n) K) using 2
          simp only [d, div_eq_mul_inv]
          linear_combination (-(c * X.trace)) * mul_inv_cancel₀ hc
      · constructor
        · intro hX
          have := congrArg (fun M => M ⟨0, by omega⟩ ⟨0, by omega⟩) (hX 1)
          simp [traceTwist] at this
          rcases this with h | h
          · exact h
          · omega
        · rintro rfl X; simp [traceTwist]
    · refine ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_, fun X => ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [Matrix.eta_fin_two X]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [traceTwist, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring
    · obtain ⟨i0, i1, i2, h01, h02, h12⟩ : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff],
          by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      have htr : ∀ X : Matrix (Fin n) (Fin n) K, (U * X * V).trace = X.trace := by
        intro X
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
      have hφ : ∀ X, U * X * V = -X.transpose - (c * X.trace) • 1 := by
        intro X
        have := h X
        simp only [traceTwist, htr] at this
        rw [this]; abel
      have hmul : ∀ X Y : Matrix (Fin n) (Fin n) K, U * (X * Y) * V = (U * X * V) * (U * Y * V) := by
        intro X Y
        calc U * (X * Y) * V = U * X * 1 * Y * V := by noncomm_ring
          _ = U * X * (V * U) * Y * V := by rw [hVU]
          _ = _ := by noncomm_ring
      have key := hmul (Matrix.single i0 i1 (1 : K)) (Matrix.single i1 i0 1)
      rw [Matrix.single_mul_single_same, hφ, hφ, hφ] at key
      simp only [Matrix.transpose_single, Matrix.trace_single_eq_of_ne (h := h01),
        Matrix.trace_single_eq_of_ne (h := h01.symm), Matrix.trace_single_eq_same, mul_zero, mul_one,
        zero_smul, sub_zero, neg_mul_neg, Matrix.single_mul_single_same] at key
      have e1 := congrArg (fun M => M i2 i2) key
      have e2 := congrArg (fun M => M i0 i0) key
      simp [Matrix.single_apply, Matrix.one_apply, h02.symm, h12.symm, h01, h02, h01.symm, h12] at e1 e2
      first
        | exact one_ne_zero (show (1 : K) = 0 by linear_combination e1 - e2)
        | exact one_ne_zero (show (1 : K) = 0 by linear_combination -e2 - e1)
        | exact one_ne_zero (show (1 : K) = 0 by linear_combination e2 - e1)
        | exact one_ne_zero (show (1 : K) = 0 by linear_combination -e1 - e2)
