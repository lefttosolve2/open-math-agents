import OMAStatements.S_mo_422001
import Mathlib
open OMA.S_mo_422001

theorem OMA.S_mo_422001.mono_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ ts : List K, (∀ t ∈ ts, 0 < t) →
      0 < ts.prod ∧ cuffMonodromy ts 0 0 = ts.prod ∧ cuffMonodromy ts 1 1 = ts.prod⁻¹ ∧
      cuffMonodromy ts 1 0 = 0 ∧ 0 ≤ cuffMonodromy ts 0 1 ∧
      (ts ≠ [] → 0 < cuffMonodromy ts 0 1)
  | [], _ => by simp [cuffMonodromy]
  | t :: ts, h => by
    have ht : 0 < t := h t (by simp)
    obtain ⟨hp, h00, h11, h10, h01, -⟩ :=
      OMA.S_mo_422001.mono_aux ts (fun x hx => h x (by simp [hx]))
    have hpi : 0 < ts.prod⁻¹ := inv_pos.mpr hp
    simp only [cuffMonodromy, fgStepLeft, fgEdge, fgLeft, Matrix.mul_apply, Fin.sum_univ_two,
      mat2, Matrix.of_apply, List.prod_cons]
    simp only [h00, h11, h10]
    refine ⟨mul_pos ht hp, by ring, ?_, by ring, ?_, fun _ => ?_⟩
    · rw [mul_inv]; ring
    · nlinarith [mul_nonneg ht.le h01, mul_pos ht hpi]
    · nlinarith [mul_nonneg ht.le h01, mul_pos ht hpi]

set_option maxHeartbeats 4000000 in
/-- Explicit 2x2 matrix computations: entrywise field identities, induction for the cuff
monodromy, a commutant computation for the diagonal matrix, and substitution of the κ² relation. -/
theorem OMA.solution : type_of% @OMA.S_mo_422001.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ t u a z ht hu ha hz hut
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [det2, fgEdge, mat2]; field_simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp
    · simp [det2, fgRight, mat2]
    · simp [det2, fgLeft, mat2]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp
    · ext i j; fin_cases i <;> fin_cases j
      · simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
        linear_combination (norm := skip) (1 / u ^ 2) * hut
        field_simp
        ring
      all_goals (simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;> ring)
    · ext i j; fin_cases i <;> fin_cases j
      rotate_left 3
      · simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
        linear_combination (norm := skip) (-1 / u ^ 2) * hut
        field_simp
        ring
      all_goals (simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;> ring)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp
  · intro K _ _ _ ts hne hpos
    obtain ⟨hp, h00, h11, h10, h01, hpos01⟩ := OMA.S_mo_422001.mono_aux ts hpos
    have hp0 : ts.prod ≠ 0 := hp.ne'
    simp only
    refine ⟨?_, h00, h11, h10, hpos01 hne, ?_, ?_⟩
    · simp only [det2, h00, h11, h10]; field_simp; ring
    · simp only [tr2, h00, h11]
    · intro h1
      simp only [tr2, h00, h11]
      have hsq : 0 < (ts.prod - 1) ^ 2 := by
        have : ts.prod - 1 ≠ 0 := sub_ne_zero.mpr h1
        positivity
      rw [← sub_pos]
      have : ts.prod + ts.prod⁻¹ - 2 = (ts.prod - 1) ^ 2 / ts.prod := by field_simp; ring
      rw [this]; positivity
  · intro K _ Λ hΛ hΛ2
    have hd : Λ - Λ⁻¹ ≠ 0 := by
      intro h
      apply hΛ2
      have : Λ * (Λ - Λ⁻¹) = 0 := by rw [h, mul_zero]
      field_simp at this
      linear_combination this
    have hd2 : Λ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hΛ2
    refine ⟨?_, ?_⟩
    · intro C
      constructor
      · rintro ⟨hdet, hcomm⟩
        have e01 := congrFun (congrFun hcomm 0) 1
        have e10 := congrFun (congrFun hcomm 1) 0
        simp [fgDiag, mat2, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
        have c01 : C 0 1 = 0 := by
          have : C 0 1 * (Λ - Λ⁻¹) = 0 := by linear_combination -e01
          exact (mul_eq_zero.mp this).resolve_right hd
        have c10 : C 1 0 = 0 := by
          have : C 1 0 * (Λ - Λ⁻¹) = 0 := by linear_combination e10
          exact (mul_eq_zero.mp this).resolve_right hd
        simp only [det2, c01, c10, mul_zero, sub_zero] at hdet
        have h0 : C 0 0 ≠ 0 := by intro h; rw [h, zero_mul] at hdet; exact zero_ne_one hdet
        refine ⟨C 0 0, h0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [fgDiag, mat2, c01, c10]
        field_simp; linear_combination hdet
      · rintro ⟨s, hs, rfl⟩
        refine ⟨by simp [det2, fgDiag, mat2]; field_simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [fgDiag, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · intro u₁ u₂ s s₁ s₂ hs hs₁ hs₂
      simp only
      have hdd : Λ - Λ⁻¹ = (Λ ^ 2 - 1) / Λ := by field_simp
      have hd3 : -1 + Λ ^ 2 ≠ 0 := by rw [neg_add_eq_sub]; exact hd2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [det2, cuffDiag, mat2]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [cuffGlue, cuffDiag, fgDiag, inv2, mat2, Matrix.mul_apply, Fin.sum_univ_two, hdd] <;> field_simp <;> ring
      · simp [det2, cuffGlue, cuffDiag, fgDiag, inv2, mat2, Matrix.mul_apply, Fin.sum_univ_two, hdd]
        field_simp
      · ext i j; fin_cases i <;> fin_cases j <;> simp [cuffGlue, cuffDiag, fgDiag, inv2, mat2, Matrix.mul_apply, Fin.sum_univ_two, hdd] <;> field_simp <;> ring
      · ext i j; fin_cases i <;> fin_cases j <;> simp [cuffGlue, cuffDiag, fgDiag, inv2, mat2, Matrix.mul_apply, Fin.sum_univ_two, hdd] <;> field_simp <;> ring
  · intro K _ a b c ha hb hc
    simp only
    have trA : tr2 (fgTorusA a b) = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
      simp [tr2, fgTorusA, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring
    have trB : tr2 (fgTorusB b c) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ := by
      simp [tr2, fgTorusB, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring
    have trK : tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) =
        -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) := by
      simp [tr2, inv2, fgTorusA, fgTorusB, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply,
        Fin.sum_univ_two]
      field_simp; ring
    have trC : tr2 (fgTorusA a b * inv2 (fgTorusB b c)) = a * c + c * a⁻¹ + c⁻¹ * a⁻¹ := by
      simp [tr2, inv2, fgTorusA, fgTorusB, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply,
        Fin.sum_univ_two]
      field_simp; ring
    refine ⟨?_, ?_, trA, trB, trC, trK, ?_, ?_⟩
    · simp [det2, fgTorusA, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring
    · simp [det2, fgTorusB, fgRight, fgLeft, fgEdge, mat2, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring
    · rw [trA, trB, trC, trK]; field_simp; ring
    · intro Λ Lb κ s hΛ hΛ2 hLb hs hκ
      have hd : Λ - Λ⁻¹ ≠ 0 := by
        intro h
        apply hΛ2
        have : Λ * (Λ - Λ⁻¹) = 0 := by rw [h, mul_zero]
        field_simp at this
        linear_combination this
      have trKfn : tr2 (fgDiag Λ * fnTorusB Λ Lb κ s * inv2 (fgDiag Λ) *
          inv2 (fnTorusB Λ Lb κ s)) = -(Lb ^ 2 + (Lb ^ 2)⁻¹) := by
        simp [tr2, inv2, fgDiag, fnTorusB, mat2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (norm := skip) (2 / (Λ - Λ⁻¹) ^ 2) * hκ
        field_simp
        ring
      have trAfn : tr2 (fgDiag Λ) = Λ + Λ⁻¹ := by simp [tr2, fgDiag, mat2]
      have trBfn : tr2 (fnTorusB Λ Lb κ s) = κ / (Λ - Λ⁻¹) * (s + s⁻¹) := by
        simp [tr2, fnTorusB, mat2]; field_simp
      refine ⟨by simp [det2, fgDiag, mat2]; field_simp, ?_, trAfn, trBfn, trKfn, ?_⟩
      · simp [det2, fnTorusB, mat2]
        linear_combination (norm := skip) (1 / (Λ - Λ⁻¹) ^ 2) * hκ
        field_simp
        ring
      · intro hL h1 h2
        refine ⟨by rw [trAfn, trA, h1], by rw [trBfn, trB, h2], by rw [trKfn, trK, hL]⟩
