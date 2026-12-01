import OMAStatements.S_mo_480767
import Mathlib

open OMA.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min (fun s : Fin n → Bool => |signedSum a s|)
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Finset.card_univ, Fintype.card_fun]
  refine ⟨s₀, hs₀, by positivity, ?_, ?_, ?_⟩
  · unfold rademacherExpectation
    apply div_le_div_of_nonneg_right _ hpos.le
    exact Finset.single_le_sum (f := fun s => Real.exp (-|signedSum a s| / 2))
      (fun s _ => (Real.exp_pos _).le) (Finset.mem_univ s₀)
  · unfold rademacherExpectation
    rw [div_le_iff₀ hpos]
    calc (∑ s : Fin n → Bool, Real.exp (-|signedSum a s| / 2))
        ≤ ∑ _s : Fin n → Bool, Real.exp (-|signedSum a s₀| / 2) := by
          apply Finset.sum_le_sum
          intro s _
          apply Real.exp_le_exp.mpr
          linarith [hs₀ s]
      _ = Real.exp (-|signedSum a s₀| / 2) * 2 ^ n := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  · have := Real.exp_pos (-|signedSum a s₀| / 2)
    field_simp
