import OMAStatements.S_mo_422031
import Mathlib

open Matrix OMA.S_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  let g : SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![0, 1; 1, 0], by rw [det_fin_two_of]; decide⟩
  have hu : ∀ t : (ZMod 2)ˣ, t = 1 := by
    decide
  have hright : g ∈ {g | ∀ s ∈ Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    rw [hu t] at ht
    have he : s = 1 := by
      apply Subtype.ext
      rw [ht]
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    simp [he]
  have hleft : g ∉ ZGSk := by
    intro h
    obtain ⟨r, hr⟩ := ({(0 : K), 1, -1} : Finset K).exists_notMem
    have hr' : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by simpa using hr
    let t := Units.mk0 r hr'.1
    have ht : (t : K) ≠ ((t⁻¹ : Kˣ) : K) := by
      intro he
      have hh : r * r = 1 := by
        change (t : K) * (t : K) = 1
        nth_rw 2 [he]
        exact t.mul_inv
      have hz : (r - 1) * (r + 1) = 0 := by linear_combination hh
      rcases mul_eq_zero.mp hz with h₁ | h₂
      · exact hr'.2.1 (sub_eq_zero.mp h₁)
      · exact hr'.2.2 (eq_neg_of_add_eq_zero_left h₂)
    have hcomm := h t
    have he := congrFun (congrFun hcomm (0 : Fin 2)) (1 : Fin 2)
    have hbad : ((t⁻¹ : Kˣ) : K) = (t : K) := by
      simpa [g, OMA.S_mo_422031.diag, Matrix.mul_apply, Fin.sum_univ_two] using he
    exact ht hbad.symm
  intro he
  exact hleft (he ▸ hright)
