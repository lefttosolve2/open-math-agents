import OMAStatements.S_mo_374137
import Mathlib

namespace OMA.S_mo_374137.Aux

open OMA.S_mo_374137

lemma lc_apply (a b c d : ℂ) (g : Fin 4 → ℂ) :
    Fintype.linearCombination ℂ (w a b c d) g =
      ![g 0 * a + g 2 * c, g 0 * b + g 3 * c, g 1 * a + g 2 * d, g 1 * b + g 3 * d] := by
  rw [Fintype.linearCombination_apply, Fin.sum_univ_four]
  funext j
  fin_cases j <;> simp [w]

lemma rel (a b c d : ℂ) : Fintype.linearCombination ℂ (w a b c d) ![c, d, -a, -b] = 0 := by
  rw [lc_apply]
  funext j
  fin_cases j <;> simp <;> ring

lemma ker_le (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hcd : ¬ (c = 0 ∧ d = 0)) :
    LinearMap.ker (Fintype.linearCombination ℂ (w a b c d)) =
      Submodule.span ℂ {(![c, d, -a, -b] : Fin 4 → ℂ)} := by
  apply le_antisymm
  · intro g hg
    rw [LinearMap.mem_ker, lc_apply] at hg
    have e1 := congrFun hg 0
    have e2 := congrFun hg 1
    have e3 := congrFun hg 2
    have e4 := congrFun hg 3
    simp at e1 e2 e3 e4
    rw [Submodule.mem_span_singleton]
    have fin : ∀ l : ℂ, g 0 = l * c → g 1 = l * d → g 2 = -(l * a) → g 3 = -(l * b) →
        ∃ l : ℂ, l • (![c, d, -a, -b] : Fin 4 → ℂ) = g := by
      intro l h0 h1 h2 h3
      refine ⟨l, ?_⟩
      funext j
      fin_cases j <;> simp [h0, h1, h2, h3]
    have cancel : ∀ x : ℂ, x * a = 0 → x * b = 0 → x = 0 := by
      intro x h1 h2
      by_contra hx
      exact hab ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd => hcd ⟨hc, hd⟩
      subst hc
      refine fin (g 1 / d) ?_ ?_ ?_ ?_
      · have := cancel (g 0) (by linear_combination e1) (by linear_combination e2)
        simp [this]
      · field_simp
      · field_simp
        linear_combination e3
      · field_simp
        linear_combination e4
    · refine fin (g 0 / c) ?_ ?_ ?_ ?_
      · field_simp
      · have := cancel (g 1 - g 0 / c * d) (by field_simp; linear_combination c * e3 - d * e1)
          (by field_simp; linear_combination c * e4 - d * e2)
        linear_combination this
      · field_simp
        linear_combination e1
      · field_simp
        linear_combination e2
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact rel a b c d

end OMA.S_mo_374137.Aux

theorem OMA.solution : type_of% @OMA.S_mo_374137.main := by
  open OMA.S_mo_374137 OMA.S_mo_374137.Aux in
  intro a b c d
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro h
    by_cases hz : c = 0 ∧ d = 0 ∧ a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      have := h ![1, 0, 0, 0] (by
        have := lc_apply 0 0 0 0 ![1, 0, 0, 0]
        rw [Fintype.linearCombination_apply] at this
        rw [this]
        funext j
        fin_cases j <;> simp)
      simpa using this 0
    · have := h ![c, d, -a, -b] (by
        have := rel a b c d
        simpa [Fintype.linearCombination_apply] using this)
      apply hz
      refine ⟨by simpa using this 0, by simpa using this 1, by simpa using this 2, by simpa using this 3⟩
  · intro hab hcd
    have h := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℂ (w a b c d))
    rw [Fintype.range_linearCombination, ker_le a b c d hab hcd, Module.finrank_fin_fun] at h
    rw [finrank_span_singleton] at h
    · omega
    · intro h0
      have := congrFun h0 0
      have := congrFun h0 1
      have := congrFun h0 2
      have := congrFun h0 3
      simp at *
      tauto
