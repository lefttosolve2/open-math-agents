import OMAStatements.S_mo_459632
import Mathlib
open OMA.S_mo_459632
open MvPolynomial
namespace OMAAux_S_mo_459632

theorem main_aux :
    ∀ f g : MvPolynomial (Fin 3) ℚ, f.IsSymmetric → g.IsSymmetric →
      f * g = s3 - s21 + s111 → f.totalDegree = 0 ∨ g.totalDegree = 0  := by
  intro f g hf hg hfg
  have hcubic : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
    rw [hfg]; unfold s3 s21 s111; ring
  have heval : ∀ p : Fin 3 → ℚ, eval p f * eval p g = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by
    intro p
    have := congrArg (eval p) hcubic
    simpa using this
  have hne : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
    intro h
    have := congrArg (eval ![1,0,0]) h
    simp at this
  have hf0 : f ≠ 0 := by
    intro h; rw [h, zero_mul] at hcubic; exact hne hcubic.symm
  have hg0 : g ≠ 0 := by
    intro h; rw [h, mul_zero] at hcubic; exact hne hcubic.symm
  have hdeg : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      rw [totalDegree_X_pow]
  have hsum : f.totalDegree + g.totalDegree ≤ 3 := by
    rw [← totalDegree_mul_of_isDomain hf0 hg0, hcubic]
    exact hdeg
  have key : ∀ u v : MvPolynomial (Fin 3) ℚ, u.IsSymmetric → u.totalDegree = 1 →
      (∀ p : Fin 3 → ℚ, eval p u * eval p v = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3) → False := by
    intro u v hu hu1 huv
    obtain ⟨a, ha⟩ : ∃ a, a = coeff 0 u := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = coeff (Finsupp.single (0 : Fin 3) 1) u := ⟨_, rfl⟩
    have hsym : ∀ i : Fin 3, coeff (Finsupp.single i 1) u = b := by
      intro i
      have h1 := coeff_rename_mapDomain (Equiv.swap (0 : Fin 3) i) (Equiv.injective _) u (Finsupp.single 0 1)
      rw [hu (Equiv.swap (0 : Fin 3) i), Finsupp.mapDomain_single, Equiv.swap_apply_left] at h1
      rw [hb, h1]
    have hform : u = C a + C b * (X 0 + X 1 + X 2) := by
      ext d
      rw [coeff_add, coeff_C, coeff_C_mul, coeff_add, coeff_add]
      simp only [coeff_X']
      by_cases h0 : d = 0
      · subst h0
        have h3 : ∀ i : Fin 3, Finsupp.single i 1 ≠ 0 := fun i => by
          simp [Finsupp.single_eq_zero]
        rw [if_pos rfl, if_neg (h3 0), if_neg (h3 1), if_neg (h3 2), ← ha]
        ring
      · rw [if_neg (Ne.symm h0), zero_add]
        by_cases h1 : ∃ i : Fin 3, d = Finsupp.single i 1
        · obtain ⟨i, rfl⟩ := h1
          rw [hsym]
          have h3 : ∀ j : Fin 3, (Finsupp.single j 1 = (Finsupp.single i 1 : Fin 3 →₀ ℕ)) ↔ j = i :=
            fun j => Finsupp.single_left_inj one_ne_zero
          simp only [h3]
          fin_cases i <;> simp
        · rw [if_neg (fun h => h1 ⟨0, h.symm⟩), if_neg (fun h => h1 ⟨1, h.symm⟩),
            if_neg (fun h => h1 ⟨2, h.symm⟩), add_zero, add_zero, mul_zero]
          by_contra hc
          have h2 : (d.sum fun _ e => e) ≤ 1 := hu1 ▸ le_totalDegree (mem_support_iff.mpr hc)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h2
          have h3 : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
            by_contra h4
            rw [not_or, not_or] at h4
            apply h0
            ext j
            fin_cases j
            · exact not_not.mp h4.1
            · exact not_not.mp h4.2.1
            · exact not_not.mp h4.2.2
          apply h1
          rcases h3 with h3 | h3 | h3
          · refine ⟨0, ?_⟩
            ext j
            fin_cases j <;> simp <;> omega
          · refine ⟨1, ?_⟩
            ext j
            fin_cases j <;> simp <;> omega
          · refine ⟨2, ?_⟩
            ext j
            fin_cases j <;> simp <;> omega
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, C_0, zero_mul, add_zero] at hform
      rw [hform, totalDegree_C] at hu1
      exact zero_ne_one hu1
    have hz : ∀ p : Fin 3 → ℚ, p 0 + p 1 + p 2 = -a / b → p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 = 0 := by
      intro p hp
      have h1 : eval p u = 0 := by
        rw [hform]
        simp only [map_add, map_mul, eval_C, eval_X]
        rw [hp]; field_simp; ring
      rw [← huv p, h1, zero_mul]
    obtain ⟨s, hs⟩ : ∃ s, s = -a / b := ⟨_, rfl⟩
    have h1 := hz ![s, 0, 0] (by simp [hs])
    simp at h1
    have h2 := hz ![1, -1, 0] (by simp [← hs, h1])
    have h3 := hz ![1, 1, -2] (by simp [← hs, h1]; norm_num)
    simp at h3
    norm_num at h3
  by_contra hc
  rw [not_or] at hc
  have h1 : f.totalDegree = 1 ∨ g.totalDegree = 1 := by omega
  rcases h1 with h1 | h1
  · exact key f g hf h1 heval
  · exact key g f hg h1 (fun p => by rw [mul_comm]; exact heval p)
end OMAAux_S_mo_459632

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by exact @OMAAux_S_mo_459632.main_aux
