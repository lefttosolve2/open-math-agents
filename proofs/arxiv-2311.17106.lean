import OMAStatements.S_arxiv_2311_17106
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hdiv := Int.emod_add_mul_ediv a (m : ℤ)
  constructor
  · rintro ⟨h1, h2⟩
    simp only [OMA.S_arxiv_2311_17106.qme, OMA.S_arxiv_2311_17106.rme] at h1 h2
    subst h1 h2
    linear_combination (-(e : ℤ)) * hdiv
  · intro hcop h
    have hc : IsCoprime (m : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have h1 : (m : ℤ) ∣ (d - a) * e := ⟨b - c, by linear_combination -h⟩
    have h2 : (m : ℤ) ∣ d - a := hc.dvd_of_dvd_mul_right h1
    have h3 : a % (m : ℤ) = d := by
      have := (Int.modEq_iff_dvd.mpr h2)
      rw [Int.ModEq] at this
      rw [this]
      exact Int.emod_eq_of_lt hd0 hdm
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    refine ⟨?_, h3⟩
    simp only [OMA.S_arxiv_2311_17106.qme]
    rw [h3] at hdiv
    apply mul_left_cancel₀ hm'
    linear_combination h + (e : ℤ) * hdiv
