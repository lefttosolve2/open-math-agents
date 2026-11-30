import OMAStatements.S_arxiv_2311_17106

open OMA.S_arxiv_2311_17106

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hdiv := Int.mul_ediv_add_emod a (m : ℤ)
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    simp only [qme, rme] at h1 h2
    rw [← h1, ← h2]
    linear_combination (-(e : ℤ)) * hdiv
  · intro hcop h
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hcop' : IsCoprime (m : ℤ) (e : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact Nat.coprime_comm.mp hcop
    have hdvd : (m : ℤ) ∣ e * (a - d) := ⟨c - b, by linear_combination h⟩
    have hdvd' : (m : ℤ) ∣ a - d := hcop'.dvd_of_dvd_mul_left hdvd
    have hr : a % m = d := by
      have h1 : d % m = a % m := (Int.modEq_iff_dvd.mpr hdvd')
      rw [← h1]
      exact Int.emod_eq_of_lt hd0 hdm
    refine ⟨?_, hr⟩
    simp only [qme]
    rw [hr] at hdiv
    apply mul_left_cancel₀ hm'
    linear_combination h + (e : ℤ) * hdiv
