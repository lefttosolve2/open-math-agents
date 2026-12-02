import OMAStatements.S_arxiv_2311_17106

open OMA.S_arxiv_2311_17106

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d _ _ hd0 hdm
  constructor
  · rintro ⟨rfl,rfl⟩
    unfold qme rme
    have h := Int.emod_add_mul_ediv a (m:ℤ)
    linear_combination -(e:ℤ)*h
  · intro hcop h
    have hc : IsCoprime (m : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hdiv : (m : ℤ) ∣ (a-d)*e := ⟨c-b, by linear_combination h⟩
    have hdiv' : (m : ℤ) ∣ a-d := hc.dvd_of_dvd_mul_right hdiv
    have heq : a % m = d := by
      have hmod := Int.emod_eq_zero_of_dvd hdiv'
      have hd : d % (m:ℤ) = d := Int.emod_eq_of_lt hd0 hdm
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod).trans hd
    have hdecomp : (m : ℤ) * (a / m) + d = a := by
      rw [← heq, add_comm]
      exact Int.emod_add_mul_ediv _ _
    refine ⟨?_, heq⟩
    unfold qme
    have heq' : (m:ℤ)*((e:ℤ)*(a/m)+b-c) = 0 := by
      linear_combination (e:ℤ)*hdecomp+h
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left (by exact_mod_cast hm.ne'))
