import OMAStatements.S_mo_464332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hnt htr
  have hcard : Fintype.card G ≠ 1 := by
    have := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    omega
  set p := (Fintype.card G).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hcard
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (Nat.minFac_dvd (Fintype.card G))
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hord : ∀ g : G, g ≠ 1 → orderOf g = p := by
    intro g hg
    obtain ⟨φ, hφ⟩ := htr x g hx1 hg
    rw [← hφ, MulEquiv.orderOf_eq, hx]
  have hexp : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, one_pow]
    · rw [← hord g hg]
      exact pow_orderOf_eq_one g
  refine ⟨p, hp, hexp, ?_⟩
  have hpg : IsPGroup p G := fun g => ⟨1, by rw [pow_one]; exact hexp g⟩
  haveI := hpg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center G)
  have hz1 : (z : G) ≠ 1 := fun h => hz (Subtype.ext h)
  have hcent : ∀ g : G, g ≠ 1 → ∀ y : G, g * y = y * g := by
    intro g hg y
    obtain ⟨φ, hφ⟩ := htr z g hz1 hg
    have hzc := Subgroup.mem_center_iff.mp z.2 (φ.symm y)
    have h2 := congrArg φ hzc
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at h2
    rw [← hφ]
    exact h2.symm
  intro a b
  by_cases ha : a = 1
  · rw [ha, one_mul, mul_one]
  · exact hcent a ha b
