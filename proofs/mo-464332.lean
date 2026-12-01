import OMAStatements.S_mo_464332

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hnt htr
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne1 : orderOf g ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  haveI := Fact.mk hp
  set h := g ^ (orderOf g / p) with hh
  have hord : orderOf h = p := orderOf_pow_orderOf_div hpos.ne' hpd
  have hh1 : h ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord; exact hp.one_lt.ne' hord.symm
  have hall : ∀ x : G, x ^ p = 1 := by
    intro x
    by_cases hx : x = 1
    · rw [hx, one_pow]
    · obtain ⟨φ, hφ⟩ := htr h x hh1 hx
      rw [← hφ, ← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  refine ⟨p, hp, hall, ?_⟩
  have hpg : IsPGroup p G := fun x => ⟨1, by rw [pow_one]; exact hall x⟩
  haveI : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz1' : z ≠ 1 := fun e => hz1 (Subtype.ext e)
  have hcomm : ∀ x : G, ∀ y : G, x * y = y * x := by
    intro x y
    by_cases hx : x = 1
    · rw [hx, one_mul, mul_one]
    · obtain ⟨φ, hφ⟩ := htr z x hz1' hx
      obtain ⟨w, rfl⟩ := φ.surjective y
      rw [← hφ, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz w]
  exact hcomm
