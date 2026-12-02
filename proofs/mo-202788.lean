import OMAStatements.S_mo_202788

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hcard
  have h2 : (2 : F) = 0 := by
    have h : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
    rw [hcard] at h
    push_cast at h
    exact eq_zero_of_pow_eq_zero h
  refine ⟨?_, ?_⟩
  · intro x y
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + x * y) * h2
  · intro h3
    have key : ∀ a : F, a ^ 4 + a ^ 2 + a = 0 → a = 0 := by
      intro a hk
      have h8' : a ^ 8 = a := by
        linear_combination (a ^ 3 + a ^ 2 + 1) * (a - 1) * hk + (-a ^ 5 + a ^ 4) * h2
      have h8 : a ^ 2 ^ 3 = a := by
        norm_num
        exact h8'
      have hq : a ^ 2 ^ q = a := by
        rw [← hcard]
        exact FiniteField.pow_card a
      have p3 : Function.IsPeriodicPt (fun x : F => x ^ 2) 3 a := by
        unfold Function.IsPeriodicPt Function.IsFixedPt
        rw [pow_iterate]
        exact h8
      have pq : Function.IsPeriodicPt (fun x : F => x ^ 2) q a := by
        unfold Function.IsPeriodicPt Function.IsFixedPt
        rw [pow_iterate]
        exact hq
      have p1 := p3.gcd pq
      have hg : Nat.gcd 3 q = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
      rw [hg] at p1
      have e : a ^ 2 = a := by
        unfold Function.IsPeriodicPt Function.IsFixedPt at p1
        simpa using p1
      linear_combination hk - (a ^ 2 + a + 2) * e - a * h2
    have hinj : Function.Injective (fun x : F => x ^ 4 + x ^ 2 + x) := by
      intro x y hxy
      have hxy' : x ^ 4 + x ^ 2 + x = y ^ 4 + y ^ 2 + y := hxy
      have hk : (x - y) ^ 4 + (x - y) ^ 2 + (x - y) = 0 := by
        linear_combination hxy' + (-2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 - 2 * x * y ^ 3 + y ^ 4
          - x * y + y ^ 2) * h2
      exact sub_eq_zero.mp (key (x - y) hk)
    exact Finite.injective_iff_bijective.mp hinj
