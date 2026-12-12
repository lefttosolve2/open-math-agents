import OMAStatements.S_mo_321862

open OMA.S_mo_321862


namespace OMA.S_mo_321862

private lemma euler_prime (n : ℕ) (hn : n ∈ Finset.Icc 1 40) :
    Nat.Prime (n ^ 2 - n + 41) := by
  have h1 : n ≤ 40 := (Finset.mem_Icc.mp hn).2
  have h2 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  interval_cases n <;> norm_num

private lemma euler_injOn :
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  intro a ha b hb hab
  have ha' := Set.mem_Icc.mp ha
  have hb' := Set.mem_Icc.mp hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hprod : a * (a - 1) < b * (b - 1) := by
      exact Nat.mul_lt_mul_of_lt_of_lt hlt (Nat.sub_lt_sub_right ha'.1 hlt)
    have ha_sq : a ^ 2 - a = a * (a - 1) := by
      rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
    have hb_sq : b ^ 2 - b = b * (b - 1) := by
      rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
    have hmono : a ^ 2 - a + 41 < b ^ 2 - b + 41 := by
      rw [ha_sq, hb_sq]
      exact Nat.add_lt_add_right hprod 41
    exact (ne_of_lt hmono) hab
  · have hprod : b * (b - 1) < a * (a - 1) := by
      exact Nat.mul_lt_mul_of_lt_of_lt hlt (Nat.sub_lt_sub_right hb'.1 hlt)
    have ha_sq : a ^ 2 - a = a * (a - 1) := by
      rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
    have hb_sq : b ^ 2 - b = b * (b - 1) := by
      rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
    have hmono : b ^ 2 - b + 41 < a ^ 2 - a + 41 := by
      rw [ha_sq, hb_sq]
      exact Nat.add_lt_add_right hprod 41
    exact (ne_of_lt hmono) hab.symm

end OMA.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  exact ⟨euler_prime, euler_injOn⟩
