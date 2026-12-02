import OMAStatements.S_mo_476199

namespace OMA.P476199

theorem sq_mod (a : ℕ) (ha : Nat.Coprime a 24) : a ^ 2 % 24 = 1 := by
  have hc : Nat.gcd (a % 24) 24 = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  rw [Nat.pow_mod]
  have hb : a % 24 < 24 := Nat.mod_lt _ (by norm_num)
  generalize a % 24 = b at hb hc ⊢
  interval_cases b <;> simp_all

theorem pow_odd_mod (a x : ℕ) (ha : Nat.Coprime a 24) (hx : Odd x) : a ^ x % 24 = a % 24 := by
  obtain ⟨k, rfl⟩ := hx
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq_mod a ha, one_pow, Nat.one_mod,
    one_mul, Nat.mod_mod]

end OMA.P476199

open OMA.P476199 in
theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz h1 h2
  have e1 := pow_odd_mod p x hp hx
  have e2 := pow_odd_mod q y hq hy
  have e3 := pow_odd_mod r z hr hz
  generalize p ^ x = P at e1 h1 h2
  generalize q ^ y = Q at e2 h1 h2
  generalize r ^ z = R at e3 h1 h2
  omega
