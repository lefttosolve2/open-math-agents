import OMAStatements.S_mo_476199
import Mathlib

-- For p coprime to 24, p^2 = 1 mod 24, so odd powers keep the residue.
theorem OMA.odd_pow_mod24 (p x : ℕ) (hp : Nat.Coprime p 24) (hx : Odd x) :
    p ^ x % 24 = p % 24 := by
  obtain ⟨k, rfl⟩ := hx
  have hg : Nat.gcd (p % 24) 24 = 1 := by
    have : Nat.gcd 24 p = 1 := by rw [Nat.gcd_comm]; exact hp
    rwa [Nat.gcd_rec] at this
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hsq : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    generalize p % 24 = m at hg hlt
    interval_cases m <;> simp_all
  have h1 : (p ^ 2) ^ k % 24 = 1 := by
    rw [Nat.pow_mod, hsq]; simp
  rw [pow_succ, pow_mul, Nat.mul_mod, h1]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  intro p q r x y z _ _ _ cp cq cr _ _ _ ox oy oz h1 h2
  have ep := OMA.odd_pow_mod24 p x cp ox
  have eq := OMA.odd_pow_mod24 q y cq oy
  have er := OMA.odd_pow_mod24 r z cr oz
  have a1 : (p ^ x + q) % 24 = (q ^ y + r) % 24 := by rw [h1]
  have a2 : (q ^ y + r) % 24 = (r ^ z + p) % 24 := by rw [h2]
  rw [Nat.add_mod, ep, Nat.add_mod (q ^ y), eq] at a1
  rw [Nat.add_mod, eq, Nat.add_mod (r ^ z), er] at a2
  omega
