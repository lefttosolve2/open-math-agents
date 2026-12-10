import OMAStatements.S_mo_358583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hcop : Nat.Coprime p 24 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have h' : p ∣ 2 ^ 3 * 3 := by norm_num; exact h
    rcases (Nat.Prime.dvd_mul hp).mp h' with h'' | h''
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h''); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h''; omega
  have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨
      p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  have hsq : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h | h | h | h | h <;> rw [h]
  obtain ⟨A, hA⟩ : ∃ A, p ^ 2 = 24 * A + 1 := ⟨p ^ 2 / 24, by omega⟩
  have hAdiv : (p ^ 2 - 1) / 24 = A := by omega
  set q := p / 24 with hq
  set r := p % 24 with hrdef
  have hpqr : p = 24 * q + r := (Nat.div_add_mod p 24).symm
  have hsq' : p ^ 2 = 24 * (p * q) + p * r := by
    rw [sq]; nth_rewrite 2 [hpqr]; ring
  have hpr : 1 ≤ p * r := Nat.one_le_iff_ne_zero.mpr (by
    apply Nat.mul_ne_zero <;> omega)
  intro x
  have hx : x = A - p * q := by simp only [x, hAdiv]
  have key : 24 * x + 1 = p * r := by rw [hx]; omega
  have hb1 : 1 ≤ x ∧ x ≤ p - 1 := by
    rcases hr with h | h | h | h | h | h | h | h <;> rw [h] at key <;> omega
  refine ⟨hb1.1, hb1.2, ⟨r, key⟩, ?_⟩
  intro y hy hyx hdvd
  have hd : p ∣ (24 * x + 1) - (24 * y + 1) := Nat.dvd_sub (⟨r, key⟩) hdvd
  have he : (24 * x + 1) - (24 * y + 1) = 24 * (x - y) := by omega
  rw [he] at hd
  have hxy : p ∣ x - y := hcop.dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega) hxy
  omega
