import OMAStatements.S_mo_416024
import Mathlib

namespace OMA.P416024

theorem cop (t : ℕ) : Nat.Coprime (1323 * t ^ 2 + 357 * t + 17) (2646 * t ^ 2 + 420 * t + 20) := by
  apply Nat.coprime_of_dvd
  intro q hq hx hw
  have h2x : q ∣ (2646 * t ^ 2 + 420 * t + 20) + 14 * (21 * t + 1) := by
    have : (2646 * t ^ 2 + 420 * t + 20) + 14 * (21 * t + 1) = 2 * (1323 * t ^ 2 + 357 * t + 17) := by
      ring
    rw [this]
    exact Dvd.dvd.mul_left hx 2
  have h14 : q ∣ 14 * (21 * t + 1) := (Nat.dvd_add_right hw).mp h2x
  have hsmall : q = 2 ∨ q = 3 ∨ q = 7 := by
    rcases (Nat.Prime.dvd_mul hq).mp h14 with h | h
    · have h' : q ∣ 2 * 7 := h
      rcases (Nat.Prime.dvd_mul hq).mp h' with h'' | h''
      · left
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h''
      · right
        right
        exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h''
    · have h3 : q ∣ (21 * t + 1) * (63 * t + 14) + 3 := by
        have : (21 * t + 1) * (63 * t + 14) + 3 = 1323 * t ^ 2 + 357 * t + 17 := by ring
        rw [this]
        exact hx
      have : q ∣ 3 := (Nat.dvd_add_right (Dvd.dvd.mul_right h _)).mp h3
      right
      left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this
  have hz : ((1323 * t ^ 2 + 357 * t + 17 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at hz
  rcases hsmall with rfl | rfl | rfl
  · generalize (t : ZMod 2) = s at hz
    revert hz
    revert s
    decide
  · generalize (t : ZMod 3) = s at hz
    revert hz
    revert s
    decide
  · generalize (t : ZMod 7) = s at hz
    revert hz
    revert s
    decide

end OMA.P416024

theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun t =>
    (1323 * t ^ 2 + 357 * t + 17, 1764 * t ^ 2 + 252 * t + 14, 2205 * t ^ 2 + 315 * t + 7,
      2646 * t ^ 2 + 420 * t + 20)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro t s h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨-, -, -, h4⟩ := h
    rcases lt_trichotomy t s with hts | hts | hts
    · nlinarith
    · exact hts
    · nlinarith
  · intro t
    simp only [f, Set.mem_setOf_eq]
    refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, by ring⟩
    have hcop := OMA.P416024.cop t
    have h1 : Nat.gcd (Nat.gcd (1323 * t ^ 2 + 357 * t + 17) (1764 * t ^ 2 + 252 * t + 14))
        (Nat.gcd (2205 * t ^ 2 + 315 * t + 7) (2646 * t ^ 2 + 420 * t + 20)) ∣
        Nat.gcd (1323 * t ^ 2 + 357 * t + 17) (2646 * t ^ 2 + 420 * t + 20) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    exact Nat.dvd_one.mp h1
