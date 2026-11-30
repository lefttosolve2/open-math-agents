import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-!
The up switch at 11: write `x = 10 * k`. Since `8 ∣ x` and `5 ^ 2 ∣ x` (5 is a listed prime dividing
`x`), `k` is divisible by 2 and 5, so `φ(10 * k) = 10 * φ(k)`, and since `11 ∤ x` the number
`y = 11 * k` has `φ(y) = φ(11) * φ(k) = 10 * φ(k) = φ(x)` with `y ≠ x`.
-/

namespace A014197SwitchTwo

theorem totient_mul_of_support : ∀ a : ℕ, 0 < a → ∀ m : ℕ,
    (∀ q : ℕ, q.Prime → q ∣ a → q ∣ m) → (a * m).totient = a * m.totient := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha m h
    by_cases h1 : a = 1
    · subst h1
      simp
    · obtain ⟨q, hq, b, rfl⟩ : ∃ q : ℕ, q.Prime ∧ ∃ b : ℕ, a = q * b :=
        ⟨a.minFac, Nat.minFac_prime h1, Nat.minFac_dvd a⟩
      have hbpos : 0 < b := Nat.pos_of_mul_pos_left ha
      have hblt : b < q * b := by
        have := hq.two_le
        nlinarith
      have hqm : q ∣ m := h q hq (Dvd.intro b rfl)
      have hb := ih b hblt hbpos m (fun r hr hrb => h r hr (Dvd.dvd.mul_left hrb q))
      rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hq (Dvd.dvd.mul_left hqm b), hb, mul_assoc]

theorem support_four {k : ℕ} (h2 : 2 ∣ k) : ∀ q : ℕ, q.Prime → q ∣ 4 → q ∣ k := by
  intro q hq hqd
  have h : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hqd)
  rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]
  exact h2

theorem support_ten {k : ℕ} (h2 : 2 ∣ k) (h5 : 5 ∣ k) :
    ∀ q : ℕ, q.Prime → q ∣ 10 → q ∣ k := by
  intro q hq hqd
  rcases hq.dvd_mul.mp (show q ∣ 2 * 5 from hqd) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]
    exact h2
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h]
    exact h5

end A014197SwitchTwo

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H2 := by
  intro x hx hd h8 hP h5 h11
  have h25 : 5 ^ 2 ∣ x := hP 5 (by simp) h5
  clear hd hP
  obtain ⟨k, rfl⟩ : 10 ∣ x := by omega
  have hk : 0 < k := by omega
  have h2k : 2 ∣ k := by omega
  have h5k : 5 ∣ k := by omega
  have h11k : ¬ 11 ∣ k := fun h => h11 (Dvd.dvd.mul_left h 10)
  have hp11 : Nat.Prime 11 := by norm_num
  have hcop : Nat.Coprime 11 k := (Nat.Prime.coprime_iff_not_dvd hp11).mpr h11k
  refine ⟨11 * k, by omega, by omega, ?_⟩
  rw [A014197SwitchTwo.totient_mul_of_support 10 (by norm_num) k
    (A014197SwitchTwo.support_ten h2k h5k), Nat.totient_mul hcop, Nat.totient_prime hp11]
