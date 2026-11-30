import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
Write `x = p * m` with `p` not dividing `m`. Each listed prime `p` has `p - 1` dividing a power
of `1806`, so every prime factor of `p - 1` divides `x` and differs from `p`, hence divides `m`.
Therefore `φ((p - 1) * m) = (p - 1) * φ(m) = φ(p) * φ(m) = φ(x)`, while `(p - 1) * m < x`.
-/

namespace A014197Aux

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

end A014197Aux

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H1 := by
  intro x p hx hd h8 hp hpx hp2
  have hpp : p.Prime ∧ p - 1 ∣ 1806 ^ 8 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> constructor <;> norm_num
  obtain ⟨hprime, hsupp⟩ := hpp
  obtain ⟨m, rfl⟩ := hpx
  have hm : 0 < m := Nat.pos_of_mul_pos_left hx
  have hp1 : 0 < p - 1 := by
    have := hprime.two_le
    omega
  have hpm : ¬ p ∣ m := fun ⟨k, hk⟩ => hp2 ⟨k, by rw [hk]; ring⟩
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hpm
  have key : ((p - 1) * m).totient = (p - 1) * m.totient := by
    apply A014197Aux.totient_mul_of_support _ hp1
    intro q hq hqd
    have hq1806 : q ∣ 1806 := hq.dvd_of_dvd_pow (hqd.trans hsupp)
    have hqx : q ∣ p * m := (hq1806.trans (dvd_pow_self 1806 (by norm_num))).trans hd
    have hqp : ¬ q ∣ p := by
      intro hdvd
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd
      subst heq
      have := Nat.le_of_dvd hp1 hqd
      omega
    exact (hq.dvd_mul.mp hqx).resolve_left hqp
  refine ⟨(p - 1) * m, Nat.mul_pos hp1 hm, ?_, ?_⟩
  · have hlt : (p - 1) * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    exact Nat.ne_of_lt hlt
  · rw [key, Nat.totient_mul hcop, Nat.totient_prime hprime]
