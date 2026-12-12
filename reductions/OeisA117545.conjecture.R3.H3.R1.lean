import OMAReductions.R_OeisA117545_conjecture_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

-- Reduction OeisA117545.conjecture.R3.H3.R1 of step OeisA117545.conjecture.R3.H3
-- Credit: @para1lel

namespace OMA.R_OeisA117545_conjecture_R3_H3_R1

open Polynomial

-- The prime expansion argument extends the construction in R2 by @Nutcasey.
private def CoversExponent (m k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k

private def PrimeValue (b k : ℕ) : Prop :=
  ((cyclotomic k ℤ).eval (b : ℤ)).natAbs.Prime

private theorem eval_power_of_cover (b : ℤ) (m : ℕ) (hm : 0 < m) {k : ℕ}
    (hcover : CoversExponent m k) :
    (cyclotomic k ℤ).eval (b ^ m) = (cyclotomic (k * m) ℤ).eval b := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hunit : m = 1
    · subst m
      simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hunit
    obtain ⟨u, hu⟩ := hpd
    have hu0 : 0 < u := by
      by_contra! hz
      have hz' : u = 0 := by omega
      simp [hz'] at hu
      omega
    have hult : u < m := by rw [hu]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
    have hpk := hcover p hp (hu ▸ dvd_mul_right p u)
    have hstep : (cyclotomic k ℤ).eval ((b ^ u) ^ p) = (cyclotomic (k * p) ℤ).eval (b ^ u) := by
      rw [← expand_eval, cyclotomic_expand_eq_cyclotomic hp hpk]
    have hu_cover : CoversExponent u (k * p) := by
      intro r hr hru
      have hum : u ∣ m := hu ▸ dvd_mul_left u p
      exact (hcover r hr (hru.trans hum)).trans (dvd_mul_right k p)
    calc
      _ = (cyclotomic k ℤ).eval ((b ^ u) ^ p) := by rw [hu, ← pow_mul, mul_comm p u]
      _ = (cyclotomic (k * p) ℤ).eval (b ^ u) := hstep
      _ = _ := by simpa only [mul_assoc, ← hu] using ih u hult hu0 hu_cover

/-- For an index above one, each prime divisor of the base exponent must divide the index.
This condition also makes the expansion a single cyclotomic polynomial. -/
theorem prime_value_power_iff {b m k : ℕ} (hb : 1 < b) (hm : 0 < m) (hk : 1 < k) :
    PrimeValue (b ^ m) k ↔ CoversExponent m k ∧ PrimeValue b (k * m) := by
  constructor
  · intro hprime
    have hcover : CoversExponent m k := by
      intro p hp hpm
      by_contra hpk
      obtain ⟨u, hu⟩ := hpm
      have hu0 : 0 < u := by
        by_contra! hz
        have hz' : u = 0 := by omega
        simp [hz'] at hu
        omega
      have hbpow : 1 < b ^ u := one_lt_pow₀ hb hu0.ne'
      have hek : 1 < k * p := hp.one_lt.trans_le (by
        simpa using Nat.mul_le_mul_right p (show 1 ≤ k by omega))
      have hprod : (((cyclotomic (k * p) ℤ).eval ((b ^ u : ℕ) : ℤ)).natAbs *
          ((cyclotomic k ℤ).eval ((b ^ u : ℕ) : ℤ)).natAbs).Prime := by
        unfold PrimeValue at hprime
        rw [hu, mul_comm p u, pow_mul, Nat.cast_pow, ← expand_eval,
          cyclotomic_expand_eq_cyclotomic_mul hp hpk, eval_mul, Int.natAbs_mul] at hprime
        exact hprime
      have hleft := sub_one_lt_natAbs_cyclotomic_eval (q := b ^ u) hek (by omega)
      have hright := sub_one_lt_natAbs_cyclotomic_eval (q := b ^ u) hk (by omega)
      exact Nat.not_prime_mul (by omega) (by omega) hprod
    refine ⟨hcover, ?_⟩
    unfold PrimeValue at hprime ⊢
    rwa [Nat.cast_pow, eval_power_of_cover (b : ℤ) m hm hcover] at hprime
  · rintro ⟨hcover, hprime⟩
    unfold PrimeValue at hprime ⊢
    rwa [Nat.cast_pow, eval_power_of_cover (b : ℤ) m hm hcover]

private def PrimitiveBase (b : ℕ) : Prop :=
  ∀ a e : ℕ, 1 < a → 1 < e → b ≠ a ^ e

private theorem primitiveBase_exists (n : ℕ) (hn : 1 < n) :
    ∃ b e : ℕ, 1 < b ∧ 0 < e ∧ n = b ^ e ∧ PrimitiveBase b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpower : ∃ a e : ℕ, 1 < a ∧ 1 < e ∧ n = a ^ e
    · obtain ⟨a, e, ha, he, rfl⟩ := hpower
      have hlt : a < a ^ e := by simpa using pow_lt_pow_right₀ ha he
      obtain ⟨b, f, hb, hf, hab, hprimitive⟩ := ih a hlt ha
      exact ⟨b, f * e, hb, Nat.mul_pos hf (by omega), by rw [hab, pow_mul], hprimitive⟩
    · exact ⟨n, 1, hn, by decide, by simp, fun a e ha he hn' => hpower ⟨a, e, ha, he, hn'⟩⟩

private theorem indexAboveTwo {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hlo : ¬ (n - 1).Prime) (hhi : ¬ (n + 1).Prime) (hp : PrimeValue n k) : 2 < k := by
  by_contra! h
  interval_cases k
  · unfold PrimeValue at hp
    rw [cyclotomic_one, eval_sub, eval_X, eval_one] at hp
    have hcast : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hcast, Int.natAbs_natCast] at hp
    exact hlo hp
  · unfold PrimeValue at hp
    simp only [cyclotomic_two, eval_add, eval_X, eval_one] at hp
    exact hhi hp

/-- Primitive bases whose two neighbours are composite. -/
def H1 : Prop := ∀ b : ℕ, 1 < b → PrimitiveBase b → ¬ (b - 1).Prime → ¬ (b + 1).Prime →
  ∃ k : ℕ, 2 < k ∧ PrimeValue b k

/-- A power of a primitive base, expressed through the restricted indices at the base. -/
def H2 : Prop := ∀ b m : ℕ, 1 < b → PrimitiveBase b → 1 < m →
  ¬ (b ^ m - 1).Prime → ¬ (b ^ m + 1).Prime →
  ∃ k : ℕ, 2 < k ∧ CoversExponent m k ∧ PrimeValue b (k * m)

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R3.H3 := by
  intro h₁ h₂ n hn hlo hhi
  have hn' : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    exact hhi (he.symm ▸ Nat.prime_two)
  obtain ⟨b, m, hb, hm, rfl, hbase⟩ := primitiveBase_exists n hn'
  by_cases hmone : m = 1
  · subst m
    obtain ⟨k, hk, hprime⟩ := h₁ b hb hbase (by simpa using hlo) (by simpa using hhi)
    exact ⟨k, by omega, by simpa only [pow_one, PrimeValue] using hprime⟩
  · obtain ⟨k, hk, hc, hp⟩ := h₂ b m hb hbase (by omega) hlo hhi
    exact ⟨k, by omega, (prime_value_power_iff hb hm (by omega)).mpr ⟨hc, hp⟩⟩

/-- The two remaining statements recover the parent and are consequences of it. -/
theorem parent_iff : OMA.R_OeisA117545_conjecture_R3.H3 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro b hb _ hlo hhi
      obtain ⟨k, hk, hp⟩ := h b (by omega) hlo hhi
      exact ⟨k, indexAboveTwo (by omega) hk hlo hhi hp, hp⟩
    · intro b m hb _ hm hlo hhi
      have hpos : 0 < b ^ m := pow_pos (by omega) _
      obtain ⟨k, hk, hp⟩ := h (b ^ m) hpos hlo hhi
      have hindex := indexAboveTwo hpos hk hlo hhi hp
      exact ⟨k, hindex, (prime_value_power_iff hb (by omega) (by omega)).mp hp⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_OeisA117545_conjecture_R3_H3_R1
