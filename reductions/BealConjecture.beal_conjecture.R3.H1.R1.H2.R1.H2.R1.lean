import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Mixed quartic equations with an equal cross-side exponent

When the output and odd summand have the same prime exponent, the
difference of powers is a fourth power. If the prime exponent does
not divide the base difference, the linear and geometric factors are
coprime and both must be fourth powers.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

open Finset

private theorem fourth_power_factors {d e c p : ℕ} (he : 0 < e)
    (hdc : d.Coprime c) (hp : p.Prime) (hu : ¬ p ∣ c - d)
    (heq : d ^ p + e ^ 4 = c ^ p) :
    ∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ c - d = s ^ 4 ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ 4 := by
  have hlt : d < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h p
    have hpos := pow_pos he 4
    omega
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have hmul : (c - d) * Q = e ^ 4 := by
    rw [Nat.mul_comm]
    rw [show Q * (c - d) = c ^ p - d ^ p from geom_sum₂_mul_of_ge hlt.le p]
    omega
  have hcop : (c - d).Coprime Q := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlQ
    have hmod : d ≡ c [MOD l] := (Nat.modEq_iff_dvd' hlt.le).mpr hld
    have hsum : Q ≡ p * d ^ (p - 1) [MOD l] := by
      have hterms := Nat.ModEq.sum (s := range p)
        (fun i _ => (hmod.symm.pow i).mul_right (d ^ (p - 1 - i)))
      have hself : (∑ i ∈ range p, d ^ i * d ^ (p - 1 - i)) = p * d ^ (p - 1) :=
        geom_sum₂_self d p
      rw [hself] at hterms
      exact hterms
    have hdiv := (hsum.dvd_iff (dvd_refl l)).mp hlQ
    rcases hl.dvd_mul.mp hdiv with hlp | hldp
    · have hl_eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
      exact hu (hl_eq ▸ hld)
    · have hd := hl.dvd_of_dvd_pow hldp
      have hc : l ∣ c := by
        simpa only [Nat.sub_add_cancel hlt.le] using Nat.dvd_add hld hd
      exact (hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hd)) hc
  -- Apply the local coprime-factor argument to each factor.
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop) hmul
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop.symm)
    (by simpa only [Nat.mul_comm] using hmul)
  have hst : s.Coprime t := by
    rw [hs, ht] at hcop
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 4) s t).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 4) s (t ^ 4)).mp hcop)
  have he_st : e = s * t := by
    apply (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
    rw [mul_pow, ← hs, ← ht, hmul]
  exact ⟨s, t, hst, he_st, hs, ht⟩

/-- Equal cross-side exponents with coprime fourth-power factors. -/
def H1 : Prop :=
  ∀ d e c p : ℕ, 0 < d → 0 < e → 0 < c → d.Coprime e → d.Coprime c → e.Coprime c →
    p.Prime → Odd p → ¬ p ∣ c - d →
    (∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ c - d = s ^ 4 ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ 4) →
    d ^ p + e ^ 4 ≠ c ^ p

/-- Equal cross-side exponents with the exponent prime dividing the base difference. -/
def H2 : Prop :=
  ∀ d e c p : ℕ, 0 < d → 0 < e → 0 < c → d.Coprime e → d.Coprime c → e.Coprime c →
    p.Prime → Odd p → p ∣ c - d → d ^ p + e ^ 4 ≠ c ^ p

/-- The output exponent is different from the odd summand exponent. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j.Prime ∧ Odd j ∧ 5 ≤ j)) →
    (r.Prime ∧ Odd r) → r ≠ i → r ≠ j → (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7)) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro hunram hram hdiff a b c i j r ha hb hc hab hsig hr hcop hbound hpar hmod heq
  have hsame {d e p : ℕ} (hd : 0 < d) (he : 0 < e) (hde : d.Coprime e)
      (hdc : d.Coprime c) (hec : e.Coprime c) (hp : p.Prime) (hpo : Odd p)
      (heq' : d ^ p + e ^ 4 = c ^ p) : False := by
    by_cases hpdiv : p ∣ c - d
    · exact hram d e c p hd he hc hde hdc hec hp hpo hpdiv heq'
    · exact hunram d e c p hd he hc hde hdc hec hp hpo hpdiv
        (fourth_power_factors he hdc hp hpdiv heq') heq'
  have hr4 : r ≠ 4 := by
    intro he
    subst r
    exact (by decide : ¬ Odd (4 : ℕ)) hr.2
  by_cases hri : r = i
  · rcases hsig with ⟨_, rfl⟩ | ⟨hi, _⟩
    · subst r
      exact hsame ha hb hab hcop.1 hcop.2 hr.1 hr.2 heq
    · exact hr4 (hri.trans hi)
  by_cases hrj : r = j
  · rcases hsig with ⟨_, hj⟩ | ⟨rfl, _⟩
    · exact hr4 (hrj.trans hj)
    · subst r
      exact hsame hb ha hab.symm hcop.2 hcop.1 hr.1 hr.2 ((Nat.add_comm _ _).trans heq)
  exact hdiff a b c i j r ha hb hc hab hsig hr hri hrj hcop hbound hpar hmod heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1
