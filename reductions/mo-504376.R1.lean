import OMAStatements.S_mo_504376

namespace OMA.R_mo_504376_R1

open OMA.S_mo_504376 Filter

/-- Uniform gap estimate when the powers have a shared exponent. -/
def H1 : Prop :=
  ∀ a b d : ℕ, 1 < a → a < b → 1 < d →
    a ^ d ≤ (b ^ d - a ^ d) ^ 2

/-- The remaining gaps use distinct prime exponents. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ a b p q : ℕ,
    1 < a → 1 < b → Nat.Prime p → Nat.Prime q → p ≠ q →
    N ≤ a ^ p → a ^ p < b ^ q → K ≤ b ^ q - a ^ p

lemma has_prime_exponent {x : ℕ} (h : IsPerfectPower x) :
    ∃ a p : ℕ, 1 < a ∧ Nat.Prime p ∧ x = a ^ p := by
  obtain ⟨a, k, ha, hk, rfl⟩ := h
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have htpos : t ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  have hb : 1 < a ^ t := by
    simpa using Nat.pow_lt_pow_left (show 1 < a from ha) htpos
  exact ⟨a ^ t, p, hb, hp, by rw [← pow_mul, mul_comm t p, ← ht]⟩

lemma infinite_powers : (Set.ofPred IsPerfectPower).Infinite := by
  have h : Set.range (fun n : ℕ => (n + 2)^2) ⊆ Set.ofPred IsPerfectPower := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 2, 2, by omega, by decide, rfl⟩
  exact (Set.infinite_range_of_injective (fun x y hxy =>
    by have h' := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hxy; omega)).mono h

theorem main : H1 → H2 → type_of% @OMA.S_mo_504376.main := by
  intro shared distinct
  apply tendsto_atTop.2
  intro K
  obtain ⟨N, hN⟩ := distinct K
  have increasing : StrictMono perfectPowerSeq := Nat.nth_strictMono infinite_powers
  have lower (n : ℕ) : n ≤ perfectPowerSeq n := Nat.le_nth fun hf => (infinite_powers hf).elim
  filter_upwards [eventually_ge_atTop (max N (K ^ 2 + 1))] with n hn
  obtain ⟨a, p, ha, hp, hap⟩ := has_prime_exponent
    (Nat.nth_mem_of_infinite infinite_powers n)
  obtain ⟨b, q, hb, hq, hbq⟩ := has_prime_exponent
    (Nat.nth_mem_of_infinite infinite_powers (n + 1))
  have hab : a ^ p < b ^ q := by
    rw [← hap, ← hbq]
    exact increasing (Nat.lt_succ_self n)
  change K ≤ perfectPowerSeq (n + 1) - perfectPowerSeq n
  change perfectPowerSeq n = a ^ p at hap
  change perfectPowerSeq (n + 1) = b ^ q at hbq
  have hlarge : max N (K ^ 2 + 1) ≤ a ^ p := by
    rw [← hap]
    exact hn.trans (lower n)
  rw [hap, hbq]
  by_cases same : p = q
  · subst q
    have ab : a < b := by
      by_contra! h
      exact (not_le_of_gt hab) (Nat.pow_le_pow_left h p)
    have gap := shared a b p ha ab hp.one_lt
    by_contra! small
    have hsq := Nat.pow_le_pow_left small.le 2
    omega
  · exact hN a b p q ha hb hp hq same ((le_max_left _ _).trans hlarge) hab

end OMA.R_mo_504376_R1
