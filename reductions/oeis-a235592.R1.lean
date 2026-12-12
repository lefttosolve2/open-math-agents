import OMAStatements.S_oeis_a235592

/-!
A composite prime power congruent to three modulo four has exponent at
least three. Below a sixth power of two this bounds its base by a square
power of two and its exponent by the logarithm of the cutoff. A supply
of distinct prime-power differences larger than this bound therefore
forces an actual prime difference.
-/

namespace OMA.R_oeis_a235592_R1

open Finset

private noncomputable def difference (k : ℕ) : ℕ :=
  k * (k + 1) - Nat.nth Nat.Prime (k - 1)

private def box (m : ℕ) : Finset (ℕ × ℕ) :=
  range (2 ^ (2 * m) + 1) ×ˢ range (6 * m + 1)

private def value (x : ℕ × ℕ) : ℕ := x.1 ^ x.2

private theorem sq_mod_four_ne_three (p : ℕ) : p ^ 2 % 4 ≠ 3 := by
  rw [pow_two, Nat.mul_mod]
  have h : p % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (p % 4) <;> decide

private theorem composite_in_box {m n : ℕ} (hpow : IsPrimePow n) (hn : ¬n.Prime)
    (hmod : n % 4 = 3) (hcut : n ≤ 2 ^ (6 * m)) : n ∈ (box m).image value := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  have he1 : e ≠ 1 := by
    rintro rfl
    exact hn (by simpa using hp)
  have he2 : e ≠ 2 := by
    rintro rfl
    exact sq_mod_four_ne_three p hmod
  have he3 : 3 ≤ e := by omega
  have hp3 : p ^ 3 ≤ (2 ^ (2 * m)) ^ 3 := calc
    p ^ 3 ≤ p ^ e := Nat.pow_le_pow_right hp.one_lt.le he3
    _ ≤ 2 ^ (6 * m) := hcut
    _ = (2 ^ (2 * m)) ^ 3 := by rw [← pow_mul]; congr 1; omega
  have hpb : p ≤ 2 ^ (2 * m) := (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hp3
  have heb : e ≤ 6 * m := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <|
    (Nat.pow_le_pow_left hp.two_le e).trans hcut
  exact mem_image.mpr ⟨(p, e), mem_product.mpr
    ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, rfl⟩

/-- At cutoff `2^(6m)`, composite prime powers in this residue class occupy at most
`(2^(2m)+1)(6m+1)` distinct values. -/
theorem composite_prime_power_bound (m : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, IsPrimePow n ∧ ¬n.Prime ∧ n % 4 = 3 ∧ n ≤ 2 ^ (6 * m)) :
    s.card ≤ (2 ^ (2 * m) + 1) * (6 * m + 1) := by
  have hsub : s ⊆ (box m).image value := fun n hn => by
    obtain ⟨hp, hnp, hm, hc⟩ := hs n hn
    exact composite_in_box hp hnp hm hc
  exact (card_le_card hsub).trans <| card_image_le.trans <| by simp [box]

/-- Distinct sufficiently large prime indices give distinct differences. -/
def H1 : Prop := ∃ N : ℕ, Set.InjOn difference {k | k.Prime ∧ N ≤ k}

/-- At arbitrarily large cutoffs, the number of prime-power hits exceeds the
maximum number of composite values in the residue class. -/
def H2 : Prop := ∀ B : ℕ, ∃ m ≥ B, ∃ s : Finset ℕ,
  (2 ^ (2 * m) + 1) * (6 * m + 1) < s.card ∧
  ∀ k ∈ s, k.Prime ∧ m ≤ k ∧ IsPrimePow (difference k) ∧
    difference k % 4 = 3 ∧ difference k ≤ 2 ^ (6 * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235592.main := by
  rintro ⟨N, hinj⟩ hsupply
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨m, hm, s, hbig, hs⟩ := hsupply (max N (B + 1))
  by_contra! hnone
  have hs_inj : Set.InjOn difference (s : Set ℕ) := by
    intro k hk l hl heq
    obtain ⟨hkP, hkM, _⟩ := hs k hk
    obtain ⟨hlP, hlM, _⟩ := hs l hl
    exact hinj ⟨hkP, by omega⟩ ⟨hlP, by omega⟩ heq
  have hprops : ∀ n ∈ s.image difference,
      IsPrimePow n ∧ ¬n.Prime ∧ n % 4 = 3 ∧ n ≤ 2 ^ (6 * m) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hkp, hkm, hp, hmod, hcut⟩ := hs k hk
    refine ⟨hp, ?_, hmod, hcut⟩
    intro hprime
    have ht := hnone k ⟨hkp, hprime⟩
    omega
  have hsmall := composite_prime_power_bound m (s.image difference) hprops
  rw [card_image_of_injOn hs_inj] at hsmall
  exact hbig.not_ge hsmall

end OMA.R_oeis_a235592_R1
