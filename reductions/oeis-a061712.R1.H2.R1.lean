import OMAReductions.R_oeis_a061712_R1
import Mathlib.Combinatorics.Colex

/-!
# Interior zero positions and a divisibility sieve for A061712

A prime of Hamming weight `n` below `2^(n+3)` has between zero and three
interior zero bits. Starting with `2^L-1`, obtain it by subtracting the powers
of two at those positions. Modulo three, each omitted even position contributes
one and each omitted odd position contributes two. Their sum must avoid `L % 2`.
An empty omission set is possible only at a prime weight, since the prime would
be a Mersenne prime. The odd and even weight conditions below are both necessary.
-/

namespace OMA.R_oeis_a061712_R1_H2_R1

open OMA.S_oeis_a061712

private theorem weight_eq_length (p : ℕ) : hammingWeight p = p.bitIndices.length := by
  unfold hammingWeight
  induction p using Nat.binaryRecFromOne with
  | zero => decide
  | one => decide
  | bit b p hp ih =>
    rw [Nat.digits_two_eq_bits] at ih ⊢
    rw [Nat.bits_append_bit _ _ (fun hz => False.elim (hp hz))]
    cases b
    · simpa [Nat.bitIndices_bit_false] using ih
    · simpa [Nat.bitIndices_bit_true] using congrArg Nat.succ ih

private theorem mersenne_sum (L : ℕ) : (∑ j ∈ Finset.range L, 2 ^ j) = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 0 < (2 : ℕ) ^ L := by positivity
    omega

private theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

private theorem omitted_mod_three (s : Finset ℕ) :
    (∑ j ∈ s, 2 ^ j) % 3 =
      ((s.filter (fun j => j % 2 = 0)).card + 2 * (s.filter (fun j => j % 2 = 1)).card) % 3 := by
  rw [Finset.sum_nat_mod]
  simp_rw [two_pow_mod_three]
  congr 1
  rw [Finset.sum_ite]
  have hf : s.filter (fun j => j % 2 ≠ 0) = s.filter (fun j => j % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hj, hpar⟩ <;> exact ⟨hj, by omega⟩
  rw [hf]
  simp [mul_comm]

private theorem full_mod_three (L : ℕ) : (2 ^ L - 1) % 3 = L % 2 := by
  have h := two_pow_mod_three L
  have : 0 < (2 : ℕ) ^ L := by positivity
  split at h <;> omega

private theorem decode {n : ℕ} {s : Finset ℕ} (hcard : s.card ≤ 3)
    (hs : s ⊆ Finset.Ioo 0 (n + s.card - 1))
    (hp : (2 ^ (n + s.card) - 1 - ∑ j ∈ s, 2 ^ j).Prime) :
    ∃ p : ℕ, p.Prime ∧ hammingWeight p = n ∧ p < 2 ^ (n + 3) := by
  let L := n + s.card
  have hsub : s ⊆ Finset.range L := fun j hj =>
    Finset.mem_range.mpr (by have := (Finset.mem_Ioo.mp (hs hj)).2; omega)
  let t := Finset.range L \ s
  let p := ∑ j ∈ t, 2 ^ j
  have he : p = 2 ^ L - 1 - ∑ j ∈ s, 2 ^ j := by
    have hsum : p + (∑ j ∈ s, 2 ^ j) = 2 ^ L - 1 := by
      rw [← mersenne_sum]
      exact Finset.sum_sdiff hsub
    omega
  refine ⟨p, he ▸ hp, ?_, ?_⟩
  · rw [weight_eq_length, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    have hb : p.bitIndices.toFinset = t := Finset.toFinset_bitIndices_sum_two_pow t
    rw [hb, Finset.card_sdiff_of_subset hsub, Finset.card_range]
    dsimp [L]
    omega
  · rw [he]
    have hle : 2 ^ L ≤ (2 : ℕ) ^ (n + 3) := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
    have hpos : 0 < (2 : ℕ) ^ L := by positivity
    omega

private theorem encode {n p : ℕ} (hn : 200 < n) (hp : p.Prime)
    (hw : hammingWeight p = n) (hb : p < 2 ^ (n + 3)) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ s ⊆ Finset.Ioo 0 (n + s.card - 1) ∧
      (s = ∅ → n.Prime) ∧
      ((s.filter (fun j => j % 2 = 0)).card + 2 * (s.filter (fun j => j % 2 = 1)).card) % 3 ≠
        (n + s.card) % 2 ∧
      (2 ^ (n + s.card) - 1 - ∑ j ∈ s, 2 ^ j).Prime := by
  let L := (Nat.digits 2 p).length
  let t := p.bitIndices.toFinset
  let s := Finset.range L \ t
  have hlen : L ≤ n + 3 := (Nat.digits_length_le_iff (by decide) p).mpr hb
  have htcard : t.card = n := by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, ← weight_eq_length, hw]
  have htsum : (∑ j ∈ t, 2 ^ j) = p := Finset.sum_toFinset_bitIndices_two_pow p
  have hsub : t ⊆ Finset.range L := by
    intro j hj
    have hpow : 2 ^ j ≤ p := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
    have hL : p < 2 ^ L := Nat.lt_base_pow_length_digits (by decide)
    exact Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide)).mp (hpow.trans_lt hL))
  have hcard : s.card + n = L := by
    rw [← htcard]
    simpa [s] using Finset.card_sdiff_add_card_eq_card hsub
  have hp3 : 3 < p := by
    by_contra! h
    have hsmall : p < 2 ^ 2 := by omega
    have hL : L ≤ 2 := (Nat.digits_length_le_iff (by decide) p).mpr hsmall
    omega
  have h0 : 0 ∈ t := by
    have ho := hp.odd_of_ne_two (by omega)
    simpa [t, Nat.testBit_zero, Nat.odd_iff] using ho
  have htop : L - 1 ∈ t := by
    by_contra h
    have hsm : t ⊆ Finset.range (L - 1) := by
      intro j hj
      have hjL := Finset.mem_range.mp (hsub hj)
      exact Finset.mem_range.mpr (by grind)
    have hle := Finset.sum_le_sum_of_subset (f := fun j : ℕ => 2 ^ j) hsm
    rw [htsum, mersenne_sum] at hle
    have hlow : 2 ^ (L - 1) ≤ p := by
      by_contra! hlt
      have hll := (Nat.digits_length_le_iff (by decide) p).mpr hlt
      omega
    have : 0 < (2 : ℕ) ^ (L - 1) := by positivity
    omega
  have hpadd : p + (∑ j ∈ s, 2 ^ j) = 2 ^ L - 1 := by
    rw [← htsum, ← mersenne_sum, add_comm]
    exact Finset.sum_sdiff hsub
  have hnp : p % 3 ≠ 0 := by
    intro hh
    have h := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have hreplace : n + s.card = L := by omega
  have hprime : (2 ^ L - 1 - ∑ j ∈ s, 2 ^ j).Prime := by
    convert hp using 1 <;> omega
  refine ⟨s, by omega, ?_, ?_, ?_, by rwa [hreplace]⟩
  · intro j hj
    obtain ⟨hjL, hjt⟩ := Finset.mem_sdiff.mp hj
    have hjlt := Finset.mem_range.mp hjL
    rw [hreplace]
    exact Finset.mem_Ioo.mpr ⟨by grind, by grind⟩
  · intro he
    have hL : L = n := by simp [he] at hcard; omega
    exact (show (mersenne n).Prime by simpa [mersenne, he, hL] using hprime).of_mersenne
  · rw [hreplace, ← omitted_mod_three]
    have he := congrArg (· % 3) hpadd
    rw [full_mod_three, Nat.add_mod] at he
    omega

/-- Odd weights. A candidate with no omissions requires a prime exponent. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → Odd n →
  ∃ s : Finset ℕ, s.card ≤ 3 ∧ s ⊆ Finset.Ioo 0 (n + s.card - 1) ∧
    (s = ∅ → n.Prime) ∧
    ((s.filter (fun j => j % 2 = 0)).card + 2 * (s.filter (fun j => j % 2 = 1)).card) % 3 ≠
      (n + s.card) % 2 ∧
    (2 ^ (n + s.card) - 1 - ∑ j ∈ s, 2 ^ j).Prime

/-- Even weights. At least one interior digit must be omitted. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → Even n →
  ∃ s : Finset ℕ, s.card ≤ 3 ∧ s ⊆ Finset.Ioo 0 (n + s.card - 1) ∧ s.Nonempty ∧
    ((s.filter (fun j => j % 2 = 0)).card + 2 * (s.filter (fun j => j % 2 = 1)).card) % 3 ≠
      (n + s.card) % 2 ∧
    (2 ^ (n + s.card) - 1 - ∑ j ∈ s, 2 ^ j).Prime

theorem necessary (h : OMA.R_oeis_a061712_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn _
    obtain ⟨p, hp, hw, hb⟩ := h n hn
    exact encode hn hp hw hb
  · intro n hn he
    obtain ⟨p, hp, hw, hb⟩ := h n hn
    obtain ⟨s, hc, hs, hM, h3, hP⟩ := encode hn hp hw hb
    refine ⟨s, hc, hs, Finset.nonempty_iff_ne_empty.mpr (fun h => ?_), h3, hP⟩
    have hn2 := (hM h).eq_two_or_odd.resolve_right (by
      have hmod := Nat.even_iff.mp he
      omega)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a061712_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨s, hcard, hs, _, _, hp⟩ := h2 n hn he
    exact decode hcard hs hp
  · obtain ⟨s, hcard, hs, _, _, hp⟩ := h1 n hn ho
    exact decode hcard hs hp

end OMA.R_oeis_a061712_R1_H2_R1
