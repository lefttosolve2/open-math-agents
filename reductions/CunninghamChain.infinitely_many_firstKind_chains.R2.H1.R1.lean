import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2
import Mathlib

-- Credit: @ledester
/-!
Sieve the parameters up to N² at level N. For a fixed tuple, every entry
is eventually below N³, so a composite survivor is a product of just two
primes above N. The second estimate counts these balanced factorizations
with a sieve on the remaining forms. It does not require disjoint events.
-/
namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1

open CunninghamChain Finset Filter
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2

/-- Positive lower mass along a subsequence at the dimension-L sieve scale. -/
def H1 : Prop := by
  classical
  exact ∀ R : ℕ, ∃ r ≥ R,
    let L := 2^r
    let f := fun t i : ℕ => firstKindTerm ((2^L + 1) * (t+1) - 2) i
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L, ¬ q ∣ f t i) →
    ∃ C : ℕ, ∃ᶠ N : ℕ in atTop,
      N^2 < C * (Nat.log 2 N)^L *
        ((Icc 1 (N^2)).filter fun t => ∀ i < L, N < (f t i).minFac).card

/-- The balanced semiprime contribution is little-o at the same scale.
Only the other positions are sieved in each summand. -/
def H2 : Prop := by
  classical
  exact ∀ r C : ℕ,
    let L := 2^r
    let f := fun t i : ℕ => firstKindTerm ((2^L + 1) * (t+1) - 2) i
    ∀ᶠ N : ℕ in atTop,
      C * (Nat.log 2 N)^L *
        (∑ i ∈ range L, ((Icc 1 (N^2)).filter fun t =>
          (∀ j < L, j ≠ i → N < (f t j).minFac) ∧
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ N < q ∧ f t i = p*q).card)
        ≤ N^2

section Proof

private theorem split_rough {m N : ℕ} (hm : 2 ≤ m) (hs : N < m.minFac)
    (hb : m < N^3) (hn : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ N < q ∧ m = p*q := by
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hq2 : 2 ≤ q := by
    have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hn
    by_contra! h
    have := Nat.mul_le_mul_left m.minFac (show q ≤ 1 by omega)
    omega
  have hd : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have hsmall := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) hd)
  refine ⟨m.minFac, q, hp, ?_, hs, hs.trans_le (Nat.minFac_le_of_dvd hq2 hd), hq⟩
  by_contra hc
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hc
  have hle : N^3 ≤ m := by
    calc
      N^3 = N * N^2 := by ring
      _ ≤ m.minFac * q := Nat.mul_le_mul hs.le
        ((Nat.pow_le_pow_left (hs.le.trans hsmall) 2).trans hsq)
      _ = m := hq.symm
  exact hb.not_ge hle

private theorem entry_bounds {L t i N : ℕ} (ht : t ∈ Icc 1 (N^2)) (hi : i < L)
    (hN : 2^L * (2^L + 1) * 2 < N) :
    2 ≤ firstKindTerm ((2^L + 1) * (t+1) - 2) i ∧
    firstKindTerm ((2^L + 1) * (t+1) - 2) i < N^3 := by
  obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
  have hp : 0 < (2:ℕ)^L := by positivity
  have he := firstKindTerm_add_one_progression (2^L+1) t i (by omega)
  have hlo := Nat.le_mul_of_pos_left ((2^L+1)*(t+1)-1) (show 0 < (2:ℕ)^i by positivity)
  have hbase := Nat.mul_le_mul_left (2^L+1) (show 2 ≤ t+1 by omega)
  have hu : 2^i * ((2^L+1)*(t+1)-1) ≤ N^3 := by
    calc
      _ ≤ 2^L * ((2^L+1)*(2*N^2)) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) hi.le)
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 2^L * (2^L+1) * 2 * N^2 := by ring
      _ ≤ N * N^2 := Nat.mul_le_mul_right _ hN.le
      _ = N^3 := by ring
  omega

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H1 := by
  classical
  intro lower upper R
  obtain ⟨r, hr, h⟩ := lower R
  refine ⟨r, hr, ?_⟩
  intro localTest
  obtain ⟨C, hC⟩ := h localTest
  let L : ℕ := 2^r
  let f := fun t i : ℕ => firstKindTerm ((2^L + 1) * (t+1) - 2) i
  obtain ⟨N, hmass, hbad, hN⟩ :=
    (hC.and_eventually ((upper r C).and (eventually_gt_atTop (2^L * (2^L+1) * 2)))).exists
  let S := (Icc 1 (N^2)).filter fun t => ∀ i < L, N < (f t i).minFac
  let B := fun i : ℕ => (Icc 1 (N^2)).filter fun t =>
    (∀ j < L, j ≠ i → N < (f t j).minFac) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ N < q ∧ f t i = p*q
  by_contra! noChain
  have cover : S ⊆ (range L).biUnion B := by
    intro t ht
    obtain ⟨ht, rough⟩ := mem_filter.mp ht
    obtain ⟨i, hi, hc⟩ := noChain t (mem_Icc.mp ht).1
    obtain ⟨hl, hu⟩ := entry_bounds ht hi hN
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr
      ⟨ht, fun j hj _ => rough j hj, split_rough hl (rough i hi) hu hc⟩⟩
  have size : S.card ≤ ∑ i ∈ range L, (B i).card :=
    (card_le_card cover).trans card_biUnion_le
  exact hmass.not_ge ((Nat.mul_le_mul_left (C * (Nat.log 2 N)^L) size).trans hbad)

end Proof

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1

