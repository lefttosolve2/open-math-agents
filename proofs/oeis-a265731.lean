import OMAStatements.S_oeis_a265731
import Mathlib.Tactic

/-!
# Proof of oeis-a265731

Proves both parts of `OMA.S_oeis_a265731.main`:
1. `termsThrough N` is sorted, duplicate-free, and equals `{m ≤ N | Qualifies m}` via
   the equivalence `Bounded m ↔ Qualifies m ∧ m ≤ N` (normalizing exponent `2` when base is `1`
   and using `x ≤ 2 ^ x ≤ a ^ x` when `a ≥ 2`).
2. `n ≤ (termsThrough (25 * n ^ 2)).length` by injecting `k ∈ Finset.Icc 1 n` via
   `k ↦ 25 * k ^ 2 = (3 * k) ^ 2 + (4 * k) ^ 2 = (5 * k) ^ 2`.
-/

namespace OMA.Proof.oeis_a265731

open OMA.S_oeis_a265731

private lemma two_le_pow_self (x : ℕ) (hx : 2 ≤ x) : x ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ x ih =>
      by_cases hx2 : x < 2
      · have : x = 1 := by omega
        subst this; decide
      · have hx' : 2 ≤ x := by omega
        have := ih hx'
        rw [pow_succ]
        omega

private lemma bounded_iff_qualifies (m : ℕ) (hm1 : 1 ≤ m) :
    Bounded m ↔ Qualifies m := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, x, hx, y, hy, z, hz, hcz, hm⟩
    simp only [Finset.mem_Icc] at ha hb hc hx hy hz
    exact ⟨a, b, c, x, y, z, ha.1, hb.1, hc.1, hx.1, hy.1, hz.1, hcz, hm⟩
  · rintro ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩
    have ha_le : a ≤ m := by
      have h1 : a ≤ a ^ x := Nat.le_self_pow (by omega) a
      omega
    have hb_le : b ≤ m := by
      have h1 : b ≤ b ^ y := Nat.le_self_pow (by omega) b
      omega
    have hc_le : c ≤ m := by
      have h1 : c ≤ c ^ z := Nat.le_self_pow (by omega) c
      omega
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have hc1 : c = 1 := by omega
      subst hc1
      simp only [one_pow] at hcz
      have hax : 1 ≤ a ^ x := Nat.one_le_pow x a ha
      have hby : 1 ≤ b ^ y := Nat.one_le_pow y b hb
      omega
    have hz_le : z ≤ m := by
      have hz2 : z ≤ 2 ^ z := two_le_pow_self z hz
      have h2c : 2 ^ z ≤ c ^ z := Nat.pow_le_pow_left hc2 z
      omega
    let x' := if a = 1 then 2 else x
    let y' := if b = 1 then 2 else y
    have hx'1 : 2 ≤ x' := by by_cases ha1 : a = 1 <;> (simp [x', ha1]; try omega)
    have hy'1 : 2 ≤ y' := by by_cases hb1 : b = 1 <;> (simp [y', hb1]; try omega)
    have hx'_pow : a ^ x' = a ^ x := by by_cases ha1 : a = 1 <;> simp [x', ha1]
    have hy'_pow : b ^ y' = b ^ y := by by_cases hb1 : b = 1 <;> simp [y', hb1]
    have hx'_le : x' ≤ m := by
      by_cases ha1 : a = 1
      · have hm2 : 2 ≤ m := by
          have hax : 1 ≤ a ^ x := Nat.one_le_pow x a ha
          have hby : 1 ≤ b ^ y := Nat.one_le_pow y b hb
          omega
        simp [x', ha1, hm2]
      · have ha2 : 2 ≤ a := by omega
        have hx2 : x ≤ 2 ^ x := two_le_pow_self x hx
        have h2a : 2 ^ x ≤ a ^ x := Nat.pow_le_pow_left ha2 x
        simp only [x', ha1, ↓reduceIte]; omega
    have hy'_le : y' ≤ m := by
      by_cases hb1 : b = 1
      · have hm2 : 2 ≤ m := by
          have hax : 1 ≤ a ^ x := Nat.one_le_pow x a ha
          have hby : 1 ≤ b ^ y := Nat.one_le_pow y b hb
          omega
        simp [y', hb1, hm2]
      · have hb2 : 2 ≤ b := by omega
        have hy2 : y ≤ 2 ^ y := two_le_pow_self y hy
        have h2b : 2 ^ y ≤ b ^ y := Nat.pow_le_pow_left hb2 y
        simp only [y', hb1, ↓reduceIte]; omega
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, ha_le⟩, b, Finset.mem_Icc.mpr ⟨hb, hb_le⟩,
      c, Finset.mem_Icc.mpr ⟨hc, hc_le⟩, x', Finset.mem_Icc.mpr ⟨hx'1, hx'_le⟩,
      y', Finset.mem_Icc.mpr ⟨hy'1, hy'_le⟩, z, Finset.mem_Icc.mpr ⟨hz, hz_le⟩, hcz, ?_⟩
    rw [hx'_pow, hy'_pow, hm]

end OMA.Proof.oeis_a265731

open OMA.Proof.oeis_a265731 OMA.S_oeis_a265731 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265731.main := by
  refine ⟨?_, ?_⟩
  · intro N
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.pairwise_sort _ (· ≤ ·)
    · exact Finset.sort_nodup _ (· ≤ ·)
    · intro m
      simp only [termsThrough, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, hb⟩
        exact ⟨(bounded_iff_qualifies m hm1).mp hb, hmN⟩
      · rintro ⟨hq, hmN⟩
        rcases hq with ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩
        have hax : 1 ≤ a ^ x := Nat.one_le_pow x a ha
        have hby : 1 ≤ b ^ y := Nat.one_le_pow y b hb
        have hm1 : 1 ≤ m := by omega
        refine ⟨⟨hm1, hmN⟩, (bounded_iff_qualifies m hm1).mpr
          ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩⟩
  · intro n hn
    have hcard : n = (Finset.Icc 1 n).card := by simp
    conv_lhs => rw [hcard]
    rw [termsThrough, Finset.length_sort]
    refine Finset.card_le_card_of_injOn (fun k => 25 * k ^ 2) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hk1 : 1 ≤ k := hk.1
      have hkn : k ≤ n := hk.2
      have hk2_le : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
      have h1 : 1 ≤ 25 * k ^ 2 := by nlinarith
      have h2 : 25 * k ^ 2 ≤ 25 * n ^ 2 := by nlinarith
      refine ⟨⟨h1, h2⟩, (bounded_iff_qualifies (25 * k ^ 2) h1).mpr ?_⟩
      refine ⟨3 * k, 4 * k, 5 * k, 2, 2, 2, by omega, by omega, by omega,
        by decide, by decide, by decide, ?_, ?_⟩ <;> ring
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      have hsq : k₁ ^ 2 = k₂ ^ 2 := by omega
      nlinarith
