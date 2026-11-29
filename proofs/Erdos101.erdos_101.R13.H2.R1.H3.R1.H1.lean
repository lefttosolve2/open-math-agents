import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1_H3_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R13.H2.R1.H3.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Dyadic-Bucket Two-Focus Extraction via 2-Path Double-Counting

Original proof of `OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.H1`:

For each bucket point `p ∈ W ⊆ P`, every ordered pair of distinct polars `(q1, q2)` incident to `p`
produces `3 * 3 = 9` ordered distinct pairs `(p1, p2) ∈ P.offDiag` via the complements
`(P ∩ q1) \ {p}` and `(P ∩ q2) \ {p}`. By `polar_unique_pair`, distinct pairs `(q1, q2)` yield
disjoint `9`-element blocks of `P.offDiag`, giving at least `9 * D * (D - 1)` pairs `(p1, p2)` per
`p ∈ W`. For `N = ⌈2 / c⌉₊ + 2`, `D ≥ c |P| ≥ 2` and `|W| ≥ c |P|`, so summing over `p ∈ W` and
swapping with `P.offDiag` (`|P.offDiag| ≤ |P|^2`) yields a pair `(p1, p2) ∈ P.offDiag` whose
non-focal common `Q`-neighborhood in `W` has size at least `c ^ 3 * |P|`.
-/

namespace OMA.Proof_Erdos101_R13_H2_R1_H3_R1_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma bucket_point_pairs_ge {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hp : p ∈ P) :
    let Qp := Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)
    let Pairs := P.offDiag.filter (fun ab => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ ab.1 0 * q1 0 + ab.1 1 * q1 1 = 1 ∧ p 0 * q1 0 + p 1 * q1 1 = 1 ∧ ab.2 0 * q2 0 + ab.2 1 * q2 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1)
    9 * (Qp.card * (Qp.card - 1)) ≤ Pairs.card := by
  intro Qp Pairs
  let fib : ℝ² → Finset ℝ² := fun q => (P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1)).erase p
  let block : ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun qq => fib qq.1 ×ˢ fib qq.2
  have hsub : Qp.offDiag.biUnion block ⊆ Pairs := by
    intro ab hab
    obtain ⟨qq, hqq, hab_mem⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hq1Q, hpq1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hpq2⟩ := Finset.mem_filter.mp hq2
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_mem
    obtain ⟨hap, ha'⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbp, hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨haP, haq1⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hbP, hbq2⟩ := Finset.mem_filter.mp hb'
    have hab_ne : ab.1 ≠ ab.2 := by
      intro heq
      exact hq12 (OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.polar_unique_pair hap
        haq1 hpq1 (heq ▸ hbq2) hpq2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haP, hbP, hab_ne⟩,
      hap.symm, hbp.symm, qq.1, hq1Q, qq.2, hq2Q, hq12, haq1, hpq1, hbq2, hpq2⟩
  have hdisj : (Qp.offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint block := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨hx1, hx2, _⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨hy1, hy2, _⟩ := Finset.mem_offDiag.mp hy
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hab1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hab2
    obtain ⟨hap, ha1'⟩ := Finset.mem_erase.mp ha1
    obtain ⟨hbp, hb1'⟩ := Finset.mem_erase.mp hb1
    obtain ⟨_, ha2'⟩ := Finset.mem_erase.mp ha2
    obtain ⟨_, hb2'⟩ := Finset.mem_erase.mp hb2
    have e1 := OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.polar_unique_pair hap
      (Finset.mem_filter.mp ha1').2 (Finset.mem_filter.mp hx1).2
      (Finset.mem_filter.mp ha2').2 (Finset.mem_filter.mp hy1).2
    have e2 := OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.polar_unique_pair hbp
      (Finset.mem_filter.mp hb1').2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hb2').2 (Finset.mem_filter.mp hy2).2
    exact hxy (Prod.ext e1 e2)
  have hcard9 : ∀ qq ∈ Qp.offDiag, (block qq).card = 9 := by
    intro qq hqq
    obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hq1Q, hpq1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hpq2⟩ := Finset.mem_filter.mp hq2
    have c1 : (fib qq.1).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpq1⟩), hQ4 qq.1 hq1Q]
    have c2 : (fib qq.2).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpq2⟩), hQ4 qq.2 hq2Q]
    simp only [block, Finset.card_product, c1, c2]
  have hoff : Qp.offDiag.card = Qp.card * (Qp.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : Qp.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    9 * (Qp.card * (Qp.card - 1)) = ∑ _qq ∈ Qp.offDiag, 9 := by simp [hoff, mul_comm]
    _ = ∑ qq ∈ Qp.offDiag, (block qq).card := Finset.sum_congr rfl fun qq hqq => (hcard9 qq hqq).symm
    _ = (Qp.offDiag.biUnion block).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Pairs.card := Finset.card_le_card hsub

end OMA.Proof_Erdos101_R13_H2_R1_H3_R1_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R13_H2_R1_H3_R1_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.H1 := by
  intro c hc _
  dsimp only at *
  refine ⟨⌈2 / c⌉₊ + 2, fun P Q W D hN hWP hQ4 hWcard hDge hWdeg => ?_⟩
  have hPge2 : 2 ≤ P.card := by omega
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcP2 : (2 : ℝ) ≤ c * (P.card : ℝ) := by
    have hceil : (2 / c : ℝ) ≤ (P.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / c⌉₊ ≤ P.card by omega))
    have hmul := mul_le_mul_of_nonneg_left hceil hc.le
    have heq : c * (2 / c) = 2 := by field_simp [hc.ne']
    linarith
  let S : ℝ² × ℝ² → Finset ℝ² := fun ab =>
    W.filter (fun p => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ ab.1 0 * q1 0 + ab.1 1 * q1 1 = 1 ∧ p 0 * q1 0 + p 1 * q1 1 = 1 ∧ ab.2 0 * q2 0 + ab.2 1 * q2 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1)
  let Pairs : ℝ² → Finset (ℝ² × ℝ²) := fun p =>
    P.offDiag.filter (fun ab => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ ab.1 0 * q1 0 + ab.1 1 * q1 1 = 1 ∧ p 0 * q1 0 + p 1 * q1 1 = 1 ∧ ab.2 0 * q2 0 + ab.2 1 * q2 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1)
  have hswap : (∑ ab ∈ P.offDiag, (S ab).card) = ∑ p ∈ W, (Pairs p).card := by
    simp_rw [S, Pairs, Finset.card_filter]
    exact Finset.sum_comm
  have hpt_ge : ∀ p ∈ W, (9 / 2 : ℝ) * c ^ 2 * (P.card : ℝ) ^ 2 ≤ ((Pairs p).card : ℝ) := by
    intro p hp
    have hnat := bucket_point_pairs_ge hQ4 (hWP hp)
    dsimp only at hnat
    set d := (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
    have hdR : c * (P.card : ℝ) ≤ (d : ℝ) := hDge.trans (Nat.cast_le.mpr (hWdeg p hp))
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) ≤ (d : ℝ) := hcP2.trans hdR
      exact_mod_cast this
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hR : (9 : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) ≤ ((Pairs p).card : ℝ) := by
      have hcast : ((9 * (d * (d - 1)) : ℕ) : ℝ) ≤ ((Pairs p).card : ℝ) := Nat.cast_le.mpr hnat
      push_cast [hdm1] at hcast
      linarith
    have hhalf : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsq : (c * (P.card : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_ge : (9 / 2 : ℝ) * c ^ 3 * (P.card : ℝ) ^ 3 ≤ ∑ ab ∈ P.offDiag, ((S ab).card : ℝ) := by
    have hcast : (∑ ab ∈ P.offDiag, ((S ab).card : ℝ)) = ∑ p ∈ W, ((Pairs p).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    have hsumW : (W.card : ℝ) * ((9 / 2 : ℝ) * c ^ 2 * (P.card : ℝ) ^ 2) ≤
        ∑ p ∈ W, ((Pairs p).card : ℝ) := by
      calc
        (W.card : ℝ) * ((9 / 2 : ℝ) * c ^ 2 * (P.card : ℝ) ^ 2)
            = ∑ _p ∈ W, (9 / 2 : ℝ) * c ^ 2 * (P.card : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ W, ((Pairs p).card : ℝ) := Finset.sum_le_sum hpt_ge
    have hfac_nn : (0 : ℝ) ≤ (9 / 2 : ℝ) * c ^ 2 * (P.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hoff_ne : P.offDiag.Nonempty := by
    have hpos : 0 < P.offDiag.card := by
      rw [Finset.offDiag_card]
      have : P.card < P.card * P.card := by nlinarith
      omega
    exact Finset.card_pos.mp hpos
  by_contra hall
  push Not at hall
  have hlt_each : ∀ ab ∈ P.offDiag, ((S ab).card : ℝ) < c ^ 3 * (P.card : ℝ) := by
    intro ab hab
    obtain ⟨ha, hb, hab_ne⟩ := Finset.mem_offDiag.mp hab
    exact hall ab.1 ha ab.2 hb hab_ne
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hoff_ne hlt_each
  have hoff_le : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have hnat : P.offDiag.card ≤ P.card * P.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have hR : (P.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; nlinarith
  have hrhs_le : (∑ _ab ∈ P.offDiag, c ^ 3 * (P.card : ℝ)) ≤ c ^ 3 * (P.card : ℝ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (0 : ℝ) ≤ c ^ 3 * (P.card : ℝ) := by positivity
    nlinarith
  have hc3pos : (0 : ℝ) < c ^ 3 * (P.card : ℝ) ^ 3 := by positivity
  linarith
