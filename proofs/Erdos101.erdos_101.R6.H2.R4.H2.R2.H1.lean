import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R6.H2.R4.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Dual Dyadic-Bucket 2-Path Focal-Pair Extraction (`R6.H2.R4.H2.R2.H1`)

Original proof of `OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.H1`:

For each bucket line `b ∈ B ⊆ A`, every ordered pair `(q1, q2)` of distinct concurrency vertices
incident to `b` generates `3 * 3 = 9` ordered distinct line pairs `(a1, a2) ∈ A.offDiag` via the
complements `(A ∩ q1) \ {b}` and `(A ∩ q2) \ {b}`. By `dual_pt_unique`, distinct `(q1, q2)` yield
disjoint `9`-element blocks in `A.offDiag`, giving `9 * D * (D - 1)` pairs per `b ∈ B`.
For `N = ⌈2 / η⌉₊ + 2`, `D ≥ η |A| ≥ 2` and `|B| ≥ c |A|`, so summing over `b ∈ B` and swapping
with `A.offDiag` (`|A.offDiag| ≤ |A|^2`) produces `(a1, a2) ∈ A.offDiag` whose non-focal common
`Q`-neighborhood in `B` has size at least `c * η ^ 2 * |A|`.
-/

namespace OMA.Proof_Erdos101_R6_H2_R4_H2_R2_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma dual_bucket_point_pairs_ge {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    {b : ℝ²} (hb : b ∈ A) :
    let Qb := Q.filter (fun q => q 1 = b 0 * q 0 - b 1)
    let Pairs := A.offDiag.filter (fun aa => b ≠ aa.1 ∧ b ≠ aa.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ q1 1 = aa.1 0 * q1 0 - aa.1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = aa.2 0 * q2 0 - aa.2 1 ∧ q2 1 = b 0 * q2 0 - b 1)
    9 * (Qb.card * (Qb.card - 1)) ≤ Pairs.card := by
  intro Qb Pairs
  let fib : ℝ² → Finset ℝ² := fun q => (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).erase b
  let block : ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun qq => fib qq.1 ×ˢ fib qq.2
  have hsub : Qb.offDiag.biUnion block ⊆ Pairs := by
    intro aa haa
    obtain ⟨qq, hqq, haa_mem⟩ := Finset.mem_biUnion.mp haa
    obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hq1Q, hbq1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hbq2⟩ := Finset.mem_filter.mp hq2
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp haa_mem
    obtain ⟨ha1b, ha1'⟩ := Finset.mem_erase.mp ha1
    obtain ⟨ha2b, ha2'⟩ := Finset.mem_erase.mp ha2
    obtain ⟨ha1A, ha1q1⟩ := Finset.mem_filter.mp ha1'
    obtain ⟨ha2A, ha2q2⟩ := Finset.mem_filter.mp ha2'
    have haa_ne : aa.1 ≠ aa.2 := by
      intro heq
      exact hq12 (OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.dual_pt_unique ha1b
        ha1q1 hbq1 (heq ▸ ha2q2) hbq2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha1A, ha2A, haa_ne⟩,
      ha1b.symm, ha2b.symm, qq.1, hq1Q, qq.2, hq2Q, hq12, ha1q1, hbq1, ha2q2, hbq2⟩
  have hdisj : (Qb.offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint block := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun aa haa1 haa2 => ?_
    obtain ⟨hx1, hx2, _⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨hy1, hy2, _⟩ := Finset.mem_offDiag.mp hy
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp haa1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp haa2
    obtain ⟨hab1, ha1'⟩ := Finset.mem_erase.mp ha1
    obtain ⟨hab2, hb1'⟩ := Finset.mem_erase.mp hb1
    obtain ⟨_, ha2'⟩ := Finset.mem_erase.mp ha2
    obtain ⟨_, hb2'⟩ := Finset.mem_erase.mp hb2
    have e1 := OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.dual_pt_unique hab1
      (Finset.mem_filter.mp ha1').2 (Finset.mem_filter.mp hx1).2
      (Finset.mem_filter.mp ha2').2 (Finset.mem_filter.mp hy1).2
    have e2 := OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.dual_pt_unique hab2
      (Finset.mem_filter.mp hb1').2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hb2').2 (Finset.mem_filter.mp hy2).2
    exact hxy (Prod.ext e1 e2)
  have hcard9 : ∀ qq ∈ Qb.offDiag, (block qq).card = 9 := by
    intro qq hqq
    obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hq1Q, hbq1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hbq2⟩ := Finset.mem_filter.mp hq2
    have c1 : (fib qq.1).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hbq1⟩), hQ4 qq.1 hq1Q]
    have c2 : (fib qq.2).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hbq2⟩), hQ4 qq.2 hq2Q]
    simp only [block, Finset.card_product, c1, c2]
  have hoff : Qb.offDiag.card = Qb.card * (Qb.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : Qb.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    9 * (Qb.card * (Qb.card - 1)) = ∑ _qq ∈ Qb.offDiag, 9 := by simp [hoff, mul_comm]
    _ = ∑ qq ∈ Qb.offDiag, (block qq).card := Finset.sum_congr rfl fun qq hqq => (hcard9 qq hqq).symm
    _ = (Qb.offDiag.biUnion block).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Pairs.card := Finset.card_le_card hsub

end OMA.Proof_Erdos101_R6_H2_R4_H2_R2_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R6_H2_R4_H2_R2_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.H1 := by
  intro η c hη _ hc _
  dsimp only at *
  refine ⟨⌈2 / η⌉₊ + 2, fun A Q B D hN hBA hQ4 hBcard hDge hBdeg => ?_⟩
  have hAge2 : 2 ≤ A.card := by omega
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηA2 : (2 : ℝ) ≤ η * (A.card : ℝ) := by
    have hceil : (2 / η : ℝ) ≤ (A.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / η⌉₊ ≤ A.card by omega))
    have hmul := mul_le_mul_of_nonneg_left hceil hη.le
    have heq : η * (2 / η) = 2 := by field_simp [hη.ne']
    linarith
  let S : ℝ² × ℝ² → Finset ℝ² := fun aa =>
    B.filter (fun b => b ≠ aa.1 ∧ b ≠ aa.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ q1 1 = aa.1 0 * q1 0 - aa.1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = aa.2 0 * q2 0 - aa.2 1 ∧ q2 1 = b 0 * q2 0 - b 1)
  let Pairs : ℝ² → Finset (ℝ² × ℝ²) := fun b =>
    A.offDiag.filter (fun aa => b ≠ aa.1 ∧ b ≠ aa.2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ q1 1 = aa.1 0 * q1 0 - aa.1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = aa.2 0 * q2 0 - aa.2 1 ∧ q2 1 = b 0 * q2 0 - b 1)
  have hswap : (∑ aa ∈ A.offDiag, (S aa).card) = ∑ b ∈ B, (Pairs b).card := by
    simp_rw [S, Pairs, Finset.card_filter]; exact Finset.sum_comm
  have hpt_ge : ∀ b ∈ B, (9 / 2 : ℝ) * η ^ 2 * (A.card : ℝ) ^ 2 ≤ ((Pairs b).card : ℝ) := by
    intro b hb
    have hnat := dual_bucket_point_pairs_ge hQ4 (hBA hb)
    dsimp only at hnat
    set d := (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card
    have hdR : η * (A.card : ℝ) ≤ (d : ℝ) := hDge.trans (Nat.cast_le.mpr (hBdeg b hb))
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) ≤ (d : ℝ) := hηA2.trans hdR
      exact_mod_cast this
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hR : (9 : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) ≤ ((Pairs b).card : ℝ) := by
      have hcast : ((9 * (d * (d - 1)) : ℕ) : ℝ) ≤ ((Pairs b).card : ℝ) := Nat.cast_le.mpr hnat
      push_cast [hdm1] at hcast; linarith
    have hhalf : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsq : (η * (A.card : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_ge : (9 / 2 : ℝ) * c * η ^ 2 * (A.card : ℝ) ^ 3 ≤
      ∑ aa ∈ A.offDiag, ((S aa).card : ℝ) := by
    have hcast : (∑ aa ∈ A.offDiag, ((S aa).card : ℝ)) = ∑ b ∈ B, ((Pairs b).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    have hsumB : (B.card : ℝ) * ((9 / 2 : ℝ) * η ^ 2 * (A.card : ℝ) ^ 2) ≤
        ∑ b ∈ B, ((Pairs b).card : ℝ) := by
      calc
        (B.card : ℝ) * ((9 / 2 : ℝ) * η ^ 2 * (A.card : ℝ) ^ 2)
            = ∑ _b ∈ B, (9 / 2 : ℝ) * η ^ 2 * (A.card : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ B, ((Pairs b).card : ℝ) := Finset.sum_le_sum hpt_ge
    have hfac_nn : (0 : ℝ) ≤ (9 / 2 : ℝ) * η ^ 2 * (A.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hoff_ne : A.offDiag.Nonempty := by
    have hpos : 0 < A.offDiag.card := by
      rw [Finset.offDiag_card]
      have : A.card < A.card * A.card := by nlinarith
      omega
    exact Finset.card_pos.mp hpos
  by_contra hall
  push Not at hall
  have hlt_each : ∀ aa ∈ A.offDiag, ((S aa).card : ℝ) < c * η ^ 2 * (A.card : ℝ) := by
    intro aa haa
    obtain ⟨ha1, ha2, ha12⟩ := Finset.mem_offDiag.mp haa
    exact hall aa.1 ha1 aa.2 ha2 ha12
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hoff_ne hlt_each
  have hoff_le : (A.offDiag.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have hnat : A.offDiag.card ≤ A.card * A.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have hR : (A.offDiag.card : ℝ) ≤ ((A.card * A.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; nlinarith
  have hrhs_le : (∑ _aa ∈ A.offDiag, c * η ^ 2 * (A.card : ℝ)) ≤ c * η ^ 2 * (A.card : ℝ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (0 : ℝ) ≤ c * η ^ 2 * (A.card : ℝ) := by positivity
    nlinarith
  have hpos : (0 : ℝ) < c * η ^ 2 * (A.card : ℝ) ^ 3 := by positivity
  linarith
