import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R8.H2.R3.H3.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Dense Two-Focus Pencil-Intersection Extraction via 2-Path Double-Counting

Original proof of `OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.H1`:

For each point `p ∈ P`, let `U_p = {u ∈ U | ⟨p, u⟩ = 1}`. For every ordered pair of distinct
polars `(u1, u2) ∈ U_p.offDiag`, the two 3-element complements `(P ∩ u1) \ {p}` and `(P ∩ u2) \ {p}`
are disjoint (by `polar_unique_of_two_pts`), and the map `(u1, u2, p1, p2) ↦ (p1, p2) ∈ P.offDiag`
is injective on fixed `p` (since `(p, p1)` uniquely recovers `u1` and `(p, p2)` uniquely recovers `u2`).
Hence each `p ∈ P` contributes at least `9 * |U_p| * (|U_p| - 1)` pairs `(p1, p2) ∈ P.offDiag` whose
non-focal pencil-intersection set `W(p1, p2)` contains `p`.
For `N = ⌈2 / η⌉₊ + 2`, every `p ∈ P` has `|U_p| ≥ η |P| ≥ 2`, giving
`9 * |U_p| * (|U_p| - 1) ≥ (9 / 2) * η^2 * |P|^2`. Summing over `p ∈ P` and swapping sums over
`P.offDiag` (`|P.offDiag| ≤ |P|^2`), pigeonhole produces `(p1, p2) ∈ P.offDiag` with
`|W(p1, p2)| ≥ η^2 * |P|`.
-/

namespace OMA.Proof_Erdos101_R8_H2_R3_H3_R1_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

def inc (p u : ℝ²) : Prop := p 0 * u 0 + p 1 * u 1 = 1

lemma pairs_for_point_card_ge {P U : Finset ℝ²}
    (hU4 : ∀ u ∈ U, (P.filter (fun p => inc p u)).card = 4)
    {p : ℝ²} (hp : p ∈ P) :
    let Up := U.filter (fun u => inc p u)
    let Pairs := P.offDiag.filter (fun ab => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ inc ab.1 u1 ∧ inc p u1 ∧ inc ab.2 u2 ∧ inc p u2)
    9 * (Up.card * (Up.card - 1)) ≤ Pairs.card := by
  intro Up Pairs
  let fib : ℝ² → Finset ℝ² := fun u => (P.filter (fun q => inc q u)).erase p
  let block : ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun uu => fib uu.1 ×ˢ fib uu.2
  have hsub : Up.offDiag.biUnion block ⊆ Pairs := by
    intro ab hab
    obtain ⟨uu, huu, hab_mem⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨hu1, hu2, hu12⟩ := Finset.mem_offDiag.mp huu
    obtain ⟨hu1U, hpu1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2U, hpu2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_mem
    obtain ⟨hap, ha'⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbp, hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨haP, hau1⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hbP, hbu2⟩ := Finset.mem_filter.mp hb'
    have hab_ne : ab.1 ≠ ab.2 := by
      intro heq
      have ha_u2 : inc ab.1 uu.2 := heq ▸ hbu2
      exact hu12 (OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.polar_unique_of_two_pts hap hau1 hpu1 ha_u2 hpu2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haP, hbP, hab_ne⟩,
      hap.symm, hbp.symm, uu.1, hu1U, uu.2, hu2U, hu12, hau1, hpu1, hbu2, hpu2⟩
  have hdisj : (Up.offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint block := by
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
    have e1 : x.1 = y.1 := OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.polar_unique_of_two_pts hap
      (Finset.mem_filter.mp ha1').2 (Finset.mem_filter.mp hx1).2
      (Finset.mem_filter.mp ha2').2 (Finset.mem_filter.mp hy1).2
    have e2 : x.2 = y.2 := OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.polar_unique_of_two_pts hbp
      (Finset.mem_filter.mp hb1').2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hb2').2 (Finset.mem_filter.mp hy2).2
    exact hxy (Prod.ext e1 e2)
  have hcard9 : ∀ uu ∈ Up.offDiag, (block uu).card = 9 := by
    intro uu huu
    obtain ⟨hu1, hu2, _⟩ := Finset.mem_offDiag.mp huu
    obtain ⟨hu1U, hpu1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2U, hpu2⟩ := Finset.mem_filter.mp hu2
    have c1 : (fib uu.1).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpu1⟩), hU4 uu.1 hu1U]
    have c2 : (fib uu.2).card = 3 := by
      dsimp only [fib]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpu2⟩), hU4 uu.2 hu2U]
    simp only [block, Finset.card_product, c1, c2]
  have hoff : Up.offDiag.card = Up.card * (Up.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : Up.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    9 * (Up.card * (Up.card - 1)) = ∑ _uu ∈ Up.offDiag, 9 := by simp [hoff, mul_comm]
    _ = ∑ uu ∈ Up.offDiag, (block uu).card := Finset.sum_congr rfl fun uu huu => (hcard9 uu huu).symm
    _ = (Up.offDiag.biUnion block).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Pairs.card := Finset.card_le_card hsub

end OMA.Proof_Erdos101_R8_H2_R3_H3_R1_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R8_H2_R3_H3_R1_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.H1 := by
  intro η hη _
  refine ⟨⌈2 / η⌉₊ + 2, fun P U hN hU4 hmindeg => ?_⟩
  have hPge2 : 2 ≤ P.card := by omega
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηP2 : (2 : ℝ) ≤ η * (P.card : ℝ) := by
    have hceil : (2 / η : ℝ) ≤ (P.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / η⌉₊ ≤ P.card by omega))
    have hmul := mul_le_mul_of_nonneg_left hceil hη.le
    have heq : η * (2 / η) = 2 := by field_simp [hη.ne']
    linarith
  let W : ℝ² × ℝ² → Finset ℝ² := fun ab =>
    P.filter (fun p => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ inc ab.1 u1 ∧ inc p u1 ∧ inc ab.2 u2 ∧ inc p u2)
  let Pairs : ℝ² → Finset (ℝ² × ℝ²) := fun p =>
    P.offDiag.filter (fun ab => p ≠ ab.1 ∧ p ≠ ab.2 ∧
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ inc ab.1 u1 ∧ inc p u1 ∧ inc ab.2 u2 ∧ inc p u2)
  have hswap : (∑ ab ∈ P.offDiag, (W ab).card) = ∑ p ∈ P, (Pairs p).card := by
    simp_rw [W, Pairs, Finset.card_filter]
    exact Finset.sum_comm
  have hpt_ge : ∀ p ∈ P, (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤ ((Pairs p).card : ℝ) := by
    intro p hp
    have hnat := pairs_for_point_card_ge hU4 hp
    set d := (U.filter (fun u => inc p u)).card
    have hdR : η * (P.card : ℝ) ≤ (d : ℝ) := hmindeg p hp
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) ≤ (d : ℝ) := hηP2.trans hdR
      exact_mod_cast this
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hR : (9 : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) ≤ ((Pairs p).card : ℝ) := by
      have hcast : ((9 * (d * (d - 1)) : ℕ) : ℝ) ≤ ((Pairs p).card : ℝ) := by exact_mod_cast hnat
      push_cast [hdm1] at hcast
      linarith
    have hhalf : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsq : (η * (P.card : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_ge : (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3 ≤ ∑ ab ∈ P.offDiag, ((W ab).card : ℝ) := by
    have hcast : (∑ ab ∈ P.offDiag, ((W ab).card : ℝ)) = ∑ p ∈ P, ((Pairs p).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    calc
      (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3
          = ∑ _p ∈ P, (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ P, ((Pairs p).card : ℝ) := Finset.sum_le_sum hpt_ge
  have hoff_ne : P.offDiag.Nonempty := by
    have hpos : 0 < P.offDiag.card := by
      rw [Finset.offDiag_card]
      have : P.card < P.card * P.card := by nlinarith
      omega
    exact Finset.card_pos.mp hpos
  by_contra hall
  push Not at hall
  have hlt_each : ∀ ab ∈ P.offDiag, ((W ab).card : ℝ) < η ^ 2 * (P.card : ℝ) := by
    intro ab hab
    obtain ⟨ha, hb, hab_ne⟩ := Finset.mem_offDiag.mp hab
    exact hall ab.1 ha ab.2 hb hab_ne
  have hsum_lt : ∑ ab ∈ P.offDiag, ((W ab).card : ℝ) <
      ∑ _ab ∈ P.offDiag, η ^ 2 * (P.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hoff_ne hlt_each
  have hoff_le : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have hnat : P.offDiag.card ≤ P.card * P.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have hR : (P.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    nlinarith
  have hrhs_le : (∑ _ab ∈ P.offDiag, η ^ 2 * (P.card : ℝ)) ≤ η ^ 2 * (P.card : ℝ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hηP : (0 : ℝ) ≤ η ^ 2 * (P.card : ℝ) := by positivity
    nlinarith
  have hη3pos : (0 : ℝ) < η ^ 2 * (P.card : ℝ) ^ 3 := by positivity
  linarith
