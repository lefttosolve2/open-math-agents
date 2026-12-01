import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1
import Mathlib

/-!
# Dyadic block decay implies zero upper asymptotic density

If a set `S ⊆ ℕ` has `o(2^k)` elements in every dyadic block `[2^k, 2^(k+1))`, then summing
dyadic blocks up to `L = Nat.log 2 D` shows that `{v ≤ D | v ∈ S}.ncard ≤ ε * D` for all
sufficiently large `D`.
-/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1.H1 := by
  classical
  intro S hdyad ε hε
  let m : ℕ := max 1 ⌈4 / ε⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmε : (4 : ℝ) ≤ (m : ℝ) * ε := by
    have h1 : 4 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (4 / ε)).trans (by exact_mod_cast le_max_right 1 ⌈4 / ε⌉₊)
    exact (div_le_iff₀ hε).mp h1
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hdyad m hm_pos)
  filter_upwards [eventually_ge_atTop (max 1 (m * 2 ^ K))] with D hD
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDK : m * 2 ^ K ≤ D := le_trans (le_max_right _ _) hD
  let L : ℕ := Nat.log 2 D
  have h2L_le : 2 ^ L ≤ D := Nat.pow_log_le_self 2 (by omega : D ≠ 0)
  have hD_lt : D < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  let pref : Finset ℕ := (Finset.range (2 ^ K)).filter (fun v => v ∈ S)
  let blk (k : ℕ) : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v ∈ S)
  let tot : Finset ℕ := (Finset.Iic D).filter (fun v => v ∈ S)
  have htot_eq : {v : ℕ | v ≤ D ∧ v ∈ S}.ncard = tot.card := by
    rw [← Set.ncard_coe_finset tot]
    congr 1
    ext v
    simp [tot]
  have hblk_eq : ∀ k : ℕ, {v : ℕ | v ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) ∧ v ∈ S}.ncard = (blk k).card := by
    intro k
    rw [← Set.ncard_coe_finset (blk k)]
    congr 1
    ext v
    simp [blk]
  have hcover : tot ⊆ pref ∪ (Finset.Icc K L).biUnion blk := by
    intro v hv
    obtain ⟨hvD, hvS⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_Iic] at hvD
    by_cases hvK : v < 2 ^ K
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvK, hvS⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      have hv0 : v ≠ 0 := by
        have hpos : 0 < 2 ^ K := pow_pos (by decide) K
        omega
      let k := Nat.log 2 v
      have hk_lo : 2 ^ k ≤ v := Nat.pow_log_le_self 2 hv0
      have hk_hi : v < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
      have hkK : K ≤ k := by
        by_contra hlt
        have h1 : k + 1 ≤ K := by omega
        have h2 : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) h1
        omega
      have hkL : k ≤ L := Nat.log_mono_right hvD
      refine ⟨k, Finset.mem_Icc.mpr ⟨hkK, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩, hvS⟩⟩
  have hcard_le : tot.card ≤ pref.card + ∑ k ∈ Finset.Icc K L, (blk k).card := by
    calc tot.card ≤ (pref ∪ (Finset.Icc K L).biUnion blk).card := Finset.card_le_card hcover
      _ ≤ pref.card + ((Finset.Icc K L).biUnion blk).card := Finset.card_union_le _ _
      _ ≤ pref.card + ∑ k ∈ Finset.Icc K L, (blk k).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hpref_le : pref.card ≤ 2 ^ K := by
    calc pref.card ≤ (Finset.range (2 ^ K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ K := Finset.card_range _
  have hsum_pow : ∑ k ∈ Finset.Icc K L, 2 ^ k ≤ 2 * D := by
    have hsub : Finset.Icc K L ⊆ Finset.range (L + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have h1 : ∑ k ∈ Finset.Icc K L, 2 ^ k ≤ ∑ k ∈ Finset.range (L + 1), 2 ^ k :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
        ring
    have h2 := hgeom (L + 1)
    rw [pow_succ] at h2
    omega
  have hmsum : m * ∑ k ∈ Finset.Icc K L, (blk k).card ≤ 2 * D := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc K L, m * (blk k).card
        ≤ ∑ k ∈ Finset.Icc K L, 2 ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← hblk_eq k]
          exact hK k (Finset.mem_Icc.mp hk).1
      _ ≤ 2 * D := hsum_pow
  have hmtot : m * tot.card ≤ 4 * D := by
    calc m * tot.card
        ≤ m * (pref.card + ∑ k ∈ Finset.Icc K L, (blk k).card) := Nat.mul_le_mul_left m hcard_le
      _ = m * pref.card + m * ∑ k ∈ Finset.Icc K L, (blk k).card := Nat.mul_add _ _ _
      _ ≤ m * 2 ^ K + 2 * D := Nat.add_le_add (Nat.mul_le_mul_left m hpref_le) hmsum
      _ ≤ D + 2 * D := Nat.add_le_add_right hDK _
      _ ≤ 4 * D := by omega
  rw [htot_eq]
  have hmtotR : (m : ℝ) * (tot.card : ℝ) ≤ (4 : ℝ) * (D : ℝ) := by exact_mod_cast hmtot
  have hbound : (m : ℝ) * (tot.card : ℝ) ≤ (m : ℝ) * (ε * (D : ℝ)) := by
    calc (m : ℝ) * (tot.card : ℝ) ≤ (4 : ℝ) * (D : ℝ) := hmtotR
      _ ≤ ((m : ℝ) * ε) * (D : ℝ) := mul_le_mul_of_nonneg_right hmε (Nat.cast_nonneg D)
      _ = (m : ℝ) * (ε * (D : ℝ)) := by ring
  exact le_of_mul_le_mul_left hbound hmR_pos
