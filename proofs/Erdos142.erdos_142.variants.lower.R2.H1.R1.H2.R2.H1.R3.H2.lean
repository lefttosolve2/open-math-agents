import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib

-- Pre-verified proof of PR #37344 H2 (Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H2)
-- Credit: @DPS0340

open Erdos142 Finset

private lemma r_bddAbove (k N : ℕ) :
    BddAbove {c | ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = c} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, -, rfl⟩
  exact (card_le_card hS).trans_eq (Nat.card_Icc 1 N)

private lemma r_set_eq (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} =
    {c | ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = c} := by
  ext c; simp [and_left_comm, and_comm]

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  rw [r_set_eq]
  exact le_csSup (r_bddAbove k N) ⟨S, hS, hfree, rfl⟩

private lemma exists_r_witness (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hne : {c | ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = c}.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, card_empty⟩
    intro t ht hAP
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst ht0
    obtain ⟨_, _, hcard, _⟩ := hAP
    simp at hcard
    rw [← hcard]; simp
  have hmem := Nat.sSup_mem hne (r_bddAbove k N)
  unfold r Set.IsAPOfLengthFree.maxCard
  rw [r_set_eq]
  exact hmem

private lemma r_pos_of_pos (k N : ℕ) (hN : 0 < N) : 0 < r k N := by
  have h1 : ({1} : Finset ℕ) ⊆ Icc 1 N := by
    intro x hx; rw [mem_singleton.mp hx]; exact mem_Icc.mpr ⟨le_rfl, hN⟩
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t ht ⟨_, _, hcard, _⟩
    have hsub : t ⊆ ({1} : Set ℕ) := by simpa using ht
    have hle : ENat.card t ≤ 1 := by
      calc ENat.card t ≤ ENat.card ({1} : Set ℕ) :=
            ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
        _ = 1 := by simp
    rw [hcard] at hle
    exact hle
  have hge := card_le_r h1 hfree
  rw [card_singleton] at hge
  omega

private lemma r_le_N (k N : ℕ) : r k N ≤ N := by
  obtain ⟨S, hS, -, hcard⟩ := exists_r_witness k N
  rw [← hcard]
  exact (card_le_card hS).trans_eq (Nat.card_Icc 1 N)

private lemma r_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_r_witness k M
  rw [← hcard]
  exact card_le_r (hS.trans (Icc_subset_Icc_right hMN)) hfree

private lemma isAPFree_shift {k c : ℕ} {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hge : ∀ x ∈ S, c < x) :
    ((S.image (fun x => x - c) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht ⟨a, d, hcard, hterms⟩
  let t' : Set ℕ := (· + c) '' t
  have hinj : Function.Injective (fun x : ℕ => x + c) := fun _ _ h => Nat.add_right_cancel h
  have ht' : t' ⊆ (S : Set ℕ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ ((S.image (fun x => x - c) : Finset ℕ) : Set ℕ) := ht hy
    rw [coe_image] at hy'
    obtain ⟨x, hxS, rfl⟩ := hy'
    have hx := hge x hxS
    dsimp only
    have : x - c + c = x := by omega
    rwa [this]
  have hAP' : t'.IsAPOfLength k := by
    refine ⟨a + c, d, ?_, ?_⟩
    · have : ENat.card t' = ENat.card t := ENat.card_congr (Equiv.Set.image _ t hinj).symm
      rw [this, hcard]
    · ext z
      simp only [t', Set.mem_image, hterms, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp [smul_eq_mul]; omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; omega⟩
  exact hfree t' ht' hAP'

private lemma r_subadditive (k n N : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    n * r k N ≤ 2 * N * r k n := by
  classical
  obtain ⟨S, hS, hfree, hScard⟩ := exists_r_witness k N
  let q := (N + n - 1) / n
  have hq_mul : N ≤ q * n := by
    dsimp [q]
    have h1 := Nat.div_add_mod (N + n - 1) n
    have h2 := Nat.mod_lt (N + n - 1) hn
    have hcomm : (N + n - 1) / n * n = n * ((N + n - 1) / n) := Nat.mul_comm _ _
    omega
  have hq_le : q * n ≤ 2 * N := by
    dsimp [q]
    have h1 : (N + n - 1) / n * n ≤ N + n - 1 := Nat.div_mul_le_self _ _
    omega
  have hcov : S ⊆ (range q).biUnion fun j => S.filter fun x => j * n < x ∧ x ≤ (j + 1) * n := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hS hx)
    refine mem_biUnion.mpr ⟨(x - 1) / n, mem_range.mpr ?_, mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hn]
      omega
    · have h1 := Nat.div_mul_le_self (x - 1) n
      omega
    · have h1 := Nat.div_add_mod (x - 1) n
      have h2 := Nat.mod_lt (x - 1) hn
      have hcomm : (x - 1) / n * n = n * ((x - 1) / n) := Nat.mul_comm _ _
      have hadd : ((x - 1) / n + 1) * n = (x - 1) / n * n + n := by ring
      omega
  have hblock : ∀ j : ℕ, (S.filter fun x => j * n < x ∧ x ≤ (j + 1) * n).card ≤ r k n := by
    intro j
    let B := S.filter fun x => j * n < x ∧ x ≤ (j + 1) * n
    have hBsub : B ⊆ S := filter_subset _ _
    have hBfree : (B : Set ℕ).IsAPOfLengthFree k := fun t ht hAP =>
      hfree t (ht.trans (by exact_mod_cast hBsub)) hAP
    have hBge : ∀ x ∈ B, j * n < x := fun x hx => (mem_filter.mp hx).2.1
    let B' := B.image fun x => x - j * n
    have hB'card : B'.card = B.card := by
      apply card_image_of_injOn
      intro x hx y hy heq
      have hx' := hBge x hx; have hy' := hBge y hy
      dsimp at heq; omega
    have hB'sub : B' ⊆ Icc 1 n := by
      intro y hy
      obtain ⟨x, hxB, rfl⟩ := mem_image.mp hy
      obtain ⟨_, h1, h2⟩ := mem_filter.mp hxB
      have : (j + 1) * n = j * n + n := by ring
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hB'free : (B' : Set ℕ).IsAPOfLengthFree k := isAPFree_shift hBfree hBge
    rw [← hB'card]
    exact card_le_r hB'sub hB'free
  have hScard_le : S.card ≤ q * r k n := by
    calc S.card
        ≤ ((range q).biUnion fun j => S.filter fun x => j * n < x ∧ x ≤ (j + 1) * n).card :=
          card_le_card hcov
      _ ≤ ∑ j ∈ range q, (S.filter fun x => j * n < x ∧ x ≤ (j + 1) * n).card := card_biUnion_le
      _ ≤ ∑ _j ∈ range q, r k n := sum_le_sum fun j _ => hblock j
      _ = q * r k n := by simp
  rw [← hScard]
  calc n * S.card ≤ n * (q * r k n) := Nat.mul_le_mul_left n hScard_le
    _ = (q * n) * r k n := by ring
    _ ≤ (2 * N) * r k n := Nat.mul_le_mul_right (r k n) hq_le

theorem test_37344_H2 :
    ∀ k N : ℕ, 0 < N → ∃ m n : ℕ, 0 < n ∧ n ≤ N ∧
      2 ^ m * r 3 n = n ∧ (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) ∧
      N < 2 ^ (m + 1) * r 3 N ∧ n * r k N ≤ 2 * N * r k n := by
  classical
  intro k N hN
  have hrN_pos : 0 < r 3 N := r_pos_of_pos 3 N hN
  have hrN_le : r 3 N ≤ N := r_le_N 3 N
  have hex_m : ∃ m : ℕ, N < 2 ^ (m + 1) * r 3 N := by
    refine ⟨N, ?_⟩
    have h1 : N < 2 ^ (N + 1) := by
      have := Nat.lt_two_pow_self (n := N)
      have : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 : 2 ^ (N + 1) * 1 ≤ 2 ^ (N + 1) * r 3 N := Nat.mul_le_mul_left _ hrN_pos
    omega
  let m := Nat.find hex_m
  have hm_gt : N < 2 ^ (m + 1) * r 3 N := Nat.find_spec hex_m
  have hm_le : 2 ^ m * r 3 N ≤ N := by
    by_cases hm0 : m = 0
    · rw [hm0]; simpa using hrN_le
    · have hnot := Nat.find_min hex_m (show m - 1 < m by omega)
      push Not at hnot
      rwa [show m - 1 + 1 = m by omega] at hnot
  have hex_n : ∃ n : ℕ, 0 < n ∧ 2 ^ m * r 3 n ≤ n := ⟨N, hN, hm_le⟩
  let n := Nat.find hex_n
  have hn_spec : 0 < n ∧ 2 ^ m * r 3 n ≤ n := Nat.find_spec hex_n
  have hn_pos : 0 < n := hn_spec.1
  have hn_le_N : n ≤ N := Nat.find_min' hex_n ⟨hN, hm_le⟩
  have hn_min : ∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j := by
    intro j hj hjn
    have hnot := Nat.find_min hex_n hjn
    push Not at hnot
    exact hnot hj
  have hn_eq : 2 ^ m * r 3 n = n := by
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with hn1 | hn2
    · rw [← hn1] at hn_spec ⊢
      have hr1 : r 3 1 = 1 := le_antisymm (r_le_N 3 1) (r_pos_of_pos 3 1 (by norm_num))
      rw [hr1, mul_one] at hn_spec ⊢
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
    · have hprev := hn_min (n - 1) (by omega) (by omega)
      have hrm : r 3 (n - 1) ≤ r 3 n := r_mono 3 (by omega)
      have hmul : 2 ^ m * r 3 (n - 1) ≤ 2 ^ m * r 3 n := Nat.mul_le_mul_left _ hrm
      omega
  exact ⟨m, n, hn_pos, hn_le_N, hn_eq, hn_min, hm_gt, r_subadditive k n N hn_pos hn_le_N⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H2 := test_37344_H2
