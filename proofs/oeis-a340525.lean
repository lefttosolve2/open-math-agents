import OMAStatements.S_oeis_a340525
import Mathlib

namespace OMA.A340525H
open Finset

/-- number of partitions of n with at least j parts equal to a -/
def cnt (n a j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => j ≤ p.parts.count a)).card

lemma cnt_succ (n a j : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n) : cnt n a (j + 1) = cnt (n - a) a j := by
  unfold cnt
  apply Finset.card_bij'
    (fun p hp => Nat.Partition.partitionWithPartEquiv ha1 ha
      ⟨p, Multiset.one_le_count_iff_mem.1 (by simp at hp; omega)⟩)
    (fun q _ => ((Nat.Partition.partitionWithPartEquiv ha1 ha).symm q).1)
  case hi =>
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.count_erase_self]
    dsimp only
    omega
  case hj =>
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.count_cons_self]
    omega
  case left_inv =>
    intro p hp
    simp
  case right_inv =>
    intro q hq
    simp

lemma cnt_eq (a : ℕ) (ha1 : 1 ≤ a) (j : ℕ) : ∀ n, a * j ≤ n →
    cnt n a j = Fintype.card (Nat.Partition (n - a * j)) := by
  induction j with
  | zero => intro n _; simp [cnt]
  | succ j ih =>
    intro n h
    rw [cnt_succ n a j ha1 (by nlinarith), ih (n - a) (by rw [Nat.mul_succ] at h; omega)]
    have : n - a - a * j = n - a * (j + 1) := by
      rw [Nat.sub_sub, Nat.mul_succ, add_comm]
    rw [this]


lemma mul_count_le {n : ℕ} (p : Nat.Partition n) (a : ℕ) : a * p.parts.count a ≤ n := by
  have h1 : Multiset.replicate (p.parts.count a) a ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.1 le_rfl
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 h1
  have hs := p.parts_sum
  rw [ht, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [mul_comm]; exact le_trans (Nat.le_add_right _ t.sum) hs.le

lemma mem_le {n : ℕ} (p : Nat.Partition n) {a : ℕ} (ha : a ∈ p.parts) : a ≤ n := by
  have := mul_count_le p a
  have h1 : 1 ≤ p.parts.count a := Multiset.one_le_count_iff_mem.2 ha
  nlinarith

lemma count_le {n : ℕ} (p : Nat.Partition n) (a : ℕ) (ha : 1 ≤ a) : p.parts.count a ≤ n := by
  have := mul_count_le p a
  nlinarith

lemma card_eq_sum_count {n : ℕ} (p : Nat.Partition n) :
    Multiset.card p.parts = ∑ a ∈ Icc 1 n, p.parts.count a := by
  rw [← Multiset.toFinset_sum_count_eq]
  apply Finset.sum_subset
  · intro a ha
    rw [Multiset.mem_toFinset] at ha
    have := p.parts_pos ha
    have := mem_le p ha
    simp; omega
  · intro a _ ha
    rw [Multiset.mem_toFinset] at ha
    exact Multiset.count_eq_zero.2 ha

lemma count_eq_sum {n c : ℕ} (hc : c ≤ n) :
    c = ∑ j ∈ Icc 1 n, if j ≤ c then 1 else 0 := by
  rw [Finset.sum_boole]
  have : (Icc 1 n).filter (fun j => j ≤ c) = Icc 1 c := by
    ext j; simp; omega
  simp [this]

lemma cnt_eq' (n a j : ℕ) (ha1 : 1 ≤ a) :
    cnt n a j = if a * j ≤ n then Fintype.card (Nat.Partition (n - a * j)) else 0 := by
  split_ifs with h
  · exact cnt_eq a ha1 j n h
  · unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hj
    have := mul_count_le p a
    have : a * j ≤ a * p.parts.count a := Nat.mul_le_mul_left a hj
    omega

lemma A006128_eq (n : ℕ) : OMA.S_oeis_a340525.A006128 n =
    ∑ a ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
      (if a * j ≤ n then Fintype.card (Nat.Partition (n - a * j)) else 0) := by
  unfold OMA.S_oeis_a340525.A006128
  have h1 : ∀ p : Nat.Partition n, Multiset.card p.parts =
      ∑ a ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if j ≤ p.parts.count a then 1 else 0 := by
    intro p
    rw [card_eq_sum_count]
    apply Finset.sum_congr rfl
    intro a ha
    simp at ha
    exact count_eq_sum (count_le p a ha.1)
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp at ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← cnt_eq' n a j ha.1, cnt, Finset.card_filter]


lemma inner_reindex (n a : ℕ) (ha : 1 ≤ a) (f : ℕ → ℕ) :
    ∑ j ∈ Icc 1 n, (if a * j ≤ n then f (a * j) else 0)
      = ∑ m ∈ Icc 1 n, (if a ∣ m then f m else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have : (Icc 1 n).filter (fun m => a ∣ m)
      = ((Icc 1 n).filter (fun j => a * j ≤ n)).image (fun j => a * j) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      exact ⟨k, ⟨⟨hk, by nlinarith⟩, h2⟩, rfl⟩
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, h⟩, rfl⟩
      exact ⟨⟨by nlinarith, h⟩, ⟨k, rfl⟩⟩
  rw [this, Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

lemma double_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if a * j ≤ n then f (a * j) else 0)
      = ∑ m ∈ Icc 1 n, (Nat.divisors m).card * f m := by
  rw [Finset.sum_congr rfl (fun a ha => inner_reindex n a (by simp at ha; omega) f)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  simp at hm
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  congr 1
  ext a
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd (by omega) h
    have := Nat.pos_of_dvd_of_pos h (by omega)
    exact ⟨⟨by omega, by omega⟩, h⟩


lemma A002865_eq (m : ℕ) : (OMA.S_oeis_a340525.A002865 m : ℚ)
    = (Fintype.card (Nat.Partition m) : ℚ)
      - (if 1 ≤ m then (Fintype.card (Nat.Partition (m - 1)) : ℚ) else 0) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Nat.Partition m))) (fun p => 1 ∉ p.parts)
  have hc : ((Finset.univ : Finset (Nat.Partition m)).filter (fun p => ¬ (1 ∉ p.parts))).card
      = cnt m 1 1 := by
    unfold cnt
    congr 1
    ext p
    simp [Multiset.one_le_count_iff_mem]
  rw [hc, Finset.card_univ, cnt_eq' m 1 1 le_rfl] at h
  unfold OMA.S_oeis_a340525.A002865
  have h' : (((Finset.univ : Finset (Nat.Partition m)).filter (fun p => 1 ∉ p.parts)).card : ℚ)
      + ((if 1 * 1 ≤ m then Fintype.card (Nat.Partition (m - 1 * 1)) else 0 : ℕ) : ℚ)
      = (Fintype.card (Nat.Partition m) : ℚ) := by exact_mod_cast h
  rw [← h']
  simp

lemma sum_Icc_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ k ∈ Icc 1 n, g k = ∑ t ∈ range n, g (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext x; simp; omega
    rw [hI, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

open PowerSeries

noncomputable def Pq : PowerSeries ℚ := mk fun m => (Fintype.card (Nat.Partition m) : ℚ)
noncomputable def dq : PowerSeries ℚ := mk fun m => ((Nat.divisors m).card : ℚ)
noncomputable def Sq : PowerSeries ℚ := mk fun m => (OMA.S_oeis_a340525.A006218 m : ℚ)
noncomputable def Bq : PowerSeries ℚ := mk fun m => (OMA.S_oeis_a340525.A002865 m : ℚ)

lemma Sq_mul : Sq * (1 - X) = dq := by
  ext m
  rw [mul_sub, mul_one, map_sub]
  cases m with
  | zero => simp [Sq, dq, OMA.S_oeis_a340525.A006218]
  | succ m =>
    rw [coeff_succ_mul_X]
    simp only [Sq, dq, coeff_mk, OMA.S_oeis_a340525.A006218]
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

lemma Bq_eq : Bq = (1 - X) * Pq := by
  ext m
  rw [sub_mul, one_mul, map_sub]
  cases m with
  | zero =>
    simp only [Bq, Pq, coeff_mk, A002865_eq]
    simp
  | succ m =>
    rw [mul_comm, coeff_succ_mul_X]
    simp only [Bq, Pq, coeff_mk, A002865_eq]
    simp

lemma key : Sq * Bq = dq * Pq := by
  rw [Bq_eq, ← mul_assoc, Sq_mul]


lemma rhs_eq (n : ℕ) : (OMA.S_oeis_a340525.A006128 n : ℚ)
    = coeff n (dq * Pq) := by
  rw [A006128_eq, double_sum n (fun m => Fintype.card (Nat.Partition (n - m)))]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i dq * coeff j Pq)]
  rw [Finset.sum_range_succ', sum_Icc_shift]
  simp [dq, Pq]

lemma lhs_eq (n : ℕ) : ((∑ k ∈ Icc 1 n, OMA.S_oeis_a340525.T n k : ℕ) : ℚ)
    = coeff n (Bq * Sq) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i Bq * coeff j Sq)]
  rw [Finset.sum_range_succ]
  simp only [Bq, Sq, coeff_mk, Nat.sub_self]
  have h0 : OMA.S_oeis_a340525.A006218 0 = 0 := by simp [OMA.S_oeis_a340525.A006218]
  rw [h0, Nat.cast_zero, mul_zero, add_zero, Nat.cast_sum, sum_Icc_shift]
  apply Finset.sum_congr rfl
  intro t ht
  simp at ht
  simp only [OMA.S_oeis_a340525.T, Nat.add_sub_cancel]
  rw [show n - (t + 1) + 1 = n - t by omega]
  push_cast; ring

end OMA.A340525H

open OMA.A340525H in
theorem OMA.solution : type_of% @OMA.S_oeis_a340525.main := by
  intro n _
  have h : ((∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a340525.T n k : ℕ) : ℚ)
      = (OMA.S_oeis_a340525.A006128 n : ℚ) := by
    rw [lhs_eq, rhs_eq, mul_comm, key]
  exact_mod_cast h
