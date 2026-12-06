import OMAStatements.S_arxiv_2103_01040
import Mathlib

open OMA.S_arxiv_2103_01040

namespace OMA.P_arxiv_2103_01040

def A (S : Finset ℕ) : ℕ := ∑ j ∈ S, ((S.filter (fun i => j < i)).card - 1) * (j + 1)
def β (S : Finset ℕ) : ℕ := ∑ j ∈ S, (S.filter (fun i => j < i)).card * (j + 1)
def σ (S : Finset ℕ) : ℕ := ∑ j ∈ S, (j + 1)

lemma filter_insert_top (S : Finset ℕ) (n : ℕ) (hS : ∀ j ∈ S, j < n) :
    (insert n S).filter (fun i => n < i) = ∅ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | h) hlt
  · omega
  · have := hS i h; omega

lemma filter_insert_lt (S : Finset ℕ) (n j : ℕ) (hj : j < n) :
    (insert n S).filter (fun i => j < i) = insert n (S.filter (fun i => j < i)) := by
  rw [Finset.filter_insert, if_pos hj]

lemma card_filter_insert (S : Finset ℕ) (n j : ℕ) (hS : ∀ j ∈ S, j < n) (hj : j < n) :
    ((insert n S).filter (fun i => j < i)).card = (S.filter (fun i => j < i)).card + 1 := by
  rw [filter_insert_lt S n j hj, Finset.card_insert_of_notMem]
  intro h
  have := hS n (Finset.mem_filter.1 h).1
  omega

lemma A_insert (S : Finset ℕ) (n : ℕ) (hS : ∀ j ∈ S, j < n) : A (insert n S) = β S := by
  have hn : n ∉ S := fun h => by have := hS n h; omega
  unfold A β
  rw [Finset.sum_insert hn, filter_insert_top S n hS]
  simp only [Finset.card_empty, Nat.zero_sub, zero_mul, zero_add]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [card_filter_insert S n j hS (hS j hj), Nat.add_sub_cancel]

lemma β_insert (S : Finset ℕ) (n : ℕ) (hS : ∀ j ∈ S, j < n) : β (insert n S) = β S + σ S := by
  have hn : n ∉ S := fun h => by have := hS n h; omega
  unfold β σ
  rw [Finset.sum_insert hn, filter_insert_top S n hS]
  simp only [Finset.card_empty, zero_mul, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [card_filter_insert S n j hS (hS j hj)]
  ring

lemma σ_insert (S : Finset ℕ) (n : ℕ) (hS : ∀ j ∈ S, j < n) : σ (insert n S) = σ S + (n + 1) := by
  have hn : n ∉ S := fun h => by have := hS n h; omega
  unfold σ
  rw [Finset.sum_insert hn, add_comm]

lemma mem_pow_range {S : Finset ℕ} {n : ℕ} (h : S ∈ (Finset.range n).powerset) : ∀ j ∈ S, j < n := by
  intro j hj
  exact Finset.mem_range.1 (Finset.mem_powerset.1 h hj)

def Q (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (j + 1)
def P (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Q i

lemma powerset_succ (n : ℕ) (f : Finset ℕ → ℕ) :
    ∑ S ∈ (Finset.range (n + 1)).powerset, f S =
      ∑ S ∈ (Finset.range n).powerset, f S + ∑ S ∈ (Finset.range n).powerset, f (insert n S) := by
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]

lemma sigma_sum (n : ℕ) : 2 * ∑ S ∈ (Finset.range n).powerset, σ S = 2 ^ n * Q n := by
  induction n with
  | zero => simp [σ, Q]
  | succ n ih =>
    rw [powerset_succ]
    rw [Finset.sum_congr rfl (fun S hS => σ_insert S n (mem_pow_range hS)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_powerset, Finset.card_range, smul_eq_mul]
    have hQ : Q (n + 1) = Q n + (n + 1) := by simp [Q, Finset.sum_range_succ]
    rw [hQ, pow_succ]
    nlinarith [ih]

lemma beta_sum (n : ℕ) : 4 * ∑ S ∈ (Finset.range n).powerset, β S = 2 ^ n * P n := by
  induction n with
  | zero => simp [β, P]
  | succ n ih =>
    rw [powerset_succ]
    rw [Finset.sum_congr rfl (fun S hS => β_insert S n (mem_pow_range hS)), Finset.sum_add_distrib]
    have hP : P (n + 1) = P n + Q n := by simp [P, Finset.sum_range_succ]
    rw [hP, pow_succ]
    have := sigma_sum n
    nlinarith [ih]

lemma A_sum (n : ℕ) : 4 * ((∑ S ∈ (Finset.range n).powerset, A S : ℕ) : ℤ) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * (2 ^ n - 2 ^ (i + 1)) := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have h1 : ((∑ S ∈ (Finset.range (n + 1)).powerset, A S : ℕ) : ℤ) =
        ((∑ S ∈ (Finset.range n).powerset, A S : ℕ) : ℤ) + ∑ S ∈ (Finset.range n).powerset, (β S : ℤ) := by
      have := powerset_succ n A
      rw [Finset.sum_congr rfl (fun S hS => A_insert S n (mem_pow_range hS))] at this
      rw [this]; push_cast; rfl
    have h2 : 4 * (∑ S ∈ (Finset.range n).powerset, (β S : ℤ)) = 2 ^ n * (P n : ℤ) := by
      exact_mod_cast beta_sum n
    have h3 : (P n : ℤ) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) := by
      simp [P, Q]
    rw [h1, mul_add, ih, h2, h3, Finset.sum_range_succ]
    have h4 : ∑ j ∈ Finset.range n, ((j : ℤ) + 1) * (2 ^ (n + 1) - 2 ^ (n + 1)) = 0 := by simp
    rw [h4, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

lemma bij (n : ℕ) : ∑ k ∈ Finset.range (2 ^ n), alpha k = ∑ S ∈ (Finset.range n).powerset, A S := by
  refine Finset.sum_nbij' (fun k => bits k) (fun S => ∑ i ∈ S, 2 ^ i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_powerset]
    intro i hi
    simp only [bits, List.mem_toFinset] at hi
    have h1 := Nat.two_pow_le_of_mem_bitIndices hi
    rw [Finset.mem_range]
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 hk)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_range]
    exact Nat.geomSum_lt (le_refl 2) (fun k hk => Finset.mem_range.1 (hS hk))
  · intro k _
    exact Finset.sum_toFinset_bitIndices_two_pow k
  · intro S _
    exact Finset.toFinset_bitIndices_sum_two_pow S
  · intro k _
    rfl

end OMA.P_arxiv_2103_01040

open OMA.P_arxiv_2103_01040 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01040.main := by
  intro n hn
  have h := A_sum n
  rw [← bij n] at h
  have h' : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * (2 ^ n - 2 ^ (i + 1)) =
      4 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * (2 ^ (n - 2) - 2 ^ (i - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  rw [h'] at h
  linarith
