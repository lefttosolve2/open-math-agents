import OMAStatements.S_oeis_a270309
import Mathlib

namespace A270309Aux

open OMA.S_oeis_a270309

lemma sum_Icc_one (g : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_pair (F : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), F i = ∑ j ∈ Finset.range m, (F (2 * j) + F (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma row_half (n : ℕ) : rowSum n = 2 * ∑ i ∈ Finset.range n, t n (i + 1) ^ 2 := by
  have h0 : rowSum n = ∑ i ∈ Finset.range (n + n), T n (i + 1) := by
    unfold rowSum
    rw [sum_Icc_one, two_mul]
  have hs : ∑ i ∈ Finset.range (n + n), T n (i + 1) =
      ∑ i ∈ Finset.range n, T n (i + 1) + ∑ i ∈ Finset.range n, T n (n + i + 1) :=
    Finset.sum_range_add (fun i => T n (i + 1)) n n
  have h1 : ∑ i ∈ Finset.range n, T n (i + 1) = ∑ i ∈ Finset.range n, t n (i + 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold T
    rw [if_pos (by omega)]
  have hr : ∑ i ∈ Finset.range n, t n (n - 1 - i + 1) ^ 2 =
      ∑ i ∈ Finset.range n, t n (i + 1) ^ 2 :=
    Finset.sum_range_reflect (fun i => t n (i + 1) ^ 2) n
  have h2 : ∑ i ∈ Finset.range n, T n (n + i + 1) = ∑ i ∈ Finset.range n, t n (i + 1) ^ 2 := by
    rw [← hr]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold T
    rw [if_neg (by omega), show 2 * n + 1 - (n + i + 1) = n - 1 - i + 1 by omega]
  rw [h0, hs, h1, h2]
  ring

lemma sq_sum (m : ℕ) : 6 * ∑ j ∈ Finset.range m, (j + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma odd_sum (p : ℕ) :
    3 * (1 + ∑ j ∈ Finset.range p, ((2 * j + 3) ^ 2 + (2 * j + 2) ^ 2)) =
      (p + 1) * (2 * p + 1) * (4 * p + 3) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    ring

lemma even_half (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), t (2 * m) (i + 1) ^ 2 = 2 * ∑ j ∈ Finset.range m, (j + 1) ^ 2 := by
  have hp : ∑ i ∈ Finset.range (2 * m), t (2 * m) (i + 1) ^ 2 =
      ∑ j ∈ Finset.range m, (t (2 * m) (2 * j + 1) ^ 2 + t (2 * m) (2 * j + 1 + 1) ^ 2) :=
    sum_pair (fun i => t (2 * m) (i + 1) ^ 2) m
  have h1 : ∀ j ∈ Finset.range m,
      t (2 * m) (2 * j + 1) ^ 2 + t (2 * m) (2 * j + 1 + 1) ^ 2 =
        (m - 1 - j + 1) ^ 2 + (j + 1) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : t (2 * m) (2 * j + 1) = m - 1 - j + 1 := by
      unfold t
      rw [if_pos (by omega), if_neg (by omega)]
      omega
    have e2 : t (2 * m) (2 * j + 1 + 1) = j + 1 := by
      unfold t
      rw [if_pos (by omega), if_pos (by omega)]
      omega
    rw [e1, e2]
  have hr : ∑ j ∈ Finset.range m, (m - 1 - j + 1) ^ 2 = ∑ j ∈ Finset.range m, (j + 1) ^ 2 :=
    Finset.sum_range_reflect (fun j => (j + 1) ^ 2) m
  rw [hp, Finset.sum_congr rfl h1, Finset.sum_add_distrib, hr]
  ring

lemma odd_half (p : ℕ) :
    ∑ i ∈ Finset.range (2 * p + 1), t (2 * p + 1) (i + 1) ^ 2 =
      1 + ∑ j ∈ Finset.range p, ((2 * j + 3) ^ 2 + (2 * j + 2) ^ 2) := by
  have hp : ∑ i ∈ Finset.range (2 * p), t (2 * p + 1) (i + 1) ^ 2 =
      ∑ j ∈ Finset.range p,
        (t (2 * p + 1) (2 * j + 1) ^ 2 + t (2 * p + 1) (2 * j + 1 + 1) ^ 2) :=
    sum_pair (fun i => t (2 * p + 1) (i + 1) ^ 2) p
  have e0 : t (2 * p + 1) (2 * p + 1) = 1 := by
    unfold t
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  have h1 : ∀ j ∈ Finset.range p,
      t (2 * p + 1) (2 * j + 1) ^ 2 + t (2 * p + 1) (2 * j + 1 + 1) ^ 2 =
        (2 * (p - 1 - j) + 3) ^ 2 + (2 * j + 2) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : t (2 * p + 1) (2 * j + 1) = 2 * (p - 1 - j) + 3 := by
      unfold t
      rw [if_neg (by omega), if_neg (by omega)]
      omega
    have e2 : t (2 * p + 1) (2 * j + 1 + 1) = 2 * j + 2 := by
      unfold t
      rw [if_neg (by omega), if_pos (by omega)]
    rw [e1, e2]
  have hr : ∑ j ∈ Finset.range p, (2 * (p - 1 - j) + 3) ^ 2 =
      ∑ j ∈ Finset.range p, (2 * j + 3) ^ 2 :=
    Finset.sum_range_reflect (fun j => (2 * j + 3) ^ 2) p
  rw [Finset.sum_range_succ, hp, e0, Finset.sum_congr rfl h1, Finset.sum_add_distrib, hr,
    Finset.sum_add_distrib]
  ring

end A270309Aux

open OMA.S_oeis_a270309 A270309Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a270309.main := by
  refine ⟨?_, ?_⟩
  · intro m _
    unfold A002492
    rw [row_half, even_half, show 2 * m * (m + 1) * (2 * m + 1) = 2 * (m * (m + 1) * (2 * m + 1)) by ring]
    have h := sq_sum m
    omega
  · intro m hm
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    unfold A100157
    rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, show 4 * (p + 1) - 1 = 4 * p + 3 by omega,
      row_half, odd_half]
    have h := odd_sum p
    omega
