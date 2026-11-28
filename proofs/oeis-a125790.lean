import OMAStatements.S_oeis_a125790
import Mathlib

namespace OMA.S_oeis_a125790

open Finset Function fwdDiff

def u (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (T n k : ℤ)

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  cases n <;> simp [T]

lemma T_succ (n k : ℕ) : T (n + 1) (k + 1) = T (n + 1) k + T n (2 * (k + 1)) := by
  rw [T]

lemma L (n : ℕ) : ∀ f : ℕ → ℤ, (fwdDiff (1:ℕ))^[n] f = 0 → (fwdDiff (1:ℕ))^[n] (fun k => f (2 * k)) = 0 := by
  induction n with
  | zero => intro f hf; simp at hf ⊢; subst hf; rfl
  | succ n ih =>
    intro f hf
    rw [iterate_succ_apply] at hf ⊢
    have hg : (fwdDiff (1:ℕ))^[n] (fun k => fwdDiff (1:ℕ) f (k + 1)) = 0 := by
      funext y
      rw [fwdDiff_iter_comp_add, hf]; rfl
    have h1 := ih _ hf
    have h2 := ih _ hg
    have e : fwdDiff (1:ℕ) (fun k => f (2 * k)) =
        (fun k => fwdDiff (1:ℕ) f (2 * k)) + (fun k => fwdDiff (1:ℕ) f (2 * k + 1)) := by
      funext k
      simp only [fwdDiff, Pi.add_apply]
      have : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [this]; ring
    rw [e, fwdDiff_iter_add, h1]
    rw [h2]; rfl

lemma K (m : ℕ) : (fwdDiff (1:ℕ))^[m + 1] (fun k => (T m k : ℤ)) = 0 := by
  induction m with
  | zero =>
    funext y
    simp [fwdDiff, T]
  | succ m ih =>
    rw [iterate_succ_apply]
    have e : fwdDiff (1:ℕ) (fun k => (T (m + 1) k : ℤ)) = fun k => (fun j => (T m (j + 2) : ℤ)) (2 * k) := by
      funext k
      simp only [fwdDiff]
      rw [T_succ]
      have : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [this]; push_cast; ring
    rw [e]
    refine L (m + 1) (fun j => (T m (j + 2) : ℤ)) ?_
    funext y
    have h := fwdDiff_iter_comp_add (1:ℕ) (fun j => (T m j : ℤ)) 2 (m + 1) y
    rw [ih] at h
    simpa using h

lemma du (n k : ℕ) : fwdDiff (1:ℕ) (u (n + 1)) k = (T n (2 * k) : ℤ) := by
  cases k with
  | zero => simp [fwdDiff, u, T_zero]
  | succ k =>
    simp only [fwdDiff, u]
    rw [T_succ]; push_cast; ring

lemma U (n : ℕ) : (fwdDiff (1:ℕ))^[n + 2] (u (n + 1)) = 0 := by
  rw [iterate_succ_apply]
  have e : fwdDiff (1:ℕ) (u (n + 1)) = fun k => (fun j => (T n j : ℤ)) (2 * k) := by
    funext k; exact du n k
  rw [e]
  exact L _ _ (K n)


open PowerSeries in
lemma one_sub_X_pow (N : ℕ) : ((1 - X : PowerSeries ℤ)) ^ N =
    ∑ j ∈ range (N + 1), C ((-1 : ℤ) ^ j * (N.choose j : ℤ)) * X ^ j := by
  have h1 : (1 - X : PowerSeries ℤ) = (-X) + 1 := by rw [add_comm, sub_eq_add_neg]
  rw [h1, add_pow]
  refine sum_congr rfl fun j _ => ?_
  have h2 : (-X : PowerSeries ℤ) = C (-1 : ℤ) * X := by
    rw [map_neg, map_one]; ring
  rw [h2, mul_pow, ← map_pow, one_pow, map_mul, map_natCast, mul_comm (C ((-1:ℤ)^j))]
  ring

open PowerSeries in
lemma lhs_coeff (p m : ℕ) :
    coeff m (PowerSeries.mk (fun k => (T (p + 1) k : ℤ)) * (1 - X) ^ (p + 2)) =
      ∑ j ∈ range (p + 3), (-1 : ℤ) ^ j * ((p + 2).choose j : ℤ) *
        (if j ≤ m then (T (p + 1) (m - j) : ℤ) else 0) := by
  rw [one_sub_X_pow, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have : PowerSeries.mk (fun k => (T (p + 1) k : ℤ)) * (C ((-1 : ℤ) ^ j * ((p + 2).choose j : ℤ)) * X ^ j)
      = C ((-1 : ℤ) ^ j * ((p + 2).choose j : ℤ)) * (PowerSeries.mk (fun k => (T (p + 1) k : ℤ)) * X ^ j) := by ring
  rw [this, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma vanish (p m : ℕ) (hm : p + 1 ≤ m) :
    ∑ j ∈ range (p + 3), (-1 : ℤ) ^ j * ((p + 2).choose j : ℤ) *
        (if j ≤ m then (T (p + 1) (m - j) : ℤ) else 0) = 0 := by
  have h := congrFun (U p) (m - (p + 1))
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← sum_range_reflect] at h
  simp only [Pi.zero_apply] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < p + 3 := mem_range.mp hj
  have e1 : p + 2 + 1 - 1 - j = p + 2 - j := by omega
  rw [e1]
  have e2 : p + 2 - (p + 2 - j) = j := by omega
  rw [e2, Nat.choose_symm (by omega : j ≤ p + 2)]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, zsmul_eq_mul]
  by_cases hjm : j ≤ m
  · have : m - (p + 1) + (p + 2 - j) = (m - j) + 1 := by omega
    rw [this, if_pos hjm]; simp [u]
  · have : m - (p + 1) + (p + 2 - j) = 0 := by omega
    rw [this, if_neg hjm]; simp [u]

end OMA.S_oeis_a125790

open OMA.S_oeis_a125790 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a125790.main := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  open PowerSeries in
  ext m
  have hL : PowerSeries.coeff m (PowerSeries.mk (fun k => (T (p + 1) k : ℤ)) * (1 - PowerSeries.X) ^ (p + 1 + 1))
      = _ := lhs_coeff p m
  rw [hL, map_sum]
  have hin : ∀ i, (∑ j ∈ range (i + 1), ((p + 1 + 1).choose j : PowerSeries ℤ) *
        (T (p + 1) (i - j) : PowerSeries ℤ) * (-1) ^ j) =
      PowerSeries.C (∑ j ∈ range (i + 1), (((p + 2).choose j : ℤ) * (T (p + 1) (i - j) : ℤ) * (-1) ^ j)) := by
    intro i
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_natCast, map_natCast, map_pow, map_neg, map_one]
  have hR : ∀ i ∈ range (p + 1), PowerSeries.coeff m (PowerSeries.X ^ i * ∑ j ∈ range (i + 1),
      ((p + 1 + 1).choose j : PowerSeries ℤ) * (T (p + 1) (i - j) : PowerSeries ℤ) * (-1) ^ j) =
      if m = i then (∑ j ∈ range (i + 1), (((p + 2).choose j : ℤ) * (T (p + 1) (i - j) : ℤ) * (-1) ^ j)) else 0 := by
    intro i _
    rw [hin, PowerSeries.coeff_X_pow_mul']
    by_cases h1 : i ≤ m
    · rw [if_pos h1, PowerSeries.coeff_C]
      by_cases h2 : m = i
      · subst h2; simp
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  rw [sum_congr rfl hR]
  by_cases hm : p + 1 ≤ m
  · rw [vanish p m hm]
    symm
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (by omega)]
  · rw [sum_eq_single (s := range (p + 1)) m]
    · rw [if_pos rfl]
      have : range (p + 3) = range (p + 3) := rfl
      rw [← sum_filter_add_sum_filter_not (range (p + 3)) (fun j => j ≤ m)]
      have e1 : (range (p + 3)).filter (fun j => j ≤ m) = range (m + 1) := by
        ext j; simp only [mem_filter, mem_range]; omega
      rw [e1]
      have e2 : ∑ x ∈ (range (p + 3)).filter (fun j => ¬ j ≤ m), (-1 : ℤ) ^ x * ((p + 2).choose x : ℤ) *
          (if x ≤ m then (T (p + 1) (m - x) : ℤ) else 0) = 0 := by
        apply sum_eq_zero
        intro x hx
        rw [mem_filter] at hx
        rw [if_neg hx.2]; simp
      rw [e2, add_zero]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [if_pos (by omega)]
      ring
    · intro b hb hbm
      rw [if_neg (Ne.symm hbm)]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
