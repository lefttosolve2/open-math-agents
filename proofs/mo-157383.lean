import OMAStatements.S_mo_157383
import Mathlib

namespace OMA.Proof_mo_157383

open scoped BigOperators
open OMA.S_mo_157383

lemma falling_succ (x : ℂ) (n : ℕ) :
    falling x (n + 1) = falling x n * (x - (n : ℂ)) := by
  simp [falling, Finset.prod_range_succ]

lemma falling_ne_zero (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (n : ℕ) :
    falling x n ≠ 0 := by
  unfold falling
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact sub_ne_zero.mpr (hx j)

lemma choose_div_factorial (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℂ) / (m.factorial : ℂ) =
      1 / ((k.factorial : ℂ) * ((m - k).factorial : ℂ)) := by
  have hnat : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  rw [div_eq_div_iff hm (mul_ne_zero hk0 hmk0)]
  linear_combination hnat

lemma neg_one_pow_mul_neg_one_pow (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
  have h1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma newton_coeff_sum (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (k n : ℕ) (hk : k ≤ n) :
    ∑ m ∈ Finset.Icc k n,
      falling x m / (m.factorial : ℂ) * (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) =
    falling x (n + 1) / ((x - (k : ℂ)) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
      (-1 : ℂ) ^ (n - k) := by
  induction n, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, falling_succ]
    have hxk : x - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (hx k)
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  | succ n hkn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : k ≤ n + 1), ih]
    have hxk : x - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (hx k)
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hsub : n + 1 - k = n - k + 1 := by omega
    have hfac : (((n + 1 - k).factorial : ℕ) : ℂ) = ((n - k + 1 : ℕ) : ℂ) * ((n - k).factorial : ℂ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hchoose : falling x (n + 1) / ((n + 1).factorial : ℂ) * ((n + 1).choose k : ℂ) =
        falling x (n + 1) / ((k.factorial : ℂ) * ((n + 1 - k).factorial : ℂ)) := by
      have hc := choose_div_factorial (n + 1) k (by omega)
      calc
        falling x (n + 1) / ((n + 1).factorial : ℂ) * ((n + 1).choose k : ℂ)
            = falling x (n + 1) * (((n + 1).choose k : ℂ) / ((n + 1).factorial : ℂ)) := by ring
        _ = falling x (n + 1) * (1 / ((k.factorial : ℂ) * ((n + 1 - k).factorial : ℂ))) := by rw [hc]
        _ = falling x (n + 1) / ((k.factorial : ℂ) * ((n + 1 - k).factorial : ℂ)) := by ring
    rw [hchoose, falling_succ x (n + 1), hfac, hsub, pow_succ]
    have hnk1 : ((n - k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hkn
    field_simp
    push_cast
    rw [hcast]
    ring

lemma rationalSum_eq_sum_bary (x : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    rationalSum x f n =
      (-1 : ℂ) ^ n * falling x (n + 1) *
        ∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k := by
  unfold rationalSum baryWeight
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc := choose_div_factorial n k hkn
  have hpow := neg_one_pow_mul_neg_one_pow n k hkn
  rw [falling_succ]
  have h1 :
      falling x n / (n.factorial : ℂ) * ((x - (n : ℂ)) / (x - (k : ℂ)) * (n.choose k : ℂ) * (-1 : ℂ) ^ (n - k) * f k) =
      falling x n * (x - (n : ℂ)) * ((n.choose k : ℂ) / (n.factorial : ℂ)) * (1 / (x - (k : ℂ))) * (-1 : ℂ) ^ (n - k) * f k := by
    ring
  rw [h1, hc, ← hpow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma newton_eq_rationalSum (f : ℕ → ℂ) (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (n : ℕ) :
    newton x f n = rationalSum x f n := by
  unfold newton
  have hswap :
      ∑ m ∈ Finset.range (n + 1),
        falling x m / (m.factorial : ℂ) *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * f k =
      ∑ k ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.Icc k n,
          falling x m / (m.factorial : ℂ) * (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k)) * f k := by
    have h1 :
        ∑ m ∈ Finset.range (n + 1),
          falling x m / (m.factorial : ℂ) *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * f k =
        ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            if k ≤ m then falling x m / (m.factorial : ℂ) * (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * f k else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range (n + 1)).filter (fun k => k ≤ m) = Finset.range (m + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hfilt : (Finset.range (n + 1)).filter (fun m => k ≤ m) = Finset.Icc k n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt]
  rw [hswap, rationalSum_eq_sum_bary, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [newton_coeff_sum x hx k n hkn]
  unfold baryWeight
  rw [← neg_one_pow_mul_neg_one_pow n k hkn]
  ring

lemma newton_const_one (x : ℂ) (n : ℕ) :
    newton x (fun _ => 1) n = 1 := by
  unfold newton
  rw [Finset.sum_eq_single 0]
  · simp [falling]
  · intro m _ hm0
    have hinner : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * 1 = 0 := by
      have hbin := add_pow (1 : ℂ) (-1 : ℂ) m
      simp only [add_neg_cancel, zero_pow hm0, one_pow, one_mul] at hbin
      have heq : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * 1 =
          ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ (m - k) * (m.choose k : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [heq, ← hbin]
    rw [hinner, mul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos n))

lemma rationalSum_eq_barycentric (f : ℕ → ℂ) (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (n : ℕ) :
    rationalSum x f n = barycentric x f n := by
  unfold barycentric
  have h1 : rationalSum x (fun _ => 1) n = 1 := by
    rw [← newton_eq_rationalSum (fun _ => 1) x hx n, newton_const_one]
  have hden : (-1 : ℂ) ^ n * falling x (n + 1) * ∑ k ∈ Finset.range (n + 1), baryWeight x n k = 1 := by
    have := rationalSum_eq_sum_bary x (fun _ => 1) n
    simp only [mul_one] at this
    rw [← this, h1]
  have hnum := rationalSum_eq_sum_bary x f n
  have hC : (-1 : ℂ) ^ n * falling x (n + 1) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero n (by norm_num)
    · exact falling_ne_zero x hx (n + 1)
  have hsum_ne : ∑ k ∈ Finset.range (n + 1), baryWeight x n k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden
    exact zero_ne_one hden
  rw [eq_div_iff hsum_ne]
  have hmul : ((-1 : ℂ) ^ n * falling x (n + 1)) * (rationalSum x f n * ∑ k ∈ Finset.range (n + 1), baryWeight x n k) =
      ((-1 : ℂ) ^ n * falling x (n + 1)) * (∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k) := by
    calc
      ((-1 : ℂ) ^ n * falling x (n + 1)) * (rationalSum x f n * ∑ k ∈ Finset.range (n + 1), baryWeight x n k)
          = rationalSum x f n * (((-1 : ℂ) ^ n * falling x (n + 1)) * ∑ k ∈ Finset.range (n + 1), baryWeight x n k) := by ring
      _ = rationalSum x f n * 1 := by rw [hden]
      _ = rationalSum x f n := mul_one _
      _ = ((-1 : ℂ) ^ n * falling x (n + 1)) * ∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k := hnum
  exact mul_left_cancel₀ hC hmul

end OMA.Proof_mo_157383

theorem OMA.solution : type_of% @OMA.S_mo_157383.main := by
  intro f x hx n
  exact ⟨OMA.Proof_mo_157383.newton_eq_rationalSum f x hx n,
    OMA.Proof_mo_157383.rationalSum_eq_barycentric f x hx n⟩
