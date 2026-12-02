import OMAStatements.S_mo_181449
import Mathlib

namespace D8PolynomialBound
open scoped BigOperators

lemma sign_product (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℂ)^n * (-1 : ℂ)^(n-k)=(-1 : ℂ)^k := by
  have hn : (-1 : ℂ)^n=(-1 : ℂ)^(n-k)*(-1 : ℂ)^k := by
    rw [← pow_add,Nat.sub_add_cancel hk]
  have hh : (-1 : ℂ)^(n-k)*(-1 : ℂ)^(n-k)=1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℂ)^n * (-1 : ℂ)^(n-k) =
        ((-1 : ℂ)^(n-k)*(-1 : ℂ)^k)*(-1 : ℂ)^(n-k) := congrArg (fun z => z*(-1 : ℂ)^(n-k)) hn
    _ = (-1 : ℂ)^k*((-1 : ℂ)^(n-k)*(-1 : ℂ)^(n-k)) := by ring
    _ = (-1 : ℂ)^k := by rw [hh,mul_one]

lemma eval_formula (d : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ d) :
    f.eval (-1)=∑ k ∈ Finset.range (d+1),
      ((d+1).choose (k+1) : ℂ)*(-1)^k*f.eval (k : ℂ) := by
  have hz : ((fwdDiff (1 : ℂ))^[d+1] f.eval) (-1)=0 := by
    exact congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f)
      (n := d+1) (by omega)) (-1)
  have hraw := (fwdDiff_iter_eq_sum_shift (1 : ℂ) f.eval (d+1) (-1)).symm.trans hz
  have hzero : (∑ k ∈ Finset.range (d+2),
      (-1 : ℂ)^(d+1-k)*((d+1).choose k : ℂ)*f.eval ((-1 : ℂ)+k))=0 := by
    simpa [zsmul_eq_mul,nsmul_eq_mul] using hraw
  have hm := congrArg (fun z : ℂ => (-1 : ℂ)^(d+1)*z) hzero
  rw [mul_zero,Finset.mul_sum] at hm
  have hsum : (∑ k ∈ Finset.range (d+2),
      (-1 : ℂ)^k*((d+1).choose k : ℂ)*f.eval ((-1 : ℂ)+k))=0 := by
    calc
      _ = ∑ k ∈ Finset.range (d+2), (-1 : ℂ)^(d+1)*
          ((-1 : ℂ)^(d+1-k)*((d+1).choose k : ℂ)*f.eval ((-1 : ℂ)+k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hs := sign_product (d+1) k (by have := Finset.mem_range.mp hk; omega)
        calc
          _ = ((-1 : ℂ)^(d+1)*(-1 : ℂ)^(d+1-k))*
              ((d+1).choose k : ℂ)*f.eval ((-1 : ℂ)+k) := by rw [hs]
          _ = _ := by ring
      _ = 0 := hm
  rw [Finset.sum_range_succ'] at hsum
  have ht : (∑ k ∈ Finset.range (d+1),
      (-1 : ℂ)^(k+1)*((d+1).choose (k+1) : ℂ)*f.eval ((-1 : ℂ)+(k+1 : ℕ))) =
      -(∑ k ∈ Finset.range (d+1), ((d+1).choose (k+1) : ℂ)*(-1)^k*f.eval (k : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hx : (-1 : ℂ)+(k+1 : ℕ)=(k : ℂ) := by push_cast; ring
    rw [hx,pow_succ]
    ring
  rw [ht] at hsum
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.cast_zero,add_zero] at hsum
  linear_combination hsum

lemma binomial_sum (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), ((d+1).choose (k+1) : ℝ))=2^(d+1)-1 := by
  have hn : (∑ k ∈ Finset.range (d+1), (d+1).choose (k+1))+1=2^(d+1) := by
    have h := Nat.sum_range_choose (d+1)
    rw [Finset.sum_range_succ'] at h
    simpa using h
  have hr : (∑ k ∈ Finset.range (d+1), ((d+1).choose (k+1) : ℝ))+1=2^(d+1) := by
    exact_mod_cast hn
  linarith

lemma full : ∀ (d : ℕ) (f : Polynomial ℂ), f.natDegree ≤ d →
    f.eval (-1)=∑ k ∈ Finset.range (d+1),
      ((d+1).choose (k+1) : ℂ)*(-1)^k*f.eval (k : ℂ) ∧
    ∀ M : ℝ, (∀ k ≤ d, ‖f.eval (k : ℂ)‖ ≤ M) →
      ‖f.eval (-1)‖ ≤ (2^(d+1)-1)*M := by
  intro d f hf
  refine ⟨eval_formula d f hf,?_⟩
  intro M hM
  rw [eval_formula d f hf]
  calc
    _ ≤ ∑ k ∈ Finset.range (d+1),
        ‖((d+1).choose (k+1) : ℂ)*(-1)^k*f.eval (k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d+1), ((d+1).choose (k+1) : ℝ)*M := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ d := by have := Finset.mem_range.mp hk; omega
      simpa [norm_mul,norm_pow] using
        mul_le_mul_of_nonneg_left (hM k hkn) (by positivity : 0 ≤ ((d+1).choose (k+1) : ℝ))
    _ = (2^(d+1)-1)*M := by rw [← Finset.sum_mul,binomial_sum]
end D8PolynomialBound

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := D8PolynomialBound.full
