import OMAStatements.S_arxiv_2311_13071
import Mathlib

namespace P14J6H

open OMA.S_arxiv_2311_13071

theorem hx (n : ℕ) (t x : ℝ) : HasDerivAt (fun y => h n t y)
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * x ^ (n - 2 * k - 1))) x := by
  unfold h
  exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_pow (n - 2 * k) x).const_mul _)

theorem hxx (n : ℕ) (t x : ℝ) : HasDerivAt
    (fun y => ∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
      (-t / 2) ^ k * (((n - 2 * k : ℕ) : ℝ) * y ^ (n - 2 * k - 1)))
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * (((n - 2 * k - 1 : ℕ) : ℝ) * x ^ (n - 2 * k - 1 - 1)))) x := by
  exact HasDerivAt.fun_sum (fun k _ => ((hasDerivAt_pow (n - 2 * k - 1) x).const_mul _).const_mul _)

theorem ht (n : ℕ) (t x : ℝ) : HasDerivAt (fun s => h n s x)
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
      ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (n - 2 * k)) t := by
  unfold h
  apply HasDerivAt.fun_sum
  intro k _
  have hl : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := (hasDerivAt_id' t).neg.div_const 2
  have hp := (hasDerivAt_pow k (-t / 2)).comp t hl
  exact (hp.const_mul _).mul_const _

theorem coef (n k : ℕ) :
    (n.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ) * ((k : ℝ) + 1) =
      (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * ((n - 2 * k : ℕ) : ℝ) *
        ((n - 2 * k - 1 : ℕ) : ℝ) := by
  have h1 : n.descFactorial (2 * (k + 1)) = (n - 2 * k - 1) * ((n - 2 * k) * n.descFactorial (2 * k)) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
      show n - (2 * k + 1) = n - 2 * k - 1 by omega]
  rw [h1, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  try ring

theorem part3 (n : ℕ) (t x : ℝ) :
    deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0 := by
  rw [(ht n t x).deriv]
  have hfun : (fun y => deriv (fun z => h n t z) y) = fun y =>
      ∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
        (-t / 2) ^ k * (((n - 2 * k : ℕ) : ℝ) * y ^ (n - 2 * k - 1)) :=
    funext fun y => (hx n t y).deriv
  rw [hfun, (hxx n t x).deriv, Finset.sum_range_succ', Finset.sum_range_succ]
  have hB : n - 2 * n = 0 := by omega
  simp only [hB, zero_mul, mul_zero, CharP.cast_eq_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k hk
  have hc := coef n k
  rw [show n - 2 * (k + 1) = n - 2 * k - 1 - 1 by omega, show k + 1 - 1 = k by omega]
  push_cast
  linear_combination (-1 / 2 * (-t / 2) ^ k * x ^ (n - 2 * k - 1 - 1)) * hc

theorem part4 (n : ℕ) (t x : ℝ) (hn : 1 ≤ n) :
    deriv (fun y => h n t y) x = n * h (n - 1) t x := by
  rw [(hx n t x).deriv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have hlast : ((m + 1).descFactorial (2 * (m + 1)) : ℝ) = 0 := by
    exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  rw [hlast]
  simp only [zero_div, zero_mul, add_zero]
  simp only [h, show m + 1 - 1 = m by omega, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases h2k : 2 * k ≤ m
  · have e1 : m + 1 - 2 * k - 1 = m - 2 * k := by omega
    have e2 : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.descFactorial (2 * k) : ℝ) := by
      have : (m + 1).descFactorial (2 * k) * (m + 1 - 2 * k) = (m + 1) * m.descFactorial (2 * k) := by
        rw [mul_comm, ← Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
      exact_mod_cast this
    rw [e1]
    calc _ = ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) / (k.factorial : ℝ) *
          (-t / 2) ^ k * x ^ (m - 2 * k) := by ring
      _ = _ := by rw [e2]; ring
  · have hz : (m.descFactorial (2 * k) : ℝ) = 0 := by
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
    have hz2 : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) = 0 := by
      have : (m + 1).descFactorial (2 * k) * (m + 1 - 2 * k) = 0 := by
        rcases Nat.lt_or_ge (m + 1) (2 * k) with h' | h'
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 h', zero_mul]
        · rw [show m + 1 - 2 * k = 0 by omega, mul_zero]
      exact_mod_cast this
    rw [hz]
    calc _ = ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) / (k.factorial : ℝ) *
          (-t / 2) ^ k * x ^ (m + 1 - 2 * k - 1) := by ring
      _ = _ := by rw [hz2]; simp

theorem expHasSum (z : ℝ) : HasSum (fun m : ℕ => z ^ m / (m.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem expNormSummable (z : ℝ) : Summable (fun m : ℕ => ‖z ^ m / (m.factorial : ℝ)‖) :=
  (Real.summable_pow_div_factorial |z|).congr (fun m => by
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast])

noncomputable def G (α t x : ℝ) (q : ℕ × ℕ) : ℝ :=
  if 2 * q.2 ≤ q.1 then
    (α * x) ^ (q.1 - 2 * q.2) / ((q.1 - 2 * q.2).factorial : ℝ) *
      ((-(α ^ 2 * t / 2)) ^ q.2 / (q.2.factorial : ℝ)) else 0

def phiM (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 2 * p.2, p.2)

theorem phiM_inj : Function.Injective phiM := by
  intro p q hpq
  simp only [phiM, Prod.mk.injEq] at hpq
  ext <;> omega

theorem GphiM (α t x : ℝ) : G α t x ∘ phiM = fun p : ℕ × ℕ => (α * x) ^ p.1 / (p.1.factorial : ℝ) *
    ((-(α ^ 2 * t / 2)) ^ p.2 / (p.2.factorial : ℝ)) := by
  funext p
  have h1 : 2 * p.2 ≤ p.1 + 2 * p.2 := by omega
  have h2 : p.1 + 2 * p.2 - 2 * p.2 = p.1 := by omega
  simp only [G, phiM, Function.comp_apply, h1, h2, if_true]

theorem G_zero (α t x : ℝ) (q : ℕ × ℕ) (hq : q ∉ Set.range phiM) : G α t x q = 0 := by
  simp only [G]
  rw [if_neg]
  intro hle
  apply hq
  refine ⟨(q.1 - 2 * q.2, q.2), ?_⟩
  simp only [phiM]
  ext
  · simp only
    omega
  · rfl

theorem hasSum_G (α t x : ℝ) :
    HasSum (G α t x) (Real.exp (α * x) * Real.exp (-(α ^ 2 * t / 2))) := by
  have hprod := (expHasSum (α * x)).mul (expHasSum (-(α ^ 2 * t / 2)))
    (summable_mul_of_summable_norm (expNormSummable _) (expNormSummable _))
  rw [← phiM_inj.hasSum_iff (G_zero α t x), GphiM]
  exact hprod

theorem term_eq (α t x : ℝ) (k m : ℕ) :
    α ^ (2 * k + m) / ((2 * k + m).factorial : ℝ) *
      (((2 * k + m).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k * x ^ m) =
    (α * x) ^ m / (m.factorial : ℝ) * ((-(α ^ 2 * t / 2)) ^ k / (k.factorial : ℝ)) := by
  have hfact := Nat.factorial_mul_descFactorial (show 2 * k ≤ 2 * k + m by omega)
  rw [show 2 * k + m - 2 * k = m by omega] at hfact
  have hD : ((2 * k + m).descFactorial (2 * k) : ℝ) ≠ 0 := by
    have : (2 * k + m).descFactorial (2 * k) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have hcast : ((2 * k + m).factorial : ℝ) =
      (m.factorial : ℝ) * ((2 * k + m).descFactorial (2 * k) : ℝ) := by
    exact_mod_cast hfact.symm
  rw [hcast]
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have e1 : α ^ (2 * k + m) = (α ^ 2) ^ k * α ^ m := by rw [pow_add, pow_mul]
  have e2 : (-(α ^ 2 * t / 2)) ^ k = (α ^ 2) ^ k * (-t / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have e3 : (α * x) ^ m = α ^ m * x ^ m := mul_pow _ _ _
  rw [e1, e2, e3]
  generalize (α ^ 2) ^ k = P
  generalize α ^ m = Q
  generalize (-t / 2) ^ k = R
  generalize x ^ m = X
  generalize ((2 * k + m).descFactorial (2 * k) : ℝ) = D at hD ⊢
  generalize (m.factorial : ℝ) = F1 at hm ⊢
  generalize (k.factorial : ℝ) = F2 at hk ⊢
  field_simp
  try ring

theorem fib_eq (α t x : ℝ) (n : ℕ) :
    α ^ n / (n.factorial : ℝ) * h n t x = ∑ k ∈ Finset.range (n + 1), G α t x (n, k) := by
  simp only [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [G]
  split_ifs with h2k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2k
    rw [show 2 * k + m - 2 * k = m by omega]
    exact term_eq α t x k m
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
    simp

theorem hfib (α t x : ℝ) (n : ℕ) :
    HasSum (fun k => G α t x (n, k)) (α ^ n / (n.factorial : ℝ) * h n t x) := by
  rw [fib_eq]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [G]
  rw [if_neg (by omega)]

theorem part1 (α t x : ℝ) : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
    (Real.exp (α * x - α ^ 2 * t / 2)) := by
  have := (hasSum_G α t x).prod_fiberwise (hfib α t x)
  rw [← Real.exp_add] at this
  convert this using 2
  ring

end P14J6H

open P14J6H in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨part1, ?_, part3, part4, ?_⟩
  · intro t x
    constructor
    · simp [OMA.S_arxiv_2311_13071.h]
    · simp [OMA.S_arxiv_2311_13071.h, Finset.sum_range_succ]
  · intro n hn
    unfold OMA.S_arxiv_2311_13071.h
    apply Finset.sum_eq_zero
    intro k _
    rcases k with _ | k
    · simp [zero_pow (show n ≠ 0 by omega)]
    · simp
