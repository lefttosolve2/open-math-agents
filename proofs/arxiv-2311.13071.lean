import OMAStatements.S_arxiv_2311_13071
import Mathlib

open OMA.S_arxiv_2311_13071

namespace OMA.P_arxiv_2311_13071

lemma h_zero (t x : ℝ) : h 0 t x = 1 := by simp [h]

lemma h_one (t x : ℝ) : h 1 t x = x := by simp [h, Finset.sum_range_succ]

lemma desc_x (m k : ℕ) :
    (m + 1).descFactorial (2 * k) * (m + 1 - 2 * k) = (m + 1) * m.descFactorial (2 * k) := by
  rw [mul_comm, ← Nat.descFactorial_succ, Nat.succ_descFactorial_succ]

lemma hasDerivAt_x (m : ℕ) (t y : ℝ) :
    HasDerivAt (fun z => h (m + 1) t z) (((m : ℝ) + 1) * h m t y) y := by
  unfold h
  have hd : ∀ k ∈ Finset.range (m + 1 + 1), HasDerivAt
      (fun z => ((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        z ^ (m + 1 - 2 * k))
      (((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        (((m + 1 - 2 * k : ℕ) : ℝ) * y ^ (m + 1 - 2 * k - 1))) y := by
    intro k _
    exact (hasDerivAt_pow (m + 1 - 2 * k) y).const_mul _
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ (n := m + 1), Finset.mul_sum]
  have hlast : (m + 1).descFactorial (2 * (m + 1)) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  rw [hlast]
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rcases Nat.lt_or_ge m (2 * k) with h2 | h2
  · have h0 : m.descFactorial (2 * k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h2
    have key := desc_x m k
    rw [h0, mul_zero] at key
    have key' : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) = 0 := by
      exact_mod_cast key
    rw [h0]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero]
    calc ((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
          (((m + 1 - 2 * k : ℕ) : ℝ) * y ^ (m + 1 - 2 * k - 1))
        = (((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ)) /
          (k.factorial : ℝ) * (-t / 2) ^ k * y ^ (m + 1 - 2 * k - 1) := by ring
      _ = 0 := by rw [key']; simp
  · have key : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) =
        ((m : ℝ) + 1) * (m.descFactorial (2 * k) : ℝ) := by
      exact_mod_cast desc_x m k
    have he : m + 1 - 2 * k - 1 = m - 2 * k := by omega
    rw [he]
    calc ((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
          (((m + 1 - 2 * k : ℕ) : ℝ) * y ^ (m - 2 * k))
        = (((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ)) /
          (k.factorial : ℝ) * (-t / 2) ^ k * y ^ (m - 2 * k) := by ring
      _ = _ := by rw [key]; ring

lemma desc_t (m j : ℕ) :
    (m + 2).descFactorial (2 * (j + 1)) = (m + 2) * (m + 1) * m.descFactorial (2 * j) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.succ_descFactorial_succ,
    Nat.succ_descFactorial_succ]
  ring

lemma hasDerivAt_t (m : ℕ) (s x : ℝ) :
    HasDerivAt (fun s => h (m + 2) s x)
      (-(((m : ℝ) + 2) * ((m : ℝ) + 1)) / 2 * h m s x) s := by
  unfold h
  have hd : ∀ k ∈ Finset.range (m + 2 + 1), HasDerivAt
      (fun s => ((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-s / 2) ^ k *
        x ^ (m + 2 - 2 * k))
      (((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
        ((k : ℝ) * (-s / 2) ^ (k - 1) * (-1 / 2)) * x ^ (m + 2 - 2 * k)) s := by
    intro k _
    have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg.div_const 2)
    exact ((h1.pow k).const_mul _).mul_const _
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ (n := m + 1), Finset.mul_sum]
  have hlast : (m + 2).descFactorial (2 * (m + 1 + 1)) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  rw [hlast]
  simp only [zero_div, zero_mul, add_zero, CharP.cast_eq_zero, mul_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [desc_t, Nat.factorial_succ, show j + 1 - 1 = j by omega,
    show m + 2 - 2 * (j + 1) = m - 2 * j by omega]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma genfun_aux (a b : ℝ) :
    HasSum (fun q : ℕ × ℕ => if 2 * q.2 ≤ q.1 then
      a ^ (q.1 - 2 * q.2) / ((q.1 - 2 * q.2).factorial : ℝ) * (b ^ q.2 / (q.2.factorial : ℝ))
      else 0) (Real.exp a * Real.exp b) := by
  have ha : HasSum (fun m : ℕ => a ^ m / (m.factorial : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp a
  have hb : HasSum (fun m : ℕ => b ^ m / (m.factorial : ℝ)) (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp b
  have hsa : Summable (fun m : ℕ => ‖a ^ m / (m.factorial : ℝ)‖) :=
    NormedSpace.norm_expSeries_div_summable a
  have hsb : Summable (fun m : ℕ => ‖b ^ m / (m.factorial : ℝ)‖) :=
    NormedSpace.norm_expSeries_div_summable b
  have hF : HasSum (fun p : ℕ × ℕ => a ^ p.1 / (p.1.factorial : ℝ) * (b ^ p.2 / (p.2.factorial : ℝ)))
      (Real.exp a * Real.exp b) := by
    have hs := summable_mul_of_summable_norm (R := ℝ)
      (f := fun m : ℕ => a ^ m / (m.factorial : ℝ)) (g := fun m : ℕ => b ^ m / (m.factorial : ℝ))
      hsa hsb
    exact HasSum.mul (f := fun m : ℕ => a ^ m / (m.factorial : ℝ))
      (g := fun m : ℕ => b ^ m / (m.factorial : ℝ)) ha hb hs
  have hφ : Function.Injective (fun p : ℕ × ℕ => (p.1 + 2 * p.2, p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    ext <;> omega
  rw [← hφ.hasSum_iff]
  · convert hF using 1
    funext p
    simp only [Function.comp]
    rw [if_pos (by omega), show p.1 + 2 * p.2 - 2 * p.2 = p.1 by omega]
  · intro q hq
    rw [if_neg]
    intro h2
    exact hq ⟨(q.1 - 2 * q.2, q.2), by ext <;> simp; omega⟩

lemma genfun (α t x : ℝ) : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
    (Real.exp (α * x - α ^ 2 * t / 2)) := by
  rw [show α * x - α ^ 2 * t / 2 = α * x + -(α ^ 2 * t / 2) by ring, Real.exp_add]
  refine (genfun_aux (α * x) (-(α ^ 2 * t / 2))).prod_fiberwise (fun n => ?_)
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range (n + 1))
    (f := fun k : ℕ => if 2 * k ≤ n then (α * x) ^ (n - 2 * k) / ((n - 2 * k).factorial : ℝ) *
      ((-(α ^ 2 * t / 2)) ^ k / (k.factorial : ℝ)) else 0)
    (by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)])
  have heq : (∑ k ∈ Finset.range (n + 1), (if 2 * k ≤ n then (α * x) ^ (n - 2 * k) /
      ((n - 2 * k).factorial : ℝ) * ((-(α ^ 2 * t / 2)) ^ k / (k.factorial : ℝ)) else 0)) =
      α ^ n / (n.factorial : ℝ) * h n t x := by
    unfold h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with h2
    · have hfac := Nat.factorial_mul_descFactorial h2
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      have hnk : ((n - 2 * k).factorial : ℝ) ≠ 0 := by positivity
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hd : (n.descFactorial (2 * k) : ℝ) =
          (n.factorial : ℝ) / ((n - 2 * k).factorial : ℝ) := by
        rw [eq_div_iff hnk, mul_comm]; exact_mod_cast hfac
      have hα : α ^ n = α ^ (n - 2 * k) * (α ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e1 : (-(α ^ 2 * t / 2)) ^ k = (α ^ 2) ^ k * (-t / 2) ^ k := by
        rw [← mul_pow]; ring
      rw [e1, mul_pow, hd, hα]
      field_simp
    · have h0 : n.descFactorial (2 * k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0]
      simp
  rw [← heq]
  exact hfin

end OMA.P_arxiv_2311_13071

open OMA.P_arxiv_2311_13071

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨?_, fun t x => ⟨h_zero t x, h_one t x⟩, ?_, ?_, ?_⟩
  · exact genfun
  · intro n t x
    rcases n with _ | _ | m
    · simp [h_zero]
    · simp [h_one]
    · have hx : (fun y => deriv (fun z => h (m + 2) t z) y) =
          fun y => ((m + 1 : ℕ) + 1 : ℝ) * h (m + 1) t y := by
        funext y; exact (hasDerivAt_x (m + 1) t y).deriv
      rw [hx, (hasDerivAt_t m t x).deriv, deriv_const_mul _ (hasDerivAt_x m t x).differentiableAt,
        (hasDerivAt_x m t x).deriv]
      push_cast
      ring
  · intro n t x hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [(hasDerivAt_x m t x).deriv]
    simp
  · intro n hn
    unfold h
    apply Finset.sum_eq_zero
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · simp [zero_pow hk.ne']
