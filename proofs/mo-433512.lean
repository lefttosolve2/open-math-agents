import OMAStatements.S_mo_433512
import Mathlib

open Filter

lemma omaL1 (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun s : ℝ => a ^ s / b ^ s) atTop (nhds 0) := by
  have hb : 0 < b := ha.trans hab
  have h := tendsto_rpow_atTop_of_base_lt_one (a / b) (by have := div_pos ha hb; linarith)
    ((div_lt_one hb).2 hab)
  exact h.congr (fun s => Real.div_rpow ha.le hb.le s)

lemma omaL2 (q i : ℕ) (hq : 2 ≤ q) (hqi : q ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2) atTop
      (nhds (if q = i then 1 else 0)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqi' : (q : ℝ) ≤ i := by exact_mod_cast hqi
  have hq0 : (0 : ℝ) < q := by linarith
  have hi1 : (1 : ℝ) < i := by linarith
  have T1 := omaL1 1 i one_pos hi1
  simp only [Real.one_rpow] at T1
  have T2 : Tendsto (fun s : ℝ => (q : ℝ) ^ (s / 2) / (i : ℝ) ^ s) atTop (nhds 0) := by
    have hs : Real.sqrt q < i := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
    refine (omaL1 (Real.sqrt q) i (Real.sqrt_pos.2 hq0) hs).congr (fun s => ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
    ring_nf
  have T3 : Tendsto (fun s : ℝ => (q : ℝ) ^ s / (i : ℝ) ^ s) atTop
      (nhds (if q = i then 1 else 0)) := by
    by_cases h : q = i
    · rw [if_pos h]
      have e : ∀ s : ℝ, (q : ℝ) ^ s / (i : ℝ) ^ s = 1 := fun s => by
        rw [← h]; exact div_self (Real.rpow_pos_of_pos hq0 s).ne'
      simp only [e]
      exact tendsto_const_nhds
    · rw [if_neg h]
      exact omaL1 q i hq0 (by exact_mod_cast lt_of_le_of_ne hqi h)
  have h := (T1.sub (T2.const_mul 2)).add T3
  simp only [mul_zero, sub_zero, zero_add] at h
  refine h.congr (fun s => ?_)
  have h2 : (q : ℝ) ^ s = (q : ℝ) ^ (s / 2) * (q : ℝ) ^ (s / 2) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [h2]; ring

lemma omaZ1 : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (nhds 1) := by
  have hab : ∀ k : ℕ, Tendsto (fun s : ℝ => 1 / ((k + 1 : ℕ) : ℝ) ^ s) atTop
      (nhds (if k = 0 then (1 : ℝ) else 0)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        have : 1 < k + 1 := by omega
        exact_mod_cast this
      have h := omaL1 1 _ one_pos hk'
      simp only [Real.one_rpow] at h
      rw [if_neg hk.ne']
      exact h
  have hb : ∀ᶠ s : ℝ in atTop, ∀ k : ℕ,
      ‖1 / ((k + 1 : ℕ) : ℝ) ^ s‖ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    refine Filter.eventually_atTop.2 ⟨2, fun s hs k => ?_⟩
    have hx : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) k
      push_cast; linarith
    have h := Real.rpow_le_rpow_of_exponent_le hx hs
    rw [Real.rpow_two] at h
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) h
  have hs : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have hT := tendsto_tsum_of_dominated_convergence hs hab hb
  have e0 : (∑' k : ℕ, if k = 0 then (1 : ℝ) else 0) = 1 := tsum_ite_eq 0 1
  rw [e0] at hT
  have hz : ∀ s : ℝ, 1 < s →
      (riemannZeta (s : ℂ)).re = ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ s := by
    intro s hs1
    have e : (∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ (s : ℂ)) =
        ((∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr (fun k => ?_)
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast <;> rfl
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs1), e, Complex.ofReal_re]
  exact hT.congr' ((Filter.eventually_gt_atTop 1).mono fun s hs1 => (hz s hs1).symm)

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n hn
  have hterm : ∀ i ∈ Finset.Icc 2 n, Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s *
      ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i)) atTop
      (nhds (if i.Prime then 1 else 0)) := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.1 hi).1
    have hi1 : (1 : ℝ) < i := by exact_mod_cast hi2
    have hP : Tendsto (fun s : ℝ => (Nat.primeCounting (n / i) : ℝ) * (1 / (i : ℝ) ^ s))
        atTop (nhds ((Nat.primeCounting (n / i) : ℝ) * 0)) := by
      have T1 := omaL1 1 i one_pos hi1
      simp only [Real.one_rpow] at T1
      exact T1.const_mul _
    have hE : Tendsto (fun s : ℝ => ∑ q ∈ i.primeFactors,
        1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2) atTop
        (nhds (∑ q ∈ i.primeFactors, if q = i then (1 : ℝ) else 0)) :=
      tendsto_finset_sum _ (fun q hq => omaL2 q i (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)))
    have hS : ∑ q ∈ i.primeFactors, (if q = i then (1 : ℝ) else 0) =
        if i.Prime then 1 else 0 := by
      by_cases hp : i.Prime
      · simp [hp.primeFactors, hp]
      · rw [if_neg hp]
        refine Finset.sum_eq_zero (fun q hq => if_neg (fun h => hp ?_))
        rw [← h]
        exact Nat.prime_of_mem_primeFactors hq
    rw [hS] at hE
    have := hP.add hE
    rw [mul_zero, zero_add] at this
    refine this.congr (fun s => ?_)
    simp only [OMA.S_mo_433512.e, mul_add, Finset.mul_sum]
    ring
  have hπ : ∑ i ∈ Finset.Icc 2 n, (if i.Prime then (1 : ℝ) else 0) =
      (Nat.primeCounting n : ℝ) := by
    rw [Finset.sum_boole]
    have hc : Nat.primeCounting n = ((Finset.Icc 2 n).filter Nat.Prime).card := by
      show Nat.count Nat.Prime (n + 1) = _
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2.two_le, by omega⟩, h2⟩
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact ⟨by omega, h2⟩
    exact congrArg (Nat.cast : ℕ → ℝ) hc.symm
  have hsum : Tendsto (fun s : ℝ => ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ) ^ s *
      ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i)) atTop
      (nhds (Nat.primeCounting n : ℝ)) := by
    rw [← hπ]
    exact tendsto_finset_sum _ hterm
  have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1)).div
    ((omaZ1.const_mul 2).sub_const 1) (by norm_num)).mul hsum
  have e : (1 : ℝ) / (2 * 1 - 1) * (Nat.primeCounting n : ℝ) = Nat.primeCounting n := by
    norm_num
  first
    | (rw [e] at h2; exact h2)
    | (convert h2 using 2; norm_num)
