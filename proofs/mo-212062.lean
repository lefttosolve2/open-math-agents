import OMAStatements.S_mo_212062
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt

open Filter Finset Asymptotics
open scoped BigOperators Nat

namespace MO212062

private def summand (n j : ℕ) : ℕ :=
  (j + 1).factorial * (n / (j + 1) ^ 2)

private def sequence (n : ℕ) : ℕ :=
  n + ∑ j ∈ range n.sqrt, summand n j

private theorem increasing : StrictMono sequence := by
  intro n m h
  have hs : n.sqrt ≤ m.sqrt :=
    Nat.le_sqrt'.2 ((Nat.sqrt_le' n).trans h.le)
  have hsum : (∑ j ∈ range n.sqrt, summand n j) ≤
      ∑ j ∈ range m.sqrt, summand m j := by
    calc
      _ ≤ ∑ j ∈ range n.sqrt, summand m j :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right h.le)
      _ ≤ _ := sum_le_sum_of_subset (range_mono hs)
  exact Nat.add_lt_add_of_lt_of_le h hsum

private theorem extended (n cutoff : ℕ) (hc : n.sqrt ≤ cutoff) :
    (∑ j ∈ range n.sqrt, summand n j) = ∑ j ∈ range cutoff, summand n j := by
  refine sum_subset (range_mono hc) ?_
  intro j _ hj
  have hj' : n.sqrt < j + 1 := by simpa using Nat.lt_succ_of_le (by simpa using hj)
  simp [summand, Nat.div_eq_of_lt (Nat.sqrt_lt'.1 hj')]

private theorem summand_shift (p n j : ℕ) (hp : 0 < p) :
    summand (n + p * p.factorial ^ 2) j ≡ summand n j [MOD p] := by
  by_cases hj : j + 1 ≤ p
  · obtain ⟨u, hu⟩ := pow_dvd_pow_of_dvd
      (Nat.dvd_factorial (Nat.succ_pos j) hj) 2
    have hdiv : (n + p * p.factorial ^ 2) / (j + 1) ^ 2 =
        n / (j + 1) ^ 2 + p * u := by
      rw [hu, show p * ((j + 1) ^ 2 * u) = p * u * (j + 1) ^ 2 by ac_rfl,
        Nat.add_mul_div_right _ _ (by positivity)]
    unfold summand
    rw [hdiv]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right p u)).mul_left _
  · have hfactor := Nat.dvd_factorial hp (show p ≤ j + 1 by omega)
    exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hfactor _)).trans
      (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hfactor _)).symm

private theorem periodic (p : ℕ) (hp : 0 < p) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, sequence (n + t) ≡ sequence n [MOD p] := by
  let t := p * p.factorial ^ 2
  refine ⟨t, Nat.mul_pos hp (pow_pos (Nat.factorial_pos p) 2), fun n => ?_⟩
  have hs : n.sqrt ≤ (n + t).sqrt :=
    Nat.le_sqrt'.2 ((Nat.sqrt_le' n).trans (Nat.le_add_right n t))
  have hsum (s : Finset ℕ) :
      (∑ j ∈ s, summand (n + t) j) ≡ (∑ j ∈ s, summand n j) [MOD p] := by
    induction s using Finset.induction_on with
    | empty => exact Nat.ModEq.rfl
    | insert j s hj ih =>
      simpa only [sum_insert hj] using (summand_shift p n j hp).add ih
  unfold sequence
  rw [extended n _ hs]
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right p _)).add (hsum _)

private theorem factorial_lower (n : ℕ) (hn : 0 < n.sqrt) :
    n.sqrt.factorial ≤ sequence n := by
  have hj : n.sqrt - 1 ∈ range n.sqrt := mem_range.2 (by omega)
  have he : n.sqrt - 1 + 1 = n.sqrt := by omega
  have hd : 1 ≤ n / n.sqrt ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).2
    (by simpa using Nat.sqrt_le' n)
  calc
    _ ≤ summand n (n.sqrt - 1) := by
      unfold summand
      rw [he]
      simpa using Nat.mul_le_mul_left n.sqrt.factorial hd
    _ ≤ ∑ j ∈ range n.sqrt, summand n j := single_le_sum (fun _ _ => Nat.zero_le _) hj
    _ ≤ _ := Nat.le_add_left _ _

private theorem factorial_upper (n : ℕ) :
    sequence n ≤ (n + n * n) * n.sqrt.factorial := by
  have hs : n.sqrt ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.sqrt_le' n)
  have hsum : (∑ j ∈ range n.sqrt, summand n j) ≤ n * n * n.sqrt.factorial := by
    calc
      _ ≤ ∑ _j ∈ range n.sqrt, n * n.sqrt.factorial := by
        refine sum_le_sum fun j hj => ?_
        unfold summand
        rw [Nat.mul_comm n n.sqrt.factorial]
        exact Nat.mul_le_mul (Nat.factorial_le (mem_range.1 hj)) (Nat.div_le_self n _)
      _ = n.sqrt * (n * n.sqrt.factorial) := by simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ hs
  unfold sequence
  rw [Nat.add_mul]
  have hn : n ≤ n * n.sqrt.factorial := by
    simpa using Nat.mul_le_mul_left n (Nat.factorial_pos n.sqrt)
  exact Nat.add_le_add hn hsum

private theorem above_polynomials (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ k < sequence n := by
  have hsmall : (fun m : ℕ => (m : ℝ) ^ (2 * k)) =o[atTop] (fun m => (2 : ℝ) ^ m) :=
    isLittleO_pow_const_const_pow_of_one_lt (2 * k) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hsmall.def (show (0 : ℝ) < 1 / 8 by norm_num))
  refine eventually_atTop.2 ⟨(M + 1) ^ 2, fun n hn => ?_⟩
  have hs := Nat.le_sqrt'.2 hn
  have hpos : 0 < n.sqrt := by omega
  have hfact : 2 ^ (n.sqrt - 1) ≤ n.sqrt.factorial := by
    simpa [show 1 + (n.sqrt - 1) = n.sqrt by omega] using
      (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n.sqrt - 1))
  have hbound := hM (n.sqrt + 1) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    ((↑(n.sqrt + 1) : ℝ) ^ (2 * k))), abs_of_nonneg (by positivity : 0 ≤
    (2 : ℝ) ^ (n.sqrt + 1))] at hbound
  have hexp : n.sqrt + 1 = (n.sqrt - 1) + 2 := by omega
  rw [show (2 : ℝ) ^ (n.sqrt + 1) = (2 : ℝ) ^ (n.sqrt - 1) * 2 ^ 2 by
    rw [hexp, pow_add]] at hbound
  have hlt : (n.sqrt + 1) ^ (2 * k) < 2 ^ (n.sqrt - 1) := by
    exact_mod_cast (show ((↑(n.sqrt + 1) : ℝ) ^ (2 * k)) < (2 : ℝ) ^ (n.sqrt - 1) by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n.sqrt - 1)])
  calc
    n ^ k ≤ ((n.sqrt + 1) ^ 2) ^ k := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n).le _
    _ = (n.sqrt + 1) ^ (2 * k) := (pow_mul _ _ _).symm
    _ < 2 ^ (n.sqrt - 1) := hlt
    _ ≤ sequence n := hfact.trans (factorial_lower n hpos)

private theorem below_exponentials (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (sequence n : ℝ) < (1 + ε) ^ n := by
  let q : ℝ := 1 + ε / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hq' : 0 < q := by linarith
  have hqr : q < 1 + ε := by dsimp [q]; linarith
  have hr : 0 < 1 + ε := by linarith
  have hs : (fun m : ℕ => (m : ℝ) ^ 1) =o[atTop] (fun m => q ^ m) :=
    isLittleO_pow_const_const_pow_of_one_lt 1 hq
  have ht : (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) =o[atTop]
      (fun n => (1 + ε) ^ n) :=
    isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 2
      (by simpa [Real.norm_eq_abs, abs_of_pos hq'] using hqr)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hs.def zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.def (show (0 : ℝ) < 1 / 4 by norm_num))
  refine eventually_atTop.2 ⟨max 1 (max (M ^ 2) N), fun n hn => ?_⟩
  have hm : M ≤ n.sqrt := Nat.le_sqrt'.2 (by omega)
  have hbase : (n.sqrt : ℝ) ≤ q ^ n.sqrt := by
    have hb := hM n.sqrt hm
    change ‖(n.sqrt : ℝ) ^ 1‖ ≤ 1 * ‖q ^ n.sqrt‖ at hb
    rw [pow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hq' _)] at hb
    exact hb
  have hfact : (n.sqrt.factorial : ℝ) ≤ q ^ n := by
    calc
      _ ≤ (n.sqrt : ℝ) ^ n.sqrt := by exact_mod_cast Nat.factorial_le_pow n.sqrt
      _ ≤ (q ^ n.sqrt) ^ n.sqrt := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      _ = q ^ (n.sqrt ^ 2) := by rw [pow_two, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hq.le (Nat.sqrt_le' n)
  have hpoly : (n : ℝ) + (n : ℝ) * n ≤ 2 * (n : ℝ) ^ 2 := by
    have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.2 hone)]
  have hbound := hN n (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (pow_pos hr _)] at hbound
  calc
    (sequence n : ℝ) ≤ ((n : ℝ) + (n : ℝ) * n) * n.sqrt.factorial := by
      exact_mod_cast factorial_upper n
    _ ≤ (2 * (n : ℝ) ^ 2) * q ^ n :=
      mul_le_mul hpoly hfact (Nat.cast_nonneg _) (by positivity)
    _ < (1 + ε) ^ n := by linarith [pow_pos hr n]

end MO212062

theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  exact ⟨MO212062.sequence, MO212062.increasing, MO212062.above_polynomials,
    MO212062.below_exponentials, 0, fun p _ hp => MO212062.periodic p hp.pos⟩
