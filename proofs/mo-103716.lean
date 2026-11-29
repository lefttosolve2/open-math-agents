import OMAStatements.S_mo_103716
import Mathlib

open OMA.S_mo_103716
open Filter Topology

lemma hv15_S (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) * N m 2 ≤ 2 ^ m + m * 2 ^ (m / 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold N
  rw [← mul_assoc, mul_one_div_cancel hm0, one_mul]
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [Nat.totient_one, Nat.cast_one, one_mul, Nat.div_one, Nat.cast_ofNat]
  apply add_le_add le_rfl
  calc ∑ x ∈ m.divisors.erase 1, (Nat.totient x : ℝ) * (2 : ℝ) ^ (m / x)
      ≤ ∑ x ∈ m.divisors.erase 1, (Nat.totient x : ℝ) * (2 : ℝ) ^ (m / 2) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
        have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.div_le_div_left (by omega) (by norm_num)
    _ = (∑ x ∈ m.divisors.erase 1, (Nat.totient x : ℝ)) * 2 ^ (m / 2) := by
        rw [Finset.sum_mul]
    _ ≤ (m : ℝ) * 2 ^ (m / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc ∑ x ∈ m.divisors.erase 1, (Nat.totient x : ℝ)
            ≤ ∑ x ∈ m.divisors, (Nat.totient x : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
          _ = m := by exact_mod_cast Nat.sum_totient m

lemma hv15_Npos (m : ℕ) (hm : 1 ≤ m) : 0 < N m 2 := by
  unfold N
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  apply mul_pos (by positivity)
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun d _ => by positivity) h1)
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro h
  have h2 := h 2 le_rfl
  set r : ℕ → ℝ := fun n => (∏ p ∈ Finset.Icc 1 n, N p 2) /
        (((2:ℕ) : ℝ) ^ n / (n.factorial : ℝ) *
          ∏ p ∈ Finset.Icc 1 n, (1 - ((2:ℕ) : ℝ) ^ p) / (1 - ((2:ℕ) : ℝ))) with hr
  have hg : ∀ p : ℕ, (1 - ((2:ℕ) : ℝ) ^ p) / (1 - ((2:ℕ) : ℝ)) = 2 ^ p - 1 := by
    intro p; push_cast; field_simp; ring
  have hgpos : ∀ p : ℕ, 1 ≤ p → (0:ℝ) < 2 ^ p - 1 := by
    intro p hp
    have : (2:ℝ) ≤ 2 ^ p := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
    linarith
  have hPpos : ∀ n : ℕ, 0 < ∏ p ∈ Finset.Icc 1 n, (1 - ((2:ℕ) : ℝ) ^ p) / (1 - ((2:ℕ) : ℝ)) := by
    intro n
    apply Finset.prod_pos
    intro p hp
    rw [hg]; exact hgpos p (Finset.mem_Icc.mp hp).1
  have hLpos : ∀ n : ℕ, 0 < ∏ p ∈ Finset.Icc 1 n, N p 2 := by
    intro n
    apply Finset.prod_pos
    intro p hp
    exact hv15_Npos p (Finset.mem_Icc.mp hp).1
  have hrpos : ∀ n, 0 < r n := by
    intro n
    simp only [hr]
    have := hPpos n
    have := hLpos n
    positivity
  have hstep : ∀ n : ℕ, r (n + 1) = r n * (((n:ℝ) + 1) * N (n + 1) 2 / (2 * (2 ^ (n + 1) - 1))) := by
    intro n
    simp only [hr]
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), hg (n + 1),
      Nat.factorial_succ]
    have := hPpos n
    have := hLpos n
    have := hgpos (n + 1) (by omega)
    have : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    push_cast
    field_simp
    ring
  -- eventually the step factor is at most 3/4
  have hsq : (1:ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hsq
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 1 / √2 ^ m < 1 / 8 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  have hq : ∀ᶠ n : ℕ in atTop, ((n:ℝ) + 1) * N (n + 1) 2 / (2 * (2 ^ (n + 1) - 1)) ≤ 3 / 4 := by
    have hev' := (tendsto_add_atTop_nat 1).eventually hev
    filter_upwards [hev', eventually_ge_atTop 2] with n hn hn2
    have hm := hv15_S (n + 1) (by omega)
    push_cast at hm hn
    have hs2 : (2:ℝ) ^ ((n + 1) / 2) ≤ √2 ^ (n + 1) := by
      have e : (2:ℝ) ^ ((n + 1) / 2) = √2 ^ (2 * ((n + 1) / 2)) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [e]
      exact pow_le_pow_right₀ hsq.le (Nat.mul_div_le (n + 1) 2)
    have hsp : (0:ℝ) < √2 ^ (n + 1) := by positivity
    have e2 : (√2 ^ (n + 1)) ^ 2 = (2:ℝ) ^ (n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hb : ((n:ℝ) + 1) * √2 ^ (n + 1) ≤ 2 ^ (n + 1) / 8 := by
      rw [pow_one, div_lt_iff₀ hsp] at hn
      nlinarith
    have hb2 : ((n:ℝ) + 1) * 2 ^ ((n + 1) / 2) ≤ 2 ^ (n + 1) / 8 :=
      le_trans (mul_le_mul_of_nonneg_left hs2 (by positivity)) hb
    have h16 : (8:ℝ) ≤ 2 ^ (n + 1) := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr1 : Tendsto (fun n => r (n + 1)) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mpr h2
  have hr2 : Tendsto (fun n => 3 / 4 * r n) atTop (𝓝 (3 / 4 * 1)) := h2.const_mul _
  have hle : ∀ᶠ n in atTop, r (n + 1) ≤ 3 / 4 * r n := by
    filter_upwards [hq] with n hn
    rw [hstep n, mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hn (hrpos n).le
  have := le_of_tendsto_of_tendsto hr1 hr2 hle
  norm_num at this
