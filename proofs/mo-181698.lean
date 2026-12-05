import OMAStatements.S_mo_181698

namespace OMA.P_mo_181698

open OMA.S_mo_181698
open scoped BigOperators

private lemma tendsto_sq_div_two_atTop :
    Filter.Tendsto (fun t : ℝ => t ^ 2 / 2) Filter.atTop Filter.atTop :=
  (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)

private lemma incomplete_gamma_sq {β : ℝ} (hβ : 0 ≤ β) (u : ℕ) :
    ∫ t in Set.Ioi β, t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2)) =
      (u.factorial : ℝ) * Real.exp (-(β ^ 2 / 2)) *
        ∑ j ∈ Finset.range (u + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
  let S : ℕ → ℝ → ℝ := fun k t =>
    ∑ j ∈ Finset.range (k + 1), (t ^ 2 / 2) ^ j / (j.factorial : ℝ)
  let F : ℝ → ℝ := fun t => -(u.factorial : ℝ) * Real.exp (-(t ^ 2 / 2)) * S u t
  have hhalf_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := fun t => by
    have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    refine h.congr_deriv ?_
    norm_num
  have hterm_deriv : ∀ (j : ℕ) (t : ℝ),
      HasDerivAt (fun x : ℝ => (x ^ 2 / 2) ^ j / (j.factorial : ℝ))
        (if j = 0 then 0 else t * (t ^ 2 / 2) ^ (j - 1) / ((j - 1).factorial : ℝ)) t := by
    intro j t
    cases j with
    | zero =>
      simpa using hasDerivAt_const t (1 : ℝ)
    | succ m =>
      have h1 := ((hhalf_deriv t).pow (m + 1)).div_const (((m + 1).factorial : ℝ))
      refine h1.congr_deriv ?_
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  have hS_deriv : ∀ t : ℝ,
      HasDerivAt (S u) (t * ∑ j ∈ Finset.range u, (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) t := by
    intro t
    have hsum := HasDerivAt.fun_sum (u := Finset.range (u + 1)) fun j _ => hterm_deriv j t
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_one_ne_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hF_deriv : ∀ t ∈ Set.Ici β,
      HasDerivAt F (t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2))) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ => -(u.factorial : ℝ) * Real.exp (-(x ^ 2 / 2)))
        ((u.factorial : ℝ) * t * Real.exp (-(t ^ 2 / 2))) t := by
      have h1 := ((hhalf_deriv t).neg.exp).const_mul (-(u.factorial : ℝ))
      refine h1.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have hmul := hexp.mul (hS_deriv t)
    refine hmul.congr_deriv (Eq.symm ?_)
    dsimp [S]
    have hsub : (∑ j ∈ Finset.range (u + 1), (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) -
        ∑ j ∈ Finset.range u, (t ^ 2 / 2) ^ j / (j.factorial : ℝ) =
        (t ^ 2 / 2) ^ u / (u.factorial : ℝ) := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hu_ne : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    calc
      t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2))
        = (u.factorial : ℝ) * t * Real.exp (-(t ^ 2 / 2)) * ((t ^ 2 / 2) ^ u / (u.factorial : ℝ)) := by
            field_simp
      _ = (u.factorial : ℝ) * t * Real.exp (-(t ^ 2 / 2)) *
            ((∑ j ∈ Finset.range (u + 1), (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) -
              ∑ j ∈ Finset.range u, (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by rw [hsub]
      _ = (u.factorial : ℝ) * t * Real.exp (-(t ^ 2 / 2)) *
            (∑ j ∈ Finset.range (u + 1), (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) +
            -(u.factorial : ℝ) * Real.exp (-(t ^ 2 / 2)) *
              (t * ∑ j ∈ Finset.range u, (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by ring
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hsum_t : Filter.Tendsto
        (fun t : ℝ => ∑ j ∈ Finset.range (u + 1),
          ((t ^ 2 / 2) ^ j * Real.exp (-(t ^ 2 / 2))) / (j.factorial : ℝ))
        Filter.atTop (nhds 0) := by
      have hz : (0 : ℝ) = ∑ j ∈ Finset.range (u + 1), (0 : ℝ) := by simp
      rw [hz]
      refine tendsto_finsetSum _ fun j _ => ?_
      have hterm := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp tendsto_sq_div_two_atTop
      simpa using hterm.div_const (j.factorial : ℝ)
    have hF_eq : F = fun t : ℝ => -(u.factorial : ℝ) *
        ∑ j ∈ Finset.range (u + 1),
          ((t ^ 2 / 2) ^ j * Real.exp (-(t ^ 2 / 2))) / (j.factorial : ℝ) := by
      ext t
      dsimp [F, S]
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hF_eq]
    simpa using hsum_t.const_mul (-(u.factorial : ℝ))
  have hg_nonneg : ∀ t ∈ Set.Ioi β, 0 ≤ t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hβ ht
    positivity
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hg_nonneg hF_tendsto
  rw [hint, zero_sub]
  dsimp [F, S]
  ring

private lemma gaussian_even_pow {D : ℝ} (hD : 0 < D) (M : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * M) * Real.exp (-D * x ^ 2) =
      Real.Gamma ((1 : ℝ) / 2 + (M : ℝ)) / (2 * D ^ ((1 : ℝ) / 2 + (M : ℝ))) := by
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => (1 / 2 : ℝ) * (y ^ ((1 : ℝ) / 2 + (M : ℝ) - 1) * Real.exp (-(D * y))))
    zero_lt_two
  have hlhs : (∫ x in Set.Ioi (0 : ℝ),
      ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
        ((1 / 2 : ℝ) * ((x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2 + (M : ℝ) - 1) * Real.exp (-(D * x ^ (2 : ℝ)))))) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * M) * Real.exp (-D * x ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    rw [smul_eq_mul]
    have hexp1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have hexp2 : (x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2 + (M : ℝ) - 1) = x ^ (2 * (M : ℝ) - 1) := by
      rw [← Real.rpow_mul hx_pos.le]
      congr 1
      ring
    have hexp3 : x * x ^ (2 * (M : ℝ) - 1) = x ^ (2 * M) := by
      have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      calc
        x * x ^ (2 * (M : ℝ) - 1) = x ^ (1 : ℝ) * x ^ (2 * (M : ℝ) - 1) := by rw [← h1]
        _ = x ^ ((1 : ℝ) + (2 * (M : ℝ) - 1)) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ (2 * (M : ℝ)) := by congr 1; ring
        _ = x ^ ((2 * M : ℕ) : ℝ) := by simp [Nat.cast_mul]
        _ = x ^ (2 * M) := Real.rpow_natCast x (2 * M)
    rw [hexp1, hexp2, Real.rpow_two]
    calc
      (2 : ℝ) * x * (1 / 2 * (x ^ (2 * (M : ℝ) - 1) * Real.exp (-(D * x ^ 2))))
        = (x * x ^ (2 * (M : ℝ) - 1)) * Real.exp (-D * x ^ 2) := by ring
      _ = x ^ (2 * M) * Real.exp (-D * x ^ 2) := by rw [hexp3]
  have hrhs : (∫ y in Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (y ^ ((1 : ℝ) / 2 + (M : ℝ) - 1) * Real.exp (-(D * y)))) =
      Real.Gamma ((1 : ℝ) / 2 + (M : ℝ)) / (2 * D ^ ((1 : ℝ) / 2 + (M : ℝ))) := by
    rw [MeasureTheory.integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hD,
      Real.div_rpow zero_le_one hD.le, Real.one_rpow]
    ring
  rw [← hlhs, hcomp, hrhs]

private lemma doubleFactorial_two_mul_sub_one_le (M : ℕ) :
    Nat.doubleFactorial (2 * M - 1) ≤ 2 ^ M * M.factorial := by
  induction M using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · decide
    · decide
    · have hk : 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 := by omega
      rw [hk, Nat.doubleFactorial_add_two]
      have hih := ih (k + 1) (by omega)
      have hmul : 2 * (k + 1) - 1 + 2 ≤ 2 * (k + 2) := by omega
      calc
        (2 * (k + 1) - 1 + 2) * Nat.doubleFactorial (2 * (k + 1) - 1)
          ≤ (2 * (k + 2)) * (2 ^ (k + 1) * (k + 1).factorial) :=
              Nat.mul_le_mul hmul hih
        _ = 2 ^ (k + 2) * (k + 2).factorial := by
              have hfac : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
                Nat.factorial_succ (k + 1)
              rw [hfac, pow_succ' 2 (k + 1)]
              ring

private lemma gamma_half_add_nat_le (M : ℕ) :
    Real.Gamma ((1 : ℝ) / 2 + (M : ℝ)) ≤ Real.sqrt Real.pi * (M.factorial : ℝ) := by
  rw [add_comm ((1 : ℝ) / 2) (M : ℝ), Real.Gamma_nat_add_half M]
  have hle : ((Nat.doubleFactorial (2 * M - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) := by
    exact_mod_cast doubleFactorial_two_mul_sub_one_le M
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_le_iff₀ h2pos]
  nlinarith [Real.sqrt_nonneg Real.pi]

private lemma coeff_summable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Summable (fun p : ℕ × ℕ =>
      let k := p.1
      let l := p.2
      b ^ (2 * k + 2 * l) * c ^ (2 * l) * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
        ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) *
          Real.Gamma ((l : ℝ) + (k : ℝ) + 1) *
          (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))) := by
  let D : ℝ := a + (b ^ 2 + c ^ 2) / 2
  have hD : 0 < D := by positivity
  let x1 : ℝ := (b ^ 2 / 2) / D
  let x2 : ℝ := (c ^ 2 / 2) / D
  let r : ℝ := x1 + x2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r, x1, x2]
    rw [← add_div, div_lt_one hD]
    dsimp [D]
    linarith
  have hsum_prod : Summable (fun p : ℕ × ℕ =>
      (Real.sqrt Real.pi / (2 * Real.sqrt D)) * (r ^ p.1 * (r ^ 2) ^ p.2)) := by
    have h1 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
    have h2 : Summable (fun l : ℕ => (r ^ 2) ^ l) :=
      summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
    exact (h1.mul_of_nonneg h2 (fun _ => pow_nonneg hr0 _) (fun _ => pow_nonneg (sq_nonneg r) _)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hsum_prod
  dsimp only
  set k := p.1
  set l := p.2
  have hG_fac : Real.Gamma ((l : ℝ) + (k : ℝ) + 1) = ((k + l).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (k + l)
    simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using h
  have hG_ub : Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) ≤
      Real.sqrt Real.pi * ((k + 2 * l).factorial : ℝ) := by
    have h := gamma_half_add_nat_le (k + 2 * l)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using h
  have hD_pow : D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)) =
      Real.sqrt D * D ^ (k + l) * D ^ l := by
    have hsplit : (1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ) =
        (1 / 2 : ℝ) + ((k + l : ℕ) : ℝ) + (l : ℝ) := by
      simp [Nat.cast_add]; ring
    rw [hsplit, Real.rpow_add hD, Real.rpow_add hD, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast, Real.rpow_natCast]
  have hbin_le : (Nat.choose (k + 2 * l) l : ℝ) * x1 ^ (k + l) * x2 ^ l ≤ r ^ (k + 2 * l) := by
    have hsymm : (Nat.choose (k + 2 * l) l : ℝ) = (Nat.choose (k + 2 * l) (k + l) : ℝ) := by
      rw [← Nat.choose_symm (by omega : l ≤ k + 2 * l)]
      congr 2
      omega
    have hl_mem : (k + l) ∈ Finset.range (k + 2 * l + 1) := Finset.mem_range.mpr (by omega)
    have hsingle2 := Finset.single_le_sum (f := fun i =>
      x1 ^ i * x2 ^ (k + 2 * l - i) * (Nat.choose (k + 2 * l) i : ℝ))
      (fun i _ => by positivity) hl_mem
    have hbin2 : (x1 + x2) ^ (k + 2 * l) =
        ∑ i ∈ Finset.range (k + 2 * l + 1),
          x1 ^ i * x2 ^ (k + 2 * l - i) * (Nat.choose (k + 2 * l) i : ℝ) := by
      rw [add_pow]
    rw [← hbin2] at hsingle2
    have hksub : k + 2 * l - (k + l) = l := by omega
    rw [hksub, ← hsymm] at hsingle2
    calc
      (Nat.choose (k + 2 * l) l : ℝ) * x1 ^ (k + l) * x2 ^ l
        = x1 ^ (k + l) * x2 ^ l * (Nat.choose (k + 2 * l) l : ℝ) := by ring
      _ ≤ (x1 + x2) ^ (k + 2 * l) := hsingle2
      _ = r ^ (k + 2 * l) := rfl
  have hchoose_id : ((k + 2 * l).factorial : ℝ) =
      (Nat.choose (k + 2 * l) l : ℝ) * ((k + l).factorial : ℝ) * (l.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ k + 2 * l)
    have hsub : k + 2 * l - l = k + l := by omega
    rw [hsub] at hnat
    have hnat' : (k + 2 * l).factorial = (k + 2 * l).choose l * (k + l).factorial * l.factorial := by
      linarith
    exact_mod_cast hnat'
  have hr_split : r ^ (k + 2 * l) = r ^ k * (r ^ 2) ^ l := by
    rw [pow_add, pow_mul]
  have hnum_split : b ^ (2 * k + 2 * l) * c ^ (2 * l) /
      ((2 : ℝ) ^ (k + 2 * l + 1) * D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ))) =
      x1 ^ (k + l) * x2 ^ l / (2 * Real.sqrt D) := by
    rw [hD_pow]
    dsimp [x1, x2]
    rw [div_pow, div_pow, div_pow, div_pow]
    have hb_pow : b ^ (2 * k + 2 * l) = (b ^ 2) ^ (k + l) := by rw [← pow_mul]; congr 1; ring
    have hc_pow : c ^ (2 * l) = (c ^ 2) ^ l := by rw [← pow_mul]
    have h2_pow : (2 : ℝ) ^ (k + 2 * l + 1) = 2 * (2 : ℝ) ^ (k + l) * (2 : ℝ) ^ l := by
      rw [pow_succ', pow_add, pow_add]
      ring
    rw [hb_pow, hc_pow, h2_pow]
    have hDne : D ≠ 0 := hD.ne'
    have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp
  rw [hG_fac]
  calc
    b ^ (2 * k + 2 * l) * c ^ (2 * l) * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
        ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) * ((k + l).factorial : ℝ) *
          D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))
      ≤ b ^ (2 * k + 2 * l) * c ^ (2 * l) * (Real.sqrt Real.pi * ((k + 2 * l).factorial : ℝ)) /
          ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) * ((k + l).factorial : ℝ) *
            D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ))) := by gcongr
    _ = (Real.sqrt Real.pi / (2 * Real.sqrt D)) *
          ((Nat.choose (k + 2 * l) l : ℝ) * x1 ^ (k + l) * x2 ^ l) := by
          rw [hchoose_id]
          have hf1 : ((k + l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          calc
            b ^ (2 * k + 2 * l) * c ^ (2 * l) *
                (Real.sqrt Real.pi * ((Nat.choose (k + 2 * l) l : ℝ) * ((k + l).factorial : ℝ) *
                  (l.factorial : ℝ))) /
                ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) * ((k + l).factorial : ℝ) *
                  D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))
              = (b ^ (2 * k + 2 * l) * c ^ (2 * l) /
                  ((2 : ℝ) ^ (k + 2 * l + 1) * D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))) *
                  Real.sqrt Real.pi * (Nat.choose (k + 2 * l) l : ℝ) := by
                    field_simp
            _ = (x1 ^ (k + l) * x2 ^ l / (2 * Real.sqrt D)) * Real.sqrt Real.pi *
                  (Nat.choose (k + 2 * l) l : ℝ) := by rw [hnum_split]
            _ = (Real.sqrt Real.pi / (2 * Real.sqrt D)) *
                  ((Nat.choose (k + 2 * l) l : ℝ) * x1 ^ (k + l) * x2 ^ l) := by ring
    _ ≤ (Real.sqrt Real.pi / (2 * Real.sqrt D)) * (r ^ k * (r ^ 2) ^ l) := by
          rw [← hr_split]
          gcongr

private lemma I₀_summable (z : ℝ) :
    Summable (fun n : ℕ => (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by rw [pow_mul]; positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((z / 2) ^ 2))
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [pow_mul (z / 2) 2 n, sq (n.factorial : ℝ), div_mul_eq_div_div]
  exact div_le_self (by positivity) h1

private def pairSigmaEquiv : ℕ × ℕ ≃ Σ u : ℕ, Fin (u + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
  invFun s := (s.1 - s.2.1, s.2.1)
  left_inv p := by
    ext
    · dsimp
      omega
    · rfl
  right_inv s := by
    rcases s with ⟨u, ⟨j, hj⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)

/-- Evaluates `∫₀^∞ exp(-a x²) Q₁(b x, c x) dx` for `a, b, c > 0` by Tonelli series expansion
of `I₀` and the incomplete/even-power Gamma integrals. -/
theorem solution_main : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc
  dsimp only
  let I₀ : ℝ → ℝ := fun z => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
  let Q₁ : ℝ → ℝ → ℝ := fun α β =>
    ∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)
  let D : ℝ := a + (b ^ 2 + c ^ 2) / 2
  have hD : 0 < D := by positivity
  let term : ℕ → ℕ → ℝ := fun k l =>
    b ^ (2 * k + 2 * l) * c ^ (2 * l) * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
      ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) *
        Real.Gamma ((l : ℝ) + (k : ℝ) + 1) *
        D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))
  have hterm_summable : Summable (fun p : ℕ × ℕ => term p.1 p.2) := coeff_summable ha hb hc
  let innerSum : ℝ → ℝ := fun x =>
    ∑' u : ℕ, ∑ j ∈ Finset.range (u + 1),
      (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
        ((u.factorial : ℝ) * (j.factorial : ℝ)) *
        Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2)
  have hinnerSum_summable : ∀ x : ℝ, Summable (fun u : ℕ =>
      ∑ j ∈ Finset.range (u + 1),
        (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
          ((u.factorial : ℝ) * (j.factorial : ℝ)) *
          Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2)) := by
    intro x
    have hbound : Summable (fun u : ℕ =>
        Real.exp (c ^ 2 * x ^ 2 / 2) * Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) *
          ((b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (b ^ 2 * x ^ 2 / 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun u => Finset.sum_nonneg fun j _ => by positivity)
      (fun u => ?_) hbound
    have hsum_le : ∑ j ∈ Finset.range (u + 1), (c ^ 2 * x ^ 2 / 2) ^ j / (j.factorial : ℝ) ≤
        Real.exp (c ^ 2 * x ^ 2 / 2) :=
      Real.sum_le_exp_of_nonneg (by positivity) (u + 1)
    calc
      ∑ j ∈ Finset.range (u + 1),
          (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
            ((u.factorial : ℝ) * (j.factorial : ℝ)) *
            Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2)
        = Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) *
            ((b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ)) *
            ∑ j ∈ Finset.range (u + 1), (c ^ 2 * x ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ ≤ Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) *
            ((b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ)) * Real.exp (c ^ 2 * x ^ 2 / 2) := by
              gcongr
      _ = Real.exp (c ^ 2 * x ^ 2 / 2) * Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) *
            ((b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ)) := by ring
  have hQ₁_eq : ∀ x ∈ Set.Ioi (0 : ℝ), Q₁ (b * x) (c * x) = innerSum x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hI0_nonneg : ∀ z : ℝ, 0 ≤ I₀ z := fun z =>
      tsum_nonneg fun n => by rw [pow_mul]; positivity
    have hmeas_I0 : Measurable I₀ := by
      refine Measurable.tsum fun n => ?_
      fun_prop
    have hmeas_f : Measurable (fun t : ℝ =>
        t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) * I₀ (b * x * t)) := by
      have h1 : Measurable (fun t : ℝ => t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2)) := by
        fun_prop
      exact h1.mul (hmeas_I0.comp (measurable_const.mul measurable_id))
    have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (c * x))]
        (fun t : ℝ => t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) * I₀ (b * x * t)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := lt_trans (mul_pos hc hx_pos) ht
      exact mul_nonneg (mul_nonneg ht_pos.le (Real.exp_pos _).le) (hI0_nonneg _)
    have hlint_eq : Q₁ (b * x) (c * x) =
        (∫⁻ t in Set.Ioi (c * x), ENNReal.ofReal
          (t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) * I₀ (b * x * t))).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas_f.aestronglyMeasurable
    have hlin : ∫⁻ t in Set.Ioi (c * x), ENNReal.ofReal
          (t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) * I₀ (b * x * t)) =
        ∑' u : ℕ, ENNReal.ofReal
          (∑ j ∈ Finset.range (u + 1),
            (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
              ((u.factorial : ℝ) * (j.factorial : ℝ)) *
              Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2)) := by
      have hcongr : ∫⁻ t in Set.Ioi (c * x), ENNReal.ofReal
          (t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) * I₀ (b * x * t)) =
          ∫⁻ t in Set.Ioi (c * x), ∑' u : ℕ, ENNReal.ofReal
            (t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
              ((b * x * t / 2) ^ (2 * u) / (u.factorial : ℝ) ^ 2)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht_pos : 0 < t := lt_trans (mul_pos hc hx_pos) ht
        dsimp only [I₀]
        rw [← ENNReal.ofReal_tsum_of_nonneg]
        · rw [← tsum_mul_left]
        · intro u
          rw [mul_comm 2 u, pow_mul]
          positivity
        · exact (I₀_summable (b * x * t)).mul_left _
      rw [hcongr, MeasureTheory.lintegral_tsum]
      · refine tsum_congr fun u => ?_
        let C : ℝ := (b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ) ^ 2 *
          Real.exp (-((b * x) ^ 2 / 2))
        have hC_nonneg : 0 ≤ C := by positivity
        have hterm_eq : ∀ t : ℝ,
            t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
              ((b * x * t / 2) ^ (2 * u) / (u.factorial : ℝ) ^ 2) =
            C * (t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2))) := by
          intro t
          dsimp [C]
          have hexp : Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) =
              Real.exp (-((b * x) ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hpow : (b * x * t / 2) ^ (2 * u) =
              (b ^ 2 * x ^ 2 / 2) ^ u * (t ^ 2 / 2) ^ u := by
            have hsq : (b * x * t / 2) ^ 2 = (b ^ 2 * x ^ 2 / 2) * (t ^ 2 / 2) := by ring
            rw [pow_mul, hsq, mul_pow]
          rw [hexp, hpow]
          ring
        have hint_val := incomplete_gamma_sq (mul_pos hc hx_pos).le u
        let V : ℝ := (u.factorial : ℝ) * Real.exp (-((c * x) ^ 2 / 2)) *
          ∑ j ∈ Finset.range (u + 1), ((c * x) ^ 2 / 2) ^ j / (j.factorial : ℝ)
        have hV_pos : 0 < V := by
          dsimp [V]
          have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (u + 1),
              ((c * x) ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
            have h0 := Finset.single_le_sum (f := fun j : ℕ =>
              ((c * x) ^ 2 / 2) ^ j / (j.factorial : ℝ))
              (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ u))
            simpa using h0
          have hu_pos : (0 : ℝ) < (u.factorial : ℝ) := by positivity
          have hexp_pos : 0 < Real.exp (-((c * x) ^ 2 / 2)) := Real.exp_pos _
          exact mul_pos (mul_pos hu_pos hexp_pos) (lt_of_lt_of_le zero_lt_one h1)
        have hint_ig : MeasureTheory.IntegrableOn
            (fun t : ℝ => t * (t ^ 2 / 2) ^ u * Real.exp (-(t ^ 2 / 2))) (Set.Ioi (c * x)) := by
          by_contra hni
          rw [MeasureTheory.integral_undef hni] at hint_val
          linarith
        have hint_Cig : MeasureTheory.IntegrableOn
            (fun t : ℝ => t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
              ((b * x * t / 2) ^ (2 * u) / (u.factorial : ℝ) ^ 2)) (Set.Ioi (c * x)) := by
          simp_rw [hterm_eq]
          exact hint_ig.const_mul C
        have h_ae_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (c * x))]
            (fun t : ℝ => t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
              ((b * x * t / 2) ^ (2 * u) / (u.factorial : ℝ) ^ 2)) := by
          refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (mul_pos hc hx_pos) ht
          positivity
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Cig h_ae_nn]
        congr 1
        simp_rw [hterm_eq]
        rw [MeasureTheory.integral_const_mul, hint_val]
        dsimp [C]
        have hexp2 : Real.exp (-((b * x) ^ 2 / 2)) * Real.exp (-((c * x) ^ 2 / 2)) =
            Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have huf : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow_c : ((c * x) ^ 2 / 2) ^ j = (c ^ 2 * x ^ 2 / 2) ^ j := by
          congr 1
          ring
        rw [hpow_c]
        calc
          (b ^ 2 * x ^ 2 / 2) ^ u / (u.factorial : ℝ) ^ 2 * Real.exp (-((b * x) ^ 2 / 2)) *
              ((u.factorial : ℝ) * Real.exp (-((c * x) ^ 2 / 2)) *
                ((c ^ 2 * x ^ 2 / 2) ^ j / (j.factorial : ℝ)))
            = (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
                ((u.factorial : ℝ) * (j.factorial : ℝ)) *
                (Real.exp (-((b * x) ^ 2 / 2)) * Real.exp (-((c * x) ^ 2 / 2))) := by
                  field_simp
          _ = (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
                ((u.factorial : ℝ) * (j.factorial : ℝ)) *
                Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) := by rw [hexp2]
      · intro u
        exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    rw [hlint_eq, hlin, ← ENNReal.ofReal_tsum_of_nonneg]
    · rw [ENNReal.toReal_ofReal (tsum_nonneg fun u => Finset.sum_nonneg fun j _ => by positivity)]
    · intro u
      exact Finset.sum_nonneg fun j _ => by positivity
    · exact hinnerSum_summable x
  let g : ℕ → ℕ → ℝ → ℝ := fun u j x =>
    (b ^ 2 * x ^ 2 / 2) ^ u * (c ^ 2 * x ^ 2 / 2) ^ j /
      ((u.factorial : ℝ) * (j.factorial : ℝ)) * Real.exp (-D * x ^ 2)
  have hg_nonneg : ∀ u j x, 0 ≤ g u j x := fun u j x => by positivity
  have houter_pt : ∀ x : ℝ,
      Real.exp (-a * x ^ 2) * innerSum x =
        ∑' u : ℕ, ∑ j ∈ Finset.range (u + 1), g u j x := by
    intro x
    dsimp [innerSum]
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [g]
    have hexp : Real.exp (-a * x ^ 2) * Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) =
        Real.exp (-D * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [D]
      ring
    rw [← hexp]
    ring
  have hmeas_inner : Measurable innerSum := by
    refine Measurable.tsum fun u => Finset.measurable_sum _ fun j _ => ?_
    fun_prop
  have hae_meas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have hm : MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => Real.exp (-a * x ^ 2) * innerSum x)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      ((measurable_const.mul (measurable_id.pow_const 2)).exp.mul hmeas_inner).aestronglyMeasurable
    refine hm.congr ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    dsimp only
    rw [hQ₁_eq x hx]
  have hae_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      (fun x : ℝ => Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    dsimp only
    rw [hQ₁_eq x hx]
    have hin : 0 ≤ innerSum x := tsum_nonneg fun u => Finset.sum_nonneg fun j _ => by positivity
    positivity
  have houter_lint : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) =
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-a * x ^ 2) * innerSum x)).toReal := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hae_nn hae_meas]
    congr 1
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [hQ₁_eq x hx]
  have houter_lin : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-a * x ^ 2) * innerSum x) =
      ∑' p : ℕ × ℕ, ENNReal.ofReal (term p.1 p.2) := by
    have hpt : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2) * innerSum x) =
        ∑' p : ℕ × ℕ, ENNReal.ofReal (g (p.1 + p.2) p.2 x) := by
      intro x
      rw [houter_pt x, ENNReal.ofReal_tsum_of_nonneg]
      · have h1 : (∑' u : ℕ, ENNReal.ofReal (∑ j ∈ Finset.range (u + 1), g u j x)) =
            ∑' u : ℕ, ∑' j : Fin (u + 1), ENNReal.ofReal (g u (j : ℕ) x) := by
          refine tsum_congr fun u => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hg_nonneg u j x), tsum_fintype]
          exact (Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal (g u j x)) (u + 1)).symm
        rw [h1, ← ENNReal.tsum_sigma'
          (fun s : (Σ u : ℕ, Fin (u + 1)) => ENNReal.ofReal (g s.1 (s.2 : ℕ) x))]
        exact (pairSigmaEquiv.tsum_eq (fun s : (Σ u : ℕ, Fin (u + 1)) =>
          ENNReal.ofReal (g s.1 (s.2 : ℕ) x))).symm
      · intro u
        exact Finset.sum_nonneg fun j _ => hg_nonneg u j x
      · have hmul := (hinnerSum_summable x).mul_left (Real.exp (-a * x ^ 2))
        refine hmul.congr fun u => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [g]
        have hexp : Real.exp (-a * x ^ 2) * Real.exp (-((b ^ 2 + c ^ 2) / 2) * x ^ 2) =
            Real.exp (-D * x ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [D]
          ring
        rw [← hexp]
        ring
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_tsum]
    · refine tsum_congr fun p => ?_
      set k := p.1
      set l := p.2
      let K : ℝ := (b ^ 2 / 2) ^ (k + l) * (c ^ 2 / 2) ^ l /
        (((k + l).factorial : ℝ) * (l.factorial : ℝ))
      have hK_nonneg : 0 ≤ K := by positivity
      have hge_eq : ∀ x : ℝ, g (k + l) l x =
          K * (x ^ (2 * (k + 2 * l)) * Real.exp (-D * x ^ 2)) := by
        intro x
        dsimp [g, K]
        have hxp : (x ^ 2) ^ (k + l) * (x ^ 2) ^ l = x ^ (2 * (k + 2 * l)) := by
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
        calc
          (b ^ 2 * x ^ 2 / 2) ^ (k + l) * (c ^ 2 * x ^ 2 / 2) ^ l /
              (((k + l).factorial : ℝ) * (l.factorial : ℝ)) * Real.exp (-D * x ^ 2)
            = ((b ^ 2 / 2) ^ (k + l) * (c ^ 2 / 2) ^ l /
                (((k + l).factorial : ℝ) * (l.factorial : ℝ))) *
                ((x ^ 2) ^ (k + l) * (x ^ 2) ^ l * Real.exp (-D * x ^ 2)) := by
                  simp only [div_pow, mul_pow]
                  ring
          _ = K * (x ^ (2 * (k + 2 * l)) * Real.exp (-D * x ^ 2)) := by rw [hxp]
      have hint_g := gaussian_even_pow hD (k + 2 * l)
      have hval_pos : 0 < Real.Gamma ((1 : ℝ) / 2 + ((k + 2 * l : ℕ) : ℝ)) /
          (2 * D ^ ((1 : ℝ) / 2 + ((k + 2 * l : ℕ) : ℝ))) := by
        have hgp : 0 < Real.Gamma ((1 : ℝ) / 2 + ((k + 2 * l : ℕ) : ℝ)) :=
          Real.Gamma_pos_of_pos (by positivity)
        positivity
      have hint_ig : MeasureTheory.IntegrableOn
          (fun x : ℝ => x ^ (2 * (k + 2 * l)) * Real.exp (-D * x ^ 2)) (Set.Ioi 0) := by
        by_contra hni
        rw [MeasureTheory.integral_undef hni] at hint_g
        linarith
      have hint_Kig : MeasureTheory.IntegrableOn
          (fun x : ℝ => g (k + l) l x) (Set.Ioi 0) := by
        simp_rw [hge_eq]
        exact hint_ig.const_mul K
      have hae_g : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] (fun x : ℝ => g (k + l) l x) :=
        MeasureTheory.ae_of_all _ fun x => hg_nonneg (k + l) l x
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Kig hae_g]
      congr 1
      simp_rw [hge_eq]
      rw [MeasureTheory.integral_const_mul, hint_g]
      dsimp [K, term]
      have hG1 : Real.Gamma ((1 : ℝ) / 2 + ((k + 2 * l : ℕ) : ℝ)) =
          Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) := by
        congr 1
        simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hG2 : Real.Gamma ((l : ℝ) + (k : ℝ) + 1) = ((k + l).factorial : ℝ) := by
        have h := Real.Gamma_nat_eq_factorial (k + l)
        simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using h
      have hD_eq : D ^ ((1 : ℝ) / 2 + ((k + 2 * l : ℕ) : ℝ)) =
          D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)) := by
        congr 1
        simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hG1, hG2, hD_eq, div_pow, div_pow]
      have hb_pow : (b ^ 2) ^ (k + l) = b ^ (2 * k + 2 * l) := by
        rw [← pow_mul]
        congr 1
        ring
      have hc_pow : (c ^ 2) ^ l = c ^ (2 * l) := by rw [← pow_mul]
      have h2_pow : (2 : ℝ) ^ (k + 2 * l + 1) = (2 : ℝ) ^ (k + l) * (2 : ℝ) ^ l * 2 := by
        rw [pow_succ, pow_add]
        ring
      rw [hb_pow, hc_pow, h2_pow]
      have hf1 : ((k + l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hDp : D ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)) ≠ 0 := by positivity
      field_simp
    · intro p
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  rw [houter_lint, houter_lin, ← ENNReal.ofReal_tsum_of_nonneg (fun p => by dsimp [term]; positivity)
    hterm_summable, ENNReal.toReal_ofReal (tsum_nonneg fun p => by dsimp [term]; positivity)]
  exact hterm_summable.hasSum

end OMA.P_mo_181698

theorem OMA.solution : type_of% @OMA.S_mo_181698.main :=
  OMA.P_mo_181698.solution_main
