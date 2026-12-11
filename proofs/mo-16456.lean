import OMAStatements.S_mo_16456
import Mathlib

-- Problem: mo-16456
-- Upstream: https://mathoverflow.net/questions/16456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_16456

open OMA.S_mo_16456
open Filter

def hp (F : Type*) [Ring F] : ℕ → F → F
  | 0, _ => 1
  | 1, x => 2 * x
  | m + 2, x => 2 * x * hp F (m + 1) x - 2 * ((m + 1 : ℕ) : F) * hp F m x

lemma hp_real (m : ℕ) (x : ℝ) : hp ℝ m x = hermitePoly m x := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m h₀ h₁ => simp only [hp, hermitePoly, h₀, h₁]

lemma hp_cast (m : ℕ) (x : ℝ) : hp ℂ m (x : ℂ) = (hermitePoly m x : ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hp, hermitePoly]
  | one => simp [hp, hermitePoly]
  | more m h₀ h₁ => simp only [hp, hermitePoly, h₀, h₁, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]

lemma hp_rec (F : Type*) [Ring F] (m : ℕ) (x : F) :
    hp F (m + 2) x = 2 * x * hp F (m+1) x - 2 * ((m+1 : ℕ) : F) * hp F m x := rfl

lemma hp_deriv (F : Type*) [NontriviallyNormedField F] [CharZero F] (m : ℕ) (x : F) :
    HasDerivAt (hp F (m + 1)) (2 * ((m + 1 : ℕ) : F) * hp F m x) x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simpa [hp] using (hasDerivAt_id x).const_mul (2 : F)
  | one =>
    have h := ((hasDerivAt_id x).const_mul (2 : F)).mul
      ((hasDerivAt_id x).const_mul (2 : F))
    have h' := h.sub (hasDerivAt_const x (2 : F))
    convert h' using 1 <;> try rfl
    · funext y
      change hp F 2 y = 2*y*(2*y)-2
      norm_num [hp]
    · norm_num [hp]
      ring
  | more m h₀ h₁ =>
    have h := (((hasDerivAt_id x).const_mul (2 : F)).mul h₁).sub
      (h₀.const_mul (2 * ((m + 2 : ℕ) : F)))
    convert h using 1 <;> try rfl
    simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hp_rec F m x]
    push_cast
    ring

lemma herm_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x := by
  simpa only [show hp ℝ (m + 1) = hermitePoly (m + 1) from funext (hp_real _),
    hp_real] using hp_deriv ℝ m x

lemma at_zero (k : ℕ) :
    hermitePoly (2 * k + 1) 0 = 0 ∧
    hermitePoly (2 * k) 0 = (-1 : ℝ)^k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) := by
  induction k with
  | zero => norm_num [hermitePoly]
  | succ k ih =>
    have ho : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have he : 2 * (k + 1) = 2 * k + 2 := by omega
    constructor
    · rw [ho, hermitePoly, ih.1]
      ring
    · rw [he, hermitePoly, ih.2, Nat.factorial_succ, Nat.factorial_succ (2*k),
        Nat.factorial_succ, pow_succ]
      push_cast
      have h : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

noncomputable def gen (a : ℂ) (z : ℂ) := Complex.exp (2 * a * z - z ^ 2)

lemma gen_deriv (a z : ℂ) :
    HasDerivAt (gen a) (2 * (a - z) * gen a z) z := by
  have h := (((hasDerivAt_id z).const_mul (2 * a)).sub
    ((hasDerivAt_id z).pow 2)).cexp
  convert h using 1 <;> try rfl
  simp [gen]
  ring

lemma gen_iter (a : ℂ) (m : ℕ) :
    iteratedDeriv m (gen a) = fun z => hp ℂ m (a-z) * gen a z := by
  induction m with
  | zero => simp [hp]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hshift : HasDerivAt (fun w : ℂ => a-w) (-1) z := by
      convert (hasDerivAt_const z a).sub (hasDerivAt_id z) using 1 <;> try rfl
      ring
    cases m with
    | zero =>
      simpa [hp] using (gen_deriv a z).deriv
    | succ m =>
      have h := ((hp_deriv ℂ m (a-z)).comp z hshift).mul (gen_deriv a z)
      change HasDerivAt (fun w => hp ℂ (m+1) (a-w) * gen a w) _ z at h
      rw [h.deriv, hp_rec]
      simp only [Function.comp_apply]
      ring

lemma gen_sum (x : ℝ) (z : ℂ) :
    HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
      (Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by
  have hd : Differentiable ℂ (gen (x : ℂ)) := fun w => (gen_deriv _ _).differentiableAt
  have h := Complex.hasSum_taylorSeries_of_entire hd 0 z
  convert h using 1 <;> try rfl
  funext m
  rw [gen_iter]
  simp [hp_cast, gen, smul_eq_mul, div_eq_mul_inv]
  ring

end OMA.Aux_mo_16456

namespace OMA.Aux_mo_16456

open OMA.S_mo_16456 Filter

lemma term_sum (sigma x : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ => critTerm sigma x n m)
      (Complex.exp (-(sigma : ℂ) * (Real.log (n + 1 : ℝ) : ℂ) -
        Complex.I * (x : ℂ) * (Real.log (n + 1 : ℝ) : ℂ))) := by
  let L : ℝ := Real.log (n + 1 : ℝ)
  let z : ℂ := -Complex.I * (L : ℂ) / 2
  let c : ℂ := (Real.exp (-(sigma * L) - L ^ 2 / 4) : ℝ)
  have h := (gen_sum x z).mul_left c
  have hv : c * Complex.exp (2 * (x : ℂ) * z - z ^ 2) =
      Complex.exp (-(sigma : ℂ) * (L : ℂ) - Complex.I * (x : ℂ) * (L : ℂ)) := by
    dsimp [c, z]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hI := Complex.I_sq
    linear_combination -((L : ℂ)^2/4) * hI
  rw [hv] at h
  convert h using 1 <;> try rfl
  funext m
  simp only [critTerm, c, L, z, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

lemma logn_nonneg (n : ℕ) : 0 ≤ Real.log (n + 1 : ℝ) :=
  Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma norm_z (n : ℕ) :
    ‖-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2‖ = Real.log (n + 1 : ℝ) / 2 := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (logn_nonneg n)]

lemma norm_exp_pow (sigma : ℝ) (n m : ℕ) :
    ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) -
        (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
      (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖ =
    Real.exp (-(sigma * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ)) ^ 2 / 4) *
      (Real.log (n + 1 : ℝ) / 2) ^ m := by
  rw [norm_mul, norm_pow, norm_z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma shifted_summable (p : ℝ) :
    Summable (fun n : ℕ => Real.exp (-(p * Real.log (n + 1 : ℝ)))) ↔ 1 < p := by
  have h : (fun n : ℕ => Real.exp (-(p * Real.log (n + 1 : ℝ)))) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-p)) := by
    funext n
    push_cast
    rw [Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    ring_nf
  rw [h, summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-p)) 1, Real.summable_nat_rpow]
  constructor <;> intro h' <;> linarith

lemma logn_tendsto : Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ)) atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

lemma coeff_sum (sigma : ℝ) (m : ℕ) (hs : 0 ≤ sigma) :
    Summable (fun n : ℕ =>
      ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) -
          (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
        (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖) := by
  have h := ((shifted_summable 2).mpr (by norm_num)).mul_left (Nat.factorial m : ℝ)
  apply h.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [logn_tendsto.eventually_ge_atTop 10] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_exp_pow]
  let L : ℝ := Real.log (n + 1 : ℝ)
  change Real.exp (-(sigma * L) - L^2/4) * (L/2)^m ≤
    (Nat.factorial m : ℝ) * Real.exp (-(2*L))
  have hL : 0 ≤ L := logn_nonneg n
  have hfac : 0 < (Nat.factorial m : ℝ) := by positivity
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (L/2) (by positivity) m)
  calc
    _ ≤ Real.exp (-(sigma * L) - L^2/4) * (Real.exp (L/2) * (Nat.factorial m : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (Nat.factorial m : ℝ) * Real.exp (-(sigma*L) - L^2/4 + L/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfac.le
      have h₁ : 0 ≤ sigma * L := mul_nonneg hs hL
      change 10 ≤ L at hn
      nlinarith [mul_nonneg hL (sub_nonneg.mpr hn)]

lemma norm_at_zero (sigma : ℝ) (n k : ℕ) :
    ‖critTerm sigma 0 n (2*k)‖ =
      Real.exp (-(sigma * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ))^2/4) *
        (((Real.log (n + 1 : ℝ))^2/4)^k / (Nat.factorial k : ℝ)) := by
  let L : ℝ := Real.log (n + 1 : ℝ)
  rw [critTerm, norm_mul, norm_exp_pow, Complex.norm_real, (at_zero k).2]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (2*k) : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial k : ℝ))]
  have h₁ : (Nat.factorial (2*k) : ℝ) ≠ 0 := by positivity
  have h₂ : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  rw [pow_mul]
  change Real.exp (-(sigma * L) - L^2/4) * ((L/2)^2)^k *
    ((Nat.factorial (2*k) : ℝ) / (Nat.factorial k : ℝ) / (Nat.factorial (2*k) : ℝ)) =
    Real.exp (-(sigma * L) - L^2/4) * ((L^2/4)^k / (Nat.factorial k : ℝ))
  rw [show (L/2)^2 = L^2/4 by ring]
  field_simp

lemma hasSum_real_exp (L : ℝ) :
    HasSum (fun k : ℕ => L^k / (Nat.factorial k : ℝ)) (Real.exp L) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp L

lemma norm_sum_even (sigma : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => ‖critTerm sigma 0 n (2*k)‖)
      (Real.exp (-(sigma * Real.log (n + 1 : ℝ)))) := by
  let L : ℝ := Real.log (n + 1 : ℝ)
  have he := (hasSum_real_exp (L^2/4)).mul_left (Real.exp (-(sigma*L) - L^2/4))
  rw [← Real.exp_add, sub_add_cancel] at he
  exact he.congr_fun (norm_at_zero sigma n)

lemma norm_odd (sigma : ℝ) (n k : ℕ) :
    ‖critTerm sigma 0 n (2*k+1)‖ = 0 := by
  rw [critTerm, (at_zero k).1, zero_div, Complex.ofReal_zero, mul_zero, norm_zero]

lemma norm_sum_odd (sigma : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => ‖critTerm sigma 0 n (2*k+1)‖) 0 := by
  exact (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun (norm_odd sigma n)

lemma norm_sum (sigma : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ => ‖critTerm sigma 0 n m‖)
      (Real.exp (-(sigma * Real.log (n + 1 : ℝ)))) := by
  have h := HasSum.even_add_odd (f := fun m : ℕ => ‖critTerm sigma 0 n m‖)
    (norm_sum_even sigma n) (norm_sum_odd sigma n)
  rw [add_zero] at h
  exact h

lemma superpoly (d : ℕ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ((k + 1 : ℝ) ^ d) < Real.exp ((Real.log (k + 1 : ℝ)) ^ 2 / 4) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (logn_tendsto.eventually_gt_atTop (4*(d : ℝ)))
  refine ⟨K, fun k hk => ?_⟩
  have hlog := hK k hk
  have hL : 0 < Real.log (k + 1 : ℝ) := lt_of_le_of_lt (by positivity) hlog
  have hpos : 0 < (k + 1 : ℝ) ^ d := by positivity
  apply lt_of_not_ge
  intro h
  have h' := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_pow] at h'
  nlinarith [mul_pos hL (sub_pos.mpr hlog)]

end OMA.Aux_mo_16456

theorem OMA.solution : type_of% @OMA.S_mo_16456.main := by
  open OMA.Aux_mo_16456 OMA.S_mo_16456 in
  refine ⟨?_, at_zero, ⟨gen_sum, term_sum⟩, coeff_sum, ⟨norm_sum, ?_, ?_⟩, superpoly⟩
  · intro m x
    refine ⟨herm_deriv m x, ?_⟩
    rw [hermitePoly]
    push_cast
    ring
  · simp only [(norm_sum _ _).tsum_eq]
    intro h
    have := (shifted_summable (1/2)).mp h
    norm_num at this
  · intro sigma hs
    simp only [(norm_sum _ _).tsum_eq]
    exact (shifted_summable sigma).mpr (by linarith)
