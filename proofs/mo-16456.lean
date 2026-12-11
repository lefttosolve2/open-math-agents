import OMAStatements.S_mo_16456
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

open OMA.S_mo_16456
open Filter

namespace OMA.P_mo_16456

def hp {F : Type*} [NontriviallyNormedField F] : ℕ → F → F
  | 0, _ => 1
  | 1, x => 2 * x
  | m + 2, x => 2 * x * hp (m + 1) x - 2 * ((m + 1 : ℕ) : F) * hp m x

lemma hp_real (m : ℕ) (x : ℝ) : hp m x = hermitePoly m x := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m h₁ h₂ => simp only [hp, hermitePoly, h₁, h₂]

lemma hp_complex (m : ℕ) (x : ℝ) : hp m (x : ℂ) = (hermitePoly m x : ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hp, hermitePoly]
  | one => simp [hp, hermitePoly]
  | more m h₁ h₂ => simp only [hp, hermitePoly, h₁, h₂, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]

lemma hp_deriv {F : Type*} [NontriviallyNormedField F] (m : ℕ) (x : F) :
    HasDerivAt (hp (m+1)) (2 * ((m+1 : ℕ) : F) * hp m x) x := by
  have h := (hasDerivAt_id' x).const_mul (2 : F)
  induction m using Nat.twoStepInduction with
  | zero => simpa [hp] using h
  | one =>
    convert (h.mul h).sub (hasDerivAt_const x (2 : F)) using 1 <;> first | rfl | (funext y; simp [hp] <;> ring) | (simp [hp] <;> ring)
  | more m h₁ h₂ =>
    convert (h.mul h₂).sub (h₁.const_mul (2 * ((m+2 : ℕ) : F))) using 1 <;>
      first | rfl | (simp only [hp, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring)

lemma origin (k : ℕ) :
    hermitePoly (2*k+1) 0 = 0 ∧
      hermitePoly (2*k) 0 = (-1 : ℝ)^k * ((Nat.factorial (2*k) : ℝ) / Nat.factorial k) := by
  induction k with
  | zero => norm_num [hermitePoly]
  | succ k ih =>
    constructor
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, hermitePoly, ih.1]
      ring
    · rw [show 2*(k+1) = (2*k)+2 by omega, hermitePoly, ih.2, pow_succ,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ k]
      push_cast
      field_simp
      ring

lemma gen (x : ℝ) (z : ℂ) :
    HasSum (fun m : ℕ => (z^m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
      (Complex.exp (2 * (x : ℂ) * z - z^2)) := by
  let f : ℂ → ℂ := fun w => Complex.exp (2 * (x : ℂ) * w - w^2)
  have hf (w : ℂ) : HasDerivAt f (hp 1 ((x:ℂ)-w) * f w) w := by
    convert (((hasDerivAt_id' w).const_mul (2*(x:ℂ))).sub ((hasDerivAt_id' w).pow 2)).cexp using 1 <;>
      first | rfl | (simp [hp, f] <;> ring)
  have hh (m : ℕ) : iteratedDeriv m f = fun w => hp m ((x:ℂ)-w) * f w := by
    induction m with
    | zero => simp [hp]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext w
      cases m with
      | zero => simpa [hp] using (hf w).deriv
      | succ m =>
        have h := ((hp_deriv m ((x:ℂ)-w)).comp w
          ((hasDerivAt_const w (x:ℂ)).sub (hasDerivAt_id' w))).mul (hf w)
        convert h.deriv using 1 <;>
          first | rfl | (simp only [hp, Nat.cast_add, Nat.cast_one, zero_sub, id_eq, one_mul, Function.comp_apply] <;> ring)
  have hs := Complex.hasSum_taylorSeries_of_entire (fun w => (hf w).differentiableAt) 0 z
  change HasSum _ (f z)
  refine hs.congr_fun ?_
  intro m
  simp [hh, hp_complex, f, div_eq_mul_inv]
  ring

lemma term (sigma x : ℝ) (n : ℕ) :
    HasSum (fun m => critTerm sigma x n m)
      (Complex.exp (-(sigma:ℂ) * (Real.log (n+1:ℝ):ℂ) -
        Complex.I * (x:ℂ) * (Real.log (n+1:ℝ):ℂ))) := by
  let L := Real.log (n+1:ℝ)
  have hs := (gen x (-Complex.I * (L:ℂ) / 2)).mul_left
    (Complex.ofReal (Real.exp (-(sigma*L)-L^2/4)))
  change HasSum _ (Complex.exp (-(sigma:ℂ)*(L:ℂ)-Complex.I*(x:ℂ)*(L:ℂ)))
  have ht : (Complex.ofReal (Real.exp (-(sigma*L)-L^2/4))) *
      Complex.exp (2*(x:ℂ)*(-Complex.I*(L:ℂ)/2)-(-Complex.I*(L:ℂ)/2)^2) =
      Complex.exp (-(sigma:ℂ)*(L:ℂ)-Complex.I*(x:ℂ)*(L:ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    rw [show (-Complex.I * (L:ℂ) / 2)^2 = -(L:ℂ)^2/4 by
      linear_combination (L:ℂ)^2 / 4 * Complex.I_sq]
    ring
  rw [← ht]
  refine hs.congr_fun ?_
  intro m
  simp [critTerm, L, div_eq_mul_inv]
  ring

lemma normsum (sigma : ℝ) (n : ℕ) :
    HasSum (fun m => ‖critTerm sigma 0 n m‖) (Real.exp (-(sigma * Real.log (n+1:ℝ)))) := by
  let L := Real.log (n+1:ℝ)
  let A := Real.exp (-(sigma*L)-L^2/4)
  have hL : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA : 0 ≤ A := Real.exp_nonneg _
  have h : HasSum (fun k : ℕ => A * ((L/2)^2)^k / (Nat.factorial k : ℝ))
      (A * Real.exp ((L/2)^2)) := by
    have h' : HasSum (fun k : ℕ => ((L/2)^2)^k / (Nat.factorial k : ℝ))
        (Real.exp ((L/2)^2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((L/2)^2)
    simpa only [mul_div_assoc] using h'.mul_left A
  rw [show Real.exp (-(sigma * Real.log (n+1:ℝ))) = A * Real.exp ((L/2)^2) + 0 by
    rw [show A = Real.exp (-(sigma*L)-L^2/4) from rfl, ← Real.exp_add, add_zero]
    congr 1
    ring]
  refine HasSum.even_add_odd ?_ ?_
  · convert h using 1
    ext k
    simp only [critTerm, (origin k).2, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg hL, one_mul, Complex.norm_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial k : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (2*k) : ℝ))]
    rw [pow_mul]
    change A * ((L/2)^2)^k * ((Nat.factorial (2*k):ℝ) / Nat.factorial k / Nat.factorial (2*k)) = _
    field_simp
  · convert (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0) using 1
    ext k
    simp [critTerm, (origin k).1]

lemma log_lim : Tendsto (fun n : ℕ => Real.log (n+1:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma expo_sum (s : ℝ) : Summable (fun n : ℕ => Real.exp (-(s * Real.log (n+1:ℝ)))) ↔ 1 < s := by
  have h (n : ℕ) : Real.exp (-(s * Real.log (n+1:ℝ))) = ((n:ℝ)+1)^(-s) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  simp_rw [h]
  have heq : (fun n : ℕ => ((n:ℝ)+1)^(-s)) =
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-s)) := by
    funext n
    push_cast
    rfl
  rw [heq]
  exact (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-s)) 1).trans
    ((Real.summable_nat_rpow (p := -s)).trans (by constructor <;> intro h <;> linarith))

lemma inner (sigma : ℝ) (m : ℕ) (hs : 0 ≤ sigma) :
    Summable (fun n : ℕ => ‖(Complex.ofReal (Real.exp (-(sigma * Real.log (n+1:ℝ)) -
        (Real.log (n+1:ℝ))^2 / 4))) * ((-Complex.I * (Real.log (n+1:ℝ):ℂ) / 2)^m)‖) := by
  apply ((expo_sum 2).2 (by norm_num)).mul_left (Nat.factorial m : ℝ) |>.of_norm_bounded_eventually_nat
  filter_upwards [log_lim.eventually_ge_atTop 12] with n hn
  let L := Real.log (n+1:ℝ)
  have hL : 0 ≤ Real.log (n+1:ℝ) := by linarith
  have h₁ := Real.pow_div_factorial_le_exp (L/2) (show 0 ≤ L/2 by dsimp [L]; linarith) m
  have h₂ : (L/2)^m ≤ Real.exp (L/2) * Nat.factorial m := (div_le_iff₀ (by positivity)).mp h₁
  simp only [norm_norm, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hL, abs_abs, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), one_mul, Complex.norm_two]
  change Real.exp (-(sigma*L)-L^2/4) * (L/2)^m ≤ (Nat.factorial m:ℝ) * Real.exp (-(2*L))
  calc
    _ ≤ Real.exp (-(sigma*L)-L^2/4) * (Real.exp (L/2) * Nat.factorial m) := by gcongr
    _ = (Nat.factorial m:ℝ) * Real.exp (-(sigma*L)-L^2/4+L/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg hs hL, mul_nonneg (show 0 ≤ L-12 by linarith) hL]

end OMA.P_mo_16456

open OMA.P_mo_16456

theorem OMA.solution : type_of% @OMA.S_mo_16456.main := by
  refine ⟨?_, origin, ⟨gen, term⟩, inner, ⟨normsum, ?_, ?_⟩, ?_⟩
  · intro m x
    constructor
    · have heq : hp (F := ℝ) (m+1) = hermitePoly (m+1) := funext (hp_real (m+1))
      simpa only [heq, hp_real] using (hp_deriv m x)
    · rw [hermitePoly]
      ring
  · simp_rw [fun n => (normsum (1/2) n).tsum_eq, expo_sum]
    norm_num
  · intro sigma hs
    simp_rw [fun n => (normsum sigma n).tsum_eq, expo_sum]
    linarith
  · intro d
    obtain ⟨K,hK⟩ := eventually_atTop.1 (log_lim.eventually_gt_atTop (4*(d:ℝ)))
    refine ⟨K, fun k hk => ?_⟩
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.exp_lt_exp]
    have h := hK k hk
    have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    nlinarith [mul_pos (show 0 < Real.log (k+1:ℝ) - 4*(d:ℝ) by linarith)
      (show 0 < Real.log (k+1:ℝ) by linarith)]
