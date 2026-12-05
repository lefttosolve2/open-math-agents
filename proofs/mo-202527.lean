import OMAStatements.S_mo_202527

noncomputable section
open Set Filter MeasureTheory AddCircle UnitAddTorus
open scoped Topology ComplexConjugate ContDiff
namespace OMA.S_mo_202527

def modeIndex : ℕ ≃ (Fin 2 → ℤ) := Classical.choice inferInstance

def freq (n : ℕ) : ℤ := (n:ℤ)+1

def extract (m : ℤ) : C(Target,ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 m).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ))

theorem extract_apply (m : ℤ) (f : C(Target,ℂ)) : extract m f = fourierCoeff f m := by
  change fourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f) m = _
  rw [fourierBasis_repr,fourierCoeff_toLp]

theorem extract_mode (a b : ℤ) : extract a (fourier b) = if a=b then 1 else 0 := by
  rw [extract_apply,fourierCoeff_fourier]
  split_ifs with h
  · simp [h]
  · exact Pi.single_eq_of_ne h _

theorem source_unique (f : C(Source,ℂ)) (h : ∀ n : ℕ, mFourierCoeff f (modeIndex n)=0) : f=0 := by
  have hz (k : Fin 2 → ℤ) : mFourierCoeff f k = 0 := by simpa using h (modeIndex.symm k)
  have hsum : Summable (mFourierCoeff f) := by simpa [funext hz] using (summable_zero : Summable (fun _ : Fin 2 → ℤ => (0:ℂ)))
  have hval := hasSum_mFourier_series_of_summable hsum
  have hs : HasSum (fun _ : Fin 2 → ℤ => (0:C(Source,ℂ))) f := hval.congr_fun (fun i => by
    rw [hz i]; ext x; simp)
  exact hs.unique hasSum_zero

def factor (n : ℕ) (x : Source) : ℂ := mFourier (-modeIndex n) x

def harmonic (n : ℕ) (x : Source) : C(Target,ℂ) :=
  factor n x • fourier (freq n) + conj (factor n x) • fourier (-freq n)

def slice (w : ℕ → ℝ) (x : Source) : C(Target,ℂ) :=
  1 + ∑' n, (w n : ℂ) • harmonic n x

theorem harmonic_norm (n : ℕ) (x : Source) : ‖harmonic n x‖ ≤ 2 := by
  have hb : ‖factor n x‖ ≤ 1 := (mFourier (-modeIndex n)).norm_coe_le_norm x |>.trans_eq mFourier_norm
  unfold harmonic
  apply (norm_add_le _ _).trans
  simp only [norm_smul,fourier_norm,mul_one,RCLike.norm_conj]
  linarith

theorem slice_summable (w : ℕ → ℝ) (hw : Summable (fun n => ‖w n‖)) (x : Source) :
    Summable (fun n => (w n : ℂ) • harmonic n x) := by
  apply Summable.of_norm_bounded (g:=fun n => ‖w n‖*2) (hw.mul_right 2)
  intro n
  simp only [norm_smul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (harmonic_norm n x) (norm_nonneg _)

theorem recover_harmonic (j n : ℕ) (x : Source) : extract (freq j) (harmonic n x) =
    if j=n then factor n x else 0 := by
  simp only [harmonic,map_add,map_smul,extract_mode,smul_eq_mul]
  have hn : freq j ≠ -freq n := by unfold freq; omega
  rw [if_neg hn,mul_zero,add_zero]
  by_cases h : j=n
  · subst n; simp
  · rw [if_neg h,if_neg (by unfold freq; omega),mul_zero]

theorem slice_coeff (w : ℕ → ℝ) (hw : Summable (fun n => ‖w n‖)) (x : Source) (j : ℕ) :
    extract (freq j) (slice w x) = (w j:ℂ)*factor j x := by
  have h0 : (1 : C(Target,ℂ)) = fourier (0:ℤ) := by ext t; simp [fourier_zero]
  have hn : freq j ≠ 0 := by unfold freq; omega
  unfold slice
  rw [map_add,h0,extract_mode,if_neg hn,zero_add]
  have h := (extract (freq j)).hasSum (slice_summable w hw x).hasSum
  rw [← h.tsum_eq,tsum_eq_single j]
  · simp [recover_harmonic,smul_eq_mul]
  · intro b hb
    simp [recover_harmonic,Ne.symm hb]

def wave (n : ℕ) (z : Source × Target) : ℝ :=
  (factor n z.1 * fourier (freq n) z.2).re

def density (w : ℕ → ℝ) (z : Source × Target) : ℝ := 1 + ∑' n, w n * 2 * wave n z

def angle (n : ℕ) : Cover →L[ℝ] ℝ :=
  (2*Real.pi) • (((freq n:ℝ) • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ) -
    ∑ i : Fin 2, (modeIndex n i : ℝ) •
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ))

theorem wave_lift (n : ℕ) (u : Cover) : wave n (quotient u) = Real.cos (angle n u) := by
  unfold wave factor quotient mFourier
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_two,Pi.neg_apply,fourier_coe_apply,
    Complex.ofReal_one,div_one,← Complex.exp_add]
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  simp [angle,Fin.sum_univ_two,smul_eq_mul]
  ring

theorem harmonic_eq (n : ℕ) (x : Source) (t : Target) :
    harmonic n x t = ((2*wave n (x,t) : ℝ):ℂ) := by
  change factor n x * fourier (freq n) t + conj (factor n x) * fourier (-freq n) t = _
  rw [fourier_neg,← map_mul]
  exact Complex.add_conj _

theorem abs_wave (n : ℕ) (z : Source × Target) : |wave n z| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have hx : ‖factor n z.1‖ ≤ 1 := (mFourier (-modeIndex n)).norm_coe_le_norm _ |>.trans_eq mFourier_norm
  have ht : ‖fourier (freq n) z.2‖ ≤ 1 := (fourier (freq n)).norm_coe_le_norm _ |>.trans_eq (fourier_norm _)
  nlinarith [mul_le_mul hx ht (norm_nonneg _) zero_le_one]

theorem wave_continuous (n : ℕ) : Continuous (wave n) :=
  Complex.continuous_re.comp (((mFourier (-modeIndex n)).continuous.comp continuous_fst).mul
    ((fourier (freq n)).continuous.comp continuous_snd))

def tiny (n : ℕ) := (1/2:ℝ)^n / 16

def weights (n : ℕ) := tiny n / (1+‖angle n‖)^n

theorem tiny_sum : HasSum tiny (1/8:ℝ) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).div_const 16
  unfold tiny
  norm_num at h ⊢
  exact h

theorem weights_pos (n : ℕ) : 0 < weights n := by unfold weights tiny; positivity

theorem weight_pow (i n : ℕ) (h : i ≤ n) :
    weights n * ‖angle n‖^i ≤ tiny n := by
  have hs : 1 ≤ 1+‖angle n‖ := by linarith [norm_nonneg (angle n)]
  have hb : ‖angle n‖^i ≤ (1+‖angle n‖)^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans (pow_le_pow_right₀ hs h)
  have hc := mul_le_mul_of_nonneg_left hb (weights_pos n).le
  have hd : (1+‖angle n‖)^n ≠ 0 := by positivity
  simpa [weights,div_mul_cancel₀ _ hd] using hc

theorem weight_le (n : ℕ) : weights n ≤ tiny n := by simpa using weight_pow 0 n (Nat.zero_le _)

theorem weight_summable : Summable (fun n => ‖weights n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs,abs_of_pos (weights_pos n)] using weight_le n) tiny_sum.summable

theorem bound_term (n : ℕ) (z : Source × Target) : ‖weights n*2*wave n z‖ ≤ tiny n*2 := by
  rw [norm_mul,Real.norm_eq_abs (weights n*2),abs_of_pos (mul_pos (weights_pos n) (by norm_num))]
  calc
    _ ≤ (weights n*2)*1 := mul_le_mul_of_nonneg_left (abs_wave n z) (by positivity [weights_pos n])
    _ ≤ _ := by simp [weight_le n]

theorem density_cont_pos : Continuous (density weights) ∧ ∀ z, 0 < density weights z := by
  have hsum := tiny_sum.summable.mul_right 2
  constructor
  · exact continuous_const.add (continuous_tsum (fun n => continuous_const.mul (wave_continuous n)) hsum bound_term)
  · intro z
    have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => bound_term n z) hsum
    have hb := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => bound_term n z) hsum)
    rw [(tiny_sum.mul_right 2).tsum_eq] at hb
    rw [Real.norm_eq_abs] at hb
    unfold density
    linarith [(abs_le.mp hb).1]

theorem cos_bound (L : Cover →L[ℝ] ℝ) (k : ℕ) (u : Cover) :
    ‖iteratedFDeriv ℝ k (Real.cos ∘ L) u‖ ≤ ‖L‖^k := by
  rw [L.iteratedFDeriv_comp_right Real.contDiff_cos u (le_refl (k:WithTop ℕ∞))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (Real.abs_iteratedDeriv_cos_le_one _ _)

theorem density_smooth : ContDiff ℝ ∞ (fun u : Cover => density weights (quotient u)) := by
  simp only [density,wave_lift]
  apply contDiff_const.add
  apply contDiff_tsum_of_eventually (v:=fun _ n => tiny n*2)
  · intro n; exact contDiff_const.mul (Real.contDiff_cos.comp (angle n).contDiff)
  · intro k _; exact tiny_sum.summable.mul_right 2
  · intro k _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with n hn
    intro x
    change ‖iteratedFDeriv ℝ k (fun y => (weights n*2) • (Real.cos ∘ angle n) y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((Real.contDiff_cos.comp (angle n).contDiff).contDiffAt),
      norm_smul,Real.norm_eq_abs (weights n*2),abs_of_pos (mul_pos (weights_pos n) (by norm_num))]
    have h := mul_le_mul_of_nonneg_left (cos_bound (angle n) k x) (mul_nonneg (weights_pos n).le (by norm_num : (0:ℝ) ≤ 2))
    nlinarith [weight_pow k n hn]

theorem density_slice (x : Source) (t : Target) : (density weights (x,t):ℂ) = slice weights x t := by
  have h := (ContinuousMap.evalCLM ℂ t).hasSum (slice_summable weights weight_summable x).hasSum
  change _ = 1 + (∑' n, (weights n : ℂ) • harmonic n x) t
  simp only [density,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_tsum]
  congr 1
  rw [← show ∑' n, ((weights n : ℂ) • harmonic n x) t = (∑' n, (weights n : ℂ) • harmonic n x) t from h.tsum_eq]
  apply tsum_congr
  intro n
  change ((weights n*2*wave n (x,t):ℝ):ℂ) = (weights n:ℂ)*harmonic n x t
  rw [harmonic_eq]; push_cast; ring

theorem read_mode (f : C(Source,ℂ)) (j : ℕ) :
    pairing (density weights) f (fourier (-freq j)) =
      (weights j:ℂ)*mFourierCoeff f (modeIndex j) := by
  let H := fun z : Source × Target => f z.1 * (fourier (-freq j) z.2 * (density weights z:ℂ))
  have hc : Continuous H := (f.continuous.comp continuous_fst).mul
    (((fourier (-freq j)).continuous.comp continuous_snd).mul (Complex.continuous_ofReal.comp density_cont_pos.1))
  change (∫ z, H z ∂sourceHaar.prod haarAddCircle) = _
  rw [integral_prod H (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)),mFourierCoeff,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ t, f x * (fourier (-freq j) t * (density weights (x,t):ℂ)) ∂haarAddCircle) =
    (weights j:ℂ)*(mFourier (-modeIndex j) x * f x)
  rw [integral_const_mul]
  simp_rw [density_slice]
  change f x * fourierCoeff (slice weights x) (freq j) = _
  rw [←extract_apply,slice_coeff weights weight_summable]
  unfold factor; ring

theorem character_smooth (n : ℤ) : ContDiff ℝ ∞ (fun y : ℝ => fourier n (y:Target)) := by
  simp_rw [fourier_coe_apply]
  apply ContDiff.cexp
  have hh : ContDiff ℝ ∞ (fun y : ℝ => (y:ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul hh).div_const _

theorem full : ∃ K : Source × Target → ℝ,
    Continuous K ∧ (∀ z, 0 < K z) ∧ ContDiff ℝ ∞ (fun u : Cover => K (quotient u)) ∧
    ∀ f : C(Source,ℂ),
      (∀ g : C(Target,ℂ), ContDiff ℝ ∞ (fun y : ℝ => g (y:Target)) → pairing K f g = 0) →
      f = 0 := by
  refine ⟨density weights,density_cont_pos.1,density_cont_pos.2,density_smooth,?_⟩
  intro f h; apply source_unique
  intro j
  have eq := h (fourier (-freq j)) (character_smooth _)
  rw [read_mode] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (weights_pos j).ne')

end OMA.S_mo_202527

theorem OMA.solution : type_of% @OMA.S_mo_202527.main := by
  exact OMA.S_mo_202527.full
