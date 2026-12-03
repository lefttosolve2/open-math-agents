import OMAStatements.S_mo_378287

open AddCircle MeasureTheory Filter Real Finset
open scoped Topology ENNReal Real

namespace OMA.S_mo_378287

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable abbrev μ : Measure UnitTorus := haarAddCircle

theorem cL1 (f : C(UnitTorus,ℂ)) :
    circleL1 f=∫ t,‖f t‖ ∂μ := by
  rw [circleL1,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f] with t ht
  rw [ht]

theorem c12 (f : C(UnitTorus,ℂ)) :
    circleL1 f ≤ ‖ContinuousMap.toLp 2 μ ℂ f‖ := by
  rw [circleL1,Lp.norm_def,Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)]
  refine ENNReal.toReal_mono (f.memLp (p := 2) μ ℂ).2.ne ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) f.continuous.aestronglyMeasurable

theorem pBb (n a : ℕ) (ha : a ≠ 0) :
    circleL1 (primeBlock n a) ≤ sqrt (n : ℝ) := by
  let k : ℕ → ℤ := fun i => (a : ℤ)*(Nat.nth Nat.Prime i : ℤ)
  have hk : Function.Injective k := by
    intro i j hij
    apply Nat.nth_injective Nat.infinite_setOfPred_prime
    exact_mod_cast mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha) hij
  let v : ℕ → Lp ℂ 2 μ := fun i => fourierLp 2 (k i)
  have hv : Orthonormal ℂ v := (orthonormal_fourier (T := 1)).comp k hk
  apply (c12 _).trans
  change ‖ContinuousMap.toLp 2 μ ℂ (∑ i ∈ range n,fourier (k i))‖ ≤ _
  rw [map_sum]
  change ‖∑ i ∈ range n,v i‖ ≤ _
  have hinner := hv.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (range n)
  have hsquare : ‖∑ i ∈ range n,v i‖ ^ 2=(n : ℝ) := by
    rw [@norm_sq_eq_re_inner ℂ]
    simpa using congrArg Complex.re hinner
  exact ((sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsquare.symm).ge

theorem cSg (i j : ℤ) :
    fourierCoeff (fourier (T := 1) i) j=if j=i then 1 else 0 := by
  rw [← fourierCoeff_toLp,← fourierBasis_repr]
  change (fourierBasis (T := 1)).repr (fourierLp 2 i) j=_
  rw [← coe_fourierBasis,HilbertBasis.repr_self,lp.single_apply]
  split <;> simp_all

theorem dG1 (A : Finset ℕ) (hA : A.Nonempty) :
    1 ≤ circleL1 (frequencySum A) := by
  obtain ⟨a,ha⟩ := hA
  have hc : fourierCoeff (frequencySum A) (a : ℤ)=1 := by
    simp only [frequencySum,ContinuousMap.coe_sum]
    rw [fourierCoeff.sum A (fun b : ℕ => ⇑(fourier (T := 1) (b : ℤ)))
      (fun b _ => memLp_one_iff_integrable.mp
        ((fourier (T := 1) (b : ℤ)).memLp (p := 1) μ ℂ))]
    simp only [Finset.sum_apply,cSg,Int.natCast_inj]
    simp [ha]
  rw [cL1]
  calc
    1=‖fourierCoeff (frequencySum A) (a : ℤ)‖ := by rw [hc,norm_one]
    _ ≤ _ := by
      simpa only [fourierCoeff,norm_smul,fourier_apply,Circle.norm_coe,one_mul] using
        (norm_integral_le_integral_norm (μ := μ)
          (fun t : UnitTorus => fourier (-(a : ℤ)) t • frequencySum A t))

theorem rBd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : PositiveSets m) :
    0 ≤ ratio n A.1 ∧ ratio n A.1 ≤ (m : ℝ) / sqrt n := by
  have hAn : A.val.Nonempty := card_pos.mp (A.property.1.symm ▸ hm)
  have hden := dG1 _ hAn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < sqrt (n : ℝ) := sqrt_pos.2 hn'
  have hnum : circleL1 (∑ a ∈ A.val,primeBlock n a) ≤ (m : ℝ)*sqrt n := by
    simp only [circleL1,map_sum]
    calc
      _ ≤ ∑ a ∈ A.val,‖ContinuousMap.toLp 1 μ ℂ (primeBlock n a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ A.val,sqrt (n : ℝ) :=
        sum_le_sum fun a ha => pBb n a (fun h => A.property.2 (h ▸ ha))
      _=_ := by simp [A.property.1]
  constructor
  · exact div_nonneg (norm_nonneg _) (mul_nonneg hn'.le (zero_le_one.trans hden))
  · calc
      _ ≤ ((m : ℝ)*sqrt n) / (n*circleL1 (frequencySum A.val)) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg hn'.le (zero_le_one.trans hden))
      _ ≤ ((m : ℝ)*sqrt n) / n :=
        div_le_div_of_nonneg_left (by positivity) hn' (by nlinarith)
      _=(m : ℝ) / sqrt n := by
        field_simp
        rw [sq_sqrt hn'.le]

theorem uRb {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    0 ≤ upperRatio n m ∧ upperRatio n m ≤ (m : ℝ) / sqrt n := by
  let A : PositiveSets m :=
    ⟨(range m).image Nat.succ,by simp [card_image_of_injective,Nat.succ_injective],
      by simp⟩
  have bdd : BddAbove (Set.range fun A : PositiveSets m => ratio n A.val) :=
    ⟨_,by
      rintro y ⟨B,hB⟩
      rw [← hB]
      exact (rBd hn hm B).2⟩
  let : Nonempty (PositiveSets m) := ⟨A⟩
  exact ⟨(rBd hn hm A).1.trans (le_ciSup bdd A),
    ciSup_le fun A => (rBd hn hm A).2⟩

end OMA.S_mo_378287

open OMA.S_mo_378287

theorem OMA.solution : type_of% @OMA.S_mo_378287.main := by
  have hs : Tendsto (fun n : ℕ => sqrt (n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => sqrt (sqrt (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp hs
  have hn : ∀ᶠ n : ℕ in atTop,1 ≤ n := eventually_ge_atTop 1
  constructor
  · intro m hm
    have htop : Tendsto (fun n : ℕ => (m : ℝ) / sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · exact hn.mono fun n hn => (uRb hn hm).1
    · exact hn.mono fun n hn => (uRb hn hm).2
  · let f := fun n : ℕ => max 1 ⌊sqrt (sqrt (n : ℝ))⌋₊
    refine ⟨f,fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_,?_⟩
    · exact tendsto_atTop_mono (fun n => le_max_right _ _) (tendsto_nat_floor_atTop.comp hq)
    · have htop : Tendsto (fun n : ℕ => 1 / sqrt (sqrt (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hq
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · exact hn.mono fun n hn => (uRb hn (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))).1
      · filter_upwards [hn] with n hn
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hs1 : 1 ≤ sqrt (n : ℝ) := by simpa using sqrt_le_sqrt h1
        have hq1 : 1 ≤ sqrt (sqrt (n : ℝ)) := by simpa using sqrt_le_sqrt hs1
        have hf : (f n : ℝ) ≤ sqrt (sqrt (n : ℝ)) := by
          change (↑(max 1 ⌊sqrt (sqrt (n : ℝ))⌋₊) : ℝ) ≤ _
          push_cast
          exact max_le hq1 (Nat.floor_le (sqrt_nonneg _))
        have hb := (uRb hn (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 ⌊sqrt (sqrt (n : ℝ))⌋₊))).2
        calc
          _ ≤ (f n : ℝ) / sqrt (n : ℝ) := hb
          _ ≤ sqrt (sqrt (n : ℝ)) / sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right hf (sqrt_nonneg _)
          _=_ := by
            have hne : sqrt (sqrt (n : ℝ)) ≠ 0 := by linarith
            field_simp
            rw [sq_sqrt (sqrt_nonneg _)]
