import OMAStatements.S_mo_416879

open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.S_mo_416879.Disproof
open OMA.S_mo_416879

abbrev E := Domain 1

noncomputable def pr : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

lemma pr_apply (x : E) : pr x = x 0 := rfl

lemma length_coord (α : Fin 1 → ℕ) : (coordinateIndices α).length = α 0 := by
  simp [coordinateIndices, List.finRange_succ]

lemma pd_comp_aux (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (l : List (Fin 1)) (x : E) :
    iteratedFDeriv ℝ l.length (G ∘ pr) x (fun i => EuclideanSpace.single (l.get i) (1:ℝ))
      = iteratedDeriv l.length G (x 0) := by
  rw [pr.iteratedFDeriv_comp_right hG x (by exact_mod_cast le_top), iteratedDeriv_eq_iteratedFDeriv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp [pr, Fin.fin_one_eq_zero]

lemma pd_comp (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (α : Fin 1 → ℕ) (x : E) :
    partialDerivative α (G ∘ pr) x = iteratedDeriv (α 0) G (x 0) := by
  unfold partialDerivative
  simp only
  rw [pd_comp_aux G hG, length_coord]

lemma esup_ge (h : E → ℝ) (hc : Continuous h) (x : E) :
    ENNReal.ofReal |h x| ≤ eLpNorm h ⊤ volume := by
  rw [eLpNorm_exponent_top]
  by_contra hlt
  push Not at hlt
  set U := {y : E | eLpNormEssSup h volume < ‖h y‖ₑ}
  have hU : IsOpen U := isOpen_lt (f := fun _ : E => eLpNormEssSup h volume)
    (g := fun y => ‖h y‖ₑ) continuous_const (continuous_enorm.comp hc)
  have hxU : x ∈ U := by
    change eLpNormEssSup h volume < ‖h x‖ₑ
    rwa [Real.enorm_eq_ofReal_abs]
  have hpos : 0 < volume U := hU.measure_pos volume ⟨x, hxU⟩
  have h0 : volume U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
    simp only [U, Set.mem_ofPred_eq, not_lt]
    exact hy
  exact (ne_of_gt hpos) h0

lemma esup_le (h : E → ℝ) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    eLpNorm h ⊤ volume ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact hC x))

lemma pd_cont (α : Fin 1 → ℕ) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (partialDerivative α f) := by
  unfold partialDerivative
  exact (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).eval_const _

lemma pd_sub (α : Fin 1 → ℕ) (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    partialDerivative α (f - g) x = partialDerivative α f x - partialDerivative α g x := by
  unfold partialDerivative
  simp only
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  rfl

lemma pd_zero (f : E → ℝ) (x : E) : partialDerivative (fun _ => 0) f x = f x := by
  unfold partialDerivative
  have aux : ∀ l : List (Fin 1), l = [] →
      iteratedFDeriv ℝ l.length f x (fun i => EuclideanSpace.single (l.get i) (1:ℝ)) = f x := by
    rintro l rfl; simp [iteratedFDeriv_zero_apply]
  exact aux _ (by simp [coordinateIndices])

noncomputable def v (t : ℝ) : E := EuclideanSpace.single 0 t

lemma v_apply (t : ℝ) : v t 0 = t := by simp [v]
lemma norm_v (t : ℝ) : ‖v t‖ = |t| := by simp [v]
lemma norm_eq_abs0 (x : E) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

noncomputable def bumpE (z : E) : ContDiffBump z := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def bumpS (z : E) : SchwartzMap E ℝ :=
  (bumpE z).hasCompactSupport.toSchwartzMap (bumpE z).contDiff

lemma bumpS_apply (z x : E) : bumpS z x = bumpE z x := rfl

lemma bumpS_one (z x : E) (hx : dist x z ≤ 1) : bumpS z x = 1 := by
  rw [bumpS_apply]; exact (bumpE z).one_of_mem_closedBall (by simpa [bumpE] using hx)

instance instTop : TopologicalSpace (ModeratelyIncreasing 1) := moderateTopology 1

/-- the seminorm -/
noncomputable def sn (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f : E → ℝ) : ENNReal :=
  eLpNorm (fun x => φ x * partialDerivative α f x) ⊤ volume

lemma ball_open (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f : ModeratelyIncreasing 1) (ε : ℝ)
    (hε : 0 < ε) : IsOpen (seminormBall φ α f ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ, α, f, ε, hε, rfl⟩

lemma sn_ge (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    ENNReal.ofReal |φ x * partialDerivative α f x| ≤ sn φ α f :=
  esup_ge _ (φ.continuous.mul (pd_cont α f hf)) x

instance t1 : T1Space (ModeratelyIncreasing 1) := by
  rw [t1Space_iff_exists_open]
  intro x y hxy
  have : ∃ z, x.val z ≠ y.val z := by
    by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
  obtain ⟨z, hz⟩ := this
  refine ⟨seminormBall (bumpS z) (fun _ => 0) x |y.val z - x.val z|,
    ball_open _ _ _ _ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))), ?_, ?_⟩
  · show eLpNorm _ ⊤ volume < _
    have : (fun w => bumpS z w * partialDerivative (fun _ => 0) (x.val - x.val) w) = 0 := by
      funext w; simp [pd_zero]
    rw [this, eLpNorm_zero]
    exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hz)))
  · show ¬ (eLpNorm _ ⊤ volume < _)
    rw [not_lt]
    have := sn_ge (bumpS z) (fun _ => 0) (y.val - x.val) (y.2.1.sub x.2.1) z
    rw [pd_zero, bumpS_one z z (by simp), one_mul] at this
    exact this

noncomputable def ψ1 : ContDiffBump (0:ℝ) := ⟨1/4, 1/3, by norm_num, by norm_num⟩

lemma ψ1_zero : ψ1 0 = 1 := ψ1.one_of_mem_closedBall (by simp [ψ1])

lemma ψ1_bound (m : ℕ) : ∃ B, ∀ t, |iteratedDeriv m ψ1 t| ≤ B := by
  obtain ⟨B, hB⟩ := (ψ1.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    (ψ1.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨B, fun t => ?_⟩
  have := hB t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
  exact this

lemma ψ1_vanish (m : ℕ) (t : ℝ) (ht : 1/3 < |t|) : iteratedDeriv m ψ1 t = 0 := by
  have h1 : t ∉ tsupport ψ1 := by
    rw [ψ1.tsupport_eq]; simp [ψ1]; linarith
  have h2 : iteratedFDeriv ℝ m ψ1 t = 0 := by
    by_contra h
    exact h1 (support_iteratedFDeriv_subset m h)
  rw [iteratedDeriv_eq_iteratedFDeriv, h2]; rfl

lemma sinD (m : ℕ) : (iteratedDeriv m Real.sin = Real.sin ∧ iteratedDeriv m Real.cos = Real.cos) ∨
    (iteratedDeriv m Real.sin = Real.cos ∧ iteratedDeriv m Real.cos = -Real.sin) ∨
    (iteratedDeriv m Real.sin = -Real.sin ∧ iteratedDeriv m Real.cos = -Real.cos) ∨
    (iteratedDeriv m Real.sin = -Real.cos ∧ iteratedDeriv m Real.cos = Real.sin) := by
  induction m with
  | zero => left; simp
  | succ n ih =>
    rw [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · right; left; simp
    · right; right; left; simp
    · right; right; right; simp
    · left; simp

lemma sinD_le (m : ℕ) (x : ℝ) : |iteratedDeriv m Real.sin x| ≤ 1 := by
  rcases sinD m with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
    simp [Real.abs_sin_le_one, Real.abs_cos_le_one]

lemma sinD_ge (m : ℕ) : 1 ≤ |iteratedDeriv m Real.sin 0| + |iteratedDeriv m Real.sin (Real.pi/2)| := by
  rcases sinD m with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp

noncomputable def T (n : ℕ) : ℝ := (n:ℝ) + 3
def I (n : ℕ) : ℕ := (Nat.unpair n).1

lemma T_ge (n : ℕ) : 3 ≤ T n := by unfold T; have := n.cast_nonneg (α := ℝ); linarith

noncomputable def G (n : ℕ) (t : ℝ) : ℝ :=
  (T n ^ I n)⁻¹ * Real.sin (T n * t) + T n ^ (I n + 3) * ψ1 (t - T n)

lemma G_smooth (n : ℕ) : ContDiff ℝ ∞ (G n) := by
  unfold G
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (ψ1.contDiff.comp (contDiff_id.sub contDiff_const)))

lemma dG (n m : ℕ) (t : ℝ) : iteratedDeriv m (G n) t =
    (T n ^ I n)⁻¹ * (T n ^ m * iteratedDeriv m Real.sin (T n * t)) +
      T n ^ (I n + 3) * iteratedDeriv m ψ1 (t - T n) := by
  have e : G n = (fun t => (T n ^ I n)⁻¹ * Real.sin (T n * t)) +
      (fun t => T n ^ (I n + 3) * ψ1 (t - T n)) := rfl
  have h1 : ContDiffAt ℝ m (fun t => (T n ^ I n)⁻¹ * Real.sin (T n * t)) t :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have h2 : ContDiffAt ℝ m (fun t => T n ^ (I n + 3) * ψ1 (t - T n)) t :=
    (contDiff_const.mul (ψ1.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt
  rw [e, iteratedDeriv_add h1 h2]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_sin, iteratedDeriv_comp_sub_const]

lemma mod_of (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hb : ∀ m, ∃ C, ∀ t, |iteratedDeriv m F t| ≤ C) :
    ContDiff ℝ ∞ (F ∘ pr) ∧ ∀ α : Fin 1 → ℕ, ∃ N : ℕ,
      eLpNorm (fun x => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ N * partialDerivative α (F ∘ pr) x)
        ⊤ volume < ⊤ := by
  refine ⟨hF.comp pr.contDiff, fun α => ⟨0, ?_⟩⟩
  obtain ⟨C, hC⟩ := hb (α 0)
  refine lt_of_le_of_lt (esup_le _ C (fun x => ?_)) ENNReal.ofReal_lt_top
  rw [pow_zero, one_mul, pd_comp F hF]
  exact hC _

lemma G_bdd (n m : ℕ) : ∃ C, ∀ t, |iteratedDeriv m (G n) t| ≤ C := by
  obtain ⟨B, hB⟩ := ψ1_bound m
  have hT := T_ge n
  refine ⟨(T n ^ I n)⁻¹ * (T n ^ m * 1) + T n ^ (I n + 3) * B, fun t => ?_⟩
  rw [dG]
  have hp1 : 0 ≤ (T n ^ I n)⁻¹ := by positivity
  have hp2 : 0 ≤ T n ^ m := by positivity
  have hp3 : 0 ≤ T n ^ (I n + 3) := by positivity
  calc _ ≤ |(T n ^ I n)⁻¹ * (T n ^ m * iteratedDeriv m Real.sin (T n * t))| +
        |T n ^ (I n + 3) * iteratedDeriv m (ψ1) (t - T n)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2, abs_of_nonneg hp3]
      gcongr
      · exact sinD_le _ _
      · exact hB _

noncomputable def g (n : ℕ) : ModeratelyIncreasing 1 :=
  ⟨G n ∘ pr, mod_of (G n) (G_smooth n) (G_bdd n)⟩

noncomputable def z0 : ModeratelyIncreasing 1 :=
  ⟨(fun _ => (0:ℝ)) ∘ pr, mod_of _ contDiff_const (fun m => ⟨0, fun t => by
    rw [iteratedDeriv_const]; split_ifs <;> simp⟩)⟩

lemma pd_g (n : ℕ) (α : Fin 1 → ℕ) (x : E) :
    partialDerivative α (g n).val x = iteratedDeriv (α 0) (G n) (x 0) :=
  pd_comp _ (G_smooth n) α x

lemma sn_fin (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (c : ModeratelyIncreasing 1) :
    sn φ α c.val < ⊤ := by
  obtain ⟨N, hN⟩ := c.2.2 α
  set K := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ
  have key : ∀ x : E, ‖φ x * partialDerivative α c.val x‖ ≤
      K * ‖(Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ N * partialDerivative α c.val x‖ := by
    intro x
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
      le_rfl le_rfl φ x
    rw [norm_iteratedFDeriv_zero] at h1
    have hs : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg x]
    have h2 : Real.sqrt (1 + ‖x‖ ^ 2) ^ N * ‖φ x‖ ≤ K :=
      le_trans (by gcongr) h1
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hs.le]
    have hpow : 0 < Real.sqrt (1 + ‖x‖ ^ 2) ^ N := pow_pos hs N
    calc ‖φ x‖ * ‖partialDerivative α c.val x‖
        = (Real.sqrt (1 + ‖x‖ ^ 2) ^ N * ‖φ x‖) *
          ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ N * ‖partialDerivative α c.val x‖) := by
          rw [inv_pow]; field_simp
      _ ≤ K * ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ N * ‖partialDerivative α c.val x‖) := by
          gcongr
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (Filter.Eventually.of_forall key) ⊤
  exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)

lemma sn_tri (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f h : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) : sn φ α f ≤ sn φ α (f - h) + sn φ α h := by
  unfold sn
  have e : (fun x => φ x * partialDerivative α f x) =
      (fun x => φ x * partialDerivative α (f - h) x) + (fun x => φ x * partialDerivative α h x) := by
    funext x; simp only [Pi.add_apply]; rw [pd_sub α f h hf hh]; ring
  rw [e]
  exact eLpNorm_add_le
    ((φ.continuous.mul (pd_cont α _ (hf.sub hh))).aestronglyMeasurable)
    ((φ.continuous.mul (pd_cont α _ hh)).aestronglyMeasurable) le_top

lemma bdd_compact (K : Set (ModeratelyIncreasing 1)) (hK : IsCompact K) (φ : SchwartzMap E ℝ)
    (α : Fin 1 → ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ c ∈ K, sn φ α c.val ≤ ENNReal.ofReal R := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun c => seminormBall φ α c 1) (fun c _ => by
    refine (ball_open φ α c 1 one_pos).mem_nhds ?_
    show eLpNorm _ ⊤ volume < _
    have : (fun w => φ w * partialDerivative α (c.val - c.val) w) = 0 := by
      funext w
      rw [pd_sub α _ _ c.2.1 c.2.1]; simp
    rw [this, eLpNorm_zero]; simp)
  refine ⟨1 + ∑ c ∈ t, (sn φ α c.val).toReal, by positivity, fun c' hc' => ?_⟩
  obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.mp (ht hc')
  have h1 : sn φ α (c'.val - c.val) < ENNReal.ofReal 1 := hc
  have h2 := sn_tri φ α c'.val c.val c'.2.1 c.2.1
  have h3 : sn φ α c.val = ENNReal.ofReal (sn φ α c.val).toReal :=
    (ENNReal.ofReal_toReal (sn_fin φ α c).ne).symm
  have h4 : (sn φ α c.val).toReal ≤ ∑ c ∈ t, (sn φ α c.val).toReal := by
    classical
    rw [← Finset.add_sum_erase t _ hct]
    have : 0 ≤ ∑ x ∈ t.erase c, (sn φ α x.val).toReal :=
      Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    linarith
  calc sn φ α c'.val ≤ ENNReal.ofReal 1 + ENNReal.ofReal (sn φ α c.val).toReal := by
        rw [← h3]; exact h2.trans (add_le_add_left h1.le _)
    _ = ENNReal.ofReal (1 + (sn φ α c.val).toReal) := (ENNReal.ofReal_add zero_le_one
        ENNReal.toReal_nonneg).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

lemma phi_le0 (φ : SchwartzMap E ℝ) (x : E) : |φ x| ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
  have := SchwartzMap.le_seminorm ℝ 0 0 φ x
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

lemma phi_lek (φ : SchwartzMap E ℝ) (k : ℕ) (x : E) :
    |x 0| ^ k * |φ x| ≤ SchwartzMap.seminorm ℝ k 0 φ := by
  have := SchwartzMap.le_seminorm ℝ k 0 φ x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_eq_abs0] at this

lemma pt_est (φ : SchwartzMap E ℝ) (m i n : ℕ) (hi : m + 1 ≤ i) (hn : I n = i) (B : ℝ)
    (hB : ∀ t, |iteratedDeriv m ψ1 t| ≤ B) (x : E) :
    |φ x * iteratedDeriv m (G n) (x 0)| ≤
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (i+4) 0 φ * 2 ^ (i+4) * B) / T n := by
  set t := x 0 with ht
  set C := SchwartzMap.seminorm ℝ (i+4) 0 φ
  set Φ := SchwartzMap.seminorm ℝ 0 0 φ
  have hφ0 : |φ x| ≤ Φ := phi_le0 φ x
  have hC : |t| ^ (i+4) * |φ x| ≤ C := phi_lek φ (i+4) x
  have hC0 : 0 ≤ C := apply_nonneg _ _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hT : 3 ≤ T n := T_ge n
  have hTpos : 0 < T n := by linarith
  rw [dG, hn, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [add_div]
  gcongr
  · -- first term
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow, abs_pow, abs_of_pos hTpos]
    have h1 : (T n ^ i)⁻¹ * T n ^ m ≤ 1 / T n := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hTpos, one_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) hi
    have h2 := sinD_le m (T n * t)
    calc |φ x| * ((T n ^ i)⁻¹ * (T n ^ m * |iteratedDeriv m Real.sin (T n * t)|))
        = |φ x| * ((T n ^ i)⁻¹ * T n ^ m) * |iteratedDeriv m Real.sin (T n * t)| := by ring
      _ ≤ Φ * (1 / T n) * 1 := by gcongr
      _ = Φ / T n := by ring
  · by_cases hcl : |t - T n| ≤ 1/3
    · have htT : T n / 2 ≤ |t| := by
        have := abs_sub_abs_le_abs_sub (T n) t
        rw [abs_sub_comm] at hcl
        rw [abs_of_pos hTpos] at this
        linarith
      have hpow : (T n / 2) ^ (i+4) * |φ x| ≤ C :=
        le_trans (by gcongr) hC
      have key : |φ x| * T n ^ (i+4) ≤ C * 2 ^ (i+4) := by
        rw [div_pow] at hpow
        have h2 : (0:ℝ) < 2 ^ (i+4) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ h2] at hpow
        linarith
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hTpos, le_div_iff₀ hTpos]
      calc |φ x| * (T n ^ (i + 3) * |iteratedDeriv m (↑ψ1) (t - T n)|) * T n
          ≤ |φ x| * (T n ^ (i + 3) * B) * T n := by gcongr; exact hB _
        _ = (|φ x| * T n ^ (i+4)) * B := by ring
        _ ≤ C * 2 ^ (i+4) * B := by gcongr
    · push Not at hcl
      rw [ψ1_vanish m _ hcl]
      simp only [mul_zero, abs_zero]
      positivity

lemma I_pair (i j : ℕ) : I (Nat.pair i j) = i := by simp [I, Nat.unpair_pair]

lemma T_pair (i j : ℕ) : (j:ℝ) + 3 ≤ T (Nat.pair i j) := by
  unfold T
  have : (j:ℝ) ≤ (Nat.pair i j : ℝ) := by exact_mod_cast Nat.right_le_pair i j
  linarith

lemma closure_est (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, sn φ α (g (Nat.pair i j)).val ≤ ENNReal.ofReal δ := by
  filter_upwards [eventually_ge_atTop (α 0 + 1)] with i hi
  obtain ⟨B, hB⟩ := ψ1_bound (α 0)
  set K := SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (i+4) 0 φ * 2 ^ (i+4) * B
  obtain ⟨j0, hj0⟩ := exists_nat_gt (K / δ)
  filter_upwards [eventually_ge_atTop j0] with j hj
  have hT := T_pair i j
  have hTpos : 0 < T (Nat.pair i j) := by linarith [T_ge (Nat.pair i j)]
  calc sn φ α (g (Nat.pair i j)).val ≤ ENNReal.ofReal (K / T (Nat.pair i j)) := by
        unfold sn
        refine esup_le _ _ (fun x => ?_)
        rw [pd_g]
        exact pt_est φ (α 0) i _ hi (I_pair i j) B hB x
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hTpos]
        rw [div_lt_iff₀ hδ] at hj0
        have : (j0:ℝ) ≤ j := by exact_mod_cast hj
        nlinarith

lemma curry_neBot : (atTop.curry atTop : Filter (ℕ × ℕ)).NeBot := by
  refine ⟨fun h => ?_⟩
  have hmem : ∀ᶠ x in (atTop.curry atTop : Filter (ℕ × ℕ)), x ∈ (∅ : Set (ℕ × ℕ)) := by
    rw [h]; exact Filter.eventually_bot
  rw [Filter.eventually_curry_iff] at hmem
  obtain ⟨a, ha⟩ := hmem.exists
  obtain ⟨b, hb⟩ := ha.exists
  exact hb

lemma mem_ball_iff (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f w : ModeratelyIncreasing 1) (ε : ℝ) :
    w ∈ seminormBall φ α f ε ↔ sn φ α (w.val - f.val) < ENNReal.ofReal ε := Iff.rfl

lemma z0_closure : z0 ∈ closure (Set.range g) := by
  have ht : Tendsto (fun p : ℕ × ℕ => g (Nat.pair p.1 p.2)) (atTop.curry atTop) (𝓝 z0) := by
    show Tendsto _ _ (@nhds _ (TopologicalSpace.generateFrom _) _)
    rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
    rintro s ⟨φ, α, f, ε, hε, rfl⟩ hz
    have hz' : sn φ α (z0.val - f.val) < ENNReal.ofReal ε := (mem_ball_iff _ _ _ _ _).mp hz
    obtain ⟨r, hr, hr2⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hz'
    have hev := closure_est φ α (r : ℝ) (by exact_mod_cast hr)
    refine Filter.eventually_curry_iff.mpr ?_
    filter_upwards [hev] with i hi
    filter_upwards [hi] with j hj
    rw [mem_ball_iff]
    have e : (g (Nat.pair i j)).val - f.val - (z0.val - f.val) = (g (Nat.pair i j)).val := by
      funext x; simp [z0]
    have h1 := sn_tri φ α ((g (Nat.pair i j)).val - f.val) (z0.val - f.val)
      ((g _).2.1.sub f.2.1) (z0.2.1.sub f.2.1)
    rw [e] at h1
    calc _ ≤ _ := h1
      _ ≤ (r : ENNReal) + sn φ α (z0.val - f.val) := by
          gcongr; simpa using hj
      _ < _ := by rw [add_comm]; exact hr2
  have := curry_neBot
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun p => ⟨_, rfl⟩))

noncomputable def ψE : ContDiffBump (0:E) := ⟨1/4, 1/3, by norm_num, by norm_num⟩

lemma ψE_bound (k : ℕ) : ∃ B, ∀ y, ‖iteratedFDeriv ℝ k ψE y‖ ≤ B :=
  (ψE.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (ψE.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))

lemma ψE_vanish (k : ℕ) (y : E) (h : 1/3 < ‖y‖) : iteratedFDeriv ℝ k ψE y = 0 := by
  have h1 : y ∉ tsupport ψE := by
    rw [ψE.tsupport_eq]; simp [ψE]; linarith
  by_contra h2
  exact h1 (support_iteratedFDeriv_subset k h2)

lemma ψE_vanish0 (y : E) (h : 1/3 < ‖y‖) : ψE y = 0 :=
  ψE.zero_of_le_dist (by simp [ψE]; linarith)

lemma ψE_zero : ψE 0 = 1 := ψE.one_of_mem_closedBall (by simp [ψE])

lemma v_sub (a b : ℝ) : v a - v b = v (a - b) := by
  ext i; fin_cases i; simp [v]

lemma vsep (n m : ℕ) (h : n ≠ m) : 1 ≤ ‖v (T n) - v (T m)‖ := by
  rw [v_sub, norm_v]
  unfold T
  have : (1:ℝ) ≤ |(n:ℝ) - m| := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [abs_sub_comm, abs_of_pos (by exact_mod_cast (sub_pos.mpr (by exact_mod_cast h : (n:ℝ) < m)))]
      have : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith
    · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (m:ℝ) < n))]
      have : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
  have e : (n:ℝ) + 3 - (m + 3) = n - m := by ring
  rw [e]; exact this

lemma far (n m : ℕ) (h : n ≠ m) (x : E) (hx : ‖x - v (T m)‖ ≤ 1/3) : 1/3 < ‖x - v (T n)‖ := by
  have h1 := vsep n m h
  have h2 : ‖v (T n) - v (T m)‖ ≤ ‖x - v (T n)‖ + ‖x - v (T m)‖ := by
    calc ‖v (T n) - v (T m)‖ = ‖(x - v (T m)) - (x - v (T n))‖ := by congr 1; abel
      _ ≤ ‖x - v (T m)‖ + ‖x - v (T n)‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

noncomputable def term (c : ℕ → ℝ) (n : ℕ) (x : E) : ℝ := c n • ψE (x - v (T n))

lemma shift_smooth (a : E) : ContDiff ℝ ∞ (fun y => ψE (y - a)) :=
  ψE.contDiff.comp (contDiff_id.sub contDiff_const)

lemma term_smooth (c : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (term c n) :=
  (shift_smooth _).const_smul (c n)

lemma term_deriv (c : ℕ → ℝ) (n k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (term c n) x = c n • iteratedFDeriv ℝ k ψE (x - v (T n)) := by
  unfold term
  have h : ContDiffAt ℝ k (fun y => ψE (y - v (T n))) x :=
    ((shift_smooth _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' h,
    iteratedFDeriv_comp_sub (f := fun y => ψE y)]

lemma term_bound (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (B : ℕ → ℝ)
    (hB : ∀ k y, ‖iteratedFDeriv ℝ k ψE y‖ ≤ B k) (k n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (term c n) x‖ ≤ c n * B k := by
  rw [term_deriv, norm_smul, Real.norm_of_nonneg (hc0 n)]
  exact mul_le_mul_of_nonneg_left (hB _ _) (hc0 n)

noncomputable def Φfun (c : ℕ → ℝ) (x : E) : ℝ := ∑' n, term c n x

section
variable (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hcs : Summable c)
  (hdec : ∀ k : ℕ, ∃ K, ∀ n, (2 * T n) ^ k * c n ≤ K)
include hc0 hcs

lemma Φ_smooth : ContDiff ℝ ∞ (Φfun c) := by
  choose B hB using ψE_bound
  exact contDiff_tsum (f := term c) (v := fun k n => c n * B k) (fun n => term_smooth c n)
    (fun k _ => hcs.mul_right (B k)) (fun k n x _ => term_bound c hc0 B hB k n x)

lemma Φ_deriv (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (Φfun c) x = ∑' n, iteratedFDeriv ℝ k (term c n) x := by
  choose B hB using ψE_bound
  exact iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (f := term c) (v := fun k n => c n * B k)
    (fun n => term_smooth c n)
    (fun k _ => hcs.mul_right (B k)) (fun k n x _ => term_bound c hc0 B hB k n x)
    le_top x

include hdec in
lemma Φ_decay (k r : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ r (Φfun c) x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hdec k
  choose B hB using ψE_bound
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (pow_nonneg (by linarith [T_ge 0]) _) (hc0 0)) (hK 0)
  have hB0 : 0 ≤ B r := le_trans (norm_nonneg _) (hB r 0)
  refine ⟨K * B r, fun x => ?_⟩
  rw [Φ_deriv c hc0 hcs]
  by_cases h : ∃ m, ‖x - v (T m)‖ ≤ 1/3
  · obtain ⟨m, hm⟩ := h
    rw [tsum_eq_single m (fun n hn => by
      rw [term_deriv, ψE_vanish _ _ (far n m hn x hm), smul_zero])]
    have hx : ‖x‖ ≤ 2 * T m := by
      have h1 : ‖x‖ ≤ ‖x - v (T m)‖ + ‖v (T m)‖ := norm_le_norm_sub_add x (v (T m))
      rw [norm_v, abs_of_pos (by linarith [T_ge m])] at h1
      linarith [T_ge m]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ r (term c m) x‖ ≤ (2 * T m) ^ k * (c m * B r) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k)
            (term_bound c hc0 B hB r m x) (norm_nonneg _) (pow_nonneg (by linarith [T_ge m]) _)
      _ = ((2 * T m) ^ k * c m) * B r := by ring
      _ ≤ K * B r := by gcongr; exact hK m
  · push Not at h
    have : ∀ n, iteratedFDeriv ℝ r (term c n) x = 0 := fun n => by
      rw [term_deriv, ψE_vanish _ _ (h n), smul_zero]
    simp only [this, tsum_zero, norm_zero, mul_zero]
    positivity

include hdec in
noncomputable def Φ : SchwartzMap E ℝ where
  toFun := Φfun c
  smooth' := Φ_smooth c hc0 hcs
  decay' := Φ_decay c hc0 hcs hdec

include hdec in
lemma Φ_apply (x : E) : Φ c hc0 hcs hdec x = Φfun c x := rfl

omit hc0 hcs in
lemma Φfun_v (m : ℕ) : Φfun c (v (T m)) = c m := by
  unfold Φfun
  rw [tsum_eq_single m (fun n hn => by
    unfold term
    rw [ψE_vanish0 _ (by linarith [vsep m n (Ne.symm hn)]), smul_zero])]
  unfold term
  rw [sub_self, ψE_zero, smul_eq_mul, mul_one]

end

lemma G_at_T (n : ℕ) : T n - 1 ≤ (T n ^ (I n + 2))⁻¹ * G n (T n) ∧
    T n ^ (I n + 3) - 1 ≤ G n (T n) := by
  have hT := T_ge n
  have hTpos : 0 < T n := by linarith
  have hG : G n (T n) = (T n ^ I n)⁻¹ * Real.sin (T n * T n) + T n ^ (I n + 3) := by
    unfold G; rw [sub_self, ψ1_zero, mul_one]
  have hinv : (T n ^ I n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hinv0 : 0 ≤ (T n ^ I n)⁻¹ := by positivity
  have hs : |(T n ^ I n)⁻¹ * Real.sin (T n * T n)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hinv0]
    calc _ ≤ 1 * 1 := mul_le_mul hinv (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : T n ^ (I n + 3) - 1 ≤ G n (T n) := by
    rw [hG]; linarith [neg_abs_le ((T n ^ I n)⁻¹ * Real.sin (T n * T n))]
  refine ⟨?_, h2⟩
  have hc0 : 0 ≤ (T n ^ (I n + 2))⁻¹ := by positivity
  have hc1 : (T n ^ (I n + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have e : (T n ^ (I n + 2))⁻¹ * T n ^ (I n + 3) = T n := by
    rw [show I n + 3 = (I n + 2) + 1 by omega, pow_succ (T n) (I n + 2), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  calc T n - 1 ≤ (T n ^ (I n + 2))⁻¹ * T n ^ (I n + 3) - (T n ^ (I n + 2))⁻¹ := by
        rw [e]; linarith
    _ = (T n ^ (I n + 2))⁻¹ * (T n ^ (I n + 3) - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc0

lemma case_A (K : Set (ModeratelyIncreasing 1)) (hK : IsCompact K) (M : ℕ)
    (hM : {n | g n ∈ K ∧ I n ≤ M}.Infinite) : False := by
  obtain ⟨R, hR0, hR⟩ := bdd_compact K hK (bumpS 0) (fun _ => M + 1)
  obtain ⟨n, ⟨hnK, hnM⟩, hn⟩ := hM.exists_gt ⌈2 * R⌉₊
  have hT := T_ge n
  have hTpos : 0 < T n := by linarith
  have hTR : 2 * R < T n := by
    have := Nat.le_ceil (2 * R)
    have h2 : (⌈2 * R⌉₊ : ℝ) < n := by exact_mod_cast hn
    unfold T; linarith
  -- lower bound at points
  have low : ∀ t : ℝ, |t| ≤ 1 → |t - T n| > 1/3 →
      T n * |iteratedDeriv (M+1) Real.sin (T n * t)| ≤ R := by
    intro t ht1 ht2
    have h1 := sn_ge (bumpS 0) (fun _ => M + 1) (g n).val (g n).2.1 (v t)
    rw [pd_g, bumpS_one 0 (v t) (by rw [dist_zero_right, norm_v]; exact ht1), one_mul,
      v_apply, dG, ψ1_vanish _ _ ht2, mul_zero, add_zero] at h1
    have h2 := (h1.trans (hR _ hnK))
    rw [ENNReal.ofReal_le_ofReal_iff hR0] at h2
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)] at h2
    have h3 : T n ≤ (T n ^ I n)⁻¹ * T n ^ (M + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc T n * |iteratedDeriv (M+1) Real.sin (T n * t)|
        ≤ (T n ^ I n)⁻¹ * T n ^ (M + 1) * |iteratedDeriv (M+1) Real.sin (T n * t)| := by
          gcongr
      _ = _ := by ring
      _ ≤ R := h2
  have hpi : Real.pi / 2 / T n ≤ 1 := by
    rw [div_le_one hTpos]; linarith [Real.pi_le_four]
  have hpi0 : 0 ≤ Real.pi / 2 / T n := by positivity
  have l1 := low 0 (by simp) (by rw [zero_sub, abs_neg, abs_of_pos hTpos]; linarith)
  have l2 := low (Real.pi / 2 / T n) (by rw [abs_of_nonneg hpi0]; exact hpi)
    (by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  rw [mul_zero] at l1
  rw [mul_div_cancel₀ _ hTpos.ne'] at l2
  have := sinD_ge (M+1)
  nlinarith

lemma case_B (K : Set (ModeratelyIncreasing 1)) (hK : IsCompact K)
    (hS : {n | g n ∈ K}.Infinite) (hfin : ∀ M, {n | g n ∈ K ∧ I n ≤ M}.Finite) : False := by
  classical
  let c : ℕ → ℝ := fun n => if g n ∈ K then (T n ^ (I n + 2))⁻¹ else 0
  have hTpos : ∀ n, 0 < T n := fun n => by linarith [T_ge n]
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    simp only [c]; split_ifs
    · exact inv_nonneg.mpr (pow_nonneg (hTpos n).le _)
    · exact le_rfl
  have hc2 : ∀ n, c n ≤ (T n ^ 2)⁻¹ := fun n => by
    simp only [c]; split_ifs
    · exact inv_anti₀ (pow_pos (hTpos n) 2) (pow_le_pow_right₀ (by linarith [T_ge n]) (by omega))
    · positivity
  have hcs : Summable c := by
    refine Summable.of_nonneg_of_le hc0 hc2 ?_
    have h := (summable_nat_add_iff 3).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine h.congr (fun n => ?_)
    simp [T]
  have hdec : ∀ k : ℕ, ∃ Kb, ∀ n, (2 * T n) ^ k * c n ≤ Kb := by
    intro k
    let F := (hfin k).toFinset
    refine ⟨2 ^ k + ∑ n ∈ F, (2 * T n) ^ k * c n, fun n => ?_⟩
    have hsum0 : 0 ≤ ∑ n ∈ F, (2 * T n) ^ k * c n :=
      Finset.sum_nonneg (fun n _ => mul_nonneg (pow_nonneg (by linarith [hTpos n]) _) (hc0 n))
    by_cases hn : g n ∈ K
    · by_cases hk : I n ≤ k
      · have hmem : n ∈ F := by simp [F, hn, hk]
        have : (2 * T n) ^ k * c n ≤ ∑ n ∈ F, (2 * T n) ^ k * c n := by
          rw [← Finset.add_sum_erase F _ hmem]
          have : 0 ≤ ∑ x ∈ F.erase n, (2 * T x) ^ k * c x :=
            Finset.sum_nonneg (fun m _ => mul_nonneg (pow_nonneg (by linarith [hTpos m]) _) (hc0 m))
          linarith
        have : (0:ℝ) ≤ 2 ^ k := by positivity
        linarith
      · push Not at hk
        have hcn : c n = (T n ^ (I n + 2))⁻¹ := by simp [c, hn]
        rw [hcn, mul_pow, mul_assoc]
        have : T n ^ k * (T n ^ (I n + 2))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (pow_pos (hTpos n) _)]
          exact pow_le_pow_right₀ (by linarith [T_ge n]) (by omega)
        have h2 : (2:ℝ) ^ k * (T n ^ k * (T n ^ (I n + 2))⁻¹) ≤ 2 ^ k * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
    · have hcn : c n = 0 := by simp [c, hn]
      rw [hcn, mul_zero]; positivity
  let φ := Φ c hc0 hcs hdec
  obtain ⟨R, hR0, hR⟩ := bdd_compact K hK φ (fun _ => 0)
  obtain ⟨n, hnK, hn⟩ := hS.exists_gt ⌈R⌉₊
  have hTR : R + 1 < T n := by
    have := Nat.le_ceil R
    have h2 : (⌈R⌉₊ : ℝ) < n := by exact_mod_cast hn
    unfold T; linarith
  have h1 := sn_ge φ (fun _ => 0) (g n).val (g n).2.1 (v (T n))
  rw [pd_zero] at h1
  have hφv : φ (v (T n)) = c n := by
    show Φfun c (v (T n)) = c n
    exact Φfun_v c n
  have hgv : (g n).val (v (T n)) = G n (T n) := by
    show G n (pr (v (T n))) = G n (T n)
    rw [pr_apply, v_apply]
  rw [hφv, hgv] at h1
  have hnK' : g n ∈ K := hnK
  have hcn : c n = (T n ^ (I n + 2))⁻¹ := by simp only [c, if_pos hnK']
  rw [hcn] at h1
  have h2 := h1.trans (hR _ hnK')
  rw [ENNReal.ofReal_le_ofReal_iff hR0] at h2
  have h3 := (G_at_T n).1
  have h4 := le_abs_self ((T n ^ (I n + 2))⁻¹ * G n (T n))
  linarith

lemma S_finite (K : Set (ModeratelyIncreasing 1)) (hK : IsCompact K) : {n | g n ∈ K}.Finite := by
  by_contra hS
  by_cases hA : ∃ M, {n | g n ∈ K ∧ I n ≤ M}.Infinite
  · obtain ⟨M, hM⟩ := hA
    exact case_A K hK M hM
  · push Not at hA
    exact case_B K hK hS hA

lemma g_ne_z0 (n : ℕ) : g n ≠ z0 := by
  intro h
  have := congrArg (fun w : ModeratelyIncreasing 1 => w.val (v (T n))) h
  have hgv : (g n).val (v (T n)) = G n (T n) := by
    show G n (pr (v (T n))) = G n (T n)
    rw [pr_apply, v_apply]
  have hz : z0.val (v (T n)) = 0 := rfl
  rw [hgv, hz] at this
  have h2 := (G_at_T n).2
  have h3 : T n ≤ T n ^ (I n + 3) := le_self_pow₀ (by linarith [T_ge n]) (by omega)
  linarith [T_ge n]

lemma test_cg (X : Type) [TopologicalSpace X] [CompactlyGeneratedSpace X] (s : Set X)
  (h : ∀ ⦃K⦄, IsCompact K → IsClosed (s ∩ K)) : IsClosed s := CompactlyGeneratedSpace.isClosed h

end OMA.S_mo_416879.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416879.main) := by
  intro h
  have hcg : CompactlyGeneratedSpace (OMA.S_mo_416879.ModeratelyIncreasing 1) := h 1
  have hcl : IsClosed (Set.range OMA.S_mo_416879.Disproof.g) := by
    refine CompactlyGeneratedSpace.isClosed (fun K hK => ?_)
    have e : Set.range OMA.S_mo_416879.Disproof.g ∩ K =
        OMA.S_mo_416879.Disproof.g '' {n | OMA.S_mo_416879.Disproof.g n ∈ K} := by
      ext w; constructor
      · rintro ⟨⟨n, rfl⟩, hw⟩; exact ⟨n, hw, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, rfl⟩, hn⟩
    rw [e]
    exact ((OMA.S_mo_416879.Disproof.S_finite K hK).image _).isClosed
  have hz := OMA.S_mo_416879.Disproof.z0_closure
  rw [hcl.closure_eq] at hz
  obtain ⟨n, hn⟩ := hz
  exact OMA.S_mo_416879.Disproof.g_ne_z0 n hn
