import OMAStatements.S_mo_359756

namespace Dipoles
open MeasureTheory OMA.S_mo_359756 Set Filter
open scoped Topology Interval ENNReal
abbrev Plane := E 2
noncomputable abbrev Field := Lp Plane 1 (volume : Measure Plane)
abbrev T := TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤
noncomputable abbrev pt (t : ℝ) : Plane := EuclideanSpace.single 0 t
def Rep (a b : ℝ) (u : Field) : Prop := ∀ φ : T, testPairing φ u = φ (pt b) - φ (pt a)
noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable def J (ρ : Plane → ℝ) (w : ℝ × Plane) : Plane := (w.1 ^ 2)⁻¹ • (ρ (w.1⁻¹ • w.2) • (w.1⁻¹ • w.2))
lemma dimPlane : Module.finrank ℝ Plane = 2 := by simp [Plane,E]
lemma rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F) {t : ℝ} (ht : 0 < t) :
    ∫ x, (t^2)⁻¹ • f (t⁻¹ • x) = ∫ x, f x := by
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume f ht.le, dimPlane, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
lemma Jnorm (ρ : Plane → ℝ) {t : ℝ} (ht : 0 < t) : ∫ x, ‖J ρ (t,x)‖ = ∫ x, ‖ρ x • x‖ := by
  simpa only [J, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹), smul_eq_mul] using rescale (fun x => ‖ρ x • x‖) ht
lemma Jint (ρ : Plane → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ) : Integrable (J ρ) (μ.prod volume) := by
  have hf : Integrable (fun x => ρ x • x) := (hc.smul continuous_id).integrable_of_hasCompactSupport hs.smul_right
  apply (integrable_prod_iff (f := J ρ) (by unfold J; fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc] with t ht
    have hi := (integrable_comp_smul_iff (volume : Measure Plane) (fun x => ρ x • x) (inv_ne_zero ht.1.ne')).mpr hf
    exact hi.smul (t^2)⁻¹
  · apply (integrable_const (μ := μ) (∫ x, ‖ρ x • x‖)).congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc] with t ht using (Jnorm ρ ht.1).symm
lemma Jtest (ρ : Plane → ℝ) (φ : T) {t : ℝ} (ht : 0 < t) :
    ∫ x, fderiv ℝ (φ : Plane → ℝ) x (J ρ (t,x)) = ∫ z, ρ z * fderiv ℝ (φ : Plane → ℝ) (t • z) z := by
  simpa only [J,map_smul,RingHom.id_apply,smul_eq_mul,smul_inv_smul₀ ht.ne'] using rescale (fun z => ρ z * fderiv ℝ (φ : Plane → ℝ) (t • z) z) ht
lemma pairing_eq (φ : T) (u : Field) : testPairing φ u = ∫ x, fderiv ℝ (φ : Plane → ℝ) x (u x) := by
  unfold testPairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hmem : MemLp (fderiv ℝ (φ : Plane → ℝ)) ⊤ (volume : Measure Plane) :=
    (φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv ℝ)
  filter_upwards [hmem.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.id_apply, hx]
lemma radial (ρ : Plane → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ) :
    ∃ q : Field, ‖q‖ ≤ ∫ z, ‖ρ z • z‖ ∧ ∀ φ : T, testPairing φ q = ∫ z, ρ z * (φ z - φ 0) := by
  let g (x : Plane) := ∫ t, J ρ (t,x) ∂μ
  have hi := Jint ρ hc hs
  have hg : Integrable g := hi.integral_prod_right
  refine ⟨hg.toL1 g, ?_, ?_⟩
  · rw [L1.norm_of_fun_eq_integral_norm]
    calc
      _ ≤ ∫ x, ∫ t, ‖J ρ (t,x)‖ ∂μ := integral_mono hg.norm hi.norm.integral_prod_right fun _ => norm_integral_le_integral_norm _
      _ = ∫ t, (∫ x, ‖J ρ (t,x)‖) ∂μ := integral_integral_swap (f := fun x t => ‖J ρ (t,x)‖) hi.norm.swap
      _ = _ := by
        rw [show (∫ t, (∫ x, ‖J ρ (t,x)‖) ∂μ) = ∫ _t, (∫ x, ‖ρ x • x‖) ∂μ from integral_congr_ae ?_]
        · simp [μ]
        · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc] with t ht using Jnorm ρ ht.1
  · intro φ
    let D := fderiv ℝ (φ : Plane → ℝ)
    have hD : Continuous D := φ.contDiff.continuous_fderiv (by simp)
    obtain ⟨B,hB⟩ := ((φ.hasCompactSupport.fderiv ℝ).isCompact_range hD).isBounded.exists_norm_le
    have hb (x y : Plane) : ‖D x y‖ ≤ B * ‖y‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB _ ⟨x,rfl⟩) (norm_nonneg _))
    have h₁ : Integrable (fun w : ℝ × Plane => D w.2 (J ρ w)) (μ.prod volume) := by
      apply (hi.norm.const_mul B).mono' (by have hc' := hD.measurable; unfold J; fun_prop)
      exact .of_forall fun w => hb _ _
    have h₂ : Integrable (fun w : ℝ × Plane => ρ w.2 * D (w.1 • w.2) w.2) (μ.prod volume) := by
      have hv : Integrable (fun x => ρ x • x) := (hc.smul continuous_id).integrable_of_hasCompactSupport hs.smul_right
      apply ((hv.norm.const_mul B).comp_snd μ).mono' (by fun_prop)
      filter_upwards [] with w
      simpa only [map_smul, RingHom.id_apply, smul_eq_mul] using hb (w.1 • w.2) (ρ w.2 • w.2)
    rw [pairing_eq]
    calc
      _ = ∫ x, ∫ t, D x (J ρ (t,x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toL1,hi.prod_left_ae] with x hx hix
        rw [hx]
        exact ((D x).integral_comp_comm hix).symm
      _ = ∫ t, (∫ x, D x (J ρ (t,x))) ∂μ := integral_integral_swap (f := fun x t => D x (J ρ (t,x))) h₁.swap
      _ = ∫ t, (∫ z, ρ z * D (t • z) z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc] with t ht using Jtest ρ φ ht.1
      _ = ∫ z, ∫ t, ρ z * D (t • z) z ∂μ := integral_integral_swap (f := fun t z => ρ z * D (t • z) z) h₂
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [integral_const_mul]
        congr 1
        change (∫ t in Ioc 0 1, D (t • z) z) = _
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have hh (t : ℝ) : HasDerivAt (fun t : ℝ => φ (t • z)) (D (t • z) z) t := by
          have h := (φ.contDiff.differentiable (by simp) (t • z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
          simp only [one_smul, id_eq, Function.comp_def] at h
          exact h
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) ((show Continuous (fun t : ℝ => D (t • z) z) by fun_prop).intervalIntegrable 0 1)
lemma radial_at (a : Plane) (ρ : Plane → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ) :
    ∃ q : Field, ‖q‖ ≤ ∫ z, ‖ρ z • (z-a)‖ ∧ ∀ φ : T, testPairing φ q = ∫ z, ρ z * (φ z - φ a) := by
  obtain ⟨q,hq,h⟩ := radial (fun z => ρ (z+a)) (hc.comp (continuous_id.add_const a)) (hs.comp_homeomorph (Homeomorph.addRight a))
  let mp := measurePreserving_add_right (volume : Measure Plane) (-a)
  let Q := Lp.compMeasurePreserving (fun x => x + -a) mp q
  refine ⟨Q, ?_, ?_⟩
  · rw [Lp.norm_compMeasurePreserving]
    refine hq.trans_eq ?_
    simpa using integral_add_right_eq_self (μ := volume) (fun z : Plane => ‖ρ z • (z-a)‖) a
  · intro φ
    let ψ : T := ⟨fun z => φ (z+a), φ.contDiff.comp (contDiff_id.add contDiff_const), φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a), by simp⟩
    have hder (z : Plane) : fderiv ℝ (ψ : Plane → ℝ) z = fderiv ℝ (φ : Plane → ℝ) (z+a) := fderiv_comp_add_right a
    have hi : testPairing φ Q = testPairing ψ q := by
      rw [pairing_eq,pairing_eq]
      simp_rw [hder]
      calc
        _ = ∫ z, fderiv ℝ (φ : Plane → ℝ) z (q (z + -a)) := integral_congr_ae ((Lp.coeFn_compMeasurePreserving q mp).mono fun x hx => congrArg _ hx)
        _ = _ := by simpa using (integral_add_right_eq_self (μ := volume) (fun z : Plane => fderiv ℝ (φ : Plane → ℝ) z (q (z + -a))) a).symm
    rw [hi,h]
    change (∫ z, ρ (z+a) * (φ (z+a) - φ (0+a))) = _
    rw [zero_add]
    exact integral_add_right_eq_self (μ := volume) (fun z : Plane => ρ z * (φ z - φ a)) a
lemma dipoleNorm (a b : ℝ) : ∃ q : Field, ‖q‖ ≤ 3 * |b-a| ∧ Rep a b q := by
  by_cases heq : b = a
  · subst b; exact ⟨0, by simp, by intro φ; simp⟩
  let d := |b-a|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr heq)
  let f : ContDiffBump (pt a) := ⟨d / 2, d, by positivity, by linarith⟩
  let ρ := f.normed volume
  have hm : ∫ z, ρ z = 1 := f.integral_normed
  obtain ⟨qa,ha,hfa⟩ := radial_at (pt a) ρ f.continuous_normed f.hasCompactSupport_normed
  obtain ⟨qb,hb,hfb⟩ := radial_at (pt b) ρ f.continuous_normed f.hasCompactSupport_normed
  refine ⟨qa-qb, ?_, ?_⟩
  · have hbound (p : Plane) : (∫ z, ‖ρ z • (z-p)‖) ≤ d + ‖pt a - p‖ := by
      calc
        _ ≤ ∫ z, ρ z * (d + ‖pt a - p‖) := by
          apply integral_mono
          · exact (f.continuous_normed.smul (continuous_id.sub continuous_const)).norm.integrable_of_hasCompactSupport (f.hasCompactSupport_normed.smul_right.norm)
          · exact f.integrable_normed.mul_const _
          · intro z
            change ‖ρ z • (z-p)‖ ≤ ρ z * _
            rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f.nonneg_normed z)]
            change ρ z * ‖z-p‖ ≤ ρ z * _
            by_cases hz : ρ z = 0
            · simp [hz]
            · have hdist : ‖z - pt a‖ < d := by
                have hm : z ∈ Function.support ρ := hz
                rw [show Function.support ρ = Metric.ball (pt a) d from f.support_normed_eq] at hm
                exact Metric.mem_ball.mp hm
              exact mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub z (pt a) p).trans (add_le_add hdist.le le_rfl)) (f.nonneg_normed z)
        _ = _ := by rw [integral_mul_const,hm,one_mul]
    have hh : ‖pt a - pt b‖ = d := by rw [← dist_eq_norm]; simp [pt,EuclideanSpace.single,Real.dist_eq,d,abs_sub_comm]
    linarith [norm_sub_le qa qb,hbound (pt a),hbound (pt b),show ‖pt a - pt a‖ = 0 by simp]
  · intro φ
    rw [map_sub,hfa,hfb]
    have hInt p : Integrable (fun z : Plane => ρ z * (φ z - φ p)) := (f.continuous_normed.mul (φ.continuous.sub continuous_const)).integrable_of_hasCompactSupport f.hasCompactSupport_normed.mul_right
    rw [← integral_sub (hInt _) (hInt _)]
    calc
      _ = ∫ z, ρ z * (φ (pt b) - φ (pt a)) := integral_congr_ae (.of_forall fun z => by ring)
      _ = _ := by rw [integral_mul_const,hm,one_mul]
lemma finiteLift (s : Finset ℝ) : ∃ f : ℝ → Field, (∀ t, Rep 0 t (f t)) ∧ ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ 3 * |x-y| := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    choose q hq hr using dipoleNorm 0
    exact ⟨q,hr,by simp⟩
  | insert a s ha ih =>
    obtain ⟨f,hf,hl⟩ := ih
    obtain hs | hs := s.eq_empty_or_nonempty
    · subst s; exact ⟨f,hf,by simp⟩
    let b := s.max' hs
    have hb : b ∈ s := s.max'_mem _
    obtain ⟨q,hq,hr⟩ := dipoleNorm b a
    let g (t : ℝ) := if t = a then f b + q else f t
    have hga : g a = f b + q := if_pos rfl
    have hgs (x) (hx : x ∈ s) : g x = f x := if_neg (ha x hx).ne
    have hnew (x) (hx : x ∈ s) : ‖g a - g x‖ ≤ 3 * |a-x| := by
      rw [hga, hgs x hx, show f b + q - f x = q + (f b - f x) by abel]
      have h₁ := hl b hb x hx
      have h₂ := s.le_max' x hx
      have h₃ := ha b hb
      rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at h₁
      rw [abs_of_nonneg (sub_nonneg.mpr h₃.le)] at hq
      rw [abs_of_nonneg (sub_nonneg.mpr (ha x hx).le)]
      linarith [norm_add_le q (f b - f x)]
    refine ⟨g, ?_, ?_⟩
    · intro t
      by_cases ht : t = a
      · subst t; intro φ; rw [hga,map_add,hf b φ,hr φ]; ring
      · simpa [g,ht] using hf t
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with he | hxs <;> rcases Finset.mem_insert.mp hy with he' | hys
      · simp [he,he']
      · rw [he]; exact hnew _ hys
      · rw [he',norm_sub_rev,abs_sub_comm]; exact hnew _ hxs
      · rw [hgs x hxs,hgs y hys]; exact hl x hxs y hys

abbrev Idx := Finset ℝ
noncomputable abbrev U : Ultrafilter Idx := Ultrafilter.of atTop
abbrev DD (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := StrongDual ℝ (StrongDual ℝ Y)
lemma scalarLimit (a : Idx → ℝ) (C : ℝ) (h : ∀ᶠ n in (U : Filter Idx), ‖a n‖ ≤ C) :
    Tendsto a (U : Filter Idx) (𝓝 (limUnder (U : Filter Idx) a)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds' (U.map a) (by
    change ∀ᶠ n in (U : Filter Idx), a n ∈ Metric.closedBall 0 C
    simpa [Metric.mem_closedBall] using h)
  exact ⟨x, hx⟩
lemma weakLimit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : Idx → Y) (C : ℝ) (ha : ∀ᶠ n in (U : Filter Idx), ‖a n‖ ≤ C) :
    ∃ z : DD Y, ∀ f : StrongDual ℝ Y, Tendsto (fun n => f (a n)) (U : Filter Idx) (𝓝 (z f)) := by
  let v (f : StrongDual ℝ Y) := limUnder (U : Filter Idx) (fun n => f (a n))
  have b (f : StrongDual ℝ Y) : ∀ᶠ n in (U : Filter Idx), ‖f (a n)‖ ≤ ‖f‖ * C := ha.mono fun n hn => (f.le_opNorm (a n)).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hv (f : StrongDual ℝ Y) := scalarLimit _ _ (b f)
  let l : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    { toFun := v
      map_add' := fun f g => tendsto_nhds_unique (hv (f+g)) ((hv f).add (hv g))
      map_smul' := fun c f => tendsto_nhds_unique (hv (c • f)) (tendsto_const_nhds.smul (hv f)) }
  refine ⟨l.mkContinuous C (fun f => ?_), hv⟩
  change ‖v f‖ ≤ C * ‖f‖
  rw [mul_comm]
  exact le_of_tendsto_of_tendsto (hv f).norm tendsto_const_nhds (b f)
lemma bounded {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Y →L[ℝ] Z) : ∃ M : ℝ, 0 < M ∧ ∀ z, ‖P z‖ ≤ M * ‖z‖ := P.bound
lemma map_three {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Y →L[ℝ] Z) (x y z : Y) : P (x-y-z) = P x - P y - P z := by simp
lemma glue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Submodule ℝ X)
    (P : DD S →L[ℝ] S) (hP : Function.LeftInverse P (NormedSpace.inclusionInDoubleDual ℝ S))
    (a : ℝ → Idx → X) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ t n, a t n - a t ∅ ∈ S)
    (hb : ∀ t, ∃ B : ℝ, ∀ᶠ n in (U : Filter Idx), ‖a t n‖ ≤ B) (hd : ∀ s t, ∀ᶠ n in atTop, ‖a s n - a t n‖ ≤ C * |s-t|) :
    ∃ (u : ℝ → X) (K : ℝ), (∀ t, u t - a t ∅ ∈ S) ∧ ∀ s t, ‖u s - u t‖ ≤ K * |s-t| := by
  obtain ⟨M,hM,hPM⟩ := bounded (Y := DD S) (Z := ↥S) P
  let r (t : ℝ) (n : Idx) : S := ⟨a t n - a t ∅, ha t n⟩
  have lims (t : ℝ) : ∃ z : DD S, ∀ f : StrongDual ℝ S, Tendsto (fun n => f (r t n)) (U : Filter Idx) (𝓝 (z f)) := by
    obtain ⟨B,hB⟩ := hb t
    apply weakLimit _ (B + ‖a t ∅‖)
    exact hB.mono fun n hn => (norm_sub_le _ _).trans (add_le_add hn le_rfl)
  choose z hz using lims
  refine ⟨fun t => a t ∅ + (P (z t) : X), C + M * (2*C), ?_, ?_⟩
  · intro t; simp
  · intro s t
    have he : ∀ᶠ n in (U : Filter Idx), ‖a s n - a t n‖ ≤ C * |s-t| := (hd s t).filter_mono (Ultrafilter.of_le _)
    obtain ⟨m,hm⟩ := he.exists
    let c := r s m - r t m
    let j := NormedSpace.inclusionInDoubleDual ℝ S
    let w := z s - z t - j c
    have hw : ‖w‖ ≤ 2*C*|s-t| := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro f
      have hlim : Tendsto (fun n => f (r s n - r t n - c)) (U : Filter Idx) (𝓝 (w f)) := by
        simpa [w,j,map_sub] using (((hz s f).sub (hz t f)).sub (tendsto_const_nhds (x := f c)))
      apply le_of_tendsto_of_tendsto hlim.norm tendsto_const_nhds
      filter_upwards [he] with n hn
      have heq : ((r s n - r t n - c : S) : X) = (a s n - a t n) - (a s m - a t m) := by dsimp [c,r]; abel
      have hv : ‖r s n - r t n - c‖ ≤ 2*C*|s-t| := by
        change ‖((r s n - r t n - c : S) : X)‖ ≤ _
        rw [heq]
        linarith [norm_sub_le (a s n - a t n) (a s m - a t m)]
      rw [mul_comm (2*C*|s-t|)]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg f))
    have hPw : P w = P (z s) - P (z t) - c :=
      (map_three (Y := DD S) (Z := ↥S) P (z s) (z t) (j c)).trans (congrArg (P (z s) - P (z t) - ·) (hP c))
    have heq : a s ∅ + (P (z s) : X) - (a t ∅ + (P (z t) : X)) = (a s m - a t m) + (P w : X) := by
      rw [hPw]
      change _ = _ + ((P (z s) : X) - (P (z t) : X) - ((a s m - a s ∅) - (a t m - a t ∅)))
      abel
    rw [heq]
    calc
      _ ≤ ‖a s m - a t m‖ + ‖P w‖ := norm_add_le _ _
      _ ≤ C * |s-t| + M * (2*C*|s-t|) := add_le_add hm ((hPM w).trans (mul_le_mul_of_nonneg_left hw hM.le))
      _ = _ := by ring
lemma fromProj (P : StrongDual ℝ (StrongDual ℝ (N 2)) →L[ℝ] N 2) (hP : Function.LeftInverse P (NormedSpace.inclusionInDoubleDual ℝ (N 2))) : ∃ (u : ℝ → Field) (K : ℝ), (∀ t, Rep 0 t (u t)) ∧ ∀ s t, ‖u s - u t‖ ≤ K * |s-t| := by
  classical
  choose f hf hr using finiteLift
  let a (t : ℝ) (n : Idx) := f n t - f n 0
  have ha (t : ℝ) (n : Idx) : Rep 0 t (a t n) := by intro φ; dsimp [a]; rw [map_sub,hf n t φ,hf n 0 φ]; ring
  have hm (t : ℝ) (n : Idx) : a t n - a t ∅ ∈ N 2 := by rw [N, Submodule.mem_iInf]; intro φ; change testPairing φ _ = 0; rw [map_sub,ha t n φ,ha t ∅ φ, sub_self]
  have hb (t : ℝ) : ∃ B : ℝ, ∀ᶠ n in (U : Filter Idx), ‖a t n‖ ≤ B := by
    refine ⟨3 * |t|, Eventually.filter_mono (Ultrafilter.of_le _) ?_⟩
    filter_upwards [eventually_ge_atTop ({t,0} : Finset ℝ)] with n hn
    simpa [a] using hr n t (hn (by simp)) 0 (hn (by simp))
  have hd (s t : ℝ) : ∀ᶠ n in atTop, ‖a s n - a t n‖ ≤ 3 * |s-t| := by
    filter_upwards [eventually_ge_atTop ({s,t} : Finset ℝ)] with n hn
    simpa only [a,sub_sub_sub_cancel_right] using hr n s (hn (by simp)) t (hn (by simp))
  obtain ⟨u,K,hu,hK⟩ := glue _ P hP a 3 (by norm_num) hm hb hd
  refine ⟨u,K,?_,hK⟩
  intro t φ
  have hmem := hu t
  rw [N, Submodule.mem_iInf] at hmem
  have hk := hmem φ
  change testPairing φ (u t - a t ∅) = 0 at hk
  rw [map_sub, ha t ∅ φ] at hk
  exact sub_eq_zero.mp hk

noncomputable def d (n k : ℕ) : ℝ := k / (2 : ℝ)^n
noncomputable abbrev strip (n : ℕ) := {x : Plane | |x 1| ≤ (1/2:ℝ)^n}
noncomputable def mass (u : ℝ → Field) (n : ℕ) (x : Plane) : ℝ≥0∞ := ∑ k ∈ Finset.range (2^n), ‖u (d n (k+1)) x - u (d n k) x‖ₑ
lemma pair_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i = ∑ i ∈ Finset.range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; abel
lemma mass_mono (u : ℝ → Field) (x : Plane) : Monotone (fun n => mass u n x) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mass
  rw [pow_succ',pair_sum]
  apply Finset.sum_le_sum
  intro k hk
  have h0 : d (n+1) (2*k) = d n k := by simp [d,pow_succ]; ring
  have h2 : d (n+1) (2*k+1+1) = d n (k+1) := by simp [d,pow_succ]; ring
  rw [h0, h2]
  calc
    _ = ‖(u (d (n+1) (2*k+1)) x - u (d n k) x) + (u (d n (k+1)) x - u (d (n+1) (2*k+1)) x)‖ₑ := by congr 1; abel
    _ ≤ _ := enorm_add_le _ _
lemma mass_sum_bound (u : ℝ → Field) (K : ℝ) (hu : ∀ s t, ‖u s - u t‖ ≤ K * |s-t|) (n : ℕ) :
    ∫⁻ x, mass u n x ≤ ENNReal.ofReal K := by
  simp only [mass]
  rw [lintegral_finsetSum]
  · have inc (k : ℕ) : ∫⁻ x, ‖u (d n (k+1)) x - u (d n k) x‖ₑ ≤ ENNReal.ofReal (K / 2^n) := by
      let v := u (d n (k+1)) - u (d n k)
      have hv : ∫⁻ x, ‖u (d n (k+1)) x - u (d n k) x‖ₑ = ‖v‖ₑ := by
        rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm]
        exact lintegral_congr_ae ((Lp.coeFn_sub _ _).mono fun x hx => congrArg enorm hx.symm)
      rw [hv, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have h := hu (d n (k+1)) (d n k)
      have diff : d n (k+1) - d n k = 1 / (2:ℝ)^n := by simp [d]; ring
      rw [diff,abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv,v] using h
    calc
      _ ≤ ∑ _k ∈ Finset.range (2^n), ENNReal.ofReal (K / 2^n) := Finset.sum_le_sum fun k _ => inc k
      _ = ENNReal.ofReal K := by
        simp [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2^n)]
        rw [mul_comm,ENNReal.div_mul_cancel (by positivity) (by finiteness)]
  · intro k hk
    fun_prop
lemma strip_meas (n : ℕ) : MeasurableSet (strip n) := by
  apply measurableSet_le _ measurable_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.abs
lemma iInter_strip_null : volume (⋂ n, strip n) = 0 := by
  let S := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).ker
  have h : S ≠ ⊤ := by
    intro h
    have : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S := h.symm ▸ Submodule.mem_top
    simpa [S, EuclideanSpace.single,PiLp.single_apply] using this
  apply measure_mono_null _ (Measure.addHaar_submodule volume S h)
  intro x hx
  change x 1 = 0
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact Eventually.of_forall (Set.mem_iInter.mp hx)
lemma mass_vanish (u : ℝ → Field) (K : ℝ) (hK : ∀ s t, ‖u s - u t‖ ≤ K * |s-t|) :
    Tendsto (fun n => ∫⁻ x in strip n, mass u n x) atTop (𝓝 0) := by
  let F := fun x => ⨆ n, mass u n x
  let ν := volume.withDensity F
  have htotal : ∫⁻ x, F x < ⊤ := by
    change (∫⁻ x, ⨆ n, mass u n x) < ⊤
    rw [lintegral_iSup' _ (.of_forall (mass_mono u))]
    · exact lt_of_le_of_lt (iSup_le (mass_sum_bound u K hK)) ENNReal.ofReal_lt_top
    · intro n
      unfold mass
      fun_prop
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν] using htotal⟩
  have hz : ν (⋂ n, strip n) = 0 := withDensity_absolutelyContinuous _ _ iInter_strip_null
  have hm : Antitone strip := by
    intro n m h x hx
    exact (show |x 1| ≤ (1/2:ℝ)^m from hx).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  have hlim : Tendsto (fun n => ν (strip n)) atTop (𝓝 0) := by
    rw [← hz]
    apply tendsto_measure_iInter_atTop
    all_goals first | exact hm | exact fun n => (strip_meas n).nullMeasurableSet | exact ⟨0, measure_ne_top _ _⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  change _ ≤ ν (strip n)
  rw [show ν (strip n) = ∫⁻ x in strip n, F x from withDensity_apply _ (strip_meas n)]
  exact lintegral_mono fun x => le_iSup (fun k => mass u k x) n
lemma bump_test : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ, a < b → ∃ φ : T, φ (pt b) - φ (pt a) = b-a ∧
    (∀ x v, ‖fderiv ℝ (φ : Plane → ℝ) x v‖ ≤ B * ‖v‖) ∧ ∀ x : Plane, b-a < |x 1| → fderiv ℝ (φ : Plane → ℝ) x = 0 := by
  let f : ContDiffBump (0 : Plane) := ⟨1/2,1,by norm_num,by norm_num⟩
  let D := fderiv ℝ (f : Plane → ℝ)
  have hD : Continuous D := (f.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := ((f.hasCompactSupport.fderiv ℝ).isCompact_range hD).isBounded.exists_norm_le
  have hb z : ‖D z‖ ≤ B := hB _ ⟨z,rfl⟩
  refine ⟨B,(norm_nonneg _).trans (hb 0), ?_⟩
  intro a b hab
  let r := b-a
  have hr : 0 < r := sub_pos.mpr hab
  let v (x : Plane) := r⁻¹ • (x-pt b)
  let e : Plane ≃ₜ Plane := (Homeomorph.addRight (-pt b)).trans (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have hc : HasCompactSupport (fun x => f (v x)) := by
    simp only [v, sub_eq_add_neg]
    exact f.hasCompactSupport.comp_homeomorph e
  have hcv : ContDiff ℝ (↑(⊤ : ℕ∞)) v := by unfold v; fun_prop
  let φ : T := ⟨fun x => r * f (v x), contDiff_const.mul (f.contDiff.comp hcv), hc.mul_left,by simp⟩
  have hd (x y : Plane) : fderiv ℝ (φ : Plane → ℝ) x y = D (v x) y := by
    let L := ContinuousLinearMap.id ℝ Plane
    have hv : HasFDerivAt v (r⁻¹ • L) x := ((hasFDerivAt_id x).sub_const (pt b)).const_smul r⁻¹
    have hf := (f.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) (v x)).hasFDerivAt
    have hφ := (hf.comp x hv).const_smul r
    change (fderiv ℝ (r • (f : Plane → ℝ) ∘ v) x) y = _
    rw [hφ.fderiv]
    simp [D,L,hr.ne']
  refine ⟨φ, ?_, ?_, ?_⟩
  · change r * f (v (pt b)) - r * f (v (pt a)) = _
    have hz : v (pt b) = 0 := by simp [v]
    have hn : ‖v (pt a)‖ = 1 := by
      rw [show ‖v (pt a)‖ = |r⁻¹| * dist (pt a) (pt b) by simp [v,dist_eq_norm,norm_smul],show dist (pt a) (pt b) = |a-b| by simp [pt,EuclideanSpace.single, Real.dist_eq],abs_sub_comm,abs_of_pos hr,abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    rw [hz, f.zero_of_le_dist (x := v (pt a)) (by simp [f,dist_zero_right,hn]), f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    simp [r]
  · intro x y
    rw [hd]
    exact ((D (v x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  · intro x hx
    have hnorm : |x 1| ≤ ‖x-pt b‖ := by simpa [pt,EuclideanSpace.single,PiLp.single_apply] using PiLp.norm_apply_le (x-pt b) 1
    have hout : v x ∉ tsupport (f : Plane → ℝ) := by
      rw [f.tsupport_eq,Metric.mem_closedBall,dist_zero_right,not_le]
      change 1 < ‖r⁻¹ • (x-pt b)‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,lt_div_iff₀ hr,one_mul]
      exact hx.trans_le hnorm
    ext y
    rw [hd]
    simp [D,fderiv_of_notMem_tsupport ℝ hout]
lemma strip_lower (u : ℝ → Field) (hu : ∀ t, Rep 0 t (u t))
    (B : ℝ) (hB : 0 ≤ B) (htest : ∀ a b : ℝ, a < b → ∃ φ : T, φ (pt b) - φ (pt a) = b-a ∧
    (∀ x v, ‖fderiv ℝ (φ : Plane → ℝ) x v‖ ≤ B * ‖v‖) ∧ ∀ x : Plane, b-a < |x 1| → fderiv ℝ (φ : Plane → ℝ) x = 0) (n : ℕ) :
    1 ≤ ENNReal.ofReal B * ∫⁻ x in strip n, mass u n x := by
  let r := (1/2:ℝ)^n
  have hr : 0 < r := by dsimp [r]; positivity
  have inc (k : ℕ) : ENNReal.ofReal r ≤ ENNReal.ofReal B * ∫⁻ x in strip n, ‖u (d n (k+1)) x - u (d n k) x‖ₑ := by
    let a := d n k
    let b := d n (k+1)
    have he : b-a=r := by simp [a,b,d,r,div_pow]; ring
    obtain ⟨φ,hφ,hG,hout⟩ := htest a b (by linarith)
    let D := fderiv ℝ (φ : Plane → ℝ)
    let v := u b - u a
    have hval : testPairing φ v = r := by
      dsimp [v]; rw [map_sub, hu b φ,hu a φ, sub_sub_sub_cancel_right, hφ, he]
    have hzero (x : Plane) (hx : x ∉ strip n) : D x (v x) = 0 := by
      rw [show D x = 0 from hout x (by rw [he]; exact lt_of_not_ge hx)]; rfl
    calc
      ENNReal.ofReal r = ‖testPairing φ v‖ₑ := by rw [hval, ← ofReal_norm,Real.norm_eq_abs,abs_of_pos hr]
      _ = ‖∫ x in strip n, D x (v x)‖ₑ := by rw [pairing_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      _ ≤ ∫⁻ x in strip n, ‖D x (v x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x in strip n, ENNReal.ofReal B * ‖u b x - u a x‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae (s := strip n) (Lp.coeFn_sub (u b) (u a))] with x hx
        change v x = u b x - u a x at hx
        rw [← hx]
        simpa only [ENNReal.ofReal_mul hB,ofReal_norm] using ENNReal.ofReal_le_ofReal (hG x (v x))
      _ = _ := lintegral_const_mul'' _ (by fun_prop)
  change 1 ≤ ENNReal.ofReal B * ∫⁻ x in strip n, ∑ k ∈ Finset.range (2^n), ‖u (d n (k+1)) x - u (d n k) x‖ₑ
  rw [lintegral_finsetSum (hf := by intro k hk; fun_prop), Finset.mul_sum]
  calc
    1 = ∑ _k ∈ Finset.range (2^n), ENNReal.ofReal r := by symm; simp [r]; exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)
    _ ≤ _ := Finset.sum_le_sum fun k _ => inc k
lemma noLift (u : ℝ → Field) (K : ℝ) (hu : ∀ t, Rep 0 t (u t)) (hK : ∀ s t, ‖u s - u t‖ ≤ K * |s-t|) : False := by
  obtain ⟨B,hB,h⟩ := bump_test
  have hh := ge_of_tendsto' (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) (mass_vanish u K hK) (Or.inr ENNReal.ofReal_ne_top)) (strip_lower u hu B hB h)
  simpa using hh
end Dipoles

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359756.main) := by
  intro h
  obtain ⟨P,hP⟩ := h 2 (by decide)
  obtain ⟨u,K,hu,hK⟩ := Dipoles.fromProj P hP
  exact Dipoles.noLift u K hu hK