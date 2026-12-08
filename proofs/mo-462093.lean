import OMAStatements.S_mo_462093

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OMA.Counter462093

universe u v
abbrev L := lp (fun _ : ℕ => ℝ) 2
abbrev C := Icc (0:ℝ) 1
abbrev O := Ioo (0:ℝ) 1
noncomputable abbrev μ := volume.restrict O
abbrev Test := TestFunction ⟨O, isOpen_Ioo⟩ ℝ ⊤

noncomputable def diag (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) : L →L[ℝ] L :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => w n * x n, by
        change Memℓp (fun n : ℕ => w n * x n) 2
        refine (lp.memℓp x).norm.mono ?_
        intro n
        change ‖w n * x n‖ ≤ ‖x n‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw n)⟩
      map_add' := by intro x y; ext n; change w n * (x n + y n) = w n * x n + w n * y n; ring
      map_smul' := by intro a x; ext n; change w n * (a * x n) = a * (w n * x n); ring }
    1 (fun x => by
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖w n * x n‖ ≤ ‖x n‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw n))

@[simp] lemma diag_apply (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) (x : L) (n : ℕ) :
    diag w hw x n = w n * x n := rfl

lemma diag_inj (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) (hz : ∀ n, w n ≠ 0) :
    Function.Injective (diag w hw) := by
  intro x y h
  ext n
  exact mul_left_cancel₀ (hz n) (by simpa only [diag_apply] using congrArg (fun z : L => z n) h)

lemma diag_dense (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) (hz : ∀ n, w n ≠ 0) :
    DenseRange (diag w hw) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact Filter.Eventually.of_forall fun s => ⟨∑ n ∈ s, lp.single 2 n (x n / w n), by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    ext k
    by_cases h : k = n
    · subst k; simp [hz n, mul_div_cancel₀]
    · simp [h]⟩

lemma diag_inner (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) (x y : L) :
    inner ℝ x (diag w hw y) = inner ℝ (diag w hw x) y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [diag_apply, RCLike.inner_apply, conj_trivial]
  ring

lemma sep : TopologicalSpace.SeparableSpace L := by
  classical
  let f : (Σ s : Finset ℕ, s → ℚ) → L := fun a => ∑ n : a.1, lp.single 2 n.1 (a.2 n : ℝ)
  apply DenseRange.separableSpace' f
  intro x
  have hsub : ∀ s : Finset ℕ, (∑ n ∈ s, lp.single 2 n (x n)) ∈ closure (range f) := by
    intro s
    let F : (s → ℝ) → L := fun a => ∑ n : s, lp.single 2 n.1 (a n)
    have hc : Continuous F := by
      apply continuous_finsetSum
      intro n _
      exact ((lp.isometry_single (p := 2) (E := fun _ : ℕ => ℝ) n.1).continuous.comp (continuous_apply n))
    have hd : DenseRange (fun (a : s → ℚ) (n : s) => (a n : ℝ)) :=
      DenseRange.piMap (X := fun _ : s => ℚ) (Y := fun _ : s => ℝ) (fun _ => Rat.denseRange_cast)
    have hm := (image_closure_subset_closure_image hc) ⟨_, hd (fun n => x n.1), rfl⟩
    have he : F (fun n => x n.1) = ∑ n ∈ s, lp.single 2 n (x n) := by
      unfold F
      exact Finset.sum_attach s (fun n => lp.single 2 n (x n))
    rw [← he]
    apply closure_mono _ hm
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨s,a⟩, rfl⟩
  exact isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
    (Filter.Eventually.of_forall hsub)

noncomputable instance liftInner : InnerProductSpace ℝ (ULift.{u} L) where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

lemma liftSep : TopologicalSpace.SeparableSpace (ULift.{u} L) := by
  let _ := sep
  exact (LinearIsometryEquiv.ulift ℝ L).symm.surjective.denseRange.separableSpace
    (LinearIsometryEquiv.ulift ℝ L).symm.continuous

noncomputable def up : L →L[ℝ] ULift.{u} L := (LinearIsometryEquiv.ulift ℝ L).symm.toContinuousLinearEquiv.toContinuousLinearMap
noncomputable def dn : ULift.{u} L →L[ℝ] L := (LinearIsometryEquiv.ulift ℝ L).toContinuousLinearEquiv.toContinuousLinearMap
lemma up_inj : Function.Injective (up : L → ULift.{u} L) := (LinearIsometryEquiv.ulift ℝ L).symm.injective
lemma up_surj : Function.Surjective (up : L → ULift.{u} L) := (LinearIsometryEquiv.ulift ℝ L).symm.surjective
lemma dn_inj : Function.Injective (dn : ULift.{u} L → L) := (LinearIsometryEquiv.ulift ℝ L).injective
lemma dn_surj : Function.Surjective (dn : ULift.{u} L → L) := (LinearIsometryEquiv.ulift ℝ L).surjective

noncomputable def R : L →L[ℝ] StrongDual ℝ L :=
  (InnerProductSpace.toDual ℝ L).toContinuousLinearEquiv.toContinuousLinearMap
lemma R_inj : Function.Injective R := (InnerProductSpace.toDual ℝ L).injective
lemma R_surj : Function.Surjective R := (InnerProductSpace.toDual ℝ L).surjective

noncomputable def Z : L →L[ℝ] StrongDual ℝ (ULift.{u} L) :=
  ((ContinuousLinearMap.compL ℝ (ULift.{u} L) L ℝ).flip dn).comp R
lemma Z_inj : Function.Injective (Z : L → StrongDual ℝ (ULift.{u} L)) := by
  intro x y h
  apply R_inj
  ext k
  exact DFunLike.congr_fun h (ULift.up k)
lemma Z_surj : Function.Surjective (Z : L → StrongDual ℝ (ULift.{u} L)) := by
  intro f
  obtain ⟨y,hy⟩ := R_surj (f.comp up)
  refine ⟨y,?_⟩
  ext k
  change R y k.down = f k
  rw [hy]
  rfl

noncomputable def liftI (D : L →L[ℝ] L) : ULift.{u} L →L[ℝ] ULift.{v} L := up.comp (D.comp dn)
lemma liftI_dual (D : L →L[ℝ] L)
    (hd : ∀ x y, inner ℝ x (D y) = inner ℝ (D x) y) (x : ULift.{v} L) :
    (InnerProductSpace.toDualMap ℝ (ULift.{v} L) x).comp (liftI.{u,v} D) = Z (D (dn x)) := by
  ext y
  exact hd x.down y.down

noncomputable def d (n : ℕ) : ℝ := (n : ℝ) + 1
lemma d_ge (n : ℕ) : 1 ≤ d n := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) n]
noncomputable def w (n : ℕ) : ℝ := 1 / d n ^ 3
lemma w_pos (n : ℕ) : 0 < w n := by unfold w d; positivity
lemma w_le (n : ℕ) : ‖w n‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (w_pos n).le]
  exact div_le_one_of_le₀ (one_le_pow₀ (d_ge n)) (by unfold d; positivity)
noncomputable def D := diag w w_le
lemma D_inj : Function.Injective D := diag_inj w w_le (fun n => (w_pos n).ne')
lemma D_dense : DenseRange D := diag_dense w w_le (fun n => (w_pos n).ne')

noncomputable def a (n : ℕ) (t : ℝ) : ℝ := t * (1-t)^(n+1)
noncomputable def b (n : ℕ) (t : ℝ) : ℝ := (1-t)^(n+1) - t * d n * (1-t)^n
lemma a_deriv (n : ℕ) (t : ℝ) : HasDerivAt (a n) (b n t) t := by
  have hh := (hasDerivAt_id t).mul (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (n+1))
  convert hh using 1 <;> try rfl
  simp [b, d]
  ring

noncomputable def seq (f : ℕ → ℝ) : L := ∑' n, lp.single 2 n (f n)
lemma seq_summable (f : ℕ → ℝ) {M : ℕ → ℝ} (hm : Summable M) (hf : ∀ n, ‖f n‖ ≤ M n) :
    Summable (fun n => lp.single 2 n (f n) : ℕ → L) := by
  apply Summable.of_norm_bounded hm
  intro n
  simpa using hf n
lemma seq_coord (f : ℕ → ℝ) {M : ℕ → ℝ} (hm : Summable M) (hf : ∀ n, ‖f n‖ ≤ M n) (n : ℕ) :
    seq f n = f n := by
  let e : L →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  change e (∑' k, lp.single 2 k (f k)) = f n
  rw [ContinuousLinearMap.map_tsum e (seq_summable f hm hf)]
  rw [tsum_eq_single n]
  · exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 n (f n)
  · intro k hk
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 k (f k) (Ne.symm hk)
lemma seq_on (f : ℕ → ℝ → ℝ) {M : ℕ → ℝ} (hm : Summable M) (hc : ∀ n, Continuous (f n))
    (hf : ∀ n t, t ∈ C → ‖f n t‖ ≤ M n) : ContinuousOn (fun t => seq (fun n => f n t)) C := by
  apply continuousOn_tsum (u := M)
  · intro n
    exact ((lp.isometry_single (p := 2) (E := fun _ : ℕ => ℝ) n).continuous.comp (hc n)).continuousOn
  · exact hm
  · intro n t ht
    simpa using hf n t ht

lemma u_summable (t : ℝ) (ht : t ∈ C) : Summable (fun n => ‖d n ^ 3 * a n t‖) := by
  by_cases h : t = 0
  · simp [h, a]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
  have hr : ‖1-t‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]; linarith
  have hc := (summable_nat_add_iff 1).2 (summable_norm_pow_mul_geometric_of_norm_lt_one 3 hr)
  have he : (fun n => ‖d n ^ 3 * a n t‖) = (fun n : ℕ => t * ‖((n+1 : ℕ) : ℝ)^3 * (1-t)^(n+1)‖) := by
    funext n
    calc
      _ = ‖t * (((n+1 : ℕ) : ℝ)^3 * (1-t)^(n+1))‖ := by
        congr 1
        unfold d a
        push_cast
        ring
      _ = _ := by rw [norm_mul, Real.norm_of_nonneg ht.1]
  rw [he]
  exact hc.mul_left t

noncomputable def U (t : ℝ) : L := seq (fun n => d n ^ 3 * a n t)
lemma U_coord (t : ℝ) (ht : t ∈ C) (n : ℕ) : U t n = d n ^ 3 * a n t :=
  seq_coord _ (u_summable t ht) (fun _ => le_rfl) n

lemma a_bound (n : ℕ) (t : ℝ) (ht : t ∈ C) : ‖a n t‖ ≤ 1 := by
  have h : (1-t)^(n+1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  rw [a, Real.norm_of_nonneg (mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) _))]
  exact mul_le_one₀ ht.2 (pow_nonneg (sub_nonneg.mpr ht.2) _) h
lemma b_bound (n : ℕ) (t : ℝ) (ht : t ∈ C) : ‖b n t‖ ≤ 2 * d n := by
  have hr : ‖1-t‖ ≤ 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
  have ht' : ‖t‖ ≤ 1 := by simpa [Real.norm_of_nonneg ht.1] using ht.2
  have h1 : ‖(1-t)^(n+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
  have h2 : ‖(1-t)^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
  have hd : 0 ≤ d n := le_trans zero_le_one (d_ge n)
  calc
    ‖b n t‖ ≤ ‖(1-t)^(n+1)‖ + ‖t * d n * (1-t)^n‖ := norm_sub_le _ _
    _ ≤ 1 + d n := by
      gcongr
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hd]
      calc
        ‖t‖ * d n * ‖(1-t)^n‖ ≤ 1 * d n * 1 := by gcongr
        _ = _ := by ring
    _ ≤ 2 * d n := by linarith [d_ge n]

noncomputable def M (n : ℕ) : ℝ := 2 / d n ^ 2
lemma M_summable : Summable M := by
  have hs := ((summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))).mul_left (2 : ℝ)
  change Summable (fun n : ℕ => 2 / ((n : ℝ) + 1)^2)
  simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using hs
lemma wM (n : ℕ) : w n * (2 * d n) = M n := by
  unfold w M d
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

noncomputable def F (t : ℝ) : L := seq (fun n => w n * a n t)
noncomputable def G (t : ℝ) : L := seq (fun n => w n * b n t)
lemma F_bd (n : ℕ) (t : ℝ) (ht : t ∈ C) : ‖w n * a n t‖ ≤ M n := by
  rw [norm_mul, Real.norm_of_nonneg (w_pos n).le, ← wM]
  exact mul_le_mul_of_nonneg_left (by linarith [a_bound n t ht, d_ge n]) (w_pos n).le
lemma G_bd (n : ℕ) (t : ℝ) (ht : t ∈ C) : ‖w n * b n t‖ ≤ M n := by
  rw [norm_mul, Real.norm_of_nonneg (w_pos n).le, ← wM]
  exact mul_le_mul_of_nonneg_left (b_bound n t ht) (w_pos n).le
lemma F_coord (t : ℝ) (ht : t ∈ C) (n : ℕ) : F t n = w n * a n t :=
  seq_coord _ M_summable (fun n => F_bd n t ht) n
lemma G_coord (t : ℝ) (ht : t ∈ C) (n : ℕ) : G t n = w n * b n t :=
  seq_coord _ M_summable (fun n => G_bd n t ht) n
lemma F_cont : ContinuousOn F C := seq_on _ M_summable (fun n => by unfold a; fun_prop) F_bd
lemma G_cont : ContinuousOn G C := seq_on _ M_summable (fun n => by unfold b; fun_prop) G_bd
lemma DU_coord (t : ℝ) (ht : t ∈ C) (n : ℕ) : D (U t) n = a n t := by
  rw [D, diag_apply, U_coord t ht n, w]
  have h : d n ≠ 0 := by linarith [d_ge n]
  field_simp
lemma DDU_eq (t : ℝ) (ht : t ∈ C) : D (D (U t)) = F t := by
  ext n
  change diag w w_le (D (U t)) n = F t n
  rw [diag_apply, DU_coord t ht, F_coord t ht]

lemma energy (x : L) (t : ℝ) (ht : t ∈ C) (hx : ∀ n, x n = a n t) :
    ‖x‖ ^ 2 = t * (1-t)^2 / (2-t) := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [hx, RCLike.inner_apply, conj_trivial, a, pow_succ]
  by_cases hz : t = 0
  · simp [hz]
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have hr : 0 ≤ (1-t)^2 := sq_nonneg _
  have hlt : (1-t)^2 < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hp.le]
  have hfun : (fun n : ℕ => t * ((1-t)^n * (1-t)) * (t * ((1-t)^n * (1-t)))) =
      (fun n : ℕ => (t^2 * (1-t)^2) * ((1-t)^2)^n) := by
    funext n
    rw [pow_right_comm (1-t) 2 n, sq ((1-t)^n)]
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr hlt]
  have hden : (2:ℝ)-t ≠ 0 := by linarith [ht.2]
  have hden' : 1 - (1-t)^2 ≠ 0 := by linarith
  field_simp
  ring

lemma ac_congr {f g : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 1)
    (he : EqOn f g (uIcc 0 1)) : AbsolutelyContinuousOnInterval g 0 1 := by
  unfold AbsolutelyContinuousOnInterval at *
  refine h.congr' ?_
  have he' : ∀ᶠ E in 𝓟 (AbsolutelyContinuousOnInterval.disjWithin 0 1), E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by simp
  filter_upwards [he'.filter_mono inf_le_right] with E hE
  apply Finset.sum_congr rfl
  intro n hn
  have hh := hE.1 n hn
  rw [he hh.1, he hh.2]

lemma ac (f : ℝ → ℝ) (hf : ∀ t ∈ C, f t = t*(1-t)^2/(2-t)) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  have h : ContDiffOn ℝ 1 (fun t : ℝ => t*(1-t)^2/(2-t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have hh : t ≤ 1 := ht.2
      linarith
  have he : EqOn (fun t : ℝ => t*(1-t)^2/(2-t)) f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (hf t ht).symm
  exact ac_congr h.absolutelyContinuousOnInterval he

lemma big (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1/4)) (x : L)
    (hx : ∀ n, x n = d n ^ 3 * a n t) : t⁻¹ ≤ 32 * ‖x‖ := by
  let n := ⌊(4*t)⁻¹⌋₊
  have ht0 : 0 < t := ht.1
  have ht4 : t < 1/4 := ht.2
  have hn1 : (n : ℝ) ≤ (4*t)⁻¹ := Nat.floor_le (by positivity)
  have hn2 : (4*t)⁻¹ < d n := Nat.lt_floor_add_one _
  have hi : (4*t)⁻¹ * t = 1/4 := by field_simp
  have hn3 : d n * t ≤ 1/2 := by
    have hm := mul_le_mul_of_nonneg_right hn1 ht0.le
    unfold d
    nlinarith
  have hb := one_add_mul_le_pow (a := -t) (by linarith : -2 ≤ -t) (n+1)
  have hp : 1/2 ≤ (1-t)^(n+1) := by
    rw [sub_eq_add_neg]
    push_cast at hb
    unfold d at hn3
    nlinarith
  have hn4 : 1/4 ≤ d n * t := by nlinarith [mul_lt_mul_of_pos_right hn2 ht0]
  have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n
  have ht1 : 0 ≤ 1-t := by linarith
  have hd : 1 ≤ d n := d_ge n
  have hnon : 0 ≤ d n ^ 3 * (t * (1-t)^(n+1)) := by positivity
  rw [hx, a, Real.norm_of_nonneg hnon] at hcoord
  rw [← one_div]
  apply (div_le_iff₀ ht0).2
  calc
    1 = 32 * (1 * (1/4)^2 * (1/2)) := by norm_num
    _ ≤ 32 * (d n * (d n * t)^2 * (1-t)^(n+1)) := by gcongr
    _ = 32 * (d n ^ 3 * (t * (1-t)^(n+1))) * t := by ring
    _ ≤ 32 * ‖x‖ * t := by gcongr

lemma not_lp (W : ℝ → L) (hW : ∀ t ∈ O, ∀ n, W t n = d n ^ 3 * a n t) :
    ¬ MemLp W (ENNReal.ofReal 2) μ := by
  intro h
  have hu := h.integrable (by norm_num : (1:ℝ≥0∞) ≤ ENNReal.ofReal 2)
  have hi : IntegrableOn W (Ioo (0:ℝ) (1/4)) volume := IntegrableOn.mono_set hu (Ioo_subset_Ioo_right (by norm_num))
  have hh : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo (0:ℝ) (1/4)) volume := by
    apply (hi.norm.const_mul 32).mono' (measurable_inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) (1/4)) measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
    exact big t ht (W t) (hW t ⟨ht.1, by linarith [ht.2]⟩)
  have hh' : IntegrableOn (fun t : ℝ => t ^ (-1:ℝ)) (Ioo (0:ℝ) (1/4)) volume := by
    simpa [Real.rpow_neg_one] using hh
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (by norm_num : (0:ℝ) < 1/4)).1 hh'
  linarith

lemma cont_int {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : ContinuousOn f C) : IntegrableOn f O volume :=
  h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma cont_lp {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : ContinuousOn f C) : MemLp f (ENNReal.ofReal 2) μ := by
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply, Real.volume_Ioo]⟩
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn h.norm).bddAbove
  apply MemLp.of_bound (cont_int h).aestronglyMeasurable K
  filter_upwards [ae_restrict_mem (μ := volume) (s := O) measurableSet_Ioo] with t ht
  exact hK ⟨t, Ioo_subset_Icc_self ht, rfl⟩

lemma test_deriv_cont (φ : Test) : Continuous (deriv (φ : ℝ → ℝ)) := by
  have h : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  exact h.continuous_deriv le_rfl

lemma scalar_by_parts (φ : Test) {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) : (∫ t in O, φ t * g t) = -(∫ t in O, deriv (φ : ℝ → ℝ) t * f t) := by
  have h0 : φ 0 = 0 := by
    by_contra hh
    exact (lt_irrefl (0 : ℝ)) (φ.tsupport_subset (subset_tsupport _ hh)).1
  have h1 : φ 1 = 0 := by
    by_contra hh
    exact (lt_irrefl (1 : ℝ)) (φ.tsupport_subset (subset_tsupport _ hh)).2
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := (φ : ℝ → ℝ)) (v := f) (fun t _ => ((φ.contDiff.differentiable (by simp)) t).hasDerivAt)
    (fun t _ => hd t) ((test_deriv_cont φ).intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
  simpa [h0,h1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using h

lemma vec_by_parts (F G : ℝ → L) (hF : ContinuousOn F C) (hG : ContinuousOn G C)
    (f g : ℕ → ℝ → ℝ) (hfc : ∀ t ∈ C, ∀ n, F t n = f n t) (hgc : ∀ t ∈ C, ∀ n, G t n = g n t)
    (hd : ∀ n t, HasDerivAt (f n) (g n t) t) (hg : ∀ n, Continuous (g n)) :
    S_mo_462093.HasWeakTimeDeriv F G := by
  refine ⟨(cont_int hF).locallyIntegrableOn, (cont_int hG).locallyIntegrableOn, ?_⟩
  intro φ
  have hgi : IntegrableOn (fun t => φ t • G t) O volume := cont_int (φ.continuous.continuousOn.smul hG)
  have hfi : IntegrableOn (fun t => deriv (φ : ℝ → ℝ) t • F t) O volume := cont_int ((test_deriv_cont φ).continuousOn.smul hF)
  ext n
  let e : L →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  change e (∫ t in O, φ t • G t) = e (-(∫ t in O, deriv (φ : ℝ → ℝ) t • F t))
  rw [map_neg, ← e.integral_comp_comm hfi, ← e.integral_comp_comm hgi]
  have h₁ : (∫ t in O, e (φ t • G t)) = ∫ t in O, φ t * g n t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change φ t * G t n = φ t * g n t
    rw [hgc t (Ioo_subset_Icc_self ht)]
  have h₂ : (∫ t in O, e (deriv (φ : ℝ → ℝ) t • F t)) = ∫ t in O, deriv (φ : ℝ → ℝ) t * f n t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change deriv (φ : ℝ → ℝ) t * F t n = deriv (φ : ℝ → ℝ) t * f n t
    rw [hfc t (Ioo_subset_Icc_self ht)]
  rw [h₁,h₂]
  exact scalar_by_parts φ (hd n) (hg n)

lemma FG_weak : S_mo_462093.HasWeakTimeDeriv F G := by
  apply vec_by_parts F G F_cont G_cont (fun n t => w n * a n t) (fun n t => w n * b n t) F_coord G_coord
  · intro n t
    exact (a_deriv n t).const_mul (w n)
  · intro n
    unfold b
    fun_prop

lemma weak_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : L →L[ℝ] E) (F' : ℝ → E) (he : EqOn (A ∘ F) F' O) :
    S_mo_462093.HasWeakTimeDeriv F' (A ∘ G) := by
  have hf : IntegrableOn (A ∘ F) O volume := cont_int (A.continuous.comp_continuousOn F_cont)
  have hf' : IntegrableOn F' O volume := hf.congr_fun he measurableSet_Ioo
  refine ⟨hf'.locallyIntegrableOn, A.locallyIntegrableOn_comp FG_weak.2.1, ?_⟩
  intro φ
  have hgi : IntegrableOn (fun t => φ t • G t) O volume := cont_int (φ.continuous.continuousOn.smul G_cont)
  have hfi : IntegrableOn (fun t => deriv (φ : ℝ → ℝ) t • F t) O volume := cont_int ((test_deriv_cont φ).continuousOn.smul F_cont)
  have hh := congrArg A (FG_weak.2.2 φ)
  rw [map_neg, ← A.integral_comp_comm hgi, ← A.integral_comp_comm hfi] at hh
  have hh' : (∫ t in O, φ t • (A ∘ G) t) = -(∫ t in O, deriv (φ : ℝ → ℝ) t • (A ∘ F) t) := by
    simpa only [Function.comp_apply, map_smul] using hh
  rw [hh']
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact congrArg (fun y => deriv (φ : ℝ → ℝ) t • y) (he ht)

end OMA.Counter462093

open OMA.Counter462093

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462093.main) := by
  intro h
  let _ : TopologicalSpace.SeparableSpace (ULift L) := liftSep
  let _ : TopologicalSpace.SeparableSpace (ULift L) := liftSep
  let i := liftI D
  have hi : Function.Injective i := up_inj.comp (D_inj.comp dn_inj)
  have hid : DenseRange i := up_surj.denseRange.comp (D_dense.comp dn_surj.denseRange D.continuous) up.continuous
  let j := fun x => (InnerProductSpace.toDualMap ℝ _ x).comp i
  have hj : j = fun x => Z (D (dn x)) := funext (liftI_dual D (diag_inner w w_le))
  have hji : Function.Injective j := by rw [hj]; exact Z_inj.comp (D_inj.comp dn_inj)
  have hjd : DenseRange j := by
    rw [hj]
    exact Z_surj.denseRange.comp (D_dense.comp dn_surj.denseRange D.continuous) Z.continuous
  let u : C → ULift L := fun t => up (U t)
  let W : ℝ → ULift L := Function.extend Subtype.val u (fun _ => 0)
  have hW (t : ℝ) (ht : t ∈ C) : W t = up (U t) :=
    Subtype.val_injective.extend_apply u (fun _ => 0) ⟨t,ht⟩
  have hac : AbsolutelyContinuousOnInterval (fun t => ‖i (W t)‖ ^ 2) 0 1 := by
    apply ac
    intro t ht
    rw [hW t ht]
    change ‖D (U t)‖ ^ 2 = _
    exact energy _ t ht (DU_coord t ht)
  have hweak : S_mo_462093.HasWeakTimeDeriv (fun t => j (i (W t))) (Z ∘ G) := by
    refine weak_map Z (fun t => j (i (W t))) ?_
    intro t ht
    change Z (F t) = j (i (W t))
    rw [hj, hW t (Ioo_subset_Icc_self ht)]
    change Z (F t) = Z (D (D (U t)))
    rw [DDU_eq t (Ioo_subset_Icc_self ht)]
  have hlp : MemLp W (ENNReal.ofReal 2) μ := h _ _ i hi hid hji hjd u hac 2 (by norm_num)
    ⟨Z ∘ G, cont_lp (Z.continuous.comp_continuousOn G_cont), hweak⟩ 2 Real.HolderConjugate.two_two
  apply not_lp (dn ∘ W) _ (dn.comp_memLp' hlp)
  intro t ht n
  rw [Function.comp_apply, hW t (Ioo_subset_Icc_self ht)]
  exact U_coord t (Ioo_subset_Icc_self ht) n