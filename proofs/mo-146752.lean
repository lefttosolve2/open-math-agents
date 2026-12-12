import OMAStatements.S_mo_146752

/-!
Source https://mathoverflow.net/questions/146752 (Mathias R).
Lozio

On a fixed compact set, continuity into a normed space costs only finitely
many derivatives. Dilations of a translated smooth bump separate all
sufficiently high homogeneous jets from this finite list. For the
positive result, use Hahn-Banach on the space of weighted jets.
Translated bumps detect the exponential mass of the atomic example.
-/

open Function Filter Topology TopologicalSpace Set OMA.S_mo_146752
open scoped Distributions SchwartzMap ContDiff NNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

private lemma nonzero_jet (b : ContDiffBump (0 : V)) (n : ℕ) :
    ∃ a : V, iteratedFDeriv ℝ n b a ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨0, norm_ne_zero_iff.mp ?_⟩
    rw [norm_iteratedFDeriv_zero, b.one_of_mem_closedBall
      (Metric.mem_closedBall_self b.rIn_pos.le), norm_one]
    exact one_ne_zero
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    by_contra! h
    have hz : ∀ x, fderiv ℝ (iteratedFDeriv ℝ n b) x = 0 := by
      intro x
      specialize h x
      rw [iteratedFDeriv_succ_eq_comp_left, comp_apply] at h
      apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => V) ℝ).symm.injective
      exact h
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr
      (show IsCompact (tsupport (iteratedFDeriv ℝ n b)) from
        b.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).ne_univ
    apply ha
    rw [is_const_of_fderiv_eq_zero
      ((show ContDiff ℝ ∞ b from b.contDiff).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)) hz a y]
    exact notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds

private noncomputable def jet (m : ℕ) :
    𝓢(V, ℝ) →L[ℝ] (V [×m]→L[ℝ] ℝ) :=
  let L : 𝓢(V, ℝ) →ₗ[ℝ] (V [×m]→L[ℝ] ℝ) := {
    toFun f := iteratedFDeriv ℝ m f 0
    map_add' f g := iteratedFDeriv_add_apply (f.contDiffAt m) (g.contDiffAt m)
    map_smul' c f := iteratedFDeriv_const_smul_apply (f.contDiffAt m) }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_normedSpace_rng _
        (schwartz_withSeminorms ℝ V ℝ) L ⟨{(0,m)}, 1, ?_⟩
      rw [one_smul, Finset.sup_singleton]
      exact fun f => f.norm_iteratedFDeriv_le_seminorm ℝ m 0 }

private lemma upper {A I : Type} [AddCommGroup A] [Module ℝ A]
    (p : I → Seminorm ℝ A) (s : Finset I) (f : A)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, p i f ≤ C) : s.sup p f ≤ C := by
  rw [Seminorm.finset_sup_apply]
  let c : ℝ≥0 := ⟨C,hC⟩
  apply (NNReal.coe_le_coe (r₂ := c)).mpr
  exact Finset.sup_le fun i hi => show _ ≤ c from h i hi

private lemma obstruction : Obstruction V := by
  intro B _ _ j N
  let K : Compacts V := ⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩
  let inc : 𝓓_{K}(V, ℝ) →L[ℝ] Tests V :=
    TestFunction.ofSupportedInCLM ℝ (subset_univ _)
  let F := j.comp inc
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K)
    ((normSeminorm ℝ B).comp F.toLinearMap) (continuous_norm.comp F.continuous)
  let n := N + s.sup id
  let b : ContDiffBump (0 : V) := ⟨1,2,by norm_num, by norm_num⟩
  obtain ⟨a,ha⟩ := nonzero_jet b (n+1)
  let y := iteratedFDeriv ℝ (n+1) b a
  obtain ⟨u,hu,hy⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr ha)
  refine ⟨n+1, u, u.comp (jet (n+1)), by unfold n; omega, hu, fun _ => rfl, ?_⟩
  rintro ⟨U,hU⟩
  let ψ := b.hasCompactSupport.toSchwartzMap b.contDiff
  let M := (s.sup (SchwartzMap.seminorm ℝ 0)) ψ
  have hM : 0 ≤ M := apply_nonneg _ _
  obtain ⟨t, ht⟩ := exists_gt (max (2 + ‖a‖) (‖U‖ * C * M / ‖y‖))
  have ht1 : 1 ≤ t := by linarith [lt_of_le_of_lt (le_max_left _ _) ht, norm_nonneg a]
  have ht0 : 0 < t := by linarith
  let f : V → ℝ := fun x => b (t • x + a)
  have hsup : support f ⊆ (K : Set V) := by
    intro x hx
    have hxa : t • x + a ∈ support (b : V → ℝ) := hx
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hxa
    change ‖t • x + a‖ < 2 at hxa
    have h1 := norm_sub_le (t • x + a) a
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    change x ∈ Metric.closedBall (0 : V) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [lt_of_le_of_lt (le_max_left _ _) ht]
  let g : 𝓓_{K}(V, ℝ) := .of_support_subset
    (b.contDiff.comp ((contDiff_id.const_smul t).add contDiff_const)) hsup
  have hd (i : ℕ) (x : V) :
      iteratedFDeriv ℝ i g x = t^i • iteratedFDeriv ℝ i b (t • x + a) := by
    have hb : ContDiff ℝ i (fun z : V => b (z + a)) :=
      b.contDiff.comp (contDiff_id.add contDiff_const)
    change iteratedFDeriv ℝ i (fun z : V => b (t • z + a)) x = _
    simp only [iteratedFDeriv_comp_const_smul t hb, iteratedFDeriv_comp_add_right]
  have hF : ‖F g‖ ≤ (C : ℝ) * (t^n * M) := by
    refine le_trans (hC g) (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    refine upper _ _ _ (by positivity) ?_
    intro i hi
    refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity) i g).2 ?_
    intro x _
    rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hin : i ≤ n := (Finset.le_sup (f := id) hi).trans (Nat.le_add_left _ _)
    exact mul_le_mul (pow_le_pow_right₀ ht1 hin)
      ((ψ.norm_iteratedFDeriv_le_seminorm ℝ i _).trans
        ((Finset.le_sup (f := SchwartzMap.seminorm ℝ 0) hi) ψ))
      (norm_nonneg _) (by positivity)
  have hval : U (F g) = t^(n+1) * ‖y‖ := by
    rw [show F g = j (inc g) from rfl, hU]
    change u (iteratedFDeriv ℝ (n+1) g 0) = _
    rw [hd, smul_zero, zero_add, map_smul, smul_eq_mul, hy]
    rfl
  have h := (U.le_opNorm (F g)).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  rw [hval, Real.norm_of_nonneg (by positivity)] at h
  have hlt : ‖U‖ * C * M < t * ‖y‖ :=
    (div_lt_iff₀ (norm_pos_iff.mpr ha)).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  apply (not_lt_of_ge h)
  convert mul_lt_mul_of_pos_left hlt (show 0 < t^n by positivity) using 1 <;> ring


omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma polynomial (T : 𝓢(V, ℝ) →L[ℝ] ℝ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V, ℝ)) (M : ℝ), 0 ≤ M →
      (∀ i ≤ n, ∀ k ≤ n, ∀ x : V, ‖x‖^k * ‖iteratedFDeriv ℝ i f x‖ ≤ M) →
      ‖T f‖ ≤ C * M := by
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ V ℝ) ((normSeminorm ℝ ℝ).comp T.toLinearMap)
    (continuous_norm.comp T.continuous)
  refine ⟨s.sup (fun p => max p.1 p.2), C, C.coe_nonneg, ?_⟩
  intro f M hM h
  refine le_trans (hC f) (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine upper _ _ _ hM ?_
  rintro ⟨k,i⟩ hki
  have hn := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hki
  exact SchwartzMap.seminorm_le_bound ℝ k i f hM
    (h i ((le_max_right k i).trans hn) k ((le_max_left k i).trans hn))

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma weighted (T : 𝓢(V, ℝ) →L[ℝ] ℝ) :
    ∃ n, Weighted n (fun f => T (schwartz f)) := by
  obtain ⟨n,C,hC,h⟩ := polynomial T
  refine ⟨n,C * n.factorial,by positivity,?_⟩
  intro f M hM hc
  rw [mul_assoc]
  refine h (schwartz f) _ (by positivity) ?_
  intro i hi k hk x
  have hn : (k.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
  have hb : ‖x‖ ^ k ≤ n.factorial * Real.exp (2 * ‖x‖) := by
    have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc
      _ ≤ Real.exp ‖x‖ * (k.factorial : ℝ) :=
        (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp _ (norm_nonneg _) _)
      _ = k.factorial * Real.exp ‖x‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul hn (Real.exp_le_exp.mpr (by linarith [norm_nonneg x]))
        (Real.exp_pos _).le (by positivity)
  change ‖x‖^k * ‖iteratedFDeriv ℝ i f x‖ ≤ _
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc i hi x) (by positivity)

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The weighted bounds are continuous on each fixed compact support. -/
private lemma continuous_of_weighted {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Tests V →ₗ[ℝ] W) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ (f : Tests V) (M : ℝ), 0 ≤ M → Controlled n f M → ‖F f‖ ≤ C * M) :
    Continuous F := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨R,hR⟩ := K.isCompact.exists_bound_of_continuousOn
    (f := fun x => x) continuousOn_id
  let G := F.comp (TestFunction.ofSupportedInCLM ℝ hK (F := ℝ) (n := ⊤)).toLinearMap
  let p := ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K
  let s := Finset.Iic n
  let D : ℝ≥0 := ⟨C * Real.exp (2 * R), by positivity⟩
  refine WithSeminorms.continuous_normedSpace_rng W
    (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K) G ⟨s,D,?_⟩
  intro f
  change ‖F (TestFunction.ofSupportedIn hK f)‖ ≤ C * Real.exp (2 * R) * s.sup p f
  rw [mul_assoc]
  have hP : 0 ≤ s.sup p f := apply_nonneg _ _
  refine hF _ _ (by positivity) ?_
  intro i hi x
  change Real.exp (2 * ‖x‖) * ‖iteratedFDeriv ℝ i f x‖ ≤ _
  by_cases hx : x ∈ K
  · have hb : ‖x‖ ≤ R := hR _ hx
    refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _)
      (Real.exp_pos _).le
    exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
      ((Finset.le_sup (f := p) (show i ∈ s from Finset.mem_Iic.mpr hi)) f)
  · have hnot : x ∉ tsupport (iteratedFDeriv ℝ i f) :=
      fun h => hx (f.tsupport_subset (tsupport_iteratedFDeriv_subset i h))
    have hz : iteratedFDeriv ℝ i f x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    rw [hz,norm_zero,mul_zero]
    positivity

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma atomic (v : V) (hv : ‖v‖ = 1) :
    ∃ L : Tests V →L[ℝ] ℝ,
      (∀ f, HasSum (fun k : ℕ => Real.exp k * f ((k:ℝ) • v)) (L f)) ∧ Weighted 0 L := by
  let A (f : Tests V) (k : ℕ) := Real.exp k * f ((k:ℝ) • v)
  have he (f : Tests V) (k : ℕ) :
      ‖A f k‖ = Real.exp (-(k:ℝ)) *
        (Real.exp (2 * ‖(k:ℝ) • v‖) * ‖f ((k:ℝ) • v)‖) := by
    rw [norm_smul, hv, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_one,
      ← mul_assoc, ← Real.exp_add, show -(k:ℝ) + 2 * k = k by ring]
    simp only [A, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hs (f : Tests V) : Summable (A f) := by
    have hcont : Continuous (fun x => Real.exp (2 * ‖x‖) * f x) := by fun_prop
    have hcomp : HasCompactSupport (fun x => Real.exp (2 * ‖x‖) * f x) :=
      HasCompactSupport.mul_left (f := fun x => Real.exp (2 * ‖x‖)) f.hasCompactSupport
    obtain ⟨M,hM⟩ := hcont.bounded_above_of_compact_support hcomp
    refine Summable.of_norm_bounded (Real.summable_exp_neg_nat.mul_right M) ?_
    intro k
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hM ((k:ℝ) • v)
  let F : Tests V →ₗ[ℝ] ℝ := {
    toFun f := ∑' k, A f k
    map_add' f g := by
      rw [← (hs f).tsum_add (hs g)]
      apply tsum_congr
      intro k
      exact mul_add _ _ _
    map_smul' c f := by
      change ∑' k, A (c • f) k = c * ∑' k, A f k
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      exact mul_left_comm _ _ _ }
  have hw : Weighted 0 F := by
    refine ⟨∑' k : ℕ, Real.exp (-(k:ℝ)), tsum_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
    intro f M _ hc
    rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm (hs f).norm).trans
      ((hs f).norm.tsum_le_tsum ?_ (Real.summable_exp_neg_nat.mul_right M))
    intro k
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa only [norm_iteratedFDeriv_zero] using hc 0 le_rfl ((k:ℝ) • v)
  obtain ⟨C,hC,hF⟩ := hw
  exact ⟨⟨F,continuous_of_weighted F 0 C hC hF⟩, fun f => (hs f).hasSum, C,hC,hF⟩

open scoped BoundedContinuousFunction

private noncomputable def jetsLM (n : ℕ) : Tests V →ₗ[ℝ] Jets V n where
  toFun f i := by
    let d := iteratedFDeriv ℝ i.val f
    let w : V → ℝ := fun x => Real.exp (2 * ‖x‖)
    have hd : Continuous d := f.contDiff.continuous_iteratedFDeriv
      (mod_cast (show (i.val : ℕ∞) ≤ ⊤ from le_top))
    have hw : Continuous w := by unfold w; fun_prop
    have hc : HasCompactSupport (w • d) :=
      (f.hasCompactSupport.iteratedFDeriv i.val (𝕜 := ℝ)).smul_left
    have hb := (hw.smul hd).bounded_above_of_compact_support hc
    exact BoundedContinuousFunction.ofNormedAddCommGroup (w • d)
      (hw.smul hd) hb.choose hb.choose_spec
  map_add' f g := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    change Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val (f + g : V → ℝ) x =
      Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val f x +
      Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val g x
    rw [iteratedFDeriv_add_apply (show ContDiffAt ℝ i.val f x from (schwartz f).contDiffAt i.val)
      (show ContDiffAt ℝ i.val g x from (schwartz g).contDiffAt i.val), smul_add]
  map_smul' c f := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    change Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val (c • (f : V → ℝ)) x =
      c • Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val f x
    rw [iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ i.val f x from (schwartz f).contDiffAt i.val),smul_comm]

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma representation {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : Tests V →ₗ[ℝ] B) (n : ℕ) (hn : ∀ (f : Tests V) (M : ℝ), 0 ≤ M →
      (‖G f‖ ≤ M ↔ Controlled n f M)) :
    Continuous G ∧ Injective G ∧
    ∀ L : Tests V →ₗ[ℝ] ℝ, Weighted n L ↔
      ∃ U : B →L[ℝ] ℝ, ∀ f, U (G f) = L f := by
  have hi : Injective G := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hm := (hn f 0 le_rfl).mp (by rw [hf,norm_zero])
    apply DFunLike.ext
    intro x
    have hz := hm 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at hz
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hz (Real.exp_pos _))
      (norm_nonneg _))
  have hc : Continuous G := by
    refine continuous_of_weighted G n 1 zero_le_one ?_
    intro f M hM h
    rw [one_mul]
    exact (hn f M hM).mpr h
  refine ⟨hc, hi, ?_⟩
  intro L
  constructor
  · rintro ⟨C,hC,h⟩
    let e := LinearEquiv.ofInjective G hi
    let P := L.comp e.symm.toLinearMap
    have hp (x : LinearMap.range G) : ‖P x‖ ≤ C * ‖x‖ := by
      obtain ⟨f,rfl⟩ := e.surjective x
      change ‖L (e.symm (e f))‖ ≤ C * ‖G f‖
      rw [e.symm_apply_apply]
      exact h f _ (norm_nonneg _) ((hn f _ (norm_nonneg _)).mp le_rfl)
    obtain ⟨U,hU,_⟩ := exists_extension_norm_eq _ (P.mkContinuous C hp)
    refine ⟨U,fun f => ?_⟩
    change U (e f).val = L f
    rw [hU]
    change L (e.symm (e f)) = L f
    rw [e.symm_apply_apply]
  · rintro ⟨U,hU⟩
    refine ⟨‖U‖,norm_nonneg _,?_⟩
    intro f M hM h
    rw [← hU]
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hn f M hM).mpr h)
      (norm_nonneg _))

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma models : Models V := by
  intro n
  let G := jetsLM (V := V) n
  have hn (f : Tests V) (M : ℝ) (hM : 0 ≤ M) :
      ‖G f‖ ≤ M ↔ Controlled n f M := by
    rw [pi_norm_le_iff_of_nonneg hM]
    simp only [BoundedContinuousFunction.norm_le hM]
    have he (i : Fin (n+1)) (x : V) :
        ‖G f i x‖ = Real.exp (2 * ‖x‖) * ‖iteratedFDeriv ℝ i.val f x‖ := by
      change ‖Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val f x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [he]
    exact ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,
      fun h i => h i.val (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨hc,hi,he⟩ := representation (B := Jets V n) (V := V) G n hn
  exact ⟨inferInstance,⟨G,hc⟩,hi,fun _ _ _ => rfl,hn,he⟩

omit [Nontrivial V] in
private lemma non_tempered (v : V) (hv : ‖v‖ = 1) (L : Tests V →L[ℝ] ℝ)
    (hL : ∀ f, HasSum (fun k : ℕ => Real.exp k * f ((k:ℝ) • v)) (L f)) :
    ¬ ∃ T : 𝓢(V, ℝ) →L[ℝ] ℝ, ∀ f, T (schwartz f) = L f := by
  rintro ⟨T,hT⟩
  obtain ⟨n,C,hC,h⟩ := polynomial T
  let b : ContDiffBump (0 : V) := ⟨1,2,by norm_num, by norm_num⟩
  let ψ := b.hasCompactSupport.toSchwartzMap b.contDiff
  let M := ((Finset.Iic n).sup (SchwartzMap.seminorm ℝ 0)) ψ
  have hM : 0 ≤ M := apply_nonneg _ _
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)).const_mul
      (C * M * Real.exp 2)
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  change C * M * Real.exp 2 * (((k:ℝ) + 2)^n * Real.exp (-((k:ℝ) + 2))) < 1 at hk
  let a := (k:ℝ) • v
  let f : Tests V := ⟨fun x => b (x + -a),
    b.contDiff.comp (contDiff_id.add contDiff_const),
    b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-a)), subset_univ _⟩
  have hlow : Real.exp k ≤ L f := by
    have hfa : f a = 1 := by
      change b (a + -a) = 1
      rw [add_neg_cancel]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hl := (hL f).summable.le_tsum k
      (fun i _ => mul_nonneg (Real.exp_pos _).le b.nonneg)
    rw [(hL f).tsum_eq, show f ((k:ℝ) • v) = 1 from hfa, mul_one] at hl
    exact hl
  have hu : ‖T (schwartz f)‖ ≤ C * (((k:ℝ) + 2)^n * M) := by
    refine h _ _ (by positivity) ?_
    intro i hi r hr x
    change ‖x‖^r * ‖iteratedFDeriv ℝ i (fun z => b (z + -a)) x‖ ≤ _
    rw [iteratedFDeriv_comp_add_right]
    by_cases hx : x + -a ∈ tsupport (b : V → ℝ)
    · rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hx
      have hh := norm_add_le (x + -a) a
      rw [add_assoc, neg_add_cancel, add_zero, show ‖a‖ = k by
        simp [a, norm_smul, hv]] at hh
      change ‖x + -a‖ ≤ 2 at hx
      have hp : ‖x‖^r ≤ ((k:ℝ) + 2)^n :=
        (pow_le_pow_left₀ (norm_nonneg _) (show ‖x‖ ≤ (k:ℝ)+2 by linarith) r).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr)
      exact mul_le_mul hp ((ψ.norm_iteratedFDeriv_le_seminorm ℝ i _).trans
        ((Finset.le_sup (f := SchwartzMap.seminorm ℝ 0) (Finset.mem_Iic.mpr hi)) ψ))
        (norm_nonneg _) (by positivity)
    · have hnot : x + -a ∉ tsupport (iteratedFDeriv ℝ i b) :=
        fun h => hx (tsupport_iteratedFDeriv_subset i h)
      have hz : iteratedFDeriv ℝ i b (x + -a) = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      rw [hz,norm_zero,mul_zero]
      positivity
  rw [hT,Real.norm_of_nonneg ((Real.exp_pos _).le.trans hlow)] at hu
  apply (not_le_of_gt hk)
  calc
    (1:ℝ) = Real.exp k * Real.exp 2 * Real.exp (-((k:ℝ) + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ (C * (((k:ℝ) + 2)^n * M)) * Real.exp 2 * Real.exp (-((k:ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hlow.trans hu) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_146752.main := by
  intro V _ _ _ _
  refine ⟨obstruction, models, ?_, ?_⟩
  · intro T
    let L : Tests V →ₗ[ℝ] ℝ := {
      toFun f := T (schwartz f)
      map_add' f g := by
        have he : schwartz (f+g) = schwartz f + schwartz g :=
          SchwartzMap.ext fun _ => rfl
        rw [he,map_add]
      map_smul' c f := by
        have he : schwartz (c • f) = c • schwartz f := SchwartzMap.ext fun _ => rfl
        rw [he,map_smul]
        rfl }
    obtain ⟨n,C,hC,h⟩ := weighted T
    exact ⟨n,⟨L,continuous_of_weighted L n C hC h⟩,⟨C,hC,h⟩,fun _ => rfl⟩
  intro v hv
  obtain ⟨L,hL,hW⟩ := atomic v hv
  exact ⟨L,hL,hW,non_tempered v hv L hL⟩


