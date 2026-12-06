import OMAStatements.S_mo_486656
import Mathlib
open scoped ContDiff
open Set Metric Filter Topology

namespace OMA.X_mo_486656

abbrev P := ℝ × ℝ

section Nem
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- pointwise application, as a continuous bilinear map -/
noncomputable def appL (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(X, V →L[ℝ] F) →L[ℝ] (C(X, V) →L[ℝ] C(X, F)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (φ : C(X, V →L[ℝ] F)) (h : C(X, V)) =>
        (⟨fun x => φ x (h x), by fun_prop⟩ : C(X, F)))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro φ h
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk, one_mul]
      exact ((φ x).le_opNorm (h x)).trans
        (mul_le_mul (φ.norm_coe_le_norm x) (h.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg φ)))

lemma appL_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : C(X, V →L[ℝ] F)) (h : C(X, V)) (x : X) : appL F φ h x = φ x (h x) := rfl

/-- the Nemytskii (superposition) operator -/
noncomputable def nem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : C(V × W, F)) (ι : C(X, W)) (Ψ : C(X, V)) : C(X, F) :=
  ⟨fun x => H (Ψ x, ι x), by fun_prop⟩

lemma nem_continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : C(V × W, F)) (ι : C(X, W)) : Continuous (nem H ι : C(X, V) → C(X, F)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  show Continuous (fun p : C(X, V) × X => H (p.1 p.2, ι p.2))
  fun_prop

lemma hasFDerivAt_nem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : C(V × W, F)) (H' : C(V × W, V →L[ℝ] F)) (ι : C(X, W))
    (hpt : ∀ v w, HasFDerivAt (fun m => H (m, w)) (H' (v, w)) v) (Ψ : C(X, V)) :
    HasFDerivAt (nem H ι) (appL F (nem H' ι Ψ)) Ψ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuous_iff (f := nem H' ι)).1 (nem_continuous H' ι) Ψ ε hε
  filter_upwards [Metric.ball_mem_nhds Ψ hδ] with Ψ' hΨ'
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have hx : Ψ' x ∈ ball (Ψ x) δ := (ContinuousMap.dist_lt_iff hδ).1 hΨ' x
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun m => H (m, ι x) - H' (Ψ x, ι x) m) (f' := fun m => H' (m, ι x) - H' (Ψ x, ι x))
    (s := ball (Ψ x) δ) (C := ε) (x := Ψ x) (y := Ψ' x)
    (fun m _ => ((hpt m (ι x)).sub (H' (Ψ x, ι x)).hasFDerivAt).hasFDerivWithinAt)
    (fun m hm => by
      have hd : dist (Ψ + ContinuousMap.const X (m - Ψ x)) Ψ < δ := by
        rw [(ContinuousMap.dist_lt_iff hδ)]
        intro y
        simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, dist_eq_norm,
          add_sub_cancel_left]
        rw [← dist_eq_norm]; exact hm
      have h1 := (ContinuousMap.dist_lt_iff hε).1 (hδ' _ hd) x
      rw [dist_eq_norm] at h1
      simpa [nem] using h1.le)
    (convex_ball _ δ) (mem_ball_self hδ) hx
  have e : (nem H ι Ψ' - nem H ι Ψ - appL F (nem H' ι Ψ) (Ψ' - Ψ)) x
      = (H (Ψ' x, ι x) - H' (Ψ x, ι x) (Ψ' x)) - (H (Ψ x, ι x) - H' (Ψ x, ι x) (Ψ x)) := by
    simp only [ContinuousMap.sub_apply, appL_apply, map_sub, nem, ContinuousMap.coe_mk]
    abel
  rw [e]
  exact key.trans (mul_le_mul_of_nonneg_left
    (by rw [← ContinuousMap.sub_apply]; exact (Ψ' - Ψ).norm_coe_le_norm x) hε.le)

lemma nem_contDiff_nat [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (ι : C(X, W)) :
    ∀ n : ℕ, ∀ (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (H : C(V × W, F)), ContDiff ℝ ∞ H → ContDiff ℝ n (nem H ι) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ H _
    exact contDiff_zero.2 (nem_continuous H ι)
  | succ n ih =>
    intro F _ _ H hH
    have hH' : ContDiff ℝ ∞ (fun w : V × W => (fderiv ℝ H w).comp (ContinuousLinearMap.inl ℝ V W)) := by
      have : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
      fun_prop
    let H' : C(V × W, V →L[ℝ] F) :=
      ⟨fun w : V × W => (fderiv ℝ H w).comp (ContinuousLinearMap.inl ℝ V W), hH'.continuous⟩
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun Ψ => appL F (nem H' ι Ψ), ContDiff.continuousLinearMap_comp (appL F) (ih _ H' hH'), fun Ψ => ?_⟩
    refine hasFDerivAt_nem H H' ι (fun v w => ?_) Ψ
    have h1 : HasFDerivAt H (fderiv ℝ H (v, w)) (v, w) :=
      (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact h1.comp v (hasFDerivAt_prodMk_left v w)

lemma nem_contDiff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : C(X, W))
    (H : C(V × W, F)) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (nem H ι) :=
  contDiff_infty.2 fun n => nem_contDiff_nat ι n F H hH

end Nem


abbrev I := Set.Icc (-1:ℝ) 1
abbrev E := C(I, ℝ)

noncomputable def pr : ℝ → I := Set.projIcc (-1) 1 (by norm_num)

lemma pr_cont : Continuous pr := continuous_projIcc

lemma pr_of_mem {t : ℝ} (h : |t| ≤ 1) : ((pr t : I) : ℝ) = t := by
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := abs_le.1 h
  simp [pr, Set.projIcc_of_mem _ ht]

lemma I_abs (a : I) : |(a:ℝ)| ≤ 1 := abs_le.2 a.2

/-- integration from `0`, as a continuous linear operator on `C([-1,1])` -/
noncomputable def J : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun z => ∫ t in (0:ℝ)..(z:ℝ), f (pr t), by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          · have := pr_cont; fun_prop
          · fun_prop⟩
      map_add' := by
        intro f g
        ext z
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        apply intervalIntegral.integral_add
        · exact Continuous.intervalIntegrable (by have := pr_cont; fun_prop) _ _
        · exact Continuous.intervalIntegrable (by have := pr_cont; fun_prop) _ _
      map_smul' := by
        intro c f
        ext z
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul _ _ }
    1 (by
      intro f
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (z:ℝ))
        (f := fun t => f (pr t)) (C := ‖f‖) (fun t _ => f.norm_coe_le_norm _)
      have h2 : |(z:ℝ) - 0| ≤ 1 := by simpa using I_abs z
      calc _ ≤ ‖f‖ * |(z:ℝ) - 0| := h1
        _ ≤ 1 * ‖f‖ := by rw [mul_comm]; gcongr)

lemma J_apply (f : E) (z : I) : J f z = ∫ t in (0:ℝ)..(z:ℝ), f (pr t) := rfl

section IFT
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

noncomputable def Psi (G : P × B → B) (w : P × B) : P × B := (w.1, w.2 - G w)

lemma exists_equiv (G : P × B → B) (hΨ : ContDiff ℝ ∞ (Psi G)) (hG0 : ∀ U, G (0, U) = 0) :
    ∃ e : (P × B) ≃L[ℝ] (P × B),
      (e : P × B →L[ℝ] P × B) = fderiv ℝ (Psi G) ((0 : P), (0 : B)) := by
  set L := fderiv ℝ (Psi G) ((0 : P), (0 : B)) with hLdef
  have hL : HasFDerivAt (Psi G) L ((0 : P), (0 : B)) :=
    (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun U : B => Psi G ((0 : P), U))
      (L.comp (ContinuousLinearMap.inr ℝ P B)) (0 : B) :=
    hL.comp (0 : B) (hasFDerivAt_prodMk_right (0 : P) (0 : B))
  have h2 : HasFDerivAt (fun U : B => Psi G ((0 : P), U))
      (ContinuousLinearMap.inr ℝ P B) (0 : B) := by
    simp only [Psi, hG0, sub_zero]
    exact (hasFDerivAt_const (0 : P) _).prodMk (hasFDerivAt_id _)
  have hinr : ∀ u : B, L ((0 : P), u) = ((0 : P), u) := by
    intro u
    have := congrArg (fun T : B →L[ℝ] P × B => T u) (h1.unique h2)
    simpa using this
  have h3 : HasFDerivAt (fun w : P × B => (Psi G w).1)
      ((ContinuousLinearMap.fst ℝ P B).comp L) ((0 : P), (0 : B)) :=
    hL.fst
  have h4 : HasFDerivAt (fun w : P × B => (Psi G w).1)
      (ContinuousLinearMap.fst ℝ P B) ((0 : P), (0 : B)) :=
    (ContinuousLinearMap.fst ℝ P B).hasFDerivAt
  have hfst : ∀ w : P × B, (L w).1 = w.1 := by
    intro w
    have := congrArg (fun T : P × B →L[ℝ] P => T w) (h3.unique h4)
    simpa using this
  have hsplit : ∀ (v : P) (u : B), L (v, u) = (v, (L (v, 0)).2 + u) := by
    intro v u
    have e1 : ((v, u) : P × B) = (v, 0) + ((0 : P), u) := by simp
    rw [e1, map_add, hinr]
    ext <;> simp [hfst]
  let Bm : P →L[ℝ] B :=
    (ContinuousLinearMap.snd ℝ P B).comp (L.comp (ContinuousLinearMap.inl ℝ P B))
  have hB : ∀ v : P, Bm v = (L (v, 0)).2 := fun v => rfl
  let L' : P × B →L[ℝ] P × B :=
    (ContinuousLinearMap.fst ℝ P B).prod
      (ContinuousLinearMap.snd ℝ P B - Bm.comp (ContinuousLinearMap.fst ℝ P B))
  have hL' : ∀ (v : P) (u : B), L' (v, u) = (v, u - Bm v) := fun v u => rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse L L' ?_ ?_, rfl⟩
  · rintro ⟨v, u⟩
    rw [hsplit, hL', hB]
    simp
  · rintro ⟨v, u⟩
    rw [hL', hsplit, hB]
    simp

lemma ift_package (G : P × B → B) (hG : ContDiff ℝ ∞ G) (hG0 : ∀ U, G (0, U) = 0) :
    ∃ (sol : P → B) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      (∀ l : P, ‖l‖ < δ → sol l = G (l, sol l) ∧
        sol l ∈ ball (0 : B) ε ∧ ContDiffAt ℝ ∞ sol l) ∧
      (∀ (l : P) (U : B), ‖l‖ < δ → U ∈ ball (0 : B) ε →
        U = G (l, U) → U = sol l) := by
  have hΨ : ContDiff ℝ ∞ (Psi G) := contDiff_fst.prodMk (contDiff_snd.sub hG)
  obtain ⟨e, he⟩ := exists_equiv G hΨ hG0
  set w0 : P × B := ((0 : P), (0 : B)) with hw0def
  have hd : HasFDerivAt (Psi G) (e : P × B →L[ℝ] P × B) w0 := by
    rw [he]
    exact (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set φ := hΨ.contDiffAt.toOpenPartialHomeomorph (Psi G) hd hn with hφdef
  have hφ : (φ : P × B → P × B) = Psi G :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΨ.contDiffAt hd hn
  have hw0 : w0 ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ.contDiffAt hd hn
  let N : Set (P × B) := {w | fderiv ℝ (Psi G) w ∈
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : ((P × B) ≃L[ℝ] (P × B)) → _)}
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen.preimage (hΨ.continuous_fderiv (by simp))
  have hw0N : w0 ∈ N := ⟨e, he⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 ((φ.open_source.inter hN).mem_nhds ⟨hw0, hw0N⟩)
  have hΨ0 : Psi G w0 = ((0 : P), (0 : B)) := by
    rw [hw0def]; simp [Psi, hG0]
  have h0t : ((0 : P), (0 : B)) ∈ φ.target := by
    have := φ.map_source hw0
    rwa [hφ, hΨ0] at this
  have hsymm0 : φ.symm ((0 : P), (0 : B)) = w0 := by
    have := φ.left_inv hw0
    rwa [hφ, hΨ0] at this
  have hcont : ContinuousAt φ.symm ((0 : P), (0 : B)) := φ.continuousAt_symm h0t
  have ev1 : ∀ᶠ y in 𝓝 ((0 : P), (0 : B)), φ.symm y ∈ ball w0 r :=
    hcont.eventually (by rw [hsymm0]; exact ball_mem_nhds _ hr)
  have ev2 : ∀ᶠ y in 𝓝 ((0 : P), (0 : B)), y ∈ φ.target := φ.open_target.mem_nhds h0t
  have hc0 : Tendsto (fun l : P => (l, (0 : B))) (𝓝 0) (𝓝 ((0 : P), (0 : B))) :=
    (Continuous.prodMk continuous_id continuous_const).tendsto 0
  obtain ⟨δ2, hδ2, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc0.eventually (ev1.and ev2))
  refine ⟨fun l => (φ.symm (l, 0)).2, min δ2 r, r, lt_min hδ2 hr, hr, ?_, ?_⟩
  · intro l hl
    have hl2 : l ∈ ball (0 : P) δ2 := by
      rw [mem_ball_zero_iff]; exact hl.trans_le (min_le_left _ _)
    obtain ⟨hy1, hy2⟩ := hball l hl2
    have hsrc := hrsub hy1
    have hri : Psi G (φ.symm (l, 0)) = (l, 0) := by
      have := φ.right_inv hy2
      rwa [hφ] at this
    have hfst : (φ.symm (l, (0 : B))).1 = l := congrArg Prod.fst hri
    have hpair : φ.symm (l, (0 : B)) = (l, (φ.symm (l, (0 : B))).2) := by
      ext : 1
      · exact hfst
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · have h2 := congrArg Prod.snd hri
      simp only [Psi] at h2
      rw [← hpair]
      exact sub_eq_zero.1 h2
    · have h1 : dist (φ.symm (l, (0 : B))) w0 < r := hy1
      rw [Prod.dist_eq] at h1
      exact mem_ball.2 (max_lt_iff.1 h1).2
    · obtain ⟨e', he'⟩ := hsrc.2
      have hd' : HasFDerivAt φ (e' : P × B →L[ℝ] P × B) (φ.symm (l, 0)) := by
        rw [hφ, he']
        exact (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hcd : ContDiffAt ℝ ∞ φ (φ.symm (l, 0)) := by rw [hφ]; exact hΨ.contDiffAt
      have hs := φ.contDiffAt_symm hy2 hd' hcd
      have hm : ContDiffAt ℝ ∞ (fun l : P => (l, (0 : B))) l := by fun_prop
      exact contDiffAt_snd.comp l (hs.comp l hm)
  · intro l U hl hU hfix
    have hmem : (l, U) ∈ ball w0 r := by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ?_ hU
      show dist l (0 : P) < r
      rw [dist_zero_right]
      exact hl.trans_le (min_le_right _ _)
    have hsrc := (hrsub hmem).1
    have hΨl : Psi G (l, U) = (l, 0) := by
      simp only [Psi]
      rw [← hfix, sub_self]
    have := φ.left_inv hsrc
    rw [hφ, hΨl] at this
    simp [this]

end IFT

lemma ext_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]
    (f : V → ℝ) (hf : ∀ᶠ z in 𝓝 (0 : V), ContDiffAt ℝ ∞ f z) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ z in 𝓝 (0 : V), g z = f z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  let ψ : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun z => ψ z * f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : V) r
    · exact ψ.contDiff.contDiffAt.mul (hball z hz)
    · have hz2 : z ∈ (closedBall (0 : V) (r / 2))ᶜ := by
        intro hc
        apply hz
        rw [mem_ball]
        rw [mem_closedBall] at hc
        linarith
      have hev : (fun z => ψ z * f z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz2] with y hy
        have : ψ y = 0 := by
          apply ψ.zero_of_le_dist
          simp only [mem_compl_iff, mem_closedBall, not_le] at hy
          exact hy.le
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [ball_mem_nhds (0 : V) (show 0 < r / 4 by positivity)] with z hz
    have : ψ z = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [this]



section Flow

noncomputable def emb (w : P × E) : C(I, P × ℝ) := ⟨fun σ => (w.1, w.2 σ), by fun_prop⟩

lemma emb_contDiff : ContDiff ℝ ∞ emb := by
  have h : IsBoundedLinearMap ℝ emb := by
    refine ⟨⟨?_, ?_⟩, 1, one_pos, ?_⟩
    · intro x y; ext σ <;> simp [emb]
    · intro c x; ext σ <;> simp [emb]
    · intro w
      rw [ContinuousMap.norm_le _ (by positivity), one_mul]
      intro σ
      simp only [emb, ContinuousMap.coe_mk]
      rw [Prod.norm_def, Prod.norm_def w]
      exact max_le_max le_rfl (w.2.norm_coe_le_norm σ)
  exact h.contDiff

noncomputable def ιI : C(I, ℝ) := ⟨fun σ => (σ : ℝ), by fun_prop⟩

noncomputable def Hg (g : C(P, ℝ)) : C((P × ℝ) × ℝ, ℝ) :=
  ⟨fun q => g (q.1.2, q.1.1.2 * q.2), by fun_prop⟩

noncomputable def Gf (g : C(P, ℝ)) (w : P × E) : E :=
  w.1.1 • (1 : E) - w.1.2 • J (nem (Hg g) ιI (emb w))

lemma Gf_apply (g : C(P, ℝ)) (l : P) (U : E) (x : I) :
    Gf g (l, U) x = l.1 - l.2 * ∫ ρ in (0:ℝ)..(x:ℝ), g (U (pr ρ), l.2 * ((pr ρ : I) : ℝ)) := by
  simp [Gf, J_apply, nem, Hg, emb, ιI]

lemma Gf_contDiff (g : C(P, ℝ)) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Gf g) := by
  have hH : ContDiff ℝ ∞ (Hg g) := by
    show ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ => g (q.1.2, q.1.1.2 * q.2))
    fun_prop
  have h1 : ContDiff ℝ ∞ (fun w : P × E => J (nem (Hg g) ιI (emb w))) :=
    J.contDiff.comp ((nem_contDiff ιI (Hg g) hH).comp emb_contDiff)
  unfold Gf
  fun_prop

noncomputable def scl (τ : I) : C(I, I) := ⟨fun σ => pr (τ * σ), by have := pr_cont; fun_prop⟩

lemma scl_coe (τ σ : I) : ((scl τ σ : I) : ℝ) = τ * σ := by
  apply pr_of_mem
  rw [abs_mul]; exact mul_le_one₀ (I_abs τ) (abs_nonneg _) (I_abs σ)

noncomputable def onePt : I := ⟨1, by norm_num⟩

lemma uIcc_abs (y : I) {t : ℝ} (ht : t ∈ Set.uIcc (0:ℝ) (y:ℝ)) : |t| ≤ 1 := by
  have h1 := I_abs y
  rw [Set.mem_uIcc] at ht
  rw [abs_le] at h1 ⊢
  rcases ht with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> constructor <;> linarith

theorem flow_exists (g : P → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ (X : P → ℝ) (r : ℝ), 0 < r ∧ (∀ p : P, ‖p‖ < r → ContDiffAt ℝ ∞ X p) ∧
      (∀ s : ℝ, |s| < r → X (s, 0) = s) ∧
      (∀ p : P, ‖p‖ < r → HasDerivAt (fun τ => X (p.1, τ)) (- g (X p, p.2)) p.2) := by
  let gc : C(P, ℝ) := ⟨g, hg.continuous⟩
  have hgc : ContDiff ℝ ∞ gc := hg
  have hG0 : ∀ U : E, Gf gc ((0 : P), U) = 0 := by
    intro U; ext x; simp [Gf]
  obtain ⟨sol, δ, ε, hδ, hε, hsol, huniq⟩ := ift_package (Gf gc) (Gf_contDiff gc hgc) hG0
  -- scaling identity
  have hscale : ∀ l : P, ‖l‖ < δ → ∀ τ : I, (sol l).comp (scl τ) = sol (l.1, l.2 * τ) := by
    intro l hl τ
    have hl1 : ‖l.1‖ < δ := (le_max_left _ _).trans_lt (by rwa [Prod.norm_def] at hl)
    have hl2 : ‖l.2‖ < δ := (le_max_right _ _).trans_lt (by rwa [Prod.norm_def] at hl)
    apply huniq
    · rw [Prod.norm_def]
      refine max_lt hl1 ?_
      rw [norm_mul]
      calc ‖l.2‖ * ‖(τ:ℝ)‖ ≤ ‖l.2‖ * 1 := by gcongr; exact I_abs τ
        _ < δ := by rwa [mul_one]
    · have h1 := (hsol l hl).2.1
      rw [mem_ball_zero_iff] at h1 ⊢
      refine lt_of_le_of_lt ?_ h1
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      exact (sol l).norm_coe_le_norm _
    · ext σ
      have hfix : sol l (scl τ σ) = Gf gc (l, sol l) (scl τ σ) :=
        congrArg (fun f : E => f (scl τ σ)) (hsol l hl).1
      rw [ContinuousMap.comp_apply, hfix, Gf_apply, Gf_apply, scl_coe]
      have hsub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (σ:ℝ))
        (f := fun ρ => gc (sol l (pr ρ), l.2 * ((pr ρ : I) : ℝ))) (c := (τ:ℝ))
      rw [mul_zero] at hsub
      have hcongr : ∫ ρ in (0:ℝ)..(σ:ℝ), gc (((sol l).comp (scl τ)) (pr ρ),
            (l.1, l.2 * (τ:ℝ)).2 * ((pr ρ : I) : ℝ))
          = ∫ ρ in (0:ℝ)..(σ:ℝ), gc (sol l (pr ((τ:ℝ) * ρ)), l.2 * ((pr ((τ:ℝ) * ρ) : I) : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro ρ hρ
        have hρ1 : |ρ| ≤ 1 := uIcc_abs σ hρ
        have e1 : ((pr ρ : I) : ℝ) = ρ := pr_of_mem hρ1
        have hτρ : |(τ:ℝ) * ρ| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ (I_abs τ) (abs_nonneg _) hρ1
        have e2 : ((pr ((τ:ℝ) * ρ) : I) : ℝ) = τ * ρ := pr_of_mem hτρ
        have e3 : scl τ (pr ρ) = pr ((τ:ℝ) * ρ) := by
          apply Subtype.ext
          rw [scl_coe, e1, e2]
        simp only [ContinuousMap.comp_apply, e3, e1, e2]
        rw [mul_assoc]
      rw [hcongr, ← hsub]
      show l.1 - l.2 * _ = l.1 - l.2 * (τ:ℝ) * _
      ring
  -- the value at the corner
  have hXsol : ∀ l : P, ‖l‖ < δ → ∀ τ : I, sol l τ = sol (l.1, l.2 * τ) onePt := by
    intro l hl τ
    rw [← hscale l hl τ, ContinuousMap.comp_apply]
    congr 1
    apply Subtype.ext
    rw [scl_coe]; simp [onePt]
  have hint : ∀ s t : ℝ, ‖((s, t) : P)‖ < δ →
      sol (s, t) onePt = s - ∫ ρ in (0:ℝ)..t, g (sol (s, ρ) onePt, ρ) := by
    intro s t hst
    have hfix : sol (s, t) onePt = Gf gc ((s, t), sol (s, t)) onePt :=
      congrArg (fun f : E => f onePt) (hsol (s, t) hst).1
    rw [hfix, Gf_apply]
    have hsub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (1:ℝ))
        (f := fun ρ => g (sol (s, ρ) onePt, ρ)) (c := t)
    rw [mul_zero, mul_one] at hsub
    rw [← hsub]
    show s - t * _ = s - t * _
    congr 2
    apply intervalIntegral.integral_congr
    intro ρ hρ
    have hρ1 : |ρ| ≤ 1 := uIcc_abs onePt hρ
    have e1 : ((pr ρ : I) : ℝ) = ρ := pr_of_mem hρ1
    have := hXsol (s, t) hst (pr ρ)
    simp only [e1] at this ⊢
    rw [this]
    rfl
  have hsq : ∀ p : P, ‖p‖ < δ ↔ |p.1| < δ ∧ |p.2| < δ := by
    intro p
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsm : ∀ p : P, ‖p‖ < δ → ContDiffAt ℝ ∞ (fun p => sol p onePt) p := by
    intro p hp
    exact (ContinuousMap.evalCLM ℝ onePt).contDiff.contDiffAt.comp p (hsol p hp).2.2
  refine ⟨fun p => sol p onePt, δ, hδ, hsm, ?_, ?_⟩
  · intro s hs
    have h := hint s 0 ((hsq (s, 0)).2 ⟨hs, by simpa using hδ⟩)
    simpa using h
  · intro p hp
    obtain ⟨hp1, hp2⟩ := (hsq p).1 hp
    set f : ℝ → ℝ := fun ρ => g (sol (p.1, ρ) onePt, ρ) with hf
    have hfc : ∀ ρ ∈ Ioo (-δ) δ, ContinuousAt f ρ := by
      intro ρ hρ
      have hρ' : ‖((p.1, ρ) : P)‖ < δ := (hsq (p.1, ρ)).2 ⟨hp1, abs_lt.2 hρ⟩
      have h1 : ContinuousAt (fun ρ : ℝ => sol (p.1, ρ) onePt) ρ :=
        ContinuousAt.comp (f := fun ρ : ℝ => ((p.1, ρ) : P))
          (g := fun q : P => sol q onePt) (hsm _ hρ').continuousAt (by fun_prop)
      exact hg.continuous.continuousAt.comp (h1.prodMk continuousAt_id)
    have hp2' : p.2 ∈ Ioo (-δ) δ := abs_lt.1 hp2
    have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have hsub : uIcc 0 p.2 ⊆ Ioo (-δ) δ := by
      intro x hx
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> constructor <;> linarith [hp2'.1, hp2'.2]
    have hii : IntervalIntegrable f MeasureTheory.volume 0 p.2 :=
      ContinuousOn.intervalIntegrable (fun x hx => (hfc x (hsub hx)).continuousWithinAt)
    have hmeas : StronglyMeasurableAtFilter f (𝓝 p.2) :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hfc p.2 hp2'
    have hd := intervalIntegral.integral_hasDerivAt_right hii hmeas (hfc p.2 hp2')
    have hd2 : HasDerivAt (fun τ : ℝ => p.1 - ∫ ρ in (0:ℝ)..τ, f ρ) (0 - f p.2) p.2 :=
      (hasDerivAt_const p.2 p.1).sub hd
    rw [zero_sub] at hd2
    refine hd2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp2'] with τ hτ
    exact hint p.1 τ ((hsq (p.1, τ)).2 ⟨hp1, abs_lt.2 hτ⟩)

end Flow



section Transport

lemma clm_basis (T : P →L[ℝ] ℝ) (v : P) : T v = v.1 * T (1, 0) + v.2 * T (0, 1) := by
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma ldiff (f : P → P) (hf : ContDiff ℝ ∞ f) (e : P ≃L[ℝ] P)
    (he : (e : P →L[ℝ] P) = fderiv ℝ f 0) (hf0 : f 0 = 0) :
    ∃ k : P → P, k 0 = 0 ∧ (∀ᶠ y in 𝓝 (0:P), ContDiffAt ℝ ∞ k y) ∧
      (∀ᶠ y in 𝓝 (0:P), f (k y) = y) ∧ (∀ᶠ z in 𝓝 (0:P), k (f z) = z) := by
  have hd : HasFDerivAt f (e : P →L[ℝ] P) 0 := by
    rw [he]; exact (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set φ := hf.contDiffAt.toOpenPartialHomeomorph f hd hn with hφdef
  have hφ : (φ : P → P) = f := ContDiffAt.toOpenPartialHomeomorph_coe hf.contDiffAt hd hn
  have h0s : (0:P) ∈ φ.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hf.contDiffAt hd hn
  let N : Set P := {w | fderiv ℝ f w ∈
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (P ≃L[ℝ] P) → _)}
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  have h0N : (0:P) ∈ N := ⟨e, he⟩
  have h0t : (0:P) ∈ φ.target := by
    have := φ.map_source h0s
    rwa [hφ, hf0] at this
  have hsymm0 : φ.symm 0 = 0 := by
    have := φ.left_inv h0s
    rwa [hφ, hf0] at this
  have hcont : ContinuousAt φ.symm 0 := φ.continuousAt_symm h0t
  have ev1 : ∀ᶠ y in 𝓝 (0:P), φ.symm y ∈ φ.source ∩ N :=
    hcont.eventually (by rw [hsymm0]; exact (φ.open_source.inter hN).mem_nhds ⟨h0s, h0N⟩)
  have ev2 : ∀ᶠ y in 𝓝 (0:P), y ∈ φ.target := φ.open_target.mem_nhds h0t
  refine ⟨φ.symm, hsymm0, ?_, ?_, ?_⟩
  · filter_upwards [ev1, ev2] with y hy1 hy2
    obtain ⟨e', he'⟩ := hy1.2
    have hd' : HasFDerivAt φ (e' : P →L[ℝ] P) (φ.symm y) := by
      rw [hφ, he']
      exact (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℝ ∞ φ (φ.symm y) := by rw [hφ]; exact hf.contDiffAt
    exact φ.contDiffAt_symm hy2 hd' hcd
  · filter_upwards [ev2] with y hy2
    have := φ.right_inv hy2
    rwa [hφ] at this
  · filter_upwards [φ.open_source.mem_nhds h0s] with z hz
    have := φ.left_inv hz
    rwa [hφ] at this

/-- a first integral: `w_y = g w_x` with `w_x ≠ 0` -/
theorem transport (g : P → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ w : P → ℝ, w 0 = 0 ∧ (∀ᶠ z in 𝓝 (0:P), ContDiffAt ℝ ∞ w z) ∧
      fderiv ℝ w 0 (1, 0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0:P), fderiv ℝ w z (0, 1) = g z * fderiv ℝ w z (1, 0) := by
  obtain ⟨X, r, hr, hXs, hX0, hXd⟩ := flow_exists g hg
  obtain ⟨Xg, hXg, hXeq⟩ := ext_smooth X
    (Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun p hp => hXs p (mem_ball_zero_iff.1 hp)⟩)
  obtain ⟨r', hr', hXeq'⟩ := Metric.eventually_nhds_iff_ball.1 hXeq
  set ρ := min r r' with hρdef
  have hρ : 0 < ρ := lt_min hr hr'
  have hball : ∀ p ∈ ball (0:P) ρ, ∀ᶠ q in 𝓝 p, Xg q = X q := by
    intro p hp
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact hXeq' q (ball_subset_ball (min_le_right _ _) hq)
  have hdiff : ∀ p : P, HasFDerivAt Xg (fderiv ℝ Xg p) p := fun p =>
    (hXg.differentiable (by simp)).differentiableAt.hasFDerivAt
  -- the time derivative
  have ht : ∀ p ∈ ball (0:P) ρ, fderiv ℝ Xg p (0, 1) = - g (Xg p, p.2) := by
    intro p hp
    have hpr : ‖p‖ < r := (mem_ball_zero_iff.1 hp).trans_le (min_le_left _ _)
    have h1 : HasDerivAt (fun τ => Xg (p.1, τ)) (- g (X p, p.2)) p.2 := by
      refine (hXd p hpr).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun τ : ℝ => ((p.1, τ) : P)) p.2 := by fun_prop
      exact hc.eventually (hball p hp)
    have hcurve : HasDerivAt (fun τ : ℝ => ((p.1, τ) : P)) ((0:ℝ), (1:ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h2 : HasDerivAt (fun τ => Xg (p.1, τ)) (fderiv ℝ Xg p (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt (x := p.2) (f := fun τ : ℝ => ((p.1, τ) : P))
        (hdiff (p.1, p.2)) hcurve
    rw [h2.unique h1, (hball p hp).self_of_nhds]
  -- the space derivative at the origin
  have hs : fderiv ℝ Xg 0 (1, 0) = 1 := by
    have h1 : HasDerivAt (fun s => Xg (s, 0)) 1 0 := by
      refine (hasDerivAt_id (0:ℝ)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun s : ℝ => ((s, 0) : P)) 0 := by fun_prop
      have h0 : ((0:ℝ), (0:ℝ)) ∈ ball (0:P) ρ := mem_ball_self hρ
      have e1 := hc.eventually (hball _ h0)
      filter_upwards [e1, Metric.ball_mem_nhds (0:ℝ) hr] with s hs1 hs2
      rw [hs1, hX0 s (by simpa using hs2)]
      rfl
    have hcurve : HasDerivAt (fun s : ℝ => ((s, 0) : P)) ((1:ℝ), (0:ℝ)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 0)
    have h2 : HasDerivAt (fun s => Xg (s, 0)) (fderiv ℝ Xg 0 (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (f := fun s : ℝ => ((s, 0) : P))
        (hdiff ((0:ℝ), (0:ℝ))) hcurve
    exact h2.unique h1
  have hX00 : Xg 0 = 0 := by
    have h0 : (0:P) ∈ ball (0:P) ρ := mem_ball_self hρ
    rw [(hball 0 h0).self_of_nhds]
    exact hX0 0 (by simpa using hr)
  -- the straightening map
  set Ψ : P → P := fun p => (Xg p, p.2) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := hXg.prodMk contDiff_snd
  have hΨd : ∀ p : P, HasFDerivAt Ψ ((fderiv ℝ Xg p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    fun p => (hdiff p).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  set c := fderiv ℝ Xg 0 (0, 1) with hc
  let L' : P →L[ℝ] P :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLv : ∀ v : P, (fderiv ℝ Xg 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) v
      = (v.1 + v.2 * c, v.2) := by
    intro v
    rw [ContinuousLinearMap.prod_apply, clm_basis (fderiv ℝ Xg 0) v, hs, mul_one]
    rfl
  let e : P ≃L[ℝ] P := ContinuousLinearEquiv.equivOfInverse
    ((fderiv ℝ Xg 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) L'
    (by
      intro v
      rw [hLv]
      ext <;> simp [L']
      ring)
    (by
      intro v
      rw [hLv]
      ext <;> simp [L']
      ring)
  have he : (e : P →L[ℝ] P) = fderiv ℝ Ψ 0 := (hΨd 0).fderiv.symm
  have hΨ0 : Ψ 0 = 0 := by
    show (Xg 0, (0:P).2) = 0
    rw [hX00]; rfl
  obtain ⟨k, hk0, hksm, hfk, hkf⟩ := ldiff Ψ hΨ e he hΨ0
  have hkc : ContinuousAt k 0 := hksm.self_of_nhds.continuousAt
  have hkc' : Tendsto k (𝓝 0) (𝓝 0) := by
    have := hkc.tendsto
    rwa [hk0] at this
  set w : P → ℝ := fun z => (k z).1 with hwdef
  have key : ∀ᶠ y in 𝓝 (0:P), k y ∈ ball (0:P) ρ ∧ Ψ (k y) = y ∧ ContDiffAt ℝ ∞ w y ∧
      (fderiv ℝ w y).comp (fderiv ℝ Ψ (k y)) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have e1 : ∀ᶠ y in 𝓝 (0:P), k y ∈ ball (0:P) ρ := hkc'.eventually (ball_mem_nhds _ hρ)
    have e2 : ∀ᶠ y in 𝓝 (0:P), ∀ᶠ z in 𝓝 (k y), k (Ψ z) = z :=
      hkc'.eventually (eventually_eventually_nhds.2 hkf)
    filter_upwards [e1, e2, hfk, hksm] with y h1 h2 h3 h4
    have hw : ContDiffAt ℝ ∞ w y := contDiffAt_fst.comp y h4
    refine ⟨h1, h3, hw, ?_⟩
    have hwd : HasFDerivAt w (fderiv ℝ w y) (Ψ (k y)) := by
      rw [h3]; exact (hw.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun z => w (Ψ z)) ((fderiv ℝ w y).comp (fderiv ℝ Ψ (k y))) (k y) :=
      hwd.comp (k y) ((hΨd (k y)).fderiv.symm ▸ hΨd (k y))
    have hfst : HasFDerivAt (fun z => w (Ψ z)) (ContinuousLinearMap.fst ℝ ℝ ℝ) (k y) := by
      refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [h2] with z hz
      show (k (Ψ z)).1 = z.1
      rw [hz]
    exact hcomp.unique hfst
  refine ⟨w, by simp [hwdef, hk0], key.mono fun y hy => hy.2.2.1, ?_, ?_⟩
  · obtain ⟨-, -, -, h4⟩ := key.self_of_nhds
    have h5 := congrArg (fun T : P →L[ℝ] ℝ => T (1, 0)) h4
    simp only [ContinuousLinearMap.comp_apply, hk0, (hΨd 0).fderiv, hLv] at h5
    simp only [zero_mul, add_zero] at h5
    intro h0
    rw [h0] at h5
    simp at h5
  · filter_upwards [key] with y hy
    obtain ⟨h1, h3, -, h4⟩ := hy
    have h5 := congrArg (fun T : P →L[ℝ] ℝ => T (0, 1)) h4
    simp only [ContinuousLinearMap.comp_apply, (hΨd (k y)).fderiv,
      ContinuousLinearMap.prod_apply, ht (k y) h1] at h5
    have h6 : (Xg (k y), (k y).2) = y := h3
    rw [h6] at h5
    rw [clm_basis (fderiv ℝ w y)] at h5
    simp at h5
    linarith

end Transport



section Division

noncomputable def cemb (l : P) : C(I, P) := ContinuousMap.const I l

lemma cemb_contDiff : ContDiff ℝ ∞ cemb := by
  have h : IsBoundedLinearMap ℝ cemb := by
    refine ⟨⟨?_, ?_⟩, 1, one_pos, ?_⟩
    · intro x y; ext σ <;> simp [cemb]
    · intro c x; ext σ <;> simp [cemb]
    · intro w
      rw [ContinuousMap.norm_le _ (by positivity), one_mul]
      intro σ
      simp [cemb]
  exact h.contDiff

lemma onePt_coe : ((onePt : I) : ℝ) = 1 := rfl

/-- Hadamard's lemma with a parameter -/
lemma hadamard (b : P → ℝ) (hb : ContDiff ℝ ∞ b) :
    ∃ h : P → ℝ, ContDiff ℝ ∞ h ∧ ∀ l : P, b l - b (0, l.2) = l.1 * h l := by
  have hd1 : ContDiff ℝ ∞ (fun q : P × ℝ => fderiv ℝ b (q.2 * q.1.1, q.1.2) (1, 0)) := by
    have : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
    fun_prop
  let Hd : C(P × ℝ, ℝ) := ⟨fun q => fderiv ℝ b (q.2 * q.1.1, q.1.2) (1, 0), hd1.continuous⟩
  have hHd : ContDiff ℝ ∞ Hd := hd1
  refine ⟨fun l => J (nem Hd ιI (cemb l)) onePt, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun l : P => J (nem Hd ιI (cemb l))) :=
      J.contDiff.comp ((nem_contDiff ιI Hd hHd).comp cemb_contDiff)
    exact (ContinuousMap.evalCLM ℝ onePt).contDiff.comp h1
  · intro l
    have hderiv : ∀ σ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun σ : ℝ => b (σ * l.1, l.2))
        (l.1 * fderiv ℝ b (σ * l.1, l.2) (1, 0)) σ := by
      intro σ _
      have hcurve : HasDerivAt (fun σ : ℝ => ((σ * l.1, l.2) : P)) ((l.1, 0) : P) σ := by
        have h1 : HasDerivAt (fun σ : ℝ => σ * l.1) l.1 σ := by
          simpa using (hasDerivAt_id σ).mul_const l.1
        exact h1.prodMk (hasDerivAt_const σ l.2)
      have h2 := HasFDerivAt.comp_hasDerivAt (x := σ) (f := fun σ : ℝ => ((σ * l.1, l.2) : P))
        ((hb.differentiable (by simp)).differentiableAt.hasFDerivAt
          (x := ((σ * l.1, l.2) : P))) hcurve
      have e : fderiv ℝ b (σ * l.1, l.2) (l.1, 0) = l.1 * fderiv ℝ b (σ * l.1, l.2) (1, 0) := by
        rw [clm_basis (fderiv ℝ b (σ * l.1, l.2)) (l.1, 0)]
        simp
      rw [← e]
      exact h2
    have hcont : Continuous (fun σ : ℝ => l.1 * fderiv ℝ b (σ * l.1, l.2) (1, 0)) := by
      have : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    simp only [one_mul, zero_mul] at hFTC
    rw [← hFTC, intervalIntegral.integral_const_mul]
    show l.1 * _ = l.1 * (J (nem Hd ιI (cemb l)) onePt)
    rw [J_apply, onePt_coe]
    congr 1
    apply intervalIntegral.integral_congr
    intro σ hσ
    have hσ1 : |σ| ≤ 1 := uIcc_abs onePt hσ
    have e1 : ((pr σ : I) : ℝ) = σ := pr_of_mem hσ1
    simp [nem, Hd, cemb, ιI, e1]

theorem division (a b : P → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha0 : a 0 = 0)
    (hda : fderiv ℝ a 0 ≠ 0) (hab : ∀ᶠ z in 𝓝 (0:P), a z = 0 → b z = 0) :
    ∃ g : P → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ z in 𝓝 (0:P), b z = a z * g z := by
  set α := fderiv ℝ a 0 (1, 0) with hα
  set β := fderiv ℝ a 0 (0, 1) with hβ
  -- a complementary linear coordinate
  obtain ⟨ℓ, e, he⟩ : ∃ (ℓ : P →L[ℝ] ℝ) (e : P ≃L[ℝ] P),
      (e : P →L[ℝ] P) = (fderiv ℝ a 0).prod ℓ := by
    by_cases h : α = 0
    · have hβ0 : β ≠ 0 := by
        intro hβ0
        apply hda
        apply ContinuousLinearMap.ext
        intro v
        rw [clm_basis (fderiv ℝ a 0) v, ← hα, ← hβ, h, hβ0]
        simp
      refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearEquiv.equivOfInverse
        ((fderiv ℝ a 0).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (β⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - α • ContinuousLinearMap.snd ℝ ℝ ℝ))) ?_ ?_, rfl⟩
      · intro v
        ext
        · simp
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', FunLike.coe_smul,
            FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [clm_basis (fderiv ℝ a 0) v, ← hα, ← hβ]
          field_simp
          ring
      · intro v
        ext
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', FunLike.coe_smul,
            FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [clm_basis (fderiv ℝ a 0) _, ← hα, ← hβ]
          field_simp
          ring
        · simp
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearEquiv.equivOfInverse
        ((fderiv ℝ a 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((α⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - β • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) ?_ ?_, rfl⟩
      · intro v
        ext
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', FunLike.coe_smul,
            FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [clm_basis (fderiv ℝ a 0) v, ← hα, ← hβ]
          field_simp
          ring
        · simp
      · intro v
        ext
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', FunLike.coe_smul,
            FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [clm_basis (fderiv ℝ a 0) _, ← hα, ← hβ]
          field_simp
          ring
        · simp
  set Θ : P → P := fun z => (a z, ℓ z) with hΘdef
  have hΘ : ContDiff ℝ ∞ Θ := ha.prodMk ℓ.contDiff
  have hΘd : HasFDerivAt Θ ((fderiv ℝ a 0).prod ℓ) 0 :=
    ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk ℓ.hasFDerivAt
  have hΘ0 : Θ 0 = 0 := by
    show (a 0, ℓ 0) = 0
    rw [ha0, map_zero]; rfl
  obtain ⟨k, hk0, hksm, hfk, hkf⟩ := ldiff Θ hΘ e (he.trans hΘd.fderiv.symm) hΘ0
  have hkc' : Tendsto k (𝓝 0) (𝓝 0) := by
    have := hksm.self_of_nhds.continuousAt.tendsto
    rwa [hk0] at this
  -- `b` in the straightened coordinates
  obtain ⟨Bt, hBt, hBteq⟩ := ext_smooth (fun y => b (k y))
    (hksm.mono fun y hy => hb.contDiffAt.comp y hy)
  have hzero : ∀ᶠ y in 𝓝 (0:P), y.1 = 0 → Bt y = 0 := by
    filter_upwards [hBteq, hfk, hkc'.eventually hab] with y h1 h2 h3 hy
    rw [h1]
    apply h3
    have := congrArg Prod.fst h2
    simp only [hΘdef] at this
    rw [this, hy]
  obtain ⟨h, hh, hhad⟩ := hadamard Bt hBt
  refine ⟨fun z => h (Θ z), hh.comp hΘ, ?_⟩
  have hΘc : Tendsto Θ (𝓝 0) (𝓝 0) := by
    have := hΘ.continuous.continuousAt.tendsto (x := 0)
    rwa [hΘ0] at this
  have hc2 : Tendsto (fun z : P => (((0:ℝ), (Θ z).2) : P)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun z : P => (((0:ℝ), (Θ z).2) : P)) := by fun_prop
    have := hcont.continuousAt.tendsto (x := 0)
    simp only [hΘ0] at this
    exact this
  filter_upwards [hkf, hΘc.eventually hBteq, hc2.eventually hzero] with z h1 h2 h3
  have h4 := hhad (Θ z)
  rw [h2, h1, h3 rfl, sub_zero] at h4
  exact h4

end Division



section Final
open OMA.S_mo_486656

/-- the first integral with the two coordinates exchanged: `v_x = g v_y`, `v_y ≠ 0` -/
theorem transport' (g : P → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ v : P → ℝ, v 0 = 0 ∧ (∀ᶠ z in 𝓝 (0:P), ContDiffAt ℝ ∞ v z) ∧
      fderiv ℝ v 0 (0, 1) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0:P), fderiv ℝ v z (1, 0) = g z * fderiv ℝ v z (0, 1) := by
  have hg' : ContDiff ℝ ∞ (fun q : P => g (q.2, q.1)) := by fun_prop
  obtain ⟨w, hw0, hwsm, hwx, hwpde⟩ := transport (fun q : P => g (q.2, q.1)) hg'
  let sw : P →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hsw : ∀ z : P, sw z = (z.2, z.1) := fun z => rfl
  have hswc : Tendsto (fun z : P => sw z) (𝓝 0) (𝓝 0) := by
    have := sw.continuous.continuousAt.tendsto (x := 0)
    rwa [map_zero] at this
  have hfd : ∀ z : P, ContDiffAt ℝ ∞ w (sw z) →
      HasFDerivAt (fun z : P => w (sw z)) ((fderiv ℝ w (sw z)).comp sw) z := by
    intro z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt).comp z sw.hasFDerivAt
  refine ⟨fun z => w (sw z), by simp [hw0], ?_, ?_, ?_⟩
  · filter_upwards [hswc.eventually hwsm] with z hz
    exact hz.comp z sw.contDiff.contDiffAt
  · have h0 : ContDiffAt ℝ ∞ w (sw 0) := by rw [map_zero]; exact hwsm.self_of_nhds
    rw [(hfd 0 h0).fderiv]
    show fderiv ℝ w (sw 0) (1, 0) ≠ 0
    rw [map_zero]
    exact hwx
  · filter_upwards [hswc.eventually hwsm, hswc.eventually hwpde] with z hz hz2
    rw [(hfd z hz).fderiv]
    exact hz2

lemma smooth_dir (f : P → ℝ) (v : P) (hf : ∀ᶠ z in 𝓝 (0:P), ContDiffAt ℝ ∞ f z) :
    ∀ᶠ z in 𝓝 (0:P), ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z v) z := by
  filter_upwards [hf] with z hz
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hz.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

lemma smoothA (φ : GermFun) (hφ : smooth φ) : smooth (A φ) := by
  have := smooth_dir φ (1, 0) hφ
  filter_upwards [this] with z hz
  exact hz.neg

lemma smoothB (φ : GermFun) (hφ : smooth φ) : smooth (B φ) := by
  have := smooth_dir φ (0, 1) hφ
  filter_upwards [this] with z hz
  exact contDiffAt_fst.sub hz

lemma hasFDerivAt_dir (f : P → ℝ) (v : P) (z : P) (hf : ContDiffAt ℝ ∞ f z) :
    HasFDerivAt (fun z => fderiv ℝ f z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (h1.differentiableAt (by simp)).hasFDerivAt

lemma mixed (f : P → ℝ) (z : P) (hf : ContDiffAt ℝ ∞ f z) :
    dx (dy f) z = dy (dx f) z := by
  have h1 : dx (dy f) z = fderiv ℝ (fderiv ℝ f) z (1, 0) (0, 1) := by
    show fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) z (1, 0) = _
    rw [(hasFDerivAt_dir f (0, 1) z hf).fderiv]; rfl
  have h2 : dy (dx f) z = fderiv ℝ (fderiv ℝ f) z (0, 1) (1, 0) := by
    show fderiv ℝ (fun z => fderiv ℝ f z (1, 0)) z (0, 1) = _
    rw [(hasFDerivAt_dir f (1, 0) z hf).fderiv]; rfl
  have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hsymm : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt h2le
  rw [h1, h2]
  exact hsymm.eq _ _

lemma jac_one (φ u v : GermFun) (hφ : smooth φ) (hu : smooth u) (hv : smooth v)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) :
    ∀ᶠ z in 𝓝 (0 : Plane), jac u v z = 1 := by
  filter_upwards [hφ, hu, hv, eventually_eventually_nhds.2 h] with z hφz huz hvz hz
  have hud : HasFDerivAt u (fderiv ℝ u z) z := (huz.differentiableAt (by simp)).hasFDerivAt
  -- derivative of `A φ` in the `y` direction, in two ways
  have hA1 : dy (A φ) z = u z * dy (dx v) z + dx v z * dy u z := by
    have hprod : HasFDerivAt (fun z => u z * fderiv ℝ v z (1, 0)) _ z :=
      hud.mul (hasFDerivAt_dir v (1, 0) z hvz)
    have heq : A φ =ᶠ[𝓝 z] fun z => u z * fderiv ℝ v z (1, 0) := hz.mono fun y hy => hy.1
    show fderiv ℝ (A φ) z (0, 1) = u z * fderiv ℝ (fun z => fderiv ℝ v z (1, 0)) z (0, 1)
      + fderiv ℝ v z (1, 0) * fderiv ℝ u z (0, 1)
    rw [heq.fderiv_eq, hprod.fderiv, (hasFDerivAt_dir v (1, 0) z hvz).fderiv]
    rfl
  have hA2 : dy (A φ) z = - dy (dx φ) z := by
    have hneg : HasFDerivAt (fun z => - fderiv ℝ φ z (1, 0)) _ z :=
      (hasFDerivAt_dir φ (1, 0) z hφz).neg
    show fderiv ℝ (fun z => - fderiv ℝ φ z (1, 0)) z (0, 1)
      = - fderiv ℝ (fun z => fderiv ℝ φ z (1, 0)) z (0, 1)
    rw [hneg.fderiv, (hasFDerivAt_dir φ (1, 0) z hφz).fderiv]
    rfl
  have hB1 : dx (B φ) z = u z * dx (dy v) z + dy v z * dx u z := by
    have hprod : HasFDerivAt (fun z => u z * fderiv ℝ v z (0, 1)) _ z :=
      hud.mul (hasFDerivAt_dir v (0, 1) z hvz)
    have heq : B φ =ᶠ[𝓝 z] fun z => u z * fderiv ℝ v z (0, 1) := hz.mono fun y hy => hy.2
    show fderiv ℝ (B φ) z (1, 0) = u z * fderiv ℝ (fun z => fderiv ℝ v z (0, 1)) z (1, 0)
      + fderiv ℝ v z (0, 1) * fderiv ℝ u z (1, 0)
    rw [heq.fderiv_eq, hprod.fderiv, (hasFDerivAt_dir v (0, 1) z hvz).fderiv]
    rfl
  have hB2 : dx (B φ) z = 1 - dx (dy φ) z := by
    have hsub : HasFDerivAt (fun z : Plane => z.1 - fderiv ℝ φ z (0, 1)) _ z :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).sub
        (hasFDerivAt_dir φ (0, 1) z hφz)
    show fderiv ℝ (fun z : Plane => z.1 - fderiv ℝ φ z (0, 1)) z (1, 0)
      = 1 - fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) z (1, 0)
    rw [hsub.fderiv, (hasFDerivAt_dir φ (0, 1) z hφz).fderiv]
    rfl
  have hm1 := mixed v z hvz
  have hm2 := mixed φ z hφz
  show dx u z * dy v z - dy u z * dx v z = 1
  linear_combination (-1) * hB1 + hA1 + hB2 - hA2 - u z * hm1 - hm2

end Final



section Assemble
open OMA.S_mo_486656

lemma build (φ u v : GermFun) (hφ : smooth φ) (hu : smooth u) (hv : smooth v)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) :
    Generates φ :=
  ⟨u, v, hu, hv, hu0, hv0, ((jac_one φ u v hφ hu hv h).and h).mono
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2⟩⟩

/-- sufficiency when `A` is the regular coefficient -/
lemma suffA (φ : GermFun) (hφ : smooth φ) (hA0 : A φ 0 = 0) (ht : Tests (A φ) (B φ)) :
    Generates φ := by
  obtain ⟨ag, hag, hageq⟩ := ext_smooth (A φ) (smoothA φ hφ)
  obtain ⟨bg, hbg, hbgeq⟩ := ext_smooth (B φ) (smoothB φ hφ)
  have hageq' : ag =ᶠ[𝓝 (0 : P)] A φ := hageq
  have ha0 : ag 0 = 0 := by rw [hageq.self_of_nhds]; exact hA0
  have hda : fderiv ℝ ag 0 ≠ 0 := by rw [hageq'.fderiv_eq]; exact ht.1
  have hab : ∀ᶠ z in 𝓝 (0:P), ag z = 0 → bg z = 0 := by
    filter_upwards [hageq, hbgeq, ht.2] with z h1 h2 h3
    rw [h1, h2]; exact h3
  obtain ⟨g, hg, hdiv⟩ := division ag bg hag hbg ha0 hda hab
  obtain ⟨w, hw0, hwsm, hwx, hwpde⟩ := transport g hg
  have hwxs := smooth_dir w (1, 0) hwsm
  have hne : ∀ᶠ z in 𝓝 (0:P), fderiv ℝ w z (1, 0) ≠ 0 :=
    hwxs.self_of_nhds.continuousAt.eventually_ne hwx
  refine build φ (fun z => A φ z / fderiv ℝ w z (1, 0)) w hφ ?_ hwsm ?_ hw0 ?_
  · filter_upwards [smoothA φ hφ, hwxs, hne] with z h1 h2 h3
    exact h1.div h2 h3
  · show A φ 0 / _ = 0
    rw [hA0, zero_div]
  · filter_upwards [hne, hageq, hbgeq, hdiv, hwpde] with z h1 h2 h3 h4 h5
    refine ⟨(div_mul_cancel₀ _ h1).symm, ?_⟩
    show B φ z = A φ z / fderiv ℝ w z (1, 0) * fderiv ℝ w z (0, 1)
    rw [h5, ← h3, h4, h2]
    field_simp

/-- sufficiency when `B` is the regular coefficient -/
lemma suffB (φ : GermFun) (hφ : smooth φ) (hB0 : B φ 0 = 0) (ht : Tests (B φ) (A φ)) :
    Generates φ := by
  obtain ⟨ag, hag, hageq⟩ := ext_smooth (A φ) (smoothA φ hφ)
  obtain ⟨bg, hbg, hbgeq⟩ := ext_smooth (B φ) (smoothB φ hφ)
  have hbgeq' : bg =ᶠ[𝓝 (0 : P)] B φ := hbgeq
  have hb0 : bg 0 = 0 := by rw [hbgeq.self_of_nhds]; exact hB0
  have hdb : fderiv ℝ bg 0 ≠ 0 := by rw [hbgeq'.fderiv_eq]; exact ht.1
  have hba : ∀ᶠ z in 𝓝 (0:P), bg z = 0 → ag z = 0 := by
    filter_upwards [hageq, hbgeq, ht.2] with z h1 h2 h3
    rw [h1, h2]; exact h3
  obtain ⟨g, hg, hdiv⟩ := division bg ag hbg hag hb0 hdb hba
  obtain ⟨w, hw0, hwsm, hwy, hwpde⟩ := transport' g hg
  have hwys := smooth_dir w (0, 1) hwsm
  have hne : ∀ᶠ z in 𝓝 (0:P), fderiv ℝ w z (0, 1) ≠ 0 :=
    hwys.self_of_nhds.continuousAt.eventually_ne hwy
  refine build φ (fun z => B φ z / fderiv ℝ w z (0, 1)) w hφ ?_ hwsm ?_ hw0 ?_
  · filter_upwards [smoothB φ hφ, hwys, hne] with z h1 h2 h3
    exact h1.div h2 h3
  · show B φ 0 / _ = 0
    rw [hB0, zero_div]
  · filter_upwards [hne, hageq, hbgeq, hdiv, hwpde] with z h1 h2 h3 h4 h5
    refine ⟨?_, (div_mul_cancel₀ _ h1).symm⟩
    show A φ z = B φ z / fderiv ℝ w z (0, 1) * fderiv ℝ w z (1, 0)
    rw [h5, ← h2, h4, h3]
    field_simp

/-- necessity -/
lemma necessity (φ : GermFun) (h : Generates φ) : Criterion φ := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hev⟩ := h
  obtain ⟨hj, hA, hB⟩ := hev.self_of_nhds
  have hA0 : A φ 0 = 0 := by rw [hA, hu0, zero_mul]
  have hB0 : B φ 0 = 0 := by rw [hB, hu0, zero_mul]
  refine ⟨hA0, hB0, ?_⟩
  have hud : HasFDerivAt u (fderiv ℝ u 0) 0 :=
    (hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hdu : fderiv ℝ u 0 ≠ 0 := by
    intro h0
    have : jac u v 0 = 0 := by
      show fderiv ℝ u 0 (1, 0) * dy v 0 - fderiv ℝ u 0 (0, 1) * dx v 0 = 0
      rw [h0]; simp
    rw [this] at hj
    exact zero_ne_one hj
  -- a general step: a nonvanishing partial derivative of `v` gives the test
  have step : ∀ (d : P) (a b : GermFun), fderiv ℝ v 0 d ≠ 0 →
      (∀ᶠ z in 𝓝 (0 : Plane), a z = u z * fderiv ℝ v z d) →
      (∀ᶠ z in 𝓝 (0 : Plane), u z = 0 → b z = 0) → Tests a b := by
    intro d a b hd ha hb
    have hvd := smooth_dir v d hv
    have hprod : HasFDerivAt (fun z => u z * fderiv ℝ v z d) _ 0 :=
      hud.mul (hasFDerivAt_dir v d 0 hv.self_of_nhds)
    have heq : a =ᶠ[𝓝 (0 : P)] fun z => u z * fderiv ℝ v z d := ha
    refine ⟨?_, ?_⟩
    · rw [heq.fderiv_eq, hprod.fderiv, hu0, zero_smul, zero_add]
      exact smul_ne_zero hd hdu
    · have hne : ∀ᶠ z in 𝓝 (0:P), fderiv ℝ v z d ≠ 0 :=
        hvd.self_of_nhds.continuousAt.eventually_ne hd
      filter_upwards [hne, ha, hb] with z h1 h2 h3 h4
      rw [h2] at h4
      exact h3 ((mul_eq_zero.1 h4).resolve_right h1)
  by_cases hx : dx v 0 = 0
  · have hy : dy v 0 ≠ 0 := by
      intro hy
      have : jac u v 0 = 0 := by
        show dx u 0 * dy v 0 - dy u 0 * dx v 0 = 0
        rw [hx, hy]; ring
      rw [this] at hj
      exact zero_ne_one hj
    right
    refine step (0, 1) (B φ) (A φ) hy (hev.mono fun z hz => hz.2.2) ?_
    filter_upwards [hev] with z hz h0
    rw [hz.2.1, h0, zero_mul]
  · left
    refine step (1, 0) (A φ) (B φ) hx (hev.mono fun z hz => hz.2.1) ?_
    filter_upwards [hev] with z hz h0
    rw [hz.2.2, h0, zero_mul]

end Assemble

end OMA.X_mo_486656

theorem OMA.solution : type_of% @OMA.S_mo_486656.main := by
  intro φ hφ
  constructor
  · exact OMA.X_mo_486656.necessity φ
  · rintro ⟨hA0, hB0, ht | ht⟩
    · exact OMA.X_mo_486656.suffA φ hφ hA0 ht
    · exact OMA.X_mo_486656.suffB φ hφ hB0 ht
