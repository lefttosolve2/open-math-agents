import OMAStatements.S_mo_278456

-- Problem: MathOverflow 278456 (regular surfaces with boundary and C^1 domains).
-- Disproof of the reading in statements/mo-278456.lean: for the punctured disk
-- U = B(0,1) minus {0} in the plane, closure U is the closed disk, a regular 2-surface with
-- boundary of class C^1, but the boundary of U is not C^1 in Evans' sense at 0.

namespace OMA.P_mo_278456

open OMA.S_mo_278456
open Metric

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def U : Set E2 := ball (0:E2) 1 \ {0}

lemma closure_U : closure U = closedBall (0:E2) 1 := by
  apply le_antisymm
  · rw [← closure_ball (0:E2) one_ne_zero]; exact closure_mono Set.sdiff_subset
  · rw [← closure_ball (0:E2) one_ne_zero]
    have : U = ball (0:E2) 1 ∩ {0}ᶜ := rfl
    rw [this]
    refine closure_minimal ?_ isClosed_closure
    exact (dense_compl_singleton (0:E2)).open_subset_closure_inter isOpen_ball

lemma not_evans : ¬ HasC1Boundary 1 U := by
  intro h
  have h0 : (0:E2) ∈ frontier U := by
    have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
    rw [frontier, closure_U, hUo.interior_eq]
    simp [U]
  obtain ⟨r, hr, γ, L, -, hEq⟩ := h 0 h0
  set u : E2 := L.symm (EuclideanSpace.single 1 1)
  have hu : ‖u‖ = 1 := by simp [u]
  set τ : ℝ := - (min r 1 / 2)
  have hτ1 : τ < 0 := by
    have := lt_min hr one_pos; show -(min r 1 / 2) < 0; linarith
  have hτ2 : |τ| < min r 1 := by
    have := lt_min hr one_pos; rw [abs_of_neg hτ1]; show -(-(min r 1 / 2)) < _; linarith
  have hLu : L (τ • u) = τ • EuclideanSpace.single 1 1 := by simp [u]
  have hmem : τ • u ∈ U ∩ ball 0 r := by
    have hn : ‖τ • u‖ = |τ| := by rw [norm_smul, hu]; simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_ball, dist_zero_right, hn]; exact lt_of_lt_of_le hτ2 (min_le_right _ _)
    · simp only [Set.mem_singleton_iff]; intro h; rw [h, norm_zero] at hn; linarith [abs_pos.mpr hτ1.ne]
    · simp only [mem_ball, dist_zero_right, hn]; exact lt_of_lt_of_le hτ2 (min_le_left _ _)
  have h0mem : (0:E2) ∉ U ∩ ball 0 r := by simp [U]
  rw [hEq] at hmem h0mem
  simp only [Set.mem_ofPred_eq, hLu, map_zero] at hmem h0mem
  have e : (WithLp.toLp 2 (fun i : Fin 1 => (τ • EuclideanSpace.single (1:Fin 2) (1:ℝ)) (Fin.castSucc i)) : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (fun i : Fin 1 => (0 : E2) (Fin.castSucc i)) := by
    ext i; fin_cases i; simp
  rw [e] at hmem
  simp at hmem h0mem
  linarith [h0mem hr]


lemma nsq (y : E2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

noncomputable def g (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

noncomputable def Φ (t : E2) : E2 :=
  t 0 • EuclideanSpace.single 0 1 + (g (t 0) - t 1) • EuclideanSpace.single 1 1

@[simp] lemma Φ0 (t : E2) : Φ t 0 = t 0 := by simp [Φ]
@[simp] lemma Φ1 (t : E2) : Φ t 1 = g (t 0) - t 1 := by simp [Φ]

lemma ΦΦ (t : E2) : Φ (Φ t) = t := by
  ext i; fin_cases i <;> simp

lemma Φ_cont : Continuous Φ := by
  unfold Φ g; fun_prop

lemma g_contDiffAt {x : ℝ} (hx : |x| < 1) : ContDiffAt ℝ 1 g x := by
  have h1 : 1 - x ^ 2 ≠ 0 := by
    have : x ^ 2 < 1 := by
      have := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2; simpa using this
    linarith
  unfold g
  exact (Real.contDiffAt_sqrt h1).comp x (by fun_prop)

lemma Φ_contDiffAt {t : E2} (ht : |t 0| < 1) : ContDiffAt ℝ 1 Φ t := by
  have hp : ContDiff ℝ 1 (fun t : E2 => t 0) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun t : E2 => t 1) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hg : ContDiffAt ℝ 1 (fun t : E2 => g (t 0)) t :=
    ContDiffAt.comp (g := g) (f := fun t : E2 => t 0) t (g_contDiffAt ht) hp.contDiffAt
  unfold Φ
  exact (hp.contDiffAt.smul contDiffAt_const).add ((hg.sub hp1.contDiffAt).smul contDiffAt_const)

def O1 : Set E2 := {t | |t 0| < 1 / 2 ∧ t 1 < 1 / 2}

lemma O1_open : IsOpen O1 := by
  exact (isOpen_lt (f := fun t : E2 => |t 0|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun t : E2 => t 1) (by fun_prop) continuous_const)

lemma g_big {x : ℝ} (hx : |x| < 1 / 2) : 1 / 2 < g x := by
  unfold g
  rw [show (1:ℝ)/2 = Real.sqrt (1/4) by
    rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt (by norm_num)
  have := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
  nlinarith

lemma g_sq {x : ℝ} (hx : |x| < 1 / 2) : g x ^ 2 = 1 - x ^ 2 := by
  unfold g
  rw [Real.sq_sqrt]
  have := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
  nlinarith

lemma Φ_norm {t : E2} (ht : t ∈ O1 ∩ halfSpace 1) : ‖Φ t‖ ≤ 1 := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := ht
  simp only [halfSpace, Set.mem_ofPred_eq] at h2
  have hb := g_big h0
  have hs := g_sq h0
  have : ‖Φ t‖ ^ 2 ≤ 1 := by
    rw [nsq]; simp only [Φ0, Φ1]
    have : Fin.last 1 = (1 : Fin 2) := rfl
    rw [this] at h2
    nlinarith
  nlinarith [norm_nonneg (Φ t)]

lemma halfSpace_of {z : E2} (hz : ‖z‖ ≤ 1) : 0 ≤ (Φ z) (Fin.last 1) := by
  show 0 ≤ Φ z 1
  rw [Φ1]
  have h := nsq z
  have : z 1 ≤ g (z 0) := by
    unfold g
    calc z 1 ≤ |z 1| := le_abs_self _
      _ = Real.sqrt (z 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  linarith

lemma uniqueDiff_A (O : Set E2) (hO : IsOpen O) : UniqueDiffOn ℝ (O ∩ halfSpace 1) := by
  rw [Set.inter_comm]
  apply UniqueDiffOn.inter _ hO
  apply uniqueDiffOn_convex
  · intro a ha b hb s u hs hu hsu
    simp only [halfSpace, Set.mem_ofPred_eq] at *
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · refine ⟨EuclideanSpace.single 1 1, ?_⟩
    rw [mem_interior]
    refine ⟨{t | 0 < t 1}, ?_, isOpen_lt continuous_const (by fun_prop), by simp⟩
    intro t ht; exact le_of_lt (show 0 < t 1 from ht)


lemma Φ_zero : Φ 0 = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [g]

lemma Φ_hasFDerivAt {t : E2} (ht : |t 0| < 1) :
    ∃ (d : ℝ) (D : E2 →L[ℝ] E2), HasFDerivAt Φ D t ∧
      D (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1 ∧
      D (EuclideanSpace.single 1 1) = - EuclideanSpace.single 1 1 := by
  have hgd : DifferentiableAt ℝ g (t 0) := (g_contDiffAt ht).differentiableAt (by norm_num)
  have hp0 : HasFDerivAt (fun t : E2 => t 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun t : E2 => t 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hg : HasFDerivAt (fun t : E2 => g (t 0)) (deriv g (t 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) t :=
    HasDerivAt.comp_hasFDerivAt (f := fun t : E2 => t 0) t hgd.hasDerivAt hp0
  refine ⟨deriv g (t 0), _, (hp0.smul_const _).add ((hg.sub hp1).smul_const _), ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

lemma pair_indep (D : E2 →L[ℝ] E2) (d : ℝ) (h0 : D (EuclideanSpace.single 0 1) =
    EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1)
    (h1 : D (EuclideanSpace.single 1 1) = - EuclideanSpace.single 1 1) :
    LinearIndependent ℝ (fun i : Fin 2 => D (EuclideanSpace.single i 1)) := by
  have : (fun i : Fin 2 => D (EuclideanSpace.single i 1)) =
      ![D (EuclideanSpace.single 0 1), D (EuclideanSpace.single 1 1)] := by
    ext i : 1; fin_cases i <;> rfl
  rw [this, LinearIndependent.pair_iff, h0, h1]
  intro s u hsu
  have e0 := congrArg (fun v : E2 => v 0) hsu
  have e1 := congrArg (fun v : E2 => v 1) hsu
  simp at e0 e1
  refine ⟨e0, ?_⟩
  rw [e0] at e1; simpa using e1

lemma reg : IsRegularSurfaceWithBoundary 1 2 1 (closedBall (0:E2) 1) := by
  refine ⟨⟨0, by simp⟩, fun x hx => ?_⟩
  rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq
  · -- interior point: a translation chart
    set ρ : ℝ := (1 - ‖x‖) / 2 with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    set c : E2 := EuclideanSpace.single 1 ρ
    have hmaps : ∀ t ∈ ball c ρ ∩ halfSpace 1, ‖t + (x - c)‖ ≤ 1 := by
      intro t ht
      have h1 : ‖t - c‖ < ρ := by simpa [dist_eq_norm] using ht.1
      calc ‖t + (x - c)‖ = ‖(t - c) + x‖ := by congr 1; abel
        _ ≤ ‖t - c‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 := by rw [hρ] at h1; linarith
    refine ⟨ball c ρ ∩ halfSpace 1, fun t => t + (x - c), ⟨ball c ρ, isOpen_ball, rfl⟩,
      fun t ht => by simpa using hmaps t ht, fun a _ b _ hab => add_right_cancel hab,
      (contDiff_id.add contDiff_const).contDiffOn, ⟨c, ⟨mem_ball_self hρ0, ?_⟩, by simp⟩, ?_, ?_⟩
    · simp [halfSpace, c, hρ0.le]
    · rintro B - ⟨OB, hOB, rfl⟩
      refine ⟨{y | y - (x - c) ∈ OB ∩ ball c ρ},
        (hOB.inter isOpen_ball).preimage (by fun_prop), ?_⟩
      ext y
      constructor
      · rintro ⟨t, ⟨htB, htA⟩, rfl⟩
        exact ⟨⟨by simpa using htB, by simpa using htA.1⟩, by simpa using hmaps t htA⟩
      · rintro ⟨⟨h1, h2⟩, -⟩
        refine ⟨y - (x - c), ⟨h1, h2, ?_⟩, by simp⟩
        have hn : ‖(y - (x - c) - c) 1‖ ≤ ‖y - (x - c) - c‖ := PiLp.norm_apply_le _ _
        have hd : ‖y - (x - c) - c‖ < ρ := by simpa [dist_eq_norm] using h2
        show 0 ≤ (y - (x - c)) 1
        have : (y - (x - c) - c) 1 = (y - (x - c)) 1 - ρ := by simp [c]
        rw [this, Real.norm_eq_abs] at hn
        have := (abs_le.mp (hn.trans hd.le)).1
        linarith
    · intro t ht
      have hD : HasFDerivAt (fun t : E2 => t + (x - c)) (ContinuousLinearMap.id ℝ E2) t :=
        (hasFDerivAt_id t).add_const _
      rw [hD.hasFDerivWithinAt.fderivWithin (uniqueDiff_A _ isOpen_ball t ht)]
      have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
      simp only [OrthonormalBasis.coe_toBasis] at h
      have e : ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) = fun i => EuclideanSpace.single i 1 := by
        ext i : 1; simp [EuclideanSpace.basisFun_apply]
      simpa [e] using h
  · -- boundary point: a graph chart composed with a reflection
    set R := Submodule.reflection (ℝ ∙ (EuclideanSpace.single (1 : Fin 2) (1:ℝ) - x))ᗮ
    have hR : R (EuclideanSpace.single 1 1) = x := Submodule.reflection_sub (by simp [heq])
    refine ⟨O1 ∩ halfSpace 1, fun t => R (Φ t), ⟨O1, O1_open, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa [LinearIsometryEquiv.norm_map] using Φ_norm ht
    · intro a _ b _ hab
      have h := R.injective hab
      have e0 := congrArg (fun v : E2 => v 0) h
      have e1 := congrArg (fun v : E2 => v 1) h
      simp only [Φ0, Φ1] at e0 e1
      rw [e0] at e1
      ext i; fin_cases i
      · exact e0
      · simpa using e1
    · intro t ht
      have h0 : |t 0| < 1 := by linarith [ht.1.1]
      exact (R.contDiff.comp_contDiffAt t (Φ_contDiffAt h0)).contDiffWithinAt
    · refine ⟨0, ⟨⟨by simp, by simp⟩, by simp [halfSpace]⟩, ?_⟩
      simp only [Φ_zero, hR]
    · rintro B - ⟨OB, hOB, rfl⟩
      refine ⟨{y | Φ (R.symm y) ∈ OB ∩ O1},
        (hOB.inter O1_open).preimage (Φ_cont.comp R.symm.continuous), ?_⟩
      ext y
      constructor
      · rintro ⟨t, ⟨htB, htA⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show Φ (R.symm (R (Φ t))) ∈ OB ∩ O1
          rw [LinearIsometryEquiv.symm_apply_apply, ΦΦ]
          exact ⟨htB, htA.1⟩
        · simpa [LinearIsometryEquiv.norm_map] using Φ_norm htA
      · rintro ⟨⟨h1, h2⟩, hy⟩
        refine ⟨Φ (R.symm y), ⟨h1, h2, ?_⟩, ?_⟩
        · apply halfSpace_of
          simpa [LinearIsometryEquiv.norm_map] using hy
        · show R (Φ (Φ (R.symm y))) = y
          rw [ΦΦ, LinearIsometryEquiv.apply_symm_apply]
    · intro t ht
      have h0 : |t 0| < 1 := by linarith [ht.1.1]
      obtain ⟨d, D, hd, hD0, hD1⟩ := Φ_hasFDerivAt h0
      have hRd := (R.toContinuousLinearEquiv : E2 →L[ℝ] E2).hasFDerivAt.comp t hd
      rw [show (fun t => R (Φ t)) = (R.toContinuousLinearEquiv : E2 →L[ℝ] E2) ∘ Φ from rfl,
        hRd.hasFDerivWithinAt.fderivWithin (uniqueDiff_A _ O1_open t ht)]
      have hli := pair_indep D d hD0 hD1
      have := hli.map' (R.toLinearEquiv : E2 →ₗ[ℝ] E2) (LinearEquiv.ker _)
      exact this

theorem disproof_main : ¬ (∀ m : ℕ, 1 ≤ m → ∀ U : Set (EuclideanSpace ℝ (Fin (m + 1))),
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      (HasC1Boundary m U ↔ IsRegularSurfaceWithBoundary m (m + 1) 1 (closure U))) := by
  intro h
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUb : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
  have hUn : U.Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1/2), ?_, ?_⟩
    · simp; norm_num
    · simp
  have := h 1 le_rfl U hUo hUb hUn
  rw [closure_U] at this
  exact not_evans (this.mpr reg)

end OMA.P_mo_278456

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278456.main) := OMA.P_mo_278456.disproof_main
