import OMAReductions.R_mo_235589_R1

/-!
# Proof of Step `mo-235589.R1.H1`

Proves that the complement `Uᶜ` of every bounded open topological plane `U ⊆ ℝ²`
(`U ≃ₜ EuclideanSpace ℝ (Fin 2)`) is connected.
We show exterior sets `{x | r < ‖x‖}` are path-connected, identify `frontier U` as the
nested intersection of compact connected closures of chart images of exterior sets, deduce
`IsPreconnected (frontier U)` by normal separation and finite intersection, and rule out
clopen separations of `Uᶜ`.
-/

namespace OMA.P_mo_235589_R1_H1

open OMA.R_mo_235589_R1 Set Metric Filter Topology
open scoped unitInterval

private noncomputable def circPt (R t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![R * Real.cos t, R * Real.sin t]

private lemma circPt_continuous (R : ℝ) : Continuous (circPt R) := by
  unfold circPt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i <;> continuity

private lemma circPt_norm {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : ‖circPt R t‖ = R := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : circPt R t 0 = R * Real.cos t := rfl
  have h1 : circPt R t 1 = R * Real.sin t := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsq : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    calc (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2
        = R ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = R ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hR]

private lemma exists_circPt_eq {R : ℝ} (hR : 0 < R) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ = R) : ∃ θ : ℝ, circPt R θ = y := by
  have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = R ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hy
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (by positivity)] at h
    exact h
  let z : ℂ := ⟨y 0 / R, y 1 / R⟩
  have hz_normSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    dsimp [z]
    field_simp
    nlinarith
  have hz_norm : ‖z‖ = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact hz_normSq
    nlinarith [norm_nonneg z]
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz_norm, Complex.ofReal_one, one_mul] at h
  have hcos : Real.cos z.arg = y 0 / R := by
    have hre := congrArg Complex.re hexp
    rwa [Complex.exp_ofReal_mul_I_re] at hre
  have hsin : Real.sin z.arg = y 1 / R := by
    have him := congrArg Complex.im hexp
    rwa [Complex.exp_ofReal_mul_I_im] at him
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change R * Real.cos z.arg = y 0
    rw [hcos]
    field_simp
  · change R * Real.sin z.arg = y 1
    rw [hsin]
    field_simp

private lemma isPreconnected_of_isPathConnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (h : IsPathConnected s) : IsPreconnected s := by
  obtain ⟨x₀, hx₀, hjoin⟩ := h
  have hhit : ∀ (U V : Set X), IsOpen U → IsOpen V → s ⊆ U ∪ V →
      x₀ ∈ U → ∀ w ∈ s, w ∈ V → (s ∩ (U ∩ V)).Nonempty := by
    intro U V hU hV hcov hx₀U w hws hwV
    obtain ⟨γ, hγ⟩ := hjoin hws
    have hpc : IsPreconnected (univ : Set unitInterval) := PreconnectedSpace.isPreconnected_univ
    obtain ⟨t, _, htU, htV⟩ := hpc (γ ⁻¹' U) (γ ⁻¹' V)
      (hU.preimage γ.continuous) (hV.preimage γ.continuous)
      (fun t _ => hcov (hγ t)) ⟨0, mem_univ _, by simpa using hx₀U⟩
      ⟨1, mem_univ _, by simpa using hwV⟩
    exact ⟨γ t, hγ t, htU, htV⟩
  intro U V hU hV hcov ⟨u, hus, huU⟩ ⟨v, hvs, hvV⟩
  rcases hcov hx₀ with hx₀U | hx₀V
  · exact hhit U V hU hV hcov hx₀U v hvs hvV
  · obtain ⟨y, hys, hyV, hyU⟩ := hhit V U hV hU
      (fun z hz => (hcov hz).symm) hx₀V u hus huU
    exact ⟨y, hys, hyU, hyV⟩

private lemma exterior_preconnected {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin 2) | r < ‖x‖} := by
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | r < ‖x‖}
  let R : ℝ := r + 1
  have hR_pos : 0 < R := by linarith
  have hrR : r < R := by linarith
  let x₀ : EuclideanSpace ℝ (Fin 2) := circPt R 0
  have hx₀ : x₀ ∈ E := by
    change r < ‖circPt R 0‖
    rw [circPt_norm hR_pos.le 0]
    exact hrR
  refine isPreconnected_of_isPathConnected ⟨x₀, hx₀, ?_⟩
  intro x hx
  change r < ‖x‖ at hx
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hr hx
  let y : EuclideanSpace ℝ (Fin 2) := (R / ‖x‖) • x
  have hy_norm : ‖y‖ = R := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
  obtain ⟨θ, hθ⟩ := exists_circPt_eq hR_pos hy_norm
  let p₁ : Path x y :=
    { toFun := fun s => ((1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖)) • x
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const
      source' := by simp
      target' := by simp [y] }
  have hp₁ : ∀ s : unitInterval, p₁ s ∈ E := by
    intro s
    change r < ‖((1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖)) • x‖
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hcoeff : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hcoeff]
    have hcalc : ((1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖)) * ‖x‖ =
        (1 - (s : ℝ)) * ‖x‖ + (s : ℝ) * R := by
      field_simp
    rw [hcalc]
    by_cases hs0_eq : (s : ℝ) = 0
    · simpa [hs0_eq] using hx
    · have h1 : (1 - (s : ℝ)) * r ≤ (1 - (s : ℝ)) * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx.le (by linarith)
      have h2 : (s : ℝ) * r < (s : ℝ) * R :=
        mul_lt_mul_of_pos_left hrR (lt_of_le_of_ne hs0 (Ne.symm hs0_eq))
      linarith
  let p₂ : Path y x₀ :=
    { toFun := fun s => circPt R ((1 - (s : ℝ)) * θ)
      continuous_toFun :=
        (circPt_continuous R).comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)
      source' := by simp [hθ]
      target' := by simp [x₀] }
  have hp₂ : ∀ s : unitInterval, p₂ s ∈ E := by
    intro s
    change r < ‖circPt R ((1 - (s : ℝ)) * θ)‖
    rw [circPt_norm hR_pos.le _]
    exact hrR
  have hxy : JoinedIn E x y := ⟨p₁, hp₁⟩
  have hyx₀ : JoinedIn E y x₀ := ⟨p₂, hp₂⟩
  exact (hxy.trans hyx₀).symm

private lemma frontier_eq_iInter {U : Set (EuclideanSpace ℝ (Fin 2))} (ho : IsOpen U)
    (e : U ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    frontier U = ⋂ n : ℕ, closure ((Subtype.val ∘ e.symm) '' {x | (n : ℝ) < ‖x‖}) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Subtype.val ∘ e.symm
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n => {x | (n : ℝ) < ‖x‖}
  let F : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n => closure (g '' E n)
  change frontier U = ⋂ n : ℕ, F n
  have hfront : frontier U = closure U \ U := by
    unfold frontier
    rw [ho.interior_eq]
  rw [hfront]
  ext y
  rw [mem_iInter]
  constructor
  · rintro ⟨hy_cl, hy_nU⟩ n
    let K : Set (EuclideanSpace ℝ (Fin 2)) := g '' Metric.closedBall 0 (n : ℝ)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n : ℝ)).image
        (continuous_subtype_val.comp e.symm.continuous)
    have hK_closed : IsClosed K := hK_compact.isClosed
    have hK_sub : K ⊆ U := by
      rintro z ⟨x, _, rfl⟩
      exact (e.symm x).2
    have hy_nK : y ∉ K := fun hyK => hy_nU (hK_sub hyK)
    rw [_root_.mem_closure_iff]
    intro W hW hyW
    have hWK_open : IsOpen (W ∩ Kᶜ) := hW.inter hK_closed.isOpen_compl
    have hy_WK : y ∈ W ∩ Kᶜ := ⟨hyW, hy_nK⟩
    obtain ⟨z, ⟨hzW, hznK⟩, hzU⟩ := (_root_.mem_closure_iff.mp hy_cl) (W ∩ Kᶜ) hWK_open hy_WK
    refine ⟨z, hzW, ⟨e ⟨z, hzU⟩, ?_, ?_⟩⟩
    · change (n : ℝ) < ‖e ⟨z, hzU⟩‖
      by_contra hle
      have hnot : ¬ (n : ℝ) < ‖e ⟨z, hzU⟩‖ := hle
      have hcb : e ⟨z, hzU⟩ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      apply hznK
      refine ⟨e ⟨z, hzU⟩, hcb, ?_⟩
      change (e.symm (e ⟨z, hzU⟩)).1 = z
      rw [e.symm_apply_apply]
    · change (e.symm (e ⟨z, hzU⟩)).1 = z
      rw [e.symm_apply_apply]
  · intro hyF
    have hF0_sub : F 0 ⊆ closure U := by
      refine closure_minimal ?_ isClosed_closure
      rintro z ⟨x, _, rfl⟩
      exact subset_closure (e.symm x).2
    refine ⟨hF0_sub (hyF 0), ?_⟩
    intro hyU
    obtain ⟨n, hn⟩ := exists_nat_gt ‖e ⟨y, hyU⟩‖
    let B : Set U := e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (n : ℝ)
    have hB_open : IsOpen B := Metric.isOpen_ball.preimage e.continuous
    let W : Set (EuclideanSpace ℝ (Fin 2)) := Subtype.val '' B
    have hW_open : IsOpen W := ho.isOpenMap_subtype_val B hB_open
    have hyW : y ∈ W := by
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      rw [mem_preimage, Metric.mem_ball, dist_zero_right]
      exact hn
    have hdisj : Disjoint W (g '' E n) := by
      rw [disjoint_left]
      rintro z ⟨u, huB, rfl⟩ ⟨x, hxE, hux⟩
      have hu_eq : u = e.symm x := Subtype.val_injective hux.symm
      have heu : e u = x := by rw [hu_eq, e.apply_symm_apply]
      rw [mem_preimage, Metric.mem_ball, dist_zero_right, heu] at huB
      have hx' : (n : ℝ) < ‖x‖ := hxE
      linarith
    have hy_cl := hyF n
    rw [_root_.mem_closure_iff] at hy_cl
    obtain ⟨z, hzW, hzE⟩ := hy_cl W hW_open hyW
    exact hdisj.notMem_of_mem_left hzW hzE

private lemma frontier_preconnected {U : Set (EuclideanSpace ℝ (Fin 2))} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (e : U ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    IsPreconnected (frontier U) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Subtype.val ∘ e.symm
  have hg_cont : Continuous g := continuous_subtype_val.comp e.symm.continuous
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n => {x | (n : ℝ) < ‖x‖}
  let F : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n => closure (g '' E n)
  have hfront : frontier U = ⋂ n : ℕ, F n := frontier_eq_iInter ho e
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun _ => isClosed_closure
  have hF_sub_cl : ∀ n : ℕ, F n ⊆ closure U := by
    intro n
    refine closure_minimal ?_ isClosed_closure
    rintro z ⟨x, _, rfl⟩
    exact subset_closure (e.symm x).2
  have hF0_compact : IsCompact (F 0) :=
    hb.isCompact_closure.of_isClosed_subset (hF_closed 0) (hF_sub_cl 0)
  have hF_anti : Antitone F := by
    intro m n hmn
    refine closure_mono (image_mono fun x hx => ?_)
    have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    change (n : ℝ) < ‖x‖ at hx
    change (m : ℝ) < ‖x‖
    linarith
  have hF_preconn : ∀ n : ℕ, IsPreconnected (F n) := fun n =>
    ((exterior_preconnected (Nat.cast_nonneg n)).image g hg_cont.continuousOn).closure
  rw [hfront]
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  by_contra hdisj_empty
  have hdisj_int : (⋂ n : ℕ, F n) ∩ (U₁ ∩ U₂) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hdisj_empty
  let A : Set (EuclideanSpace ℝ (Fin 2)) := (⋂ n : ℕ, F n) \ U₂
  let B : Set (EuclideanSpace ℝ (Fin 2)) := (⋂ n : ℕ, F n) \ U₁
  have hI_closed : IsClosed (⋂ n : ℕ, F n) := isClosed_iInter hF_closed
  have hA_closed : IsClosed A := hI_closed.sdiff hU₂
  have hB_closed : IsClosed B := hI_closed.sdiff hU₁
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    rcases hcov hxA.1 with hx1 | hx2
    · exact hxB.2 hx1
    · exact hxA.2 hx2
  obtain ⟨V₁, V₂, hV₁, hV₂, hAV₁, hBV₂, hV_disj⟩ := normal_separation hA_closed hB_closed hAB_disj
  have hinter_empty : F 0 ∩ ⋂ n : ℕ, (F n \ (V₁ ∪ V₂)) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false, mem_inter_iff, mem_iInter, Set.mem_sdiff]
    rintro ⟨_, hx⟩
    have hxI : x ∈ ⋂ n : ℕ, F n := mem_iInter.mpr fun n => (hx n).1
    have hxnV : x ∉ V₁ ∪ V₂ := (hx 0).2
    rcases hcov hxI with hx1 | hx2
    · by_cases hx2' : x ∈ U₂
      · have hne : x ∈ (⋂ n : ℕ, F n) ∩ (U₁ ∩ U₂) := ⟨hxI, hx1, hx2'⟩
        rw [hdisj_int] at hne
        exact hne
      · exact hxnV (Or.inl (hAV₁ ⟨hxI, hx2'⟩))
    · exact hxnV (Or.inr (hBV₂ ⟨hxI, fun hx1 => by
        have hne : x ∈ (⋂ n : ℕ, F n) ∩ (U₁ ∩ U₂) := ⟨hxI, hx1, hx2⟩
        rw [hdisj_int] at hne
        exact hne⟩))
  have hfin_fun : ∀ n : ℕ, IsClosed (F n \ (V₁ ∪ V₂)) :=
    fun n => (hF_closed n).sdiff (hV₁.union hV₂)
  obtain ⟨t, ht⟩ := hF0_compact.elim_finite_subfamily_closed (fun n => F n \ (V₁ ∪ V₂))
    hfin_fun hinter_empty
  let N : ℕ := t.sup id
  have hFN_empty : F N \ (V₁ ∪ V₂) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false, Set.mem_sdiff]
    intro hx
    have hx0 : x ∈ F 0 := hF_anti (Nat.zero_le N) hx.1
    have hxt : x ∈ ⋂ n ∈ t, (F n \ (V₁ ∪ V₂)) := by
      simp only [mem_iInter, Set.mem_sdiff]
      intro n hn
      exact ⟨hF_anti (Finset.le_sup (f := id) hn) hx.1, hx.2⟩
    have hx_mem : x ∈ F 0 ∩ ⋂ n ∈ t, (F n \ (V₁ ∪ V₂)) := ⟨hx0, hxt⟩
    rw [ht] at hx_mem
    exact hx_mem
  have hFN_sub : F N ⊆ V₁ ∪ V₂ := by
    intro x hx
    by_contra hxn
    have hdiff : x ∈ F N \ (V₁ ∪ V₂) := ⟨hx, hxn⟩
    rw [hFN_empty] at hdiff
    exact hdiff
  obtain ⟨x₁, hx₁I, hx₁U₁⟩ := hne₁
  have hx₁A : x₁ ∈ A := by
    refine ⟨hx₁I, fun hx₁U₂ => ?_⟩
    have hne : x₁ ∈ (⋂ n : ℕ, F n) ∩ (U₁ ∩ U₂) := ⟨hx₁I, hx₁U₁, hx₁U₂⟩
    rw [hdisj_int] at hne
    exact hne
  obtain ⟨x₂, hx₂I, hx₂U₂⟩ := hne₂
  have hx₂B : x₂ ∈ B := by
    refine ⟨hx₂I, fun hx₂U₁ => ?_⟩
    have hne : x₂ ∈ (⋂ n : ℕ, F n) ∩ (U₁ ∩ U₂) := ⟨hx₂I, hx₂U₁, hx₂U₂⟩
    rw [hdisj_int] at hne
    exact hne
  have hFN_ne₁ : (F N ∩ V₁).Nonempty := ⟨x₁, mem_iInter.mp hx₁I N, hAV₁ hx₁A⟩
  have hFN_ne₂ : (F N ∩ V₂).Nonempty := ⟨x₂, mem_iInter.mp hx₂I N, hBV₂ hx₂B⟩
  obtain ⟨y, _, hy1, hy2⟩ := hF_preconn N V₁ V₂ hV₁ hV₂ hFN_sub hFN_ne₁ hFN_ne₂
  exact hV_disj.notMem_of_mem_left hy1 hy2

private lemma not_split_of_frontier_subset {U A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsClosed A) (hB : IsClosed B) (hdisj : Disjoint A B) (hunion : A ∪ B = Uᶜ)
    (hB_ne : B.Nonempty) (hU_ne : U.Nonempty) (hfront : frontier U ⊆ A) : False := by
  have hBc : Bᶜ = A ∪ U := by
    ext x
    constructor
    · intro hxB
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · have hxUc : x ∈ Uᶜ := hxU
        rw [← hunion] at hxUc
        rcases hxUc with hxA | hxB'
        · exact Or.inl hxA
        · exact False.elim (hxB hxB')
    · rintro (hxA | hxU) hxB
      · exact hdisj.notMem_of_mem_left hxA hxB
      · have hxUc : x ∈ Uᶜ := by
          rw [← hunion]
          exact Or.inr hxB
        exact hxUc hxU
  have hAU_closed : IsClosed (A ∪ U) := by
    rw [← closure_subset_iff_isClosed, closure_union, hA.closure_eq, closure_eq_self_union_frontier]
    rintro x (hxA | hxU | hxf)
    · exact Or.inl hxA
    · exact Or.inr hxU
    · exact Or.inl (hfront hxf)
  have hB_open : IsOpen B := by
    rw [← isClosed_compl_iff, hBc]
    exact hAU_closed
  have hB_clopen : IsClopen B := ⟨hB, hB_open⟩
  rcases isClopen_iff.mp hB_clopen with rfl | hBuniv
  · exact hB_ne.ne_empty rfl
  · obtain ⟨u, huU⟩ := hU_ne
    have huB : u ∈ B := hBuniv ▸ mem_univ u
    have huUc : u ∈ Uᶜ := by
      rw [← hunion]
      exact Or.inr huB
    exact huUc huU

end OMA.P_mo_235589_R1_H1

open OMA.R_mo_235589_R1 OMA.P_mo_235589_R1_H1 Set Metric in
theorem OMA.solution : OMA.R_mo_235589_R1.H1 := by
  intro U ho hb ⟨e⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hUR⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
    let M : ℝ := max R 0 + 1
    have hM : 0 ≤ M := by positivity
    refine ⟨circPt M 0, ?_⟩
    intro hcU
    have hball : dist (circPt M 0) 0 < R := hUR hcU
    rw [dist_zero_right, circPt_norm hM 0] at hball
    have hMR : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    linarith
  · intro O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂
    by_contra hdisj_empty
    have hdisj_int : Uᶜ ∩ (O₁ ∩ O₂) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj_empty
    let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := Uᶜ \ O₂
    let A₂ : Set (EuclideanSpace ℝ (Fin 2)) := Uᶜ \ O₁
    have hUc_closed : IsClosed Uᶜ := ho.isClosed_compl
    have hA₁_closed : IsClosed A₁ := hUc_closed.sdiff hO₂
    have hA₂_closed : IsClosed A₂ := hUc_closed.sdiff hO₁
    have hA_disj : Disjoint A₁ A₂ := by
      rw [disjoint_left]
      intro x hx₁ hx₂
      rcases hcov hx₁.1 with hxO₁ | hxO₂
      · exact hx₂.2 hxO₁
      · exact hx₁.2 hxO₂
    have hA_union : A₁ ∪ A₂ = Uᶜ := by
      ext x
      constructor
      · rintro (hx | hx) <;> exact hx.1
      · intro hxUc
        rcases hcov hxUc with hxO₁ | hxO₂
        · by_cases hxO₂' : x ∈ O₂
          · have hne : x ∈ Uᶜ ∩ (O₁ ∩ O₂) := ⟨hxUc, hxO₁, hxO₂'⟩
            rw [hdisj_int] at hne
            exact False.elim hne
          · exact Or.inl ⟨hxUc, hxO₂'⟩
        · exact Or.inr ⟨hxUc, fun hxO₁ => by
            have hne : x ∈ Uᶜ ∩ (O₁ ∩ O₂) := ⟨hxUc, hxO₁, hxO₂⟩
            rw [hdisj_int] at hne
            exact hne⟩
    have hA₁_ne : A₁.Nonempty := by
      obtain ⟨x, hxUc, hxO₁⟩ := hne₁
      refine ⟨x, hxUc, fun hxO₂ => ?_⟩
      have hne : x ∈ Uᶜ ∩ (O₁ ∩ O₂) := ⟨hxUc, hxO₁, hxO₂⟩
      rw [hdisj_int] at hne
      exact hne
    have hA₂_ne : A₂.Nonempty := by
      obtain ⟨x, hxUc, hxO₂⟩ := hne₂
      refine ⟨x, hxUc, fun hxO₁ => ?_⟩
      have hne : x ∈ Uᶜ ∩ (O₁ ∩ O₂) := ⟨hxUc, hxO₁, hxO₂⟩
      rw [hdisj_int] at hne
      exact hne
    have hU_ne : U.Nonempty := ⟨(e.symm 0).1, (e.symm 0).2⟩
    have hfront_sub : frontier U ⊆ Uᶜ := by
      intro x hx
      have h' := hx
      unfold frontier at h'
      rw [ho.interior_eq] at h'
      exact h'.2
    have hfront_pc := frontier_preconnected ho hb e
    by_cases hf₁ : (frontier U ∩ O₁).Nonempty
    · by_cases hf₂ : (frontier U ∩ O₂).Nonempty
      · obtain ⟨y, hyf, hy1, hy2⟩ :=
          hfront_pc O₁ O₂ hO₁ hO₂ (hfront_sub.trans hcov) hf₁ hf₂
        have hne : y ∈ Uᶜ ∩ (O₁ ∩ O₂) := ⟨hfront_sub hyf, hy1, hy2⟩
        rw [hdisj_int] at hne
        exact hne
      · have hf_sub : frontier U ⊆ A₁ := by
          intro x hx
          refine ⟨hfront_sub hx, fun hxO₂ => ?_⟩
          rcases hcov (hfront_sub hx) with hxO₁ | _
          · exact hf₂ ⟨x, hx, hxO₂⟩
          · exact hf₂ ⟨x, hx, hxO₂⟩
        exact not_split_of_frontier_subset hA₁_closed hA₂_closed hA_disj hA_union hA₂_ne hU_ne hf_sub
    · have hf_sub : frontier U ⊆ A₂ := by
        intro x hx
        exact ⟨hfront_sub hx, fun hxO₁ => hf₁ ⟨x, hx, hxO₁⟩⟩
      exact not_split_of_frontier_subset hA₂_closed hA₁_closed hA_disj.symm
        (by rw [union_comm, hA_union]) hA₁_ne hU_ne hf_sub
