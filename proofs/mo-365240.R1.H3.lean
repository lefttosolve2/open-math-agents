import OMAReductions.R_mo_365240_R1
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.UrysohnsLemma

open ZeroAtInfty Topology Filter

namespace OMA.P_mo_365240_R1_H3

section BasicHelpers

variable {X : Type} [TopologicalSpace X]
variable {A : Type} [NonUnitalCStarAlgebra A]

private lemma norm_eval_le (f : C₀(X, A)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

private lemma norm_le_of_forall {f : C₀(X, A)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : X, ‖f x‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private def mulBump (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) : C₀(X, A) where
  toFun t := (φ t : ℂ) • g t
  continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul g.continuous
  zero_at_infty' := by
    have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
      mem_cocompact.mpr ⟨tsupport φ, hφ, Set.Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]

@[simp]
private lemma mulBump_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) (t : X) :
    mulBump φ hφ g t = (φ t : ℂ) • g t := rfl

private lemma mulBump_mul_left (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (u g : C₀(X, A)) :
    mulBump φ hφ (u * g) = mulBump φ hφ u * g := by
  ext t
  change (φ t : ℂ) • (u t * g t) = ((φ t : ℂ) • u t) * g t
  rw [smul_mul_assoc]

private lemma exists_pos_bound_of_compactSupport (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : X, |φ t| ≤ M := by
  obtain ⟨C, hC⟩ := hφ.exists_bound_of_continuousOn φ.continuous.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun t => ?_⟩
  by_cases ht : t ∈ tsupport φ
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC t ht) (le_max_left C 1)
  · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
    exact le_trans zero_le_one (le_max_right C 1)

private lemma closed_ideal_mulBump {I : TwoSidedIdeal C₀(X, A)}
    (hI : IsClosed (I : Set C₀(X, A))) (φ : C(X, ℝ)) (hφ : HasCompactSupport φ)
    (g : C₀(X, A)) (hg : g ∈ I) : mulBump φ hφ g ∈ I := by
  change mulBump φ hφ g ∈ (I : Set C₀(X, A))
  rw [← hI.closure_eq]
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  obtain ⟨M, hMpos, hM⟩ := exists_pos_bound_of_compactSupport φ hφ
  let ε : ℝ := (δ / (2 * M)) ^ 2
  have hε : 0 < ε := sq_pos_of_pos (div_pos hδ (by linarith))
  let _ : PartialOrder C₀(X, A) := CStarAlgebra.spectralOrder C₀(X, A)
  let _ : StarOrderedRing C₀(X, A) := CStarAlgebra.spectralOrderedRing C₀(X, A)
  let a : C₀(X, A) := g * star g
  have ha_nonneg : 0 ≤ a := mul_star_self_nonneg g
  have ha_sa : IsSelfAdjoint a := ha_nonneg.isSelfAdjoint
  have hspec : ∀ r ∈ quasispectrum ℝ a, 0 ≤ r :=
    quasispectrum_nonneg_of_nonneg a ha_nonneg
  let f : ℝ → ℝ := fun r => r / (ε + r)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_cont : ContinuousOn f (quasispectrum ℝ a) := by
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) fun r hr => ?_
    exact ne_of_gt (by linarith [hspec r hr])
  let u : C₀(X, A) := cfcₙ f a
  have hu_sa : star u = u := by
    change star (cfcₙ f a) = cfcₙ f a
    rw [← cfcₙ_star]
    simp
  have hmem : mulBump φ hφ (u * g) ∈ I := by
    rw [mulBump_mul_left]
    exact I.mul_mem_left (mulBump φ hφ u) g hg
  have hsq : ‖u * g - g‖ * ‖u * g - g‖ ≤ ε := by
    rw [← CStarRing.norm_self_mul_star]
    have hexpand : (u * g - g) * star (u * g - g) = u * a * u - u * a - a * u + a := by
      rw [star_sub, star_mul, hu_sa]
      simp only [a, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hexpand]
    have hid_cont : ContinuousOn (id : ℝ → ℝ) (quasispectrum ℝ a) := continuousOn_id
    have hfa_cont : ContinuousOn (fun r => f r * r) (quasispectrum ℝ a) := hf_cont.mul hid_cont
    have hfaf_cont : ContinuousOn (fun r => f r * r * f r) (quasispectrum ℝ a) :=
      hfa_cont.mul hf_cont
    have haf_cont : ContinuousOn (fun r => r * f r) (quasispectrum ℝ a) := hid_cont.mul hf_cont
    have hcfc_eq : u * a * u - u * a - a * u + a =
        cfcₙ (fun r => f r * r * f r - f r * r - r * f r + r) a := by
      have ha_eq : a = cfcₙ (id : ℝ → ℝ) a := (cfcₙ_id ℝ a).symm
      calc u * a * u - u * a - a * u + a
          = cfcₙ f a * cfcₙ id a * cfcₙ f a - cfcₙ f a * cfcₙ id a -
              cfcₙ id a * cfcₙ f a + cfcₙ id a := by rw [← ha_eq]
        _ = cfcₙ (fun r => f r * r) a * cfcₙ f a - cfcₙ (fun r => f r * r) a -
              cfcₙ (fun r => r * f r) a + cfcₙ id a := by
            rw [← cfcₙ_mul f id a hf_cont hf0 hid_cont rfl,
                ← cfcₙ_mul id f a hid_cont rfl hf_cont hf0]
            rfl
        _ = cfcₙ (fun r => f r * r * f r) a - cfcₙ (fun r => f r * r) a -
              cfcₙ (fun r => r * f r) a + cfcₙ id a := by
            rw [← cfcₙ_mul (fun r => f r * r) f a hfa_cont (by simp [hf0]) hf_cont hf0]
        _ = cfcₙ (fun r => f r * r * f r - f r * r) a -
              cfcₙ (fun r => r * f r) a + cfcₙ id a := by
            rw [← cfcₙ_sub (fun r => f r * r * f r) (fun r => f r * r) a
              hfaf_cont (by simp [hf0]) hfa_cont (by simp [hf0])]
        _ = cfcₙ (fun r => f r * r * f r - f r * r - r * f r) a + cfcₙ id a := by
            rw [← cfcₙ_sub (fun r => f r * r * f r - f r * r) (fun r => r * f r) a
              (hfaf_cont.sub hfa_cont) (by simp [hf0]) haf_cont (by simp [hf0])]
        _ = cfcₙ (fun r => f r * r * f r - f r * r - r * f r + r) a := by
            rw [← cfcₙ_add (fun r => f r * r * f r - f r * r - r * f r) id a
              ((hfaf_cont.sub hfa_cont).sub haf_cont) (by simp [hf0]) hid_cont rfl]
            rfl
    rw [hcfc_eq]
    refine norm_cfcₙ_le fun r hr => ?_
    have hr0 : 0 ≤ r := hspec r hr
    have hden : 0 < ε + r := by linarith
    have hval : f r * r * f r - f r * r - r * f r + r = r * ε ^ 2 / (ε + r) ^ 2 := by
      dsimp [f]
      field_simp [ne_of_gt hden]
      ring
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hr0 (sq_nonneg ε)) (sq_nonneg _))]
    rw [div_le_iff₀ (sq_pos_of_pos hden)]
    nlinarith [sq_nonneg ε, sq_nonneg r, mul_nonneg (sq_nonneg ε) hr0, mul_nonneg hε.le (sq_nonneg r)]
  have hnorm_diff : ‖u * g - g‖ ≤ δ / (2 * M) := by
    have hle : ‖u * g - g‖ ^ 2 ≤ (δ / (2 * M)) ^ 2 := by
      rw [sq]
      exact hsq
    exact le_of_sq_le_sq hle (div_nonneg hδ.le (by linarith))
  refine ⟨mulBump φ hφ (u * g), hmem, ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖mulBump φ hφ g - mulBump φ hφ (u * g)‖ ≤ δ / 2 := by
    apply norm_le_of_forall (by linarith)
    intro t
    have hsub : (mulBump φ hφ g - mulBump φ hφ (u * g)) t =
        (φ t : ℂ) • (g - u * g) t := by
      change (φ t : ℂ) • g t - (φ t : ℂ) • (u * g) t = (φ t : ℂ) • (g t - (u * g) t)
      rw [smul_sub]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |φ t| * ‖(g - u * g) t‖
        ≤ M * ‖g - u * g‖ :=
          mul_le_mul (hM t) (norm_eval_le (g - u * g) t) (norm_nonneg _) hMpos.le
      _ = M * ‖u * g - g‖ := by rw [norm_sub_rev]
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hnorm_diff hMpos.le
      _ = δ / 2 := by field_simp [ne_of_gt hMpos]
  linarith

end BasicHelpers

section Reconstruction

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {A : Type} [NonUnitalCStarAlgebra A]

omit [LocallyCompactSpace X] [T2Space X] in
private lemma isCompact_norm_ge (f : C₀(X, A)) {r : ℝ} (hr : 0 < r) :
    IsCompact {x : X | r ≤ ‖f x‖} := by
  have hpre : f ⁻¹' Metric.ball (0 : A) r ∈ cocompact X :=
    f.zero_at_infty' (Metric.ball_mem_nhds 0 hr)
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hpre
  have hsub : {x : X | r ≤ ‖f x‖} ⊆ K := by
    intro x hx
    by_contra hxK
    have hlt : dist (f x) 0 < r := hK_sub hxK
    rw [dist_zero_right] at hlt
    linarith [show r ≤ ‖f x‖ from hx]
  exact hK_comp.of_isClosed_subset
    (isClosed_le continuous_const (continuous_norm.comp f.continuous)) hsub

private lemma exists_eval_eq (x : X) (a : A) : ∃ f : C₀(X, A), f x = a := by
  obtain ⟨φ, h1, _, hsupp, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isOpen_univ.isClosed_compl (by simp)
  let f : C₀(X, A) :=
    { toFun := fun t => (φ t : ℂ) • a
      continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
      zero_at_infty' := by
        have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
          mem_cocompact.mpr ⟨tsupport φ, hsupp, Set.Subset.rfl⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem] with t ht
        simp [image_eq_zero_of_notMem_tsupport ht] }
  refine ⟨f, ?_⟩
  change (φ x : ℂ) • a = a
  have hx1 : φ x = 1 := h1 (Set.mem_singleton x)
  rw [hx1, Complex.ofReal_one, one_smul]

private def closedFiberIdeal (I : TwoSidedIdeal C₀(X, A)) (x : X) : TwoSidedIdeal A :=
  let S : Set A := (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A))
  TwoSidedIdeal.mk' (closure S)
    (subset_closure ⟨0, I.zero_mem, rfl⟩)
    (fun {a b} ha hb => by
      obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.mp ha
      obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.mp hb
      refine mem_closure_iff_seq_limit.mpr ⟨fun n => u n + v n, fun n => ?_, hu.add hv⟩
      obtain ⟨f, hfI, hfx⟩ := huS n
      obtain ⟨g, hgI, hgx⟩ := hvS n
      exact ⟨f + g, I.add_mem hfI hgI, by simp [hfx, hgx]⟩)
    (fun {a} ha => by
      obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.mp ha
      refine mem_closure_iff_seq_limit.mpr ⟨fun n => -u n, fun n => ?_, hu.neg⟩
      obtain ⟨f, hfI, hfx⟩ := huS n
      exact ⟨-f, I.neg_mem hfI, by simp [hfx]⟩)
    (fun {a b} hb => by
      obtain ⟨h, hhx⟩ := exists_eval_eq (X := X) x a
      obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.mp hb
      refine mem_closure_iff_seq_limit.mpr
        ⟨fun n => a * v n, fun n => ?_, tendsto_const_nhds.mul hv⟩
      obtain ⟨g, hgI, hgx⟩ := hvS n
      exact ⟨h * g, I.mul_mem_left h g hgI, by simp [hhx, hgx]⟩)
    (fun {a b} ha => by
      obtain ⟨h, hhx⟩ := exists_eval_eq (X := X) x b
      obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.mp ha
      refine mem_closure_iff_seq_limit.mpr
        ⟨fun n => u n * b, fun n => ?_, hu.mul tendsto_const_nhds⟩
      obtain ⟨f, hfI, hfx⟩ := huS n
      exact ⟨f * h, I.mul_mem_right f h hfI, by simp [hfx, hhx]⟩)

private lemma mem_closedFiberIdeal_iff (I : TwoSidedIdeal C₀(X, A)) (x : X) (a : A) :
    a ∈ closedFiberIdeal I x ↔ a ∈ closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A))) := by
  unfold closedFiberIdeal
  exact TwoSidedIdeal.mem_mk' ..

private lemma coe_closedFiberIdeal (I : TwoSidedIdeal C₀(X, A)) (x : X) :
    (closedFiberIdeal I x : Set A) =
      closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A))) :=
  Set.ext fun a => mem_closedFiberIdeal_iff I x a

private lemma telescoping_sum {m : ℕ} (a : Fin m → ℝ) :
    (∑ k : Fin m, (∏ j : Fin m with j.val < k.val, (1 - a j)) * a k) +
      ∏ j : Fin m, (1 - a j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ k : Fin m,
        (∏ j : Fin (m + 1) with j.val < k.castSucc.val, (1 - a j)) =
          ∏ j : Fin m with j.val < k.val, (1 - a j.castSucc) := by
      intro k
      refine Finset.prod_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 k.is_lt⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.castSucc, by simp [hj], rfl⟩
      · intro j _; rfl
    have hlast : (∏ j : Fin (m + 1) with j.val < (Fin.last m).val, (1 - a j)) =
        ∏ j : Fin m, (1 - a j.castSucc) := by
      refine Finset.prod_bij (fun j _ => ⟨j.val, by simp_all⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j _; exact ⟨j.castSucc, by simp [Fin.is_lt], rfl⟩
      · intro j _; rfl
    simp_rw [hcast, hlast]
    have hih := ih (fun j => a j.castSucc)
    linarith

private lemma mem_iff_forall_mem_closedFiber (I : TwoSidedIdeal C₀(X, A))
    (hI : IsClosed (I : Set C₀(X, A))) (f : C₀(X, A)) :
    f ∈ I ↔ ∀ x : X, f x ∈ closedFiberIdeal I x := by
  constructor
  · intro hf x
    exact (mem_closedFiberIdeal_iff I x (f x)).mpr (subset_closure ⟨f, hf, rfl⟩)
  · intro hforall
    change f ∈ (I : Set C₀(X, A))
    rw [← hI.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let K : Set X := {x : X | ε / 2 ≤ ‖f x‖}
    have hK_comp : IsCompact K := isCompact_norm_ge f (by linarith)
    have hcov : ∀ x ∈ K, ∃ (g : C₀(X, A)) (U V : Set X),
        g ∈ I ∧ IsOpen U ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ interior V ∧
        ∀ t ∈ U, ‖f t - g t‖ < ε / 2 := by
      intro x _
      have hfx : f x ∈ closure ((fun h : C₀(X, A) => h x) '' (I : Set C₀(X, A))) :=
        (mem_closedFiberIdeal_iff I x (f x)).mp (hforall x)
      obtain ⟨_, ⟨g, hgI, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hfx (ε / 2) (by linarith)
      let U : Set X := {t : X | ‖f t - g t‖ < ε / 2}
      have hU : IsOpen U :=
        isOpen_lt (continuous_norm.comp (f.continuous.sub g.continuous)) continuous_const
      have hxU : x ∈ U := by
        change ‖f x - g x‖ < ε / 2
        rwa [dist_eq_norm] at hdist
      obtain ⟨V, hV_comp, _, hxV, hVU⟩ :=
        exists_compact_closed_between (isCompact_singleton (x := x)) hU
          (Set.singleton_subset_iff.mpr hxU)
      exact ⟨g, U, V, hgI, hU, hV_comp, hVU, hxV (Set.mem_singleton x), fun t ht => ht⟩
    choose gOf UOf VOf hgOf hUOf hVOf hVUOf hxVOf hboundOf using fun x : K => hcov x.1 x.2
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K => interior (VOf x))
      (fun _ => isOpen_interior) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVOf ⟨x, hx⟩⟩)
    let e := s.equivFin
    let m := s.card
    let idx : Fin m → K := fun i => (e.symm i).1
    have hpsi : ∀ i : Fin m, ∃ ψ : C(X, ℝ),
        Set.EqOn ψ 1 (VOf (idx i)) ∧ Set.EqOn ψ 0 (UOf (idx i))ᶜ ∧
        HasCompactSupport ψ ∧ ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hdisj : Disjoint (VOf (idx i)) (UOf (idx i))ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr (hVUOf (idx i))
      exact exists_continuous_one_zero_of_isCompact (hVOf (idx i)) (hUOf (idx i)).isClosed_compl hdisj
    choose ψ hψ1 hψ0 hψsupp hψIcc using hpsi
    let φ : Fin m → C(X, ℝ) := fun k =>
      ⟨fun t => (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t,
        (continuous_finsetProd _ fun j _ => continuous_const.sub (ψ j).continuous).mul
          (ψ k).continuous⟩
    have hφ_supp : ∀ k : Fin m, HasCompactSupport (φ k) := by
      intro k
      refine (hψsupp k).mono fun t ht => ?_
      simp only [Function.mem_support, ne_eq] at ht ⊢
      intro h0
      apply ht
      change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
      rw [h0, mul_zero]
    have hφ_nonneg : ∀ (k : Fin m) (t : X), 0 ≤ φ k t := fun k t =>
      mul_nonneg (Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]) (hψIcc k t).1
    let G : C₀(X, A) := ∑ k : Fin m, mulBump (φ k) (hφ_supp k) (gOf (idx k))
    have hGI : G ∈ I :=
      sum_mem fun k _ => closed_ideal_mulBump hI (φ k) (hφ_supp k) (gOf (idx k)) (hgOf (idx k))
    refine ⟨G, hGI, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f - G‖ ≤ ε / 2 := by
      apply norm_le_of_forall (by linarith)
      intro t
      let r : ℝ := ∏ j : Fin m, (1 - ψ j t)
      have hr_nonneg : 0 ≤ r := Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]
      have htel : (∑ k : Fin m, φ k t) + r = 1 := telescoping_sum (fun j => ψ j t)
      have htelC : ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) = 1 := by exact_mod_cast htel
      have hdecomp :
          (f - G) t = (r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t) := by
        have hGt : G t = ∑ k : Fin m, (φ k t : ℂ) • gOf (idx k) t := by
          let ev : C₀(X, A) →+ A := AddMonoidHom.mk' (fun h => h t) (fun _ _ => rfl)
          exact map_sum ev (fun k : Fin m => mulBump (φ k) (hφ_supp k) (gOf (idx k))) Finset.univ
        change f t - G t = _
        rw [hGt]
        have h1 : f t = ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) • f t := by rw [htelC, one_smul]
        conv_lhs => rw [h1]
        rw [add_smul, Finset.sum_smul]
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        abel
      rw [hdecomp]
      have hterm_le : ∀ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ ≤ φ k t * (ε / 2) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg k t)]
        by_cases htU : t ∈ UOf (idx k)
        · exact mul_le_mul_of_nonneg_left (hboundOf (idx k) t htU).le (hφ_nonneg k t)
        · have hψ0t : ψ k t = 0 := hψ0 k htU
          have hφ0t : φ k t = 0 := by
            change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
            rw [hψ0t, mul_zero]
          rw [hφ0t, zero_mul, zero_mul]
      have hr_le : ‖(r : ℂ) • f t‖ ≤ r * (ε / 2) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
        by_cases htK : t ∈ K
        · have hmemU := hs htK
          simp only [Set.mem_iUnion] at hmemU
          rcases hmemU with ⟨x, hxs, htx⟩
          let k0 : Fin m := e ⟨x, hxs⟩
          have hidx : idx k0 = x := by simp [idx, k0]
          have htV : t ∈ VOf (idx k0) := by rw [hidx]; exact interior_subset htx
          have hψ1t : ψ k0 t = 1 := hψ1 k0 htV
          have hr0 : r = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [hψ1t, sub_self])
          rw [hr0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (not_le.mp htK).le hr_nonneg
      calc ‖(r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖
          ≤ ‖(r : ℂ) • f t‖ + ‖∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖ := norm_add_le _ _
        _ ≤ r * (ε / 2) + ∑ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ :=
            add_le_add hr_le (norm_sum_le _ _)
        _ ≤ r * (ε / 2) + ∑ k : Fin m, φ k t * (ε / 2) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm_le k)
        _ = ((∑ k : Fin m, φ k t) + r) * (ε / 2) := by rw [← Finset.sum_mul]; ring
        _ = ε / 2 := by rw [htel, one_mul]
    linarith

end Reconstruction

end OMA.P_mo_365240_R1_H3

theorem OMA.solution : OMA.R_mo_365240_R1.H3 := by
  intro X _ _ _ A _ _ I hI
  exact ⟨OMA.P_mo_365240_R1_H3.closedFiberIdeal I,
    OMA.P_mo_365240_R1_H3.coe_closedFiberIdeal I,
    OMA.P_mo_365240_R1_H3.mem_iff_forall_mem_closedFiber I hI⟩
