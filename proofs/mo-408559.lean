import OMAStatements.S_mo_408559
import Mathlib

open scoped ContDiff Manifold Topology

namespace OMA.P408559

/-- fibre shape: reals above -1 that are not integers -/
def P (y : ℝ) : Prop := -1 < y ∧ Real.sin (Real.pi * y) ≠ 0

noncomputable def c (x : ℝ) : ℝ := if 0 < x then 0 else 1

lemma P_shift {y : ℝ} (h : P (y - 1)) : P y := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linarith, fun h0 => h2 ?_⟩
  have h3 : Real.pi * (y - 1) = Real.pi * y - Real.pi := by ring
  rw [h3, Real.sin_sub_pi, h0, neg_zero]

lemma isOpen_P : IsOpen {y : ℝ | P y} := by
  have h1 : IsOpen {y : ℝ | -1 < y} := isOpen_lt continuous_const continuous_id
  have h2 : IsOpen {y : ℝ | Real.sin (Real.pi * y) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact h1.inter h2

def Uset : Set (ℝ × ℝ) := {p | P (p.2 - c p.1)}

lemma isOpen_Uset : IsOpen Uset := by
  have h : Uset = ({p : ℝ × ℝ | 0 < p.1} ∩ {p | P p.2}) ∪ {p | P (p.2 - 1)} := by
    ext p
    simp only [Uset, c, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
    by_cases hp : 0 < p.1
    · simp only [hp, if_true, sub_zero, true_and]
      exact ⟨Or.inl, fun h => h.elim id P_shift⟩
    · simp [hp]
  rw [h]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_P.preimage continuous_snd)).union
    (isOpen_P.preimage (continuous_snd.sub continuous_const))

def Uo : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Uset, isOpen_Uset⟩

lemma snd_ne_zero {p : ℝ × ℝ} (hp : p ∈ Uo) : p.2 ≠ 0 := by
  have hp' : P (p.2 - c p.1) := hp
  intro h0
  unfold c at hp'
  split_ifs at hp' with hx
  · apply hp'.2
    rw [h0]
    simp
  · have h1 := hp'.1
    rw [h0] at h1
    linarith

def fmap (p : Uo) : ℝ := p.1.1

lemma val_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val : Uo → ℝ × ℝ) :=
  contMDiff_subtype_val

lemma fmap_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fmap :=
  (contMDiff_iff_contDiff.mpr contDiff_fst).comp val_smooth

noncomputable def phi (a b : ℝ) (p : Uo) : Uo := by
  classical
  exact if h : ((b, p.1.2 - c a + c b) : ℝ × ℝ) ∈ Uo then ⟨_, h⟩ else p

lemma phi_mem {a b : ℝ} {p : Uo} (hp : p.1.1 = a) :
    ((b, p.1.2 - c a + c b) : ℝ × ℝ) ∈ Uo := by
  have h : P (p.1.2 - c p.1.1) := p.2
  rw [hp] at h
  show P ((p.1.2 - c a + c b) - c b)
  rwa [add_sub_cancel_right]

lemma phi_val {a b : ℝ} {p : Uo} (hp : p.1.1 = a) :
    (phi a b p).1 = (b, p.1.2 - c a + c b) := by
  unfold phi
  rw [dif_pos (phi_mem hp)]

lemma diffeo (a b : ℝ) :
    OMA.S_mo_408559.AreDiffeomorphic (E := ℝ × ℝ) (fmap ⁻¹' {a}) (fmap ⁻¹' {b}) := by
  have maps : ∀ a b : ℝ, Set.MapsTo (phi a b) (fmap ⁻¹' {a}) (fmap ⁻¹' {b}) := by
    intro a b p hp
    have hp' : p.1.1 = a := hp
    show (phi a b p).1.1 = b
    rw [phi_val hp']
  have linv : ∀ a b : ℝ, Set.LeftInvOn (phi b a) (phi a b) (fmap ⁻¹' {a}) := by
    intro a b p hp
    have hp' : p.1.1 = a := hp
    have hq : (phi a b p).1.1 = b := by rw [phi_val hp']
    apply Subtype.ext
    rw [phi_val hq, phi_val hp']
    ext
    · exact hp'.symm
    · simp
  have smooth : ∀ a b : ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (phi a b) (fmap ⁻¹' {a}) := by
    intro a b p hp
    have hp' : p.1.1 = a := hp
    refine (ContMDiffWithinAt.subtypeVal_comp_iff Uo (phi a b) _ p).mp ?_
    have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × ℝ => ((b, q.2 - c a + c b) : ℝ × ℝ)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    refine ((hT.comp val_smooth).contMDiffAt.contMDiffWithinAt).congr (fun q hq => ?_) ?_
    · have hq' : q.1.1 = a := hq
      exact phi_val hq'
    · exact phi_val hp'
  unfold OMA.S_mo_408559.AreDiffeomorphic
  exact ⟨phi a b, phi b a, maps a b, maps b a, linv a b, linv b a, smooth a b, smooth b a⟩

noncomputable def gam (p : Uo) (t : ℝ) : Uo := by
  classical
  exact if h : ((t, p.1.2) : ℝ × ℝ) ∈ Uo then ⟨_, h⟩ else p

lemma surj (p : Uo) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) fmap p) := by
  have hmem0 : ((p.1.1, p.1.2) : ℝ × ℝ) ∈ Uo := p.2
  have hev : ∀ᶠ t in 𝓝 p.1.1, ((t, p.1.2) : ℝ × ℝ) ∈ Uo := by
    have hc : Continuous (fun t : ℝ => ((t, p.1.2) : ℝ × ℝ)) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Uo.isOpen.mem_nhds hmem0)
  have hg0 : gam p p.1.1 = p := by
    apply Subtype.ext
    unfold gam
    rw [dif_pos hmem0]
  have hgs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (gam p) p.1.1 := by
    refine (ContMDiffAt.subtypeVal_comp_iff Uo (gam p) p.1.1).mp ?_
    have hT : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((t, p.1.2) : ℝ × ℝ)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    refine hT.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    simp only [Function.comp_apply, gam, dif_pos ht]
  have hcomp : (fmap ∘ gam p) =ᶠ[𝓝 p.1.1] id := by
    filter_upwards [hev] with t ht
    simp only [Function.comp_apply, gam, dif_pos ht, fmap, id]
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) fmap (gam p p.1.1) :=
    fmap_smooth.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (gam p) p.1.1 :=
    hgs.mdifferentiableAt (by simp)
  have key := mfderiv_comp (x := p.1.1) hf hg
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fmap ∘ gam p) p.1.1 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1.1 := hcomp.mfderiv_eq
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) fmap (gam p p.1.1)) := by
    intro w
    refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (gam p) p.1.1 w, ?_⟩
    have h2 := congrArg (fun L => L w) key
    rw [h1, mfderiv_id] at h2
    exact h2.symm
  rw [hg0] at hs
  exact hs

lemma not_bundle :
    ¬ OMA.S_mo_408559.IsSmoothFiberBundle (E := ℝ × ℝ) (E' := ℝ) fmap := by
  intro hB
  unfold OMA.S_mo_408559.IsSmoothFiberBundle at hB
  obtain ⟨EF, _, _, _, F, _, _, _, e, hb, -, -⟩ := hB (0 : ℝ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_baseSet 0 hb
  have hx1 : (0 : ℝ) < δ / 2 := by positivity
  have hIcc : Set.Icc (0 : ℝ) (δ / 2) ⊆ e.baseSet := by
    intro v hv
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
    linarith [hv.2]
  have hp0 : ((δ / 2, -1 / 2) : ℝ × ℝ) ∈ Uo := by
    show P ((-1 / 2 : ℝ) - c (δ / 2))
    rw [c, if_pos hx1, sub_zero]
    refine ⟨by norm_num, ?_⟩
    have h3 : Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) := by ring
    rw [h3, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hsrc : (⟨_, hp0⟩ : Uo) ∈ e.source := e.mem_source.mpr (hIcc ⟨hx1.le, le_rfl⟩)
  obtain ⟨t0, ht0⟩ : ∃ t0 : F, t0 = (e ⟨_, hp0⟩).2 := ⟨_, rfl⟩
  have hg1 : e.toOpenPartialHomeomorph.symm (δ / 2, t0) = (⟨_, hp0⟩ : Uo) := by
    rw [ht0]
    exact e.symm_apply_mk_proj hsrc
  have hgf : ∀ v ∈ Set.Icc (0 : ℝ) (δ / 2),
      (e.toOpenPartialHomeomorph.symm (v, t0)).1.1 = v :=
    fun v hv => e.proj_symm_apply' (hIcc hv)
  have hcont : ContinuousOn (fun v : ℝ => (e.toOpenPartialHomeomorph.symm (v, t0)).1.2)
      (Set.Icc (0 : ℝ) (δ / 2)) := by
    have h1 : ContinuousOn (fun v : ℝ => e.toOpenPartialHomeomorph.symm (v, t0))
        (Set.Icc (0 : ℝ) (δ / 2)) := by
      refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (Continuous.continuousOn (by fun_prop)) ?_
      intro v hv
      exact e.mem_target.mpr (hIcc hv)
    exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn h1
  have h0 : 0 < (e.toOpenPartialHomeomorph.symm (0, t0)).1.2 := by
    have hm : P ((e.toOpenPartialHomeomorph.symm (0, t0)).1.2 -
        c (e.toOpenPartialHomeomorph.symm (0, t0)).1.1) :=
      (e.toOpenPartialHomeomorph.symm (0, t0)).2
    rw [hgf 0 ⟨le_rfl, hx1.le⟩, c, if_neg (lt_irrefl _)] at hm
    linarith [hm.1]
  have h1 : (e.toOpenPartialHomeomorph.symm (δ / 2, t0)).1.2 = -1 / 2 := by rw [hg1]
  have hmem : (0 : ℝ) ∈ Set.Icc ((e.toOpenPartialHomeomorph.symm (δ / 2, t0)).1.2)
      ((e.toOpenPartialHomeomorph.symm (0, t0)).1.2) := ⟨by rw [h1]; norm_num, h0.le⟩
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hx1.le hcont hmem
  exact snd_ne_zero (e.toOpenPartialHomeomorph.symm (v, t0)).2 hv0

end OMA.P408559

open OMA.P408559 in
theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, Uo, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fmap,
    ?_, ?_, ?_, ?_⟩
  · exact fmap_smooth
  · exact surj
  · intro a b
    exact diffeo a b
  · exact not_bundle
