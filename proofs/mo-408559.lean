import OMAStatements.S_mo_408559
import Mathlib

namespace OMA.P408559
open Real Set Filter Topology
open scoped ContDiff Manifold

lemma tan_eq_iff (a x : ℝ) (hx : cos x ≠ 0) :
    tan x = a ↔ ∃ k : ℤ, x = arctan a + k * π := by
  constructor
  · intro h
    set k : ℤ := ⌊x / π + 1 / 2⌋ with hk
    have h1 := Int.floor_le (x / π + 1 / 2)
    have h2 := Int.lt_floor_add_one (x / π + 1 / 2)
    rw [← hk] at h1 h2
    have hpi := pi_pos
    have e1 : (k : ℝ) * π ≤ x + π / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hpi.le
      rw [add_mul, div_mul_cancel₀ _ hpi.ne'] at this; linarith
    have e2 : x + π / 2 < (k + 1) * π := by
      have := mul_lt_mul_of_pos_right h2 hpi
      rw [add_mul, div_mul_cancel₀ _ hpi.ne'] at this; linarith
    have hne : x - k * π ≠ -(π / 2) := by
      intro he
      apply hx
      rw [cos_eq_zero_iff]
      refine ⟨k - 1, ?_⟩
      push_cast
      linarith
    have hlo : -(π / 2) < x - k * π := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    have hhi : x - k * π < π / 2 := by linarith
    refine ⟨k, ?_⟩
    have ht : tan (x - k * π) = a := by
      rw [← h]; exact (tan_periodic.sub_int_mul_eq k)
    rw [← ht, arctan_tan hlo hhi]; ring
  · rintro ⟨k, rfl⟩
    rw [tan_periodic.int_mul k (arctan a), tan_arctan]

def U : TopologicalSpace.Opens ℝ :=
  ⟨{x | cos x ≠ 0 ∧ x ≠ 0}, (isOpen_ne_fun continuous_cos continuous_const).inter isOpen_ne⟩

noncomputable def fU : U → ℝ := fun p => tan p.1

lemma cos_ne (p : U) : cos p.1 ≠ 0 := p.2.1

lemma fiber_sep (a : ℝ) (p q : U) (hp : fU p = a) (hq : fU q = a) (hpq : p ≠ q) :
    π ≤ |p.1 - q.1| := by
  obtain ⟨k, hk⟩ := (tan_eq_iff a p.1 (cos_ne p)).1 hp
  obtain ⟨j, hj⟩ := (tan_eq_iff a q.1 (cos_ne q)).1 hq
  have hkj : k ≠ j := by
    rintro rfl; exact hpq (Subtype.ext (hk.trans hj.symm))
  rw [hk, hj, show arctan a + k * π - (arctan a + j * π) = ((k - j : ℤ) : ℝ) * π by push_cast; ring,
    abs_mul, abs_of_pos pi_pos]
  have : (1 : ℝ) ≤ |((k - j : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkj)
  nlinarith [pi_pos]

lemma fiber_infinite (a : ℝ) : (fU ⁻¹' {a}).Infinite := by
  have hmem : ∀ n : ℕ, arctan a + ((n + 1 : ℕ) : ℤ) * π ∈ (U : Set ℝ) := by
    intro n
    have hc : cos (arctan a + ((n + 1 : ℕ) : ℤ) * π) ≠ 0 := by
      intro h0
      rw [cos_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have h3 := arctan_lt_pi_div_two a
      have h4 := neg_pi_div_two_lt_arctan a
      have hpi := pi_pos
      -- arctan a = (2m+1)π/2 - (n+1)π, so arctan a / π + 1/2 is an integer in (0,1)
      have e : arctan a = ((m - (n + 1 : ℕ) : ℤ) : ℝ) * π + π / 2 := by push_cast at hm ⊢; linarith
      rw [e] at h3 h4
      have h5 : ((m - (n + 1 : ℕ) : ℤ) : ℝ) < 0 := by
        by_contra hc; have hc := le_of_not_gt hc; nlinarith
      have h6 : -1 < ((m - (n + 1 : ℕ) : ℤ) : ℝ) := by
        by_contra hc; have hc := le_of_not_gt hc; nlinarith
      have h5' : (m - (n + 1 : ℕ) : ℤ) < 0 := by exact_mod_cast h5
      have h6' : -1 < (m - (n + 1 : ℕ) : ℤ) := by exact_mod_cast h6
      omega
    refine ⟨hc, ?_⟩
    have := neg_pi_div_two_lt_arctan a
    have hpi := pi_pos
    push_cast
    nlinarith
  let g : ℕ → U := fun n => ⟨_, hmem n⟩
  have hg : Function.Injective g := by
    intro m n h
    have := congrArg Subtype.val h
    simp only [g] at this
    have h2 : (((m + 1 : ℕ) : ℤ) : ℝ) = (((n + 1 : ℕ) : ℤ) : ℝ) := by
      have := add_left_cancel this
      exact mul_right_cancel₀ pi_pos.ne' this
    exact_mod_cast (by exact_mod_cast h2 : (m + 1 : ℕ) = n + 1) |> Nat.succ_injective
  refine Set.infinite_of_injective_forall_mem hg (fun n => ?_)
  show tan (arctan a + ((n + 1 : ℕ) : ℤ) * π) = a
  exact (tan_eq_iff a _ (hmem n).1).2 ⟨_, rfl⟩

lemma fiber_countable (a : ℝ) : (fU ⁻¹' {a}).Countable := by
  have : ∀ p : fU ⁻¹' {a}, ∃ k : ℤ, p.1.1 = arctan a + k * π :=
    fun p => (tan_eq_iff a p.1.1 (cos_ne p.1)).1 p.2
  choose k hk using this
  have : Function.Injective k := by
    intro p q h
    apply Subtype.ext; apply Subtype.ext
    rw [hk p, hk q, h]
  exact Set.countable_coe_iff.mp (Function.Injective.countable this)

lemma cmdwa_singleton (g : U → U) (x : U) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g {x} x := by
  rw [contMDiffWithinAt_iff']
  refine ⟨continuousWithinAt_singleton, ?_⟩
  apply (contDiffWithinAt_singleton (x := extChartAt 𝓘(ℝ, ℝ) x x)).mono
  rintro z ⟨hz, hz2⟩
  simp only [mem_preimage, mem_inter_iff, mem_singleton_iff] at hz2
  rw [mem_singleton_iff]
  have := PartialEquiv.right_inv _ hz
  rw [hz2.1] at this
  exact this.symm

lemma fiber_smooth (a : ℝ) (g : U → U) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g (fU ⁻¹' {a}) := by
  intro x hx
  have heq : (fU ⁻¹' {a} : Set U) =ᶠ[𝓝 x] ({x} : Set U) := by
    have hopen : IsOpen {q : U | |q.1 - x.1| < π} :=
      isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
        continuous_const
    have hmem : {q : U | |q.1 - x.1| < π} ∈ 𝓝 x :=
      hopen.mem_nhds (by simp [pi_pos])
    filter_upwards [hmem] with q hq
    apply propext
    constructor
    · intro hq'
      by_contra hne
      have := fiber_sep a q x hq' hx hne
      linarith
    · intro hq'
      have hq'' : q = x := hq'
      rw [hq'']; exact hx
  exact (contMDiffWithinAt_congr_set heq).2 (cmdwa_singleton g x)

lemma fU_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fU := by
  intro x
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ tan x.1 :=
    (contDiffAt_tan.2 (cos_ne x)).contMDiffAt
  exact h1.comp x (contMDiff_subtype_val x)

lemma fU_surj (x : U) : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fU x) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fU x :=
    (fU_smooth x).mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  have hev : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x fU =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ) x x)] tan := by
    have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) U (x := x)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      id_eq] at h
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, chartAt_self_eq,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe,
      OpenPartialHomeomorph.toFun_eq_coe, PartialEquiv.refl_symm] at h ⊢
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, fU, id_eq] at hz ⊢
    exact congrArg tan hz.symm
  have hrange : Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = univ := by simp
  rw [hrange, fderivWithin_univ, hev.fderiv_eq]
  have hx0 : extChartAt 𝓘(ℝ, ℝ) x x = x.1 := by simp [extChartAt]; rfl
  rw [hx0, (hasDerivAt_tan (cos_ne x)).hasFDerivAt.fderiv]
  intro (w : ℝ)
  refine ⟨w * cos x.1 ^ 2, ?_⟩
  have hc : cos x.1 ^ 2 ≠ 0 := pow_ne_zero _ (cos_ne x)
  change (w * cos x.1 ^ 2) • (1 / cos x.1 ^ 2) = w
  rw [smul_eq_mul, mul_assoc, mul_one_div_cancel hc, mul_one]

lemma not_bundle : ¬ OMA.S_mo_408559.IsSmoothFiberBundle (E := ℝ) (E' := ℝ) fU := by
  intro h
  obtain ⟨EF, _, _, _, F, _, _, _, e, hb, -, -⟩ := h 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_baseSet 0 hb
  set t0 := ε / 2 with ht0
  have ht0pos : 0 < t0 := by positivity
  have hsub : Icc 0 t0 ⊆ e.baseSet := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have harc_pos : 0 < arctan t0 := arctan_pos.2 ht0pos
  let p : U := ⟨arctan t0, (cos_arctan_pos t0).ne', harc_pos.ne'⟩
  have hfp : fU p = t0 := tan_arctan t0
  have hps : p ∈ e.source := e.mem_source.2 (hfp ▸ hsub ⟨ht0pos.le, le_rfl⟩)
  set v := (e p).2
  let σ : ℝ → U := fun t => e.toOpenPartialHomeomorph.symm (t, v)
  have hσf : ∀ t ∈ Icc 0 t0, fU (σ t) = t := fun t ht => e.proj_symm_apply' (hsub ht)
  have hσt0 : σ t0 = p := by
    have := e.symm_apply_mk_proj hps
    rw [hfp] at this
    exact this
  have hcont : ContinuousOn (fun t => (σ t).1) (Icc 0 t0) := by
    apply continuous_subtype_val.comp_continuousOn
    apply e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (Continuous.continuousOn (continuous_id.prodMk continuous_const))
    intro t ht
    exact e.mem_target.2 (hsub ht)
  have hg0 : tan (σ 0).1 = 0 := hσf 0 ⟨le_rfl, ht0pos.le⟩
  have hgt0 : (σ t0).1 = arctan t0 := by rw [hσt0]
  have hlt : arctan t0 < π / 2 := arctan_lt_pi_div_two t0
  rcases le_or_gt (σ 0).1 0 with h0 | h0
  · obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc ht0pos.le hcont
      ⟨h0, by rw [hgt0]; exact harc_pos.le⟩
    exact (σ t).2.2 hteq
  · have h1 : π / 2 ≤ (σ 0).1 := by
      by_contra hc
      have hc := lt_of_not_ge hc
      exact (tan_pos_of_pos_of_lt_pi_div_two h0 hc).ne' hg0
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' ht0pos.le hcont
      ⟨by rw [hgt0]; exact hlt.le, h1⟩
    apply (σ t).2.1
    simp only at hteq
    rw [hteq, cos_pi_div_two]

lemma fibers_diffeo (a b : ℝ) :
    OMA.S_mo_408559.AreDiffeomorphic (E := ℝ) (fU ⁻¹' {a}) (fU ⁻¹' {b}) := by
  classical
  set A := fU ⁻¹' {a}
  set B := fU ⁻¹' {b}
  have hA : Countable A := (fiber_countable a).to_subtype
  have hB : Countable B := (fiber_countable b).to_subtype
  have hA' : Infinite A := (fiber_infinite a).to_subtype
  have hB' : Infinite B := (fiber_infinite b).to_subtype
  obtain ⟨dA⟩ := nonempty_denumerable A
  obtain ⟨dB⟩ := nonempty_denumerable B
  let eq : A ≃ B := (Denumerable.eqv A).trans (Denumerable.eqv B).symm
  let φ : U → U := fun x => if h : x ∈ A then (eq ⟨x, h⟩).1 else x
  let ψ : U → U := fun x => if h : x ∈ B then (eq.symm ⟨x, h⟩).1 else x
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, fiber_smooth a φ, fiber_smooth b ψ⟩
  · intro x hx; simp only [φ, dif_pos hx]; exact (eq ⟨x, hx⟩).2
  · intro x hx; simp only [ψ, dif_pos hx]; exact (eq.symm ⟨x, hx⟩).2
  · intro x hx
    simp only [φ, ψ, dif_pos hx, dif_pos (eq ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro x hx
    simp only [φ, ψ, dif_pos hx, dif_pos (eq.symm ⟨x, hx⟩).2, Subtype.coe_eta,
      Equiv.apply_symm_apply]

end OMA.P408559

open OMA.P408559 in
theorem OMA.solution : type_of% @OMA.S_mo_408559.main :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, U, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance, ℝ, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fU,
    fU_smooth, fU_surj, fibers_diffeo, not_bundle⟩

