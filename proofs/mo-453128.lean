import OMAStatements.S_mo_453128
import Mathlib

-- Problem: mo-453128
-- Upstream: https://mathoverflow.net/questions/453128
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open Set Filter Topology
open scoped UniformConvergence


namespace OMA.Aux_mo_453128

open OMA.S_mo_453128
open scoped Pointwise

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

lemma singleton_test (φ : WeakDual 𝕜 E) : {φ} ∈ testSets 𝕜 E := by
  intro ε hε
  have hcont : Continuous (fun x : E => φ x) := φ.toStrongDual.continuous
  have h := hcont.continuousAt (x := (0 : E))
  have h' : Tendsto (fun x : E => φ x) (𝓝 0) (𝓝 (0 : 𝕜)) := by
    simpa only [ContinuousAt, map_zero] using h
  refine ⟨{x | ‖φ x‖ < ε}, ?_, ?_⟩
  · have hm := h' (Metric.ball_mem_nhds 0 hε)
    change {x : E | φ x ∈ Metric.ball 0 ε} ∈ 𝓝 0 at hm
    simpa only [Metric.mem_ball, dist_zero_right] using hm
  · intro x hx ψ hψ
    rw [Set.mem_singleton_iff.mp hψ]
    exact hx

lemma test_nonempty : (testSets 𝕜 E).Nonempty :=
  ⟨{0}, singleton_test (0 : WeakDual 𝕜 E)⟩

lemma test_directed : DirectedOn (· ⊆ ·) (testSets 𝕜 E) := by
  intro S hS T hT
  refine ⟨S ∪ T, ?_, subset_union_left, subset_union_right⟩
  intro ε hε
  obtain ⟨U, hU, h₁⟩ := hS ε hε
  obtain ⟨V, hV, h₂⟩ := hT ε hε
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx φ hφ =>
    hφ.elim (h₁ x hx.1 φ) (h₂ x hx.2 φ)⟩

lemma test_cover : ⋃₀ (testSets 𝕜 E) = univ := by
  apply eq_univ_of_forall
  intro φ
  exact mem_sUnion.mpr ⟨{φ}, singleton_test φ, mem_singleton φ⟩

lemma eval_cont (φ : WeakDual 𝕜 E) :
    Continuous (fun f : Ambient 𝕜 E => values 𝕜 E f φ) :=
  (UniformOnFun.uniformContinuous_eval (test_cover (𝕜 := 𝕜) (E := E)) φ).continuous

lemma basis_ambient (f : Ambient 𝕜 E) :
    (𝓝 f).HasBasis (fun i : Set (WeakDual 𝕜 E) × ℝ => i.1 ∈ testSets 𝕜 E ∧ 0 < i.2)
      (fun i => {g | ∀ φ ∈ i.1, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < i.2}) := by
  exact UniformOnFun.hasBasis_nhds_of_basis _ _ _ f test_nonempty test_directed
    Metric.uniformity_basis_dist

lemma approx_iff_closure {A : Set (Ambient 𝕜 E)} {f : Ambient 𝕜 E} :
    Approximates 𝕜 E A f ↔ f ∈ closure A := by
  rw [mem_closure_iff_frequently, (basis_ambient f).frequently_iff]
  constructor
  · intro h i hi
    obtain ⟨g, hg, hgf⟩ := h i.1 hi.1 i.2 hi.2
    exact ⟨g, hgf, hg⟩
  · intro h S hS ε hε
    obtain ⟨g, hgf, hg⟩ := h (S, ε) ⟨hS, hε⟩
    exact ⟨g, hg, hgf⟩

lemma completion_eval (x : E) : InCompletion 𝕜 E (evaluation 𝕜 E x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ
    change (φ + ψ) x = φ x + ψ x
    rfl
  · intro c φ
    change (c • φ) x = c * φ x
    rfl
  · intro S hS
    exact (WeakDual.eval_continuous x).comp continuous_subtype_val

lemma completion_add {f g : Ambient 𝕜 E} (hf : InCompletion 𝕜 E f)
    (hg : InCompletion 𝕜 E g) : InCompletion 𝕜 E (f + g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ
    change values 𝕜 E f (φ + ψ) + values 𝕜 E g (φ + ψ) = _
    simp only [UniformOnFun.toFun_add, Pi.add_apply, hf.1, hg.1, add_add_add_comm]
  · intro c φ
    change values 𝕜 E f (c • φ) + values 𝕜 E g (c • φ) = _
    simp only [UniformOnFun.toFun_add, Pi.add_apply, hf.2.1, hg.2.1, mul_add]
  · intro S hS
    exact (hf.2.2 S hS).add (hg.2.2 S hS)

lemma completion_smul (c : 𝕜) {f : Ambient 𝕜 E} (hf : InCompletion 𝕜 E f) :
    InCompletion 𝕜 E (c • f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ
    change c * values 𝕜 E f (φ + ψ) = c * values 𝕜 E f φ + c * values 𝕜 E f ψ
    rw [hf.1, mul_add]
  · intro d φ
    change c * values 𝕜 E f (d • φ) = d * (c * values 𝕜 E f φ)
    rw [hf.2.1, mul_left_comm]
  · intro S hS
    exact continuous_const.mul (hf.2.2 S hS)

lemma completion_closed : IsClosed {f : Ambient 𝕜 E | InCompletion 𝕜 E f} := by
  have h₁ : IsClosed (⋂ φ : WeakDual 𝕜 E, ⋂ ψ : WeakDual 𝕜 E,
      {f : Ambient 𝕜 E | values 𝕜 E f (φ + ψ) = values 𝕜 E f φ + values 𝕜 E f ψ}) :=
    isClosed_iInter fun φ => isClosed_iInter fun ψ =>
      isClosed_eq (eval_cont (φ + ψ)) ((eval_cont φ).add (eval_cont ψ))
  have h₂ : IsClosed (⋂ c : 𝕜, ⋂ φ : WeakDual 𝕜 E,
      {f : Ambient 𝕜 E | values 𝕜 E f (c • φ) = c * values 𝕜 E f φ}) :=
    isClosed_iInter fun c => isClosed_iInter fun φ =>
      isClosed_eq (eval_cont (c • φ)) (continuous_const.mul (eval_cont φ))
  have h₃ : IsClosed (⋂ S ∈ testSets 𝕜 E,
      {f : Ambient 𝕜 E | Continuous (fun φ : S => values 𝕜 E f φ)}) := by
    refine isClosed_biInter fun S hS => ?_
    exact (UniformFun.isClosed_setOfPred_continuous S).preimage
      (UniformOnFun.uniformContinuous_restrict _ _ _ hS).continuous
  simpa only [← Set.ofPred_forall, ← Set.ofPred_and, InCompletion] using h₁.inter (h₂.inter h₃)

lemma generated_completion {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f) :
    InCompletion 𝕜 E f := by
  induction hf with
  | eval x => exact completion_eval x
  | add _ _ h₁ h₂ => exact completion_add h₁ h₂
  | smul c _ h => exact completion_smul c h
  | approx A _ _ ha ih =>
    exact closure_minimal ih completion_closed (approx_iff_closure.mp ha)

lemma basis_submodule (M : Submodule 𝕜 (Ambient 𝕜 E)) :
    (𝓝 (0 : M)).HasBasis (fun i : Set (WeakDual 𝕜 E) × ℝ => i.1 ∈ testSets 𝕜 E ∧ 0 < i.2)
      (fun i => {g : M | ∀ φ ∈ i.1, ‖values 𝕜 E (g : Ambient 𝕜 E) φ‖ < i.2}) := by
  change (𝓝 (⟨0, M.zero_mem⟩ : M)).HasBasis _ _
  rw [nhds_subtype_eq_comap]
  have hz (φ : WeakDual 𝕜 E) : values 𝕜 E (0 : Ambient 𝕜 E) φ = 0 := rfl
  simpa only [Set.preimage_ofPred_eq, hz, dist_zero_right] using
    (basis_ambient (0 : Ambient 𝕜 E)).comap (Subtype.val : M → Ambient 𝕜 E)

lemma bounded_iff (M : Submodule 𝕜 (Ambient 𝕜 E)) (A : Set M) :
    Bornology.IsVonNBounded 𝕜 A ↔ HasBounds 𝕜 E (Subtype.val '' A) := by
  rw [(basis_submodule M).isVonNBounded_iff]
  constructor
  · intro h S hS
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h (S, 1) ⟨hS, zero_lt_one⟩)
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
    refine ⟨‖c‖, ?_⟩
    intro g hg φ hφ
    obtain ⟨a, ha, rfl⟩ := hg
    obtain ⟨b, hb, heq⟩ := Set.mem_smul_set.mp (hr c hc.le ha)
    rw [← heq]
    change ‖c * values 𝕜 E (b : Ambient 𝕜 E) φ‖ ≤ ‖c‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hb φ hφ).le)
  · intro h i hi
    obtain ⟨C, hC⟩ := h i.1 hi.1
    refine absorbs_iff_norm.mpr ⟨max 1 ((max C 0 + 1) / i.2), ?_⟩
    intro c hc a ha
    have hcpos : 0 < ‖c‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc)
    have hc0 : c ≠ 0 := norm_pos_iff.mp hcpos
    apply Set.mem_smul_set.mpr
    refine ⟨c⁻¹ • a, ?_, smul_inv_smul₀ hc0 _⟩
    intro φ hφ
    change ‖c⁻¹ * values 𝕜 E (a : Ambient 𝕜 E) φ‖ < i.2
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_lt_iff₀ hcpos]
    have hh := (div_le_iff₀ hi.2).mp ((le_max_right _ _).trans hc)
    have hbound := hC (a : Ambient 𝕜 E) ⟨a, ha, rfl⟩ φ hφ
    linarith [le_max_left C (0 : ℝ)]

lemma approx_mem {M : Submodule 𝕜 (Ambient 𝕜 E)} (hM : QuasiCompleteSpace 𝕜 M)
    (A : Set (Ambient 𝕜 E)) (hA : A ⊆ M) (hb : HasBounds 𝕜 E A)
    {f : Ambient 𝕜 E} (ha : Approximates 𝕜 E A f) : f ∈ M := by
  have : T2Space (Ambient 𝕜 E) := UniformOnFun.t2Space_of_covering (test_cover (𝕜 := 𝕜) (E := E))
  have : ContinuousConstSMul 𝕜 M :=
    IsInducing.subtypeVal.continuousConstSMul (id : 𝕜 → 𝕜) (fun {_ _} => rfl)
  let B : Set M := Subtype.val ⁻¹' A
  have hB : (Subtype.val : M → Ambient 𝕜 E) '' B = A := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g, hA hg⟩, hg, rfl⟩
  have hbB : Bornology.IsVonNBounded 𝕜 B :=
    (bounded_iff M B).mpr (hB.symm ▸ hb)
  have hcB : IsComplete (closure B) :=
    hM.quasiComplete hbB.closure isClosed_closure
  have hci : IsComplete ((Subtype.val : M → Ambient 𝕜 E) '' closure B) :=
    (isComplete_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mpr hcB
  have hf : f ∈ closure A := approx_iff_closure.mp ha
  have hsub : A ⊆ (Subtype.val : M → Ambient 𝕜 E) '' closure B := by
    rw [← hB]
    exact image_mono subset_closure
  obtain ⟨x, _, rfl⟩ := closure_minimal hsub hci.isClosed hf
  exact x.property

def generatedSubmodule (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Submodule 𝕜 (Ambient 𝕜 E) where
  carrier := {f | Generated 𝕜 E f}
  zero_mem' := by
    have h : evaluation 𝕜 E (0 : E) = 0 := by
      change (fun φ : WeakDual 𝕜 E => φ 0) = fun _ => 0
      funext φ
      exact map_zero φ
    exact h ▸ Generated.eval 0
  add_mem' hf hg := Generated.add hf hg
  smul_mem' c _ hf := Generated.smul c hf

lemma generated_quasiComplete :
    QuasiCompleteSpace 𝕜 (generatedSubmodule 𝕜 E) := by
  let M := generatedSubmodule 𝕜 E
  change QuasiCompleteSpace 𝕜 M
  constructor
  intro A hb hc
  let B := (Subtype.val : M → Ambient 𝕜 E) '' A
  have hB : HasBounds 𝕜 E B := (bounded_iff M A).mp hb
  have hg : ∀ g ∈ B, Generated 𝕜 E g := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  have hcl : IsClosed B := by
    apply isClosed_of_closure_subset
    intro f hf
    have hgen := Generated.approx B hg hB (approx_iff_closure.mpr hf)
    let x : M := ⟨f, hgen⟩
    have hx : x ∈ closure A := closure_subtype.mpr hf
    rw [hc.closure_eq] at hx
    exact ⟨x, hx, rfl⟩
  have hcB : IsComplete B := hcl.isComplete
  exact (isComplete_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp hcB

end OMA.Aux_mo_453128

open OMA.S_mo_453128 OMA.Aux_mo_453128 in
theorem OMA.solution : type_of% @OMA.S_mo_453128.main := by
  intro 𝕜 E _ _ _ _ _ _ f
  constructor
  · intro hf M _ hM he
    induction hf with
    | eval x => exact he x
    | add _ _ ihf ihg => exact M.add_mem ihf ihg
    | smul c _ ih => exact M.smul_mem c ih
    | approx A _ hb ha ih => exact approx_mem hM A ih hb ha
  · intro h
    exact h (generatedSubmodule 𝕜 E) (fun g hg => generated_completion hg)
      generated_quasiComplete (fun x => Generated.eval x)
