import OMAStatements.S_mo_458050
import Mathlib

namespace OMA.MO458050

open Cardinal

abbrev Q := unitInterval

section generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} (δ : I → StrongDual ℝ E)
  (hU : ∀ (s : Finset I) (P : I → Prop) [DecidablePred P],
    ∃ φ : E, ‖φ‖ ≤ 1 ∧ ∀ x ∈ s, δ x φ = if P x then 1 else 0)
include hU

lemma bound (c : I →₀ ℝ) (P : I → Prop) [DecidablePred P] :
    |c.sum (fun x a => if P x then a else 0)| ≤ ‖Finsupp.linearCombination ℝ δ c‖ := by
  obtain ⟨φ, hφ1, hφ⟩ := hU c.support P
  have key : (Finsupp.linearCombination ℝ δ c) φ = c.sum (fun x a => if P x then a else 0) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [ContinuousLinearMap.smul_apply, hφ x hx, smul_eq_mul]
    split_ifs <;> simp
  rw [← key]
  calc |(Finsupp.linearCombination ℝ δ c) φ| = ‖(Finsupp.linearCombination ℝ δ c) φ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖Finsupp.linearCombination ℝ δ c‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Finsupp.linearCombination ℝ δ c‖ * 1 := by gcongr
    _ = ‖Finsupp.linearCombination ℝ δ c‖ := mul_one _

lemma linIndep : LinearIndependent ℝ δ := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  ext i
  have h := bound δ hU c (· = i)
  have h0 : ‖Finsupp.linearCombination ℝ δ c‖ = 0 := by
    rw [hc]; exact norm_zero
  rw [h0] at h
  have h2 : c.sum (fun x a => if x = i then a else 0) = c i := by
    rw [Finsupp.sum, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hi).symm
  rw [h2] at h
  simpa using abs_nonpos_iff.mp h

open Classical in
lemma exists_g (A : Set I) :
    ∃ g : StrongDual ℝ (StrongDual ℝ E), ∀ x, g (δ x) = if x ∈ A then 1 else 0 := by
  have hli := linIndep δ hU
  let ℓ : (Submodule.span ℝ (Set.range δ)) →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun x => if x ∈ A then (1:ℝ) else 0)) ∘ₗ hli.repr
  have hle : ∀ w : Submodule.span ℝ (Set.range δ), ℓ w ≤ ‖(w : StrongDual ℝ E)‖ := by
    intro w
    have h1 := bound δ hU (hli.repr w) (· ∈ A)
    rw [hli.linearCombination_repr] at h1
    have h2 : ℓ w = (hli.repr w).sum (fun x a => if x ∈ A then a else 0) := by
      simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, Finsupp.linearCombination_apply]
      apply Finsupp.sum_congr
      intro x _
      split_ifs <;> simp
    rw [h2]
    exact (le_abs_self _).trans h1
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear
    (⟨Submodule.span ℝ (Set.range δ), ℓ⟩ : StrongDual ℝ E →ₗ.[ℝ] ℝ) (fun x => ‖x‖)
    (fun c hc x => by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc])
    (fun x y => norm_add_le x y) hle
  have hgb : ∀ x, ‖g x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [Real.norm_eq_abs, abs_le, one_mul]
    constructor
    · have := hgN (-x)
      rw [map_neg, norm_neg] at this
      linarith
    · exact hgN x
  refine ⟨g.mkContinuous 1 hgb, fun x => ?_⟩
  rw [LinearMap.mkContinuous_apply]
  have := hg ⟨δ x, Submodule.subset_span ⟨x, rfl⟩⟩
  rw [this]
  simp only [LinearPMap.mk_apply, ℓ, LinearMap.coe_comp, Function.comp_apply]
  rw [hli.repr_eq_single x ⟨δ x, Submodule.subset_span ⟨x, rfl⟩⟩ rfl,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul]

open Classical in
lemma card_dual_gen : #(Set I) ≤ #(StrongDual ℝ (StrongDual ℝ E)) := by
  choose g hg using exists_g δ hU
  have inj : Function.Injective g := by
    intro A B h
    ext x
    have hA := hg A x
    have hB := hg B x
    rw [h] at hA
    rw [hA] at hB
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp_all
  exact Cardinal.mk_le_of_injective inj

end generic

lemma urysohn (s : Finset Q) (P : Q → Prop) [DecidablePred P] :
    ∃ φ : C(Q, ℝ), ‖φ‖ ≤ 1 ∧ ∀ x ∈ s, φ x = if P x then 1 else 0 := by
  obtain ⟨φ, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x | x ∈ s ∧ ¬ P x}) (t := {x | x ∈ s ∧ P x})
    ((s.finite_toSet.subset (fun x hx => hx.1)).isClosed)
    ((s.finite_toSet.subset (fun x hx => hx.1)).isClosed)
    (Set.disjoint_left.mpr (fun x h1 h2 => h1.2 h2.2))
  refine ⟨φ, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have := hI x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    split_ifs with h
    · exact h1 ⟨hx, h⟩
    · exact h0 ⟨hx, h⟩

lemma card_dual : 2 ^ 𝔠 ≤ #(StrongDual ℝ (StrongDual ℝ C(Q, ℝ))) := by
  have := @card_dual_gen C(Q, ℝ) _ _ Q (fun x => ContinuousMap.evalCLM ℝ x) (by
    intro s P _
    obtain ⟨φ, h1, h2⟩ := urysohn s P
    exact ⟨φ, h1, fun x hx => h2 x hx⟩)
  rw [Cardinal.mk_set] at this
  have hQ : #Q = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
  rw [hQ] at this
  exact this

lemma card_bb : #(OMA.S_mo_458050.BoundedBorel Q) ≤ 𝔠 := by
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  obtain ⟨b, hbc, hb⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated Q).isCountablyGenerated
  have hms : #{t : Set Q | MeasurableSet t} ≤ 𝔠 := by
    have := MeasurableSpace.cardinal_measurableSet_le_continuum (s := b)
      (hbc.le_aleph0.trans aleph0_le_continuum)
    rwa [← hb] at this
  let F : OMA.S_mo_458050.BoundedBorel Q → (ℚ → {t : Set Q | MeasurableSet t}) :=
    fun f q => ⟨f.1 ⁻¹' Set.Iio (q : ℝ), f.2.1 measurableSet_Iio⟩
  have inj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext x
    have key : ∀ q : ℚ, f.1 x < q ↔ g.1 x < q := by
      intro q
      have := congrArg Subtype.val (congrFun h q)
      simp only [F] at this
      exact Set.ext_iff.mp this x
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have := (key q).mp hq1
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have := (key q).mpr hq1
      linarith
  calc #(OMA.S_mo_458050.BoundedBorel Q) ≤ #(ℚ → {t : Set Q | MeasurableSet t}) :=
        Cardinal.mk_le_of_injective inj
    _ = #{t : Set Q | MeasurableSet t} ^ #ℚ := (Cardinal.power_def _ _).symm
    _ ≤ 𝔠 ^ ℵ₀ := by rw [Cardinal.mkRat]; exact power_le_power_right hms
    _ = 𝔠 := continuum_power_aleph0

end OMA.MO458050

open OMA.MO458050 in
theorem OMA.solution : type_of% @OMA.S_mo_458050.main := by
  intro h
  obtain ⟨e⟩ := h unitInterval
  have h1 := card_dual
  have h2 := card_bb
  have h3 : Cardinal.mk (StrongDual ℝ (StrongDual ℝ C(Q, ℝ))) =
      Cardinal.mk (OMA.S_mo_458050.BoundedBorel Q) :=
    Cardinal.mk_congr e
  have : (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.continuum := h1.trans (h3 ▸ h2)
  exact absurd this (not_le.mpr (Cardinal.cantor _))
