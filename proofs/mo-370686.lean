import OMAStatements.S_mo_370686

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace OMA

noncomputable def coin370686 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => (1 / 2 : ℝ≥0∞)) (by
    simpa only [Fin.sum_univ_two] using ENNReal.add_halves (1 : ℝ≥0∞))

lemma coin_support370686 (a : Fin 2) : a ∈ coin370686.support := by
  simp [coin370686]

lemma projections370686 {α : Type*} [MeasurableSpace α] (a₀ : α) (q : PMF α) :
    let j := (PMF.pure a₀).bind fun x =>
      q.bind fun a => q.map fun b => (x, (a, b))
    let f : α → α × α := fun a => (a₀, a)
    Measure.map (fun t => (t.1, t.2.1)) j.toMeasure = (q.map f).toMeasure ∧
      Measure.map (fun t => (t.1, t.2.2)) j.toMeasure = (q.map f).toMeasure := by
  dsimp only
  constructor
  · rw [PMF.toMeasure_map _ _ (by fun_prop)]
    simp only [PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (q.bind fun a => q.map (Function.const _ (a₀, a))).toMeasure = _
    simp only [PMF.map_const]
    rfl
  · rw [PMF.toMeasure_map _ _ (by fun_prop)]
    simp only [PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

lemma ae_at370686 {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {P : α → Prop} {a : α} (ha : a ∈ p.support)
    (h : ∀ᵐ x ∂p.toMeasure, P x) : P a := by
  by_contra hn
  have hz := measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp h)
  rw [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)] at hz
  exact (PMF.mem_support_iff p a).mp ha hz

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  classical
  intro h
  let q : PMF (ULift (Fin 2)) := OMA.coin370686.map ULift.up
  let g : ULift (Fin 2) → ULift (Fin 2) := fun z => ULift.up z.down
  have hg : Measurable g := measurable_up.comp measurable_down
  let K := Kernel.deterministic g hg
  let a₀ := ULift.up (0 : Fin 2)
  rcases h (PMF.pure a₀) (fun _ => q) (fun _ => q) K with ⟨w, hw, hle⟩
  dsimp only at hle
  obtain ⟨h₁, h₂⟩ := OMA.projections370686 a₀ q
  rw [h₁, h₂, ← add_smul, ← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2),
    add_sub_cancel, ENNReal.ofReal_one, one_smul] at hle
  let f : ULift (Fin 2) → ULift (Fin 2) × ULift (Fin 2) := fun a => (a₀, a)
  have hmarg : Measure.map Prod.snd (q.map f).toMeasure = q.toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]
    exact congrArg PMF.toMeasure (PMF.map_id q)
  have hbind (μ : Measure (ULift (Fin 2))) : μ.bind (fun a => K a) = Measure.map g μ := by
    simp only [K, Kernel.deterministic_apply, Measure.bind_dirac_eq_map _ hg]
  rw [hmarg, hbind, PMF.toMeasure_map _ _ hg, PMF.toMeasure_pure,
    Measure.dirac_bind K.measurable] at hle
  have heq (i : Fin 2) : K (ULift.up i) = (q.map g).toMeasure := by
    have hs : f (ULift.up i) ∈ (q.map f).support := by
      rw [PMF.support_map]
      refine ⟨ULift.up i, ?_, rfl⟩
      change ULift.up i ∈ (OMA.coin370686.map ULift.up).support
      rw [PMF.support_map]
      exact ⟨i, OMA.coin_support370686 i, rfl⟩
    have hh := OMA.ae_at370686 _ hs hle
    change klDiv (K (ULift.up i)) (q.map g).toMeasure ≤ klDiv (K a₀) (K a₀) at hh
    rw [klDiv_self] at hh
    exact klDiv_eq_zero_iff.mp (le_antisymm hh bot_le)
  have hc : Measure.dirac (g (ULift.up 0)) = Measure.dirac (g (ULift.up 1)) := by
    simpa only [K, Kernel.deterministic_apply] using (heq 0).trans (heq 1).symm
  have hn : g (ULift.up 1) ≠ g (ULift.up 0) :=
    fun e => (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down e)
  have hz := congrArg (fun μ : Measure _ => μ {g (ULift.up 0)}) hc
  change Measure.dirac (g (ULift.up 0)) {g (ULift.up 0)} =
    Measure.dirac (g (ULift.up 1)) {g (ULift.up 0)} at hz
  simp [Measure.dirac_apply, hn] at hz
