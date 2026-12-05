import OMAStatements.S_mo_342800
open OMA.S_mo_342800
namespace OMAAux_S_mo_342800

theorem main_aux : ¬ ∃ (M : Type) (t : TopologicalSpace M),
    ∃ (_ : @SecondCountableTopology M t) (ι : ℝ → M),
      ∀ b : ℝ → Bool, ∃ f : M → Bool,
        @Continuous M Bool t ⊥ f ∧ f ∘ ι = b  := by
  rintro ⟨M, t, hsc, ι, h⟩
  letI := t
  haveI := hsc
  choose f hf hfι using h
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  obtain ⟨e, he⟩ := hBc.exists_injective_nat'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ → Bool) → Set ℕ, ∀ b,
      Φ b = e '' {U : B | (U : Set M) ⊆ f b ⁻¹' {true}} := ⟨_, fun _ => rfl⟩
  have hrec : ∀ b, f b ⁻¹' {true} = ⋃₀ {U ∈ B | U ⊆ f b ⁻¹' {true}} := by
    intro b
    have hcont : @Continuous M Bool t ⊥ (f b) := hf b
    have hopen : IsOpen (f b ⁻¹' {true}) := by
      letI : TopologicalSpace Bool := ⊥
      haveI : DiscreteTopology Bool := ⟨rfl⟩
      exact (isOpen_discrete _).preimage hcont
    exact hB.open_eq_sUnion' hopen
  have hΦinj : Function.Injective Φ := by
    intro b b' hbb
    rw [hΦ, hΦ] at hbb
    have hs := (Set.image_injective.mpr he) hbb
    have h1 : {U ∈ B | U ⊆ f b ⁻¹' {true}} = {U ∈ B | U ⊆ f b' ⁻¹' {true}} := by
      ext U
      constructor
      · rintro ⟨hU, hsub⟩
        have : (⟨U, hU⟩ : B) ∈ {U : B | (U : Set M) ⊆ f b ⁻¹' {true}} := hsub
        rw [hs] at this
        exact ⟨hU, this⟩
      · rintro ⟨hU, hsub⟩
        have : (⟨U, hU⟩ : B) ∈ {U : B | (U : Set M) ⊆ f b' ⁻¹' {true}} := hsub
        rw [← hs] at this
        exact ⟨hU, this⟩
    have h2 : f b ⁻¹' {true} = f b' ⁻¹' {true} := by rw [hrec b, hrec b', h1]
    have h3 : f b = f b' := by
      funext x
      have h4 : f b x = true ↔ f b' x = true := Set.ext_iff.mp h2 x
      exact Bool.eq_iff_iff.mpr h4
    rw [← hfι b, ← hfι b', h3]
  have hc : Cardinal.mk (Set ℕ) = Cardinal.mk ℝ := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0, Cardinal.mk_real]
  obtain ⟨g⟩ := Cardinal.eq.mp hc
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Set ℝ → ℝ, ∀ s, Ψ s = g (Φ (fun x => @decide (x ∈ s) (Classical.dec _))) :=
    ⟨_, fun _ => rfl⟩
  refine Function.cantor_injective Ψ (fun s s' hss => ?_)
  rw [hΨ, hΨ] at hss
  have h1 := hΦinj (g.injective hss)
  ext x
  have h2 := congrFun h1 x
  exact (@decide_eq_decide _ _ (Classical.dec _) (Classical.dec _)).mp h2
end OMAAux_S_mo_342800

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by exact @OMAAux_S_mo_342800.main_aux
