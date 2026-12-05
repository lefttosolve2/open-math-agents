import OMAStatements.S_mo_342800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, hsc, ι, h⟩
  letI : TopologicalSpace M := t
  haveI : SecondCountableTopology M := hsc
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis M
  choose f hf hfb using h
  have hopen : ∀ b, IsOpen (f b ⁻¹' {true}) := fun b =>
    (hf b).isOpen_preimage _ (@isOpen_discrete Bool ⊥ ⟨rfl⟩ {true})
  let g : (ℝ → Bool) → Set B := fun b => {s : B | (s : Set M) ⊆ f b ⁻¹' {true}}
  have hsub : ∀ b b', g b = g b' → f b ⁻¹' {true} ⊆ f b' ⁻¹' {true} := by
    intro b b' hbb x hx
    obtain ⟨s, hsB, hxs, hsU⟩ := hB.exists_subset_of_mem_open hx (hopen b)
    have hmem : (⟨s, hsB⟩ : B) ∈ g b := hsU
    rw [hbb] at hmem
    exact hmem hxs
  have hg : Function.Injective g := by
    intro b b' hbb
    have key : f b ⁻¹' {true} = f b' ⁻¹' {true} :=
      Set.Subset.antisymm (hsub b b' hbb) (hsub b' b hbb.symm)
    have hff : f b = f b' := by
      funext x
      have hx : x ∈ f b ⁻¹' {true} ↔ x ∈ f b' ⁻¹' {true} := by rw [key]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      cases h1 : f b x <;> cases h2 : f b' x <;> simp_all
    rw [← hfb b, ← hfb b', hff]
  have h1 : Cardinal.mk (ℝ → Bool) ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hg
  have h2 : Cardinal.mk (ℝ → Bool) = 2 ^ Cardinal.continuum := by
    simp [Cardinal.mk_real]
  have h3 : Cardinal.mk (Set B) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero hBc.le_aleph0
  have h4 : (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.continuum := by
    rw [← h2]
    exact h1.trans h3
  exact absurd h4 (not_le.mpr (Cardinal.cantor _))
