import OMAStatements.S_mo_342800
import Mathlib

/-!
Cardinality: fix a countable basis B of M. Each b : ℝ → Bool gives a continuous F b with
F b ∘ ι = b; the open set F b ⁻¹' {true} is determined by the basis elements it contains,
so b ↦ {U ∈ B | U ⊆ F b ⁻¹' {true}} is injective into Set B, of size at most 2 ^ ℵ₀ = 𝔠.
But there are 2 ^ 𝔠 > 𝔠 maps ℝ → Bool (Cantor).
-/

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, hsc, ι, h⟩
  obtain ⟨B, hBc, -, hB⟩ := @TopologicalSpace.exists_countable_basis M t hsc
  choose F hFc hFι using h
  have hopen : ∀ b, IsOpen (F b ⁻¹' {true}) := fun b =>
    (hFc b).isOpen_preimage _ (@isOpen_discrete Bool ⊥ ⟨rfl⟩ {true})
  let g : (ℝ → Bool) → Set ↥B := fun b => {U : ↥B | (U : Set M) ⊆ F b ⁻¹' {true}}
  have sub : ∀ b b', g b = g b' → ∀ x, F b x = true → F b' x = true := by
    intro b b' hbb x hx
    obtain ⟨v, hvB, hxv, hvu⟩ :=
      hB.exists_subset_of_mem_open (show x ∈ F b ⁻¹' {true} from hx) (hopen b)
    have hm : (⟨v, hvB⟩ : ↥B) ∈ g b' := by
      rw [← hbb]
      exact hvu
    exact hm hxv
  have hg : Function.Injective g := by
    intro b b' hbb
    have hF : F b = F b' := funext fun x =>
      Bool.eq_iff_iff.mpr ⟨sub b b' hbb x, sub b' b hbb.symm x⟩
    calc b = F b ∘ ι := (hFι b).symm
      _ = F b' ∘ ι := by rw [hF]
      _ = b' := hFι b'
  have h1 := Cardinal.mk_le_of_injective hg
  rw [Cardinal.mk_set, ← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_real] at h1
  have h2 : Cardinal.mk ↥B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hBc.to_subtype
  have h3 : (2 : Cardinal) ^ Cardinal.mk ↥B ≤ Cardinal.continuum := by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero h2
  exact absurd (h1.trans h3) (not_le.mpr (Cardinal.cantor _))
