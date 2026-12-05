import OMAReductions.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1
import Mathlib

-- Proof of WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig.R1.H1`

1. If `X` is `T2Space` and `SecondCountableTopology`, picks a countable basis `B` and embeds
   `x ↦ {U : B | x ∈ U.1}` injectively into `Set B`, yielding `#X ≤ 2 ^ #B ≤ 2 ^ ℵ₀ = 𝔠`.
2. If `X` is `CompactSpace` and `DiscreteTopology`, then `Finite X`, yielding `#X < ℵ₀ < 𝔠`.
-/

namespace OMA.P_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1_H1

open scoped Cardinal
open WeaklyFirstCountable

private lemma card_le_continuum_of_t2_secondCountable {X : Type} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : #X ≤ 𝔠 := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  let f : X → Set B := fun x => {U : B | x ∈ U.1}
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hUo, _, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWB, hxW, hWU⟩ := hBbasis.isOpen_iff.mp hUo x hxU
    have hx_mem : (⟨W, hWB⟩ : B) ∈ f x := hxW
    have hy_mem : (⟨W, hWB⟩ : B) ∈ f y := by rwa [← hxy]
    have hyU : y ∈ U := hWU hy_mem
    exact Set.disjoint_left.mp hdisj hyU hyV
  have hBcard : #B ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hBcount
  calc #X ≤ #(Set B) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hBcard
    _ = 𝔠 := Cardinal.two_power_aleph0

private lemma card_le_continuum_of_compact_discrete {X : Type} [TopologicalSpace X]
    [CompactSpace X] [DiscreteTopology X] : #X ≤ 𝔠 := by
  have hfin : Finite X := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ({x} : Set X))
      (fun _ => isOpen_discrete _) (fun x _ => Set.mem_iUnion.mpr ⟨x, Set.mem_singleton x⟩)
    have hsub : (Set.univ : Set X) ⊆ (t : Set X) := by
      intro x _
      have hx := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hy
    exact Set.finite_univ_iff.mp ((Finset.finite_toSet t).subset hsub)
  have hlt : #X < ℵ₀ := Cardinal.lt_aleph0_of_finite X
  exact le_trans hlt.le Cardinal.aleph0_lt_continuum.le

theorem proof : OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1.H1 := by
  constructor
  · rintro ⟨X, htop, hwfc, hcomp, ht2, hbig⟩
    have hnot2 : ¬ SecondCountableTopology X := fun h2 =>
      not_lt_of_ge (@card_le_continuum_of_t2_secondCountable X htop ht2 h2) hbig
    have hnotd : ¬ DiscreteTopology X := fun hd =>
      not_lt_of_ge (@card_le_continuum_of_compact_discrete X htop hcomp hd) hbig
    exact ⟨X, htop, hwfc, hcomp, ht2, hnot2, hnotd, hbig⟩
  · rintro ⟨X, htop, hwfc, hcomp, ht2, _, _, hbig⟩
    exact ⟨X, htop, hwfc, hcomp, ht2, hbig⟩

end OMA.P_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1_H1

theorem OMA.solution : OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1.H1 :=
  OMA.P_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1_H1.proof
