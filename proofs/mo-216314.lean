import OMAStatements.S_mo_216314
import Mathlib

namespace Aux216314
open OMA.S_mo_216314

inductive X2 : Type
  | p | q

instance : TopologicalSpace X2 := ⊤

inductive Z3 : Type
  | a | b | c

def g : Z3 → Prop
  | Z3.a => True
  | Z3.b => True
  | Z3.c => False

instance : TopologicalSpace Z3 := TopologicalSpace.induced g inferInstance

def f : X2 → Z3
  | X2.p => Z3.a
  | X2.q => Z3.b

theorem cont_of_g {Y : Type} [TopologicalSpace Y] (k : Y → Z3) (hk : ∀ y, g (k y)) :
    Continuous k := by
  rw [continuous_induced_rng]
  have : g ∘ k = fun _ => True := by
    funext y
    simpa using hk y
  rw [this]
  exact continuous_const

theorem gf (x : X2) : g (f x) := by
  cases x <;> trivial

theorem dspace_Z3 : IsDSpace Z3 := by
  intro N hN
  refine ⟨{Z3.c}, ?_, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_induced_iff]
    refine ⟨{True}, isOpen_singleton_true, ?_⟩
    ext z
    cases z <;> simp [g]
  · have : Subsingleton ({Z3.c} : Set Z3) := Set.subsingleton_coe _ |>.mpr Set.subsingleton_singleton
    infer_instance
  · have h1 : N Z3.c ∈ nhds Z3.c := hN Z3.c
    rw [nhds_induced] at h1
    have h2 : g Z3.c = False := rfl
    rw [h2, nhds_false, Filter.comap_top] at h1
    have h3 : N Z3.c = Set.univ := by simpa using h1
    simp [h3]

end Aux216314

open Aux216314 OMA.S_mo_216314

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216314.main) := by
  intro h
  obtain ⟨XD, tXD, ε, hD, hε, huniv⟩ := h X2
  obtain ⟨fD, ⟨hfDc, hfDeq⟩, huniq⟩ := huniv Z3 dspace_Z3 f (cont_of_g f gf)
  have hfD : ∀ x, fD (ε x) = f x := fun x => (congrFun hfDeq x).symm
  classical
  -- surjectivity of ε
  have hsurj : ∀ w : XD, ∃ x, ε x = w := by
    intro w
    by_contra hw
    have key : ∀ z : Z3, g z → (fun y => if y ∈ Set.range ε then fD y else z) = fD := by
      intro z hz
      apply huniq
      refine ⟨cont_of_g _ ?_, ?_⟩
      · intro y
        by_cases hy : y ∈ Set.range ε
        · obtain ⟨x, rfl⟩ := hy
          simp only [Set.mem_range, exists_apply_eq_apply, if_true, hfD]
          exact gf x
        · simp only [hy, if_false]
          exact hz
      · funext x
        simp [hfD]
    have h1 := congrFun (key Z3.a trivial) w
    have h2 := congrFun (key Z3.b trivial) w
    have hw' : w ∉ Set.range ε := hw
    simp only [hw', if_false] at h1 h2
    rw [← h2] at h1
    cases h1
  obtain ⟨D, hDc, hDd, hDcov⟩ := hD (fun _ => Set.univ) (fun _ => Filter.univ_mem)
  have hne : ∃ d, d ∈ D := by
    have : ε X2.p ∈ (⋃ x ∈ D, (Set.univ : Set XD)) := by rw [hDcov]; trivial
    simp only [Set.mem_iUnion] at this
    obtain ⟨d, hd, -⟩ := this
    exact ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hne
  obtain ⟨x0, rfl⟩ := hsurj d
  have hopen : IsOpen (ε ⁻¹' Dᶜ) := hDc.isOpen_compl.preimage hε
  have hall : ∀ x, ε x ∈ D := by
    rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h1 | h1
    · intro x
      by_contra hx
      have : x ∈ ε ⁻¹' Dᶜ := hx
      rw [h1] at this
      exact this
    · have : x0 ∈ ε ⁻¹' Dᶜ := by rw [h1]; trivial
      exact absurd hd this
  have hs : IsOpen ({⟨ε X2.p, hall X2.p⟩} : Set D) := isOpen_discrete _
  rw [isOpen_induced_iff] at hs
  obtain ⟨V, hV, hVeq⟩ := hs
  have hpV : ε X2.p ∈ V := by
    have : (⟨ε X2.p, hall X2.p⟩ : D) ∈ (Subtype.val ⁻¹' V : Set D) := by rw [hVeq]; rfl
    exact this
  have hVo : IsOpen (ε ⁻¹' V) := hV.preimage hε
  have hqV : ε X2.q ∈ V := by
    rcases (TopologicalSpace.isOpen_top_iff _).mp hVo with h1 | h1
    · have : X2.p ∈ ε ⁻¹' V := hpV
      rw [h1] at this
      exact absurd this (Set.notMem_empty _)
    · have : X2.q ∈ ε ⁻¹' V := by rw [h1]; trivial
      exact this
  have : (⟨ε X2.q, hall X2.q⟩ : D) ∈ ({⟨ε X2.p, hall X2.p⟩} : Set D) := by
    rw [← hVeq]; exact hqV
  have heq : ε X2.q = ε X2.p := congrArg Subtype.val this
  have := congrArg fD heq
  rw [hfD, hfD] at this
  cases this
