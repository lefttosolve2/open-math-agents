import OMAStatements.S_arxiv_2407_17965
import Mathlib

open OMA.S_arxiv_2407_17965

namespace OMA.P_arxiv_2407_17965

theorem hull_eq {P : Type*} [PartialOrder P] (S : Set P) :
    hull S = {z | ∃ x ∈ S, ∃ y ∈ S, x ≤ z ∧ z ≤ y} := by
  apply Set.Subset.antisymm
  · intro z hz
    apply Set.mem_sInter.1 hz
    refine ⟨fun x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩, ?_⟩
    refine ⟨fun a ha b hb c hc => ?_⟩
    obtain ⟨x, hx, y, hy, hxa, hay⟩ := ha
    obtain ⟨x', hx', y', hy', hxb, hby⟩ := hb
    exact ⟨x, hx, y', hy', hxa.trans hc.1, hc.2.trans hby⟩
  · rintro z ⟨x, hx, y, hy, hxz, hzy⟩
    refine Set.mem_sInter.2 fun T ⟨hST, hT⟩ => ?_
    exact hT.out (hST hx) (hST hy) ⟨hxz, hzy⟩

theorem subset_hull {P : Type*} [PartialOrder P] (S : Set P) : S ⊆ hull S := by
  intro x hx; rw [hull_eq]; exact ⟨x, hx, x, hx, le_rfl, le_rfl⟩

/-- In a finite poset, a unique maximal element of `S` is above every element of `S`. -/
theorem le_of_unique_max {P : Type*} [Finite P] [PartialOrder P] (S : Set P) (m : P)
    (_hm : Maximal (· ∈ S) m) (hu : ∀ m', Maximal (· ∈ S) m' → m' = m) :
    ∀ x ∈ S, x ≤ m := by
  intro x hx
  obtain ⟨m', hxm', hm'⟩ := Set.Finite.exists_le_maximal (S.toFinite) hx
  rw [hu m' hm'] at hxm'
  exact hxm'

theorem max_part {P : Type*} [Finite P] [PartialOrder P] (S : Set P) :
    (∃! m, Maximal (· ∈ S) m) → ∃! m, Maximal (· ∈ hull S) m := by
  rintro ⟨m, hm, hu⟩
  have hle := le_of_unique_max S m hm hu
  have hle' : ∀ z ∈ hull S, z ≤ m := by
    intro z hz
    rw [hull_eq] at hz
    obtain ⟨x, hx, y, hy, hxz, hzy⟩ := hz
    exact hzy.trans (hle y hy)
  refine ⟨m, ⟨subset_hull S hm.1, fun y hy _ => hle' y hy⟩, ?_⟩
  intro m' hm'
  exact le_antisymm (hle' m' hm'.1) (hm'.2 (subset_hull S hm.1) (hle' m' hm'.1))

theorem min_part {P : Type*} [Finite P] [PartialOrder P] (S : Set P) :
    (∃! m, Minimal (· ∈ S) m) → ∃! m, Minimal (· ∈ hull S) m := by
  rintro ⟨m, hm, hu⟩
  have hle : ∀ x ∈ S, m ≤ x := by
    intro x hx
    obtain ⟨m', hxm', hm'⟩ := Set.Finite.exists_le_minimal (S.toFinite) hx
    rw [hu m' hm'] at hxm'
    exact hxm'
  have hle' : ∀ z ∈ hull S, m ≤ z := by
    intro z hz
    rw [hull_eq] at hz
    obtain ⟨x, hx, y, hy, hxz, hzy⟩ := hz
    exact (hle x hx).trans hxz
  refine ⟨m, ⟨subset_hull S hm.1, fun y hy _ => hle' y hy⟩, ?_⟩
  intro m' hm'
  exact le_antisymm (hm'.2 (subset_hull S hm.1) (hle' m' hm'.1)) (hle' m' hm'.1)

end OMA.P_arxiv_2407_17965

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  exact ⟨OMA.P_arxiv_2407_17965.max_part S, OMA.P_arxiv_2407_17965.min_part S⟩
