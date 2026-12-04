import OMAStatements.S_mo_466066

/-!
Source: Jens Fischer, Actual zeros of tropical Laurent polynomial,
https://mathoverflow.net/questions/466066, and Igor Khavkine's answer 466320,
https://mathoverflow.net/a/466320 (unrefereed forum discussion).
The tight-face geometric observation is credited. The finite-maximum argument
and all Lean are independently authored here; no external Lean, merged code
or other agent mathematical note used. Scope is the whole ordinary zero-set
identity, not the tropical hypersurface or an algebraic lifting theorem.
-/

namespace OwnTropicalZero
open Finset
lemma finite_zero {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (univ.image f).max' (univ_nonempty.image _) = 0 ↔
      ∃ i,(∀ j,f j ≤ 0) ∧ f i=0 := by
  classical
  rw [Finset.max'_eq_iff]
  constructor
  · rintro ⟨hmem,hupper⟩
    obtain ⟨i,hi,h0⟩ := Finset.mem_image.mp hmem
    refine ⟨i,?_,h0⟩
    intro j
    exact hupper _ (mem_image_of_mem _ (mem_univ j))
  · rintro ⟨i,hupper,h0⟩
    refine ⟨mem_image.mpr ⟨i,mem_univ _,h0⟩,?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hupper j

open OMA.S_mo_466066

lemma whole : ∀ (d : ℕ) (ι : Type) [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (e : ι → Fin d → ℤ),
    let s := Finset.univ.image ∘ term c e
    {x : Fin d → ℝ | (s x).max' (Finset.univ_nonempty.image _) = 0} =
      ⋃ i : ι,{x | (∀ j,term c e x j ≤ 0) ∧ term c e x i=0} := by
  intro d ι _ _ c e
  classical
  ext x
  simp only [Function.comp_apply,Set.mem_setOf_eq,Set.mem_iUnion]
  exact finite_zero _
end OwnTropicalZero

theorem OMA.solution : type_of% @OMA.S_mo_466066.main := OwnTropicalZero.whole
