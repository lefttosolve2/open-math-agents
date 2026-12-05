import OMAStatements.S_mo_278914
import Mathlib

open Set

open OMA.S_mo_278914 in
theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  classical
  constructor
  · rintro ⟨⟨x, -⟩, h⟩
    refine ⟨⟨x⟩, fun g => ?_⟩
    have h₁ : Continuous (fun x => (g x).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have h₂ : Continuous (fun x => (g x).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    by_cases hu : (univ ∩ {x | (g x).1.1}).Nonempty
    · left
      refine ⟨⟨_, h₁⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change ((g x).1.1, False) = (g x).1
      refine Prod.ext rfl ?_
      apply propext
      refine ⟨False.elim, fun hv => ?_⟩
      obtain ⟨y, -, hy₁, hy₂⟩ :=
        h _ _ (continuous_Prop.mp h₁) (continuous_Prop.mp h₂) hu
          ⟨x, mem_univ _, hv⟩
      exact (g y).2 ⟨hy₁, hy₂⟩
    · right
      refine ⟨⟨_, h₂⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change (False, (g x).1.2) = (g x).1
      refine Prod.ext ?_ rfl
      apply propext
      exact ⟨False.elim, fun hx => hu ⟨x, mem_univ _, hx⟩⟩
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨x, mem_univ _⟩, fun u v hu hv hau hbv => ?_⟩
    obtain ⟨a, -, ha⟩ := hau
    obtain ⟨b, -, hb⟩ := hbv
    by_contra hnone
    let g : C(X, Fork) :=
      ⟨fun x => ⟨(x ∈ u, x ∈ v), fun hx => hnone ⟨x, mem_univ _, hx⟩⟩,
        ((isOpen_iff_continuous_mem.mp hu).prodMk
          (isOpen_iff_continuous_mem.mp hv)).subtype_mk (fun x hx => hnone ⟨x, mem_univ _, hx⟩)⟩
    rcases h g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have hval := congrArg (fun k : C(X, Fork) => (k b).1.2) hf
      change False = (b ∈ v) at hval
      exact hval.symm ▸ hb
    · have hval := congrArg (fun k : C(X, Fork) => (k a).1.1) hf
      change False = (a ∈ u) at hval
      exact hval.symm ▸ ha
