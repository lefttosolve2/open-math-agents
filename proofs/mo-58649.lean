import OMAStatements.S_mo_58649

/-!
# Proof of MathOverflow 58649

Given any first-order language `L`, an `L`-structure `M : Type w`, and substructures `A ≤ B`
and `A ≤ C`, we construct an unrestricted strong amalgam `N : Type w` as the pushout of sets
`B ⊔_A C` with one extra sink element: `N := Option (B ⊕ {c : C // (c : M) ∉ A})`.

The embeddings `f : B → N` and `g : C → N` agree precisely on `A` (`range f ∩ range g = range (f ∘ ι)`).
On `N`, `L`-functions map tuples contained in `range f` or `range g` via `f` or `g` (which agree
on `range f ∩ range g` because `A` is closed under `L`-functions) and send mixed tuples to `none`;
`L`-relations hold on tuples in `range f` or `range g` exactly when they hold in `B` or `C`
(agreeing on `A` because `A ≤ B, C` are substructures) and are false on mixed tuples.
-/

namespace OMA.S_mo_58649_proof

open FirstOrder
open OMA.S_mo_58649

private lemma main_proof : type_of% @OMA.S_mo_58649.main := by
  classical
  intro L M _ A B C hB hC
  let N := Option (B ⊕ {c : C // (c : M) ∉ A})
  let fFun : B → N := fun b => some (Sum.inl b)
  let gFun : C → N := fun c =>
    if hc : (c : M) ∈ A then some (Sum.inl ⟨(c : M), hB hc⟩) else some (Sum.inr ⟨c, hc⟩)
  have f_inj : Function.Injective fFun := by
    intro b₁ b₂ h
    injection h with hsum
    injection hsum
  have g_inj : Function.Injective gFun := by
    intro c₁ c₂ h
    dsimp only [gFun] at h
    by_cases hc₁ : (c₁ : M) ∈ A <;> by_cases hc₂ : (c₂ : M) ∈ A
    · rw [dif_pos hc₁, dif_pos hc₂] at h
      injection h with hsum
      injection hsum with hsub
      exact Subtype.ext (congrArg (Subtype.val : B → M) hsub)
    · rw [dif_pos hc₁, dif_neg hc₂] at h
      injection h with hsum
      cases hsum
    · rw [dif_neg hc₁, dif_pos hc₂] at h
      injection h with hsum
      cases hsum
    · rw [dif_neg hc₁, dif_neg hc₂] at h
      injection h with hsum
      injection hsum with hsub
      exact congrArg Subtype.val hsub
  have fg_agree : ∀ x : A, fFun (A.inclusion hB x) = gFun (A.inclusion hC x) := by
    intro x
    have hxA : ((A.inclusion hC x : C) : M) ∈ A := x.2
    dsimp only [fFun, gFun]
    rw [dif_pos hxA]
    rfl
  have eq_of_fg : ∀ {b : B} {c : C}, fFun b = gFun c →
      ∃ x : A, A.inclusion hB x = b ∧ A.inclusion hC x = c := by
    intro b c h
    dsimp only [fFun, gFun] at h
    by_cases hc : (c : M) ∈ A
    · rw [dif_pos hc] at h
      injection h with hsum
      injection hsum with hsub
      refine ⟨⟨(c : M), hc⟩, ?_, Subtype.ext rfl⟩
      exact hsub.symm
    · rw [dif_neg hc] at h
      injection h with hsum
      cases hsum
  let instN : L.Structure N :=
    { funMap := fun {n} F v =>
        if hb : ∀ i : Fin n, ∃ b : B, fFun b = v i then
          fFun (Language.Structure.funMap F (fun i => (hb i).choose))
        else if hc : ∀ i : Fin n, ∃ c : C, gFun c = v i then
          gFun (Language.Structure.funMap F (fun i => (hc i).choose))
        else
          none
      RelMap := fun {n} R v =>
        (∃ b : Fin n → B, (∀ i, fFun (b i) = v i) ∧ Language.Structure.RelMap R b) ∨
        (∃ c : Fin n → C, (∀ i, gFun (c i) = v i) ∧ Language.Structure.RelMap R c) }
  letI : L.Structure N := instN
  have hf_fun : ∀ {n} (F : L.Functions n) (b : Fin n → B),
      fFun (Language.Structure.funMap F b) = Language.Structure.funMap F (fFun ∘ b) := by
    intro n F b
    have hb : ∀ i : Fin n, ∃ b' : B, fFun b' = fFun (b i) := fun i => ⟨b i, rfl⟩
    change fFun (Language.Structure.funMap F b) =
      if hb' : ∀ i : Fin n, ∃ b' : B, fFun b' = fFun (b i) then
        fFun (Language.Structure.funMap F (fun i => (hb' i).choose))
      else _
    rw [dif_pos hb]
    exact congrArg (fun x => fFun (Language.Structure.funMap F x))
      (funext fun i => (f_inj (hb i).choose_spec).symm)
  have hg_fun : ∀ {n} (F : L.Functions n) (c : Fin n → C),
      gFun (Language.Structure.funMap F c) = Language.Structure.funMap F (gFun ∘ c) := by
    intro n F c
    symm
    by_cases hb : ∀ i : Fin n, ∃ b : B, fFun b = gFun (c i)
    · have hex : ∀ i : Fin n, ∃ x : A,
          A.inclusion hB x = (hb i).choose ∧ A.inclusion hC x = c i :=
        fun i => eq_of_fg (hb i).choose_spec
      let a : Fin n → A := fun i => (hex i).choose
      have haB : (fun i => (hb i).choose) = A.inclusion hB ∘ a :=
        funext fun i => (hex i).choose_spec.1.symm
      have haC : c = A.inclusion hC ∘ a :=
        funext fun i => (hex i).choose_spec.2.symm
      change (if hb' : ∀ i : Fin n, ∃ b : B, fFun b = gFun (c i) then
          fFun (Language.Structure.funMap F (fun i => (hb' i).choose))
        else _) = gFun (Language.Structure.funMap F c)
      rw [dif_pos hb]
      calc fFun (Language.Structure.funMap F (fun i => (hb i).choose))
          = fFun (Language.Structure.funMap F (A.inclusion hB ∘ a)) := by rw [haB]
        _ = fFun (A.inclusion hB (Language.Structure.funMap F a)) := by
              rw [(A.inclusion hB).map_fun]
        _ = gFun (A.inclusion hC (Language.Structure.funMap F a)) :=
              fg_agree (Language.Structure.funMap F a)
        _ = gFun (Language.Structure.funMap F (A.inclusion hC ∘ a)) := by
              rw [(A.inclusion hC).map_fun]
        _ = gFun (Language.Structure.funMap F c) := by rw [← haC]
    · have hc : ∀ i : Fin n, ∃ c' : C, gFun c' = gFun (c i) := fun i => ⟨c i, rfl⟩
      change (if hb' : ∀ i : Fin n, ∃ b : B, fFun b = gFun (c i) then
          fFun (Language.Structure.funMap F (fun i => (hb' i).choose))
        else if hc' : ∀ i : Fin n, ∃ c' : C, gFun c' = gFun (c i) then
          gFun (Language.Structure.funMap F (fun i => (hc' i).choose))
        else none) = gFun (Language.Structure.funMap F c)
      rw [dif_neg hb, dif_pos hc]
      exact congrArg (fun x => gFun (Language.Structure.funMap F x))
        (funext fun i => g_inj (hc i).choose_spec)
  have hf_rel : ∀ {n} (R : L.Relations n) (b : Fin n → B),
      Language.Structure.RelMap R (fFun ∘ b) ↔ Language.Structure.RelMap R b := by
    intro n R b
    constructor
    · rintro (⟨b', hb', hrel⟩ | ⟨c, hc, hrel⟩)
      · have hbb : b' = b := funext fun i => f_inj (hb' i)
        rwa [← hbb]
      · have hex : ∀ i : Fin n, ∃ x : A, A.inclusion hB x = b i ∧ A.inclusion hC x = c i :=
          fun i => eq_of_fg (hc i).symm
        let a : Fin n → A := fun i => (hex i).choose
        have haB : b = A.inclusion hB ∘ a := funext fun i => (hex i).choose_spec.1.symm
        have haC : c = A.inclusion hC ∘ a := funext fun i => (hex i).choose_spec.2.symm
        rw [haB, (A.inclusion hB).map_rel]
        rw [haC, (A.inclusion hC).map_rel] at hrel
        exact hrel
    · intro hrel
      exact Or.inl ⟨b, fun _ => rfl, hrel⟩
  have hg_rel : ∀ {n} (R : L.Relations n) (c : Fin n → C),
      Language.Structure.RelMap R (gFun ∘ c) ↔ Language.Structure.RelMap R c := by
    intro n R c
    constructor
    · rintro (⟨b, hb, hrel⟩ | ⟨c', hc', hrel⟩)
      · have hex : ∀ i : Fin n, ∃ x : A, A.inclusion hB x = b i ∧ A.inclusion hC x = c i :=
          fun i => eq_of_fg (hb i)
        let a : Fin n → A := fun i => (hex i).choose
        have haB : b = A.inclusion hB ∘ a := funext fun i => (hex i).choose_spec.1.symm
        have haC : c = A.inclusion hC ∘ a := funext fun i => (hex i).choose_spec.2.symm
        rw [haC, (A.inclusion hC).map_rel]
        rw [haB, (A.inclusion hB).map_rel] at hrel
        exact hrel
      · have hcc : c' = c := funext fun i => g_inj (hc' i)
        rwa [← hcc]
    · intro hrel
      exact Or.inr ⟨c, fun _ => rfl, hrel⟩
  let fEmb : L.Embedding B N :=
    { toFun := fFun
      inj' := f_inj
      map_fun' := hf_fun
      map_rel' := hf_rel }
  let gEmb : L.Embedding C N :=
    { toFun := gFun
      inj' := g_inj
      map_fun' := hg_fun
      map_rel' := hg_rel }
  refine ⟨N, instN, fEmb, gEmb, fg_agree, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    obtain ⟨x, hxB, _⟩ := eq_of_fg (hb.trans hc.symm)
    refine ⟨x, ?_⟩
    exact (congrArg fEmb hxB).trans hb
  · rintro ⟨x, rfl⟩
    exact ⟨⟨A.inclusion hB x, rfl⟩, ⟨A.inclusion hC x, (fg_agree x).symm⟩⟩

end OMA.S_mo_58649_proof

open OMA.S_mo_58649_proof in
theorem OMA.solution : type_of% @OMA.S_mo_58649.main := main_proof
