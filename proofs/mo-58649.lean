import OMAStatements.S_mo_58649
import Mathlib

/-!
Take N := M ⊕ M. B embeds as the left copy; C embeds by c ↦ inl c if c ∈ A and inr c otherwise.
Function symbols act through the value map M ⊕ M → M, landing on the left when all arguments are
left or the value lies in A. Both maps are embeddings, they agree on A, and a common value is a
left value of C, hence lies in A.
-/

open FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  classical
  intro L M _ A B C hB hC
  let v : M ⊕ M → M := Sum.elim id id
  let S : L.Structure (M ⊕ M) :=
    { funMap := fun φ xs =>
        if (∀ i, (xs i).isLeft = true) then Sum.inl (Language.Structure.funMap φ (fun i => v (xs i)))
        else if Language.Structure.funMap φ (fun i => v (xs i)) ∈ A then
          Sum.inl (Language.Structure.funMap φ (fun i => v (xs i)))
        else Sum.inr (Language.Structure.funMap φ (fun i => v (xs i)))
      RelMap := fun r xs => Language.Structure.RelMap r (fun i => v (xs i)) }
  have hS : ∀ {n} (φ : L.Functions n) (xs : Fin n → M ⊕ M),
      @Language.Structure.funMap L (M ⊕ M) S n φ xs =
        if (∀ i, (xs i).isLeft = true) then Sum.inl (Language.Structure.funMap φ (fun i => v (xs i)))
        else if Language.Structure.funMap φ (fun i => v (xs i)) ∈ A then
          Sum.inl (Language.Structure.funMap φ (fun i => v (xs i)))
        else Sum.inr (Language.Structure.funMap φ (fun i => v (xs i))) := by
    intros
    rfl
  let gC : C → M ⊕ M := fun c => if (c : M) ∈ A then Sum.inl (c : M) else Sum.inr (c : M)
  have hv : ∀ c : C, v (gC c) = (c : M) := by
    intro c
    by_cases h : (c : M) ∈ A
    · rw [show gC c = Sum.inl (c : M) from if_pos h]
      rfl
    · rw [show gC c = Sum.inr (c : M) from if_neg h]
      rfl
  have hgl : ∀ c : C, (gC c).isLeft = true → (c : M) ∈ A := by
    intro c h
    by_contra hc
    rw [show gC c = Sum.inr (c : M) from if_neg hc] at h
    exact Bool.false_ne_true h
  let f : L.Embedding B (M ⊕ M) :=
    { toFun := fun b => Sum.inl (b : M)
      inj' := fun a b h => Subtype.ext (Sum.inl_injective h)
      map_fun' := fun {n} φ bs => by
        show Sum.inl (Language.Structure.funMap φ (fun i => (bs i : M))) =
          Language.Structure.funMap φ (fun i => (Sum.inl (bs i : M) : M ⊕ M))
        rw [hS]
        exact (if_pos fun _ => rfl).symm
      map_rel' := fun {n} r bs => Iff.rfl }
  let g : L.Embedding C (M ⊕ M) :=
    { toFun := gC
      inj' := fun a b h => Subtype.ext ((hv a).symm.trans ((congrArg v h).trans (hv b)))
      map_fun' := fun {n} φ cs => by
        show gC ⟨Language.Structure.funMap φ (fun i => (cs i : M)), _⟩ =
          Language.Structure.funMap φ (fun i => gC (cs i))
        rw [hS]
        simp only [hv]
        by_cases h1 : ∀ i, (gC (cs i)).isLeft = true
        · rw [if_pos h1]
          exact if_pos (A.fun_mem φ _ fun i => hgl (cs i) (h1 i))
        · exact (if_neg h1).symm
      map_rel' := fun {n} r cs => by
        show Language.Structure.RelMap r (fun i => v (gC (cs i))) ↔
          Language.Structure.RelMap r (fun i => (cs i : M))
        simp only [hv] }
  have hagree : ∀ x : A, f (A.inclusion hB x) = g (A.inclusion hC x) := by
    intro x
    show Sum.inl (x : M) = gC (A.inclusion hC x)
    exact (if_pos x.2).symm
  refine ⟨M ⊕ M, S, f, g, hagree, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨b, rfl⟩, c, hc⟩
    have hc' : gC c = Sum.inl (b : M) := hc
    by_cases hcA : (c : M) ∈ A
    · rw [show gC c = Sum.inl (c : M) from if_pos hcA] at hc'
      exact ⟨⟨c, hcA⟩, hc'⟩
    · rw [show gC c = Sum.inr (c : M) from if_neg hcA] at hc'
      cases hc'
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, _, (hagree x).symm⟩
