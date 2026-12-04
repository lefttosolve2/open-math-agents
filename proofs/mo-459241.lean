import OMAStatements.S_mo_459241

namespace D8SmoothFixed
variable (k : Type) [Field k]

noncomputable def invol : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) :=
  AlgEquiv.piCongrLeft' k (fun _ : Fin 3 => k) (Equiv.swap 0 1)

lemma invol_apply (x : Fin 3 → k) (i : Fin 3) :
    invol k x i=x (Equiv.swap 0 1 i) := by
  change x ((Equiv.swap (0:Fin 3) 1).symm i)=_
  rw [Equiv.symm_swap]

lemma invol_ne : invol k ≠ 1 := by
  intro h
  have hh := congrArg (fun e : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) =>
    e (Pi.single (0:Fin 3) (1:k)) 0) h
  have he : (0:k)=1 := by simpa [invol_apply] using hh
  exact zero_ne_one he

lemma invol_square : invol k * invol k=1 := by
  ext x i
  change invol k (invol k x) i=x i
  rw [invol_apply,invol_apply,Equiv.swap_apply_self]

lemma smooth : Algebra.Smooth k (Fin 3 → k) :=
  ⟨inferInstance,inferInstance⟩

lemma whole : ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R),
    Algebra.Smooth k R ∧
    ∃ g : R ≃ₐ[k] R,g ≠ 1 ∧ g*g=1 ∧
      ∀ U : Set (PrimeSpectrum R),IsOpen U → Dense U →
        ∃ x : R →ₐ[k] k,
          PrimeSpectrum.comap x.toRingHom ⟨⊥,Ideal.isPrime_bot⟩ ∈ U ∧ x.comp g.toAlgHom=x := by
  refine ⟨Fin 3 → k,inferInstance,inferInstance,smooth k,invol k,invol_ne k,invol_square k,?_⟩
  intro U _ hd
  have he : U=Set.univ := by
    simpa only [(isClosed_discrete U).closure_eq] using hd.closure_eq
  refine ⟨Pi.evalAlgHom k (fun _ : Fin 3 => k) 2,?_,?_⟩
  · rw [he];trivial
  · ext f
    change invol k f 2=f 2
    rw [invol_apply]
    rfl

end D8SmoothFixed

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ p _ _
  exact D8SmoothFixed.whole k
