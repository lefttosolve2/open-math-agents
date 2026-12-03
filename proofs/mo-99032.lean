import OMAStatements.S_mo_99032

open scoped TensorProduct
open OMA.S_mo_99032

universe u

private noncomputable def rankAt (R : Type u) [CommRing R] (m : Ideal R)
    [m.IsMaximal] (P : FiniteProjective R) : ℤ :=
  Module.finrank (R ⧸ m) ((R ⧸ m) ⊗[R] P)


private lemma vanishes (R : Type u) [CommRing R] (m : Ideal R) [m.IsMaximal]
    (p : Presentation R) (hp : Relation p) :
    MvPolynomial.eval (rankAt R m) p = 0 := by
  let k := R ⧸ m
  let : Field k := Ideal.Quotient.field m
  cases hp with
  | iso P Q e =>
    have he := (LinearEquiv.baseChange R k _ _ e).finrank_eq
    simp only [map_sub, MvPolynomial.eval_X, sub_eq_zero]
    change (Module.finrank k (k ⊗[R] P) : ℤ) = (Module.finrank k (k ⊗[R] Q) : ℤ)
    exact_mod_cast he
  | add P Q S e =>
    have he := ((LinearEquiv.baseChange R k _ _ e).trans
      (TensorProduct.prodRight R k k P Q)).finrank_eq
    rw [Module.finrank_prod] at he
    simp only [map_sub, map_add, MvPolynomial.eval_X, sub_eq_zero]
    change (Module.finrank k (k ⊗[R] S) : ℤ) =
      (Module.finrank k (k ⊗[R] P) : ℤ) + (Module.finrank k (k ⊗[R] Q) : ℤ)
    exact_mod_cast he
  | mul P Q S e =>
    have he := ((LinearEquiv.baseChange R k _ _ e).trans
      (TensorProduct.AlgebraTensorModule.distribBaseChange R k P Q)).finrank_eq
    rw [Module.finrank_tensorProduct (R := k) (S := k)] at he
    simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero]
    change (Module.finrank k (k ⊗[R] S) : ℤ) =
      (Module.finrank k (k ⊗[R] P) : ℤ) * (Module.finrank k (k ⊗[R] Q) : ℤ)
    exact_mod_cast he
  | one =>
    have he := (TensorProduct.AlgebraTensorModule.rid R k k).finrank_eq
    rw [CommSemiring.finrank_self] at he
    simp only [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    change (Module.finrank k (k ⊗[R] R) : ℤ) = 1
    exact_mod_cast he

private noncomputable def rankMap (R : Type u) [CommRing R] (m : Ideal R) [m.IsMaximal] :
    KZero R →+* ℤ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (rankAt R m))
    (fun _ hx => (Ideal.span_le.2 (show Set.ofPred Relation ⊆
       RingHom.ker (MvPolynomial.eval (rankAt R m)) from
         fun p hp => vanishes R m p hp)) hx)

private lemma no_cyclotomic_integer (n : ℕ) (hn : 2 < n) :
    IsEmpty (AdjoinRoot (Polynomial.cyclotomic n ℤ) →+* ℤ) := by
  constructor
  intro f
  let g : AdjoinRoot (Polynomial.cyclotomic n ℤ) →ₐ[ℤ] ℤ :=
    { toRingHom := f, commutes' := fun i => by simp }
  let z := g (AdjoinRoot.root (Polynomial.cyclotomic n ℤ))
  have hz : (Polynomial.cyclotomic n ℤ).IsRoot z := by
    rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_id, ← Algebra.algebraMap_self, ← Polynomial.aeval_def]
    exact AdjoinRoot.aeval_algHom_eq_zero (Polynomial.cyclotomic n ℤ) g
  have : NeZero (n : ℤ) := ⟨by exact_mod_cast (show n ≠ 0 by omega)⟩
  have hprim := Polynomial.isRoot_cyclotomic_iff.mp hz
  have hu : IsUnit z := IsUnit.of_pow_eq_one hprim.pow_eq_one (by omega)
  obtain ⟨v, hv⟩ := hu
  have hs : z ^ 2 = 1 := by
    rw [← hv]
    rcases Int.units_eq_one_or v with h | h <;> simp [h]
  have hdiv := hprim.dvd_of_pow_eq_one 2 hs
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) hdiv

theorem OMA.solution : type_of% @OMA.S_mo_99032.main := by
  intro R _ _ n hn
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  exact ⟨fun f => (no_cyclotomic_integer n hn).false ((rankMap R m).comp f)⟩
