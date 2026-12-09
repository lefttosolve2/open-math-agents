import OMAStatements.S_mo_176634

open OMA.S_mo_176634
open MvPolynomial

namespace OMA.P_mo_176634

noncomputable abbrev piece {k : Type} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) (t : ℕ) :
    Submodule k (homogeneousSubmodule (Fin n) k t) :=
  (I.restrictScalars k).comap (homogeneousSubmodule (Fin n) k t).subtype

lemma piece_inf {k : Type} [Field k] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) k)) (t : ℕ) :
    piece (I ⊓ J) t = piece I t ⊓ piece J t := by
  ext x
  rfl

lemma piece_sup {k : Type} [Field k] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) k))
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) (t : ℕ) :
    piece (I ⊔ J) t = piece I t ⊔ piece J t := by
  apply le_antisymm
  · intro x hx
    change (x : MvPolynomial (Fin n) k) ∈ I ⊔ J at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨⟨homogeneousComponent t a, homogeneousComponent_mem t a⟩,
      hI a ha t, ⟨homogeneousComponent t b, homogeneousComponent_mem t b⟩,
      hJ b hb t, ?_⟩
    apply Subtype.ext
    change homogeneousComponent t a + homogeneousComponent t b = (x : MvPolynomial (Fin n) k)
    rw [← map_add, hab, homogeneousComponent_eq_self x.property]
  · apply sup_le
    · intro x hx
      exact Ideal.mem_sup_left (show (x : MvPolynomial (Fin n) k) ∈ I from hx)
    · intro x hx
      exact Ideal.mem_sup_right (show (x : MvPolynomial (Fin n) k) ∈ J from hx)

lemma fn_add {k : Type} [Field k] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) k))
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) (t : ℕ) :
    hilbertFn (I ⊓ J) t + hilbertFn (I ⊔ J) t = hilbertFn I t + hilbertFn J t := by
  letI : FiniteDimensional k (homogeneousSubmodule (Fin n) k t) :=
    (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg (Fin n) k t)
  change Module.finrank k (_ ⧸ piece (I ⊓ J) t) +
    Module.finrank k (_ ⧸ piece (I ⊔ J) t) =
    Module.finrank k (_ ⧸ piece I t) + Module.finrank k (_ ⧸ piece J t)
  rw [piece_inf, piece_sup I J hI hJ]
  have h₁ := (piece I t ⊓ piece J t).finrank_quotient_add_finrank
  have h₂ := (piece I t ⊔ piece J t).finrank_quotient_add_finrank
  have h₃ := (piece I t).finrank_quotient_add_finrank
  have h₄ := (piece J t).finrank_quotient_add_finrank
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (piece I t) (piece J t)
  omega

end OMA.P_mo_176634

open OMA.P_mo_176634

theorem OMA.solution : type_of% @OMA.S_mo_176634.main := by
  intro k _ n I J hI hJ
  have h := fn_add I J hI hJ
  refine ⟨h, ?_⟩
  intro P Q R S hP hQ hR hS
  have hall := hP.and (hQ.and (hR.and hS))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioi_infinite N).image (Nat.cast_injective (R := ℚ)).injOn).mono
  rintro x ⟨t, ht, rfl⟩
  obtain ⟨a, b, c, d⟩ := hN t (le_of_lt ht)
  change (P + Q).eval (t : ℚ) = (R + S).eval (t : ℚ)
  rw [Polynomial.eval_add, Polynomial.eval_add, a, b, c, d]
  exact_mod_cast h t
