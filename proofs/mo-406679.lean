import OMAStatements.S_mo_406679

open Set MvPolynomial OMA.S_mo_406679
open scoped Pointwise

namespace OMA.S_mo_406679.Proof

private theorem upwards {I : Ideal Ring} {a b : Exponent}
    (hab : a ≤ b) (ha : pureMonomial a ∈ I) : pureMonomial b ∈ I := by
  have h := I.mul_mem_left (pureMonomial (b - a)) ha
  simpa only [pureMonomial, monomial_mul, one_mul, tsub_add_cancel_of_le hab] using h

private def fromIdeal {N M : Option ℕ} (I : RectangularIdeals N M) : RestrictedPartition N M where
  cells := standardExponents I.val
  finite := I.property.2.2.2
  lower := by
    intro a b hab hb ha
    exact hb (upwards hab ha)
  bounded := by
    intro a ha
    exact ⟨fun k hk => lt_of_not_ge fun h =>
      ha (upwards (Finsupp.single_le_iff.mpr h) (I.property.2.1 k hk)),
      fun k hk => lt_of_not_ge fun h =>
        ha (upwards (Finsupp.single_le_iff.mpr h) (I.property.2.2.1 k hk))⟩

private def idealOf {N M : Option ℕ} (D : RestrictedPartition N M) : Ideal Ring where
  carrier := {p | ∀ e ∈ D.cells, coeff e p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq e he
    simp [coeff_add, hp e he, hq e he]
  smul_mem' := by
    intro p q hq e he
    apply notMem_support_iff.mp
    intro hs
    have hm := support_mul p q hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hm
    have hle : b ≤ a + b := by
      intro j
      simp only [Finsupp.add_apply]
      omega
    have hbe := D.lower hle he
    exact (notMem_support_iff.mpr (hq b hbe)) hb

private theorem monomial_idealOf {N M : Option ℕ} (D : RestrictedPartition N M) (a : Exponent) :
    pureMonomial a ∈ idealOf D ↔ a ∉ D.cells := by
  classical
  change (∀ e ∈ D.cells, coeff e (monomial a (1 : ℂ)) = 0) ↔ _
  constructor
  · intro h ha
    simpa [coeff_monomial] using h a ha
  · intro ha e he
    have h : a ≠ e := fun h => ha (h.symm ▸ he)
    simp [coeff_monomial, h, Ne.symm h]

private def toIdeal {N M : Option ℕ} (D : RestrictedPartition N M) : RectangularIdeals N M := by
  classical
  refine ⟨idealOf D, ?_, ?_, ?_, ?_⟩
  · intro p
    change (∀ e ∈ D.cells, coeff e p = 0) ↔ _
    simp only [monomial_idealOf]
    constructor
    · intro h e he hd
      exact (notMem_support_iff.mpr (h e hd)) he
    · intro h e hd
      exact notMem_support_iff.mp (fun he => h e he hd)
  · intro k hk
    apply (monomial_idealOf D _).2
    intro h
    have hh := (D.bounded h).1 k hk
    simpa using hh
  · intro k hk
    apply (monomial_idealOf D _).2
    intro h
    have hh := (D.bounded h).2 k hk
    simpa using hh
  · have he : standardExponents (idealOf D) = D.cells := by
      ext e
      simp [standardExponents, monomial_idealOf]
    rw [he]
    exact D.finite

private theorem to_from {N M : Option ℕ} (I : RectangularIdeals N M) : toIdeal (fromIdeal I) = I := by
  classical
  apply Subtype.ext
  ext p
  change (∀ e, pureMonomial e ∉ I.val → coeff e p = 0) ↔ p ∈ I.val
  rw [I.property.1 p]
  constructor
  · intro h e he
    by_contra hn
    exact (notMem_support_iff.mpr (h e hn)) he
  · intro h e he
    exact notMem_support_iff.mp (fun he' => he (h e he'))

private theorem partition_ext {N M : Option ℕ} (D E : RestrictedPartition N M)
    (h : D.cells = E.cells) : D = E := by
  cases D
  cases E
  cases h
  rfl

private theorem from_to {N M : Option ℕ} (D : RestrictedPartition N M) : fromIdeal (toIdeal D) = D := by
  apply partition_ext
  ext e
  change (pureMonomial e ∉ idealOf D) ↔ e ∈ D.cells
  simp [monomial_idealOf]

private theorem ideal_colength {N M : Option ℕ} (D : RestrictedPartition N M) :
    colength (idealOf D) = Nat.card D.cells := by
  classical
  letI : Fintype D.cells := D.finite.fintype
  let f : Ring →ₗ[ℂ] (D.cells → ℂ) :=
    { toFun := fun p e => coeff e.val p
      map_add' := fun p q => funext fun e => coeff_add _ _ _
      map_smul' := fun c p => funext fun e => coeff_smul _ _ _ }
  have ker : f.ker = (idealOf D).restrictScalars ℂ := by
    ext p
    change (f p = 0) ↔ ∀ e ∈ D.cells, coeff e p = 0
    exact ⟨fun h e he => congrFun h ⟨e, he⟩, fun h => funext fun e => h e.val e.property⟩
  have surj : Function.Surjective f := by
    intro g
    refine ⟨∑ e : D.cells, monomial e.val (g e), ?_⟩
    funext e
    change coeff e.val (∑ j : D.cells, monomial j.val (g j)) = g e
    rw [coeff_sum, Finset.sum_eq_single e]
    · simp [coeff_monomial]
    · intro b _ hb
      have h : b.val ≠ e.val := fun h => hb (Subtype.ext h)
      simp [coeff_monomial, h, Ne.symm h]
    · simp
  have h := (f.quotKerEquivOfSurjective surj).finrank_eq
  rw [ker] at h
  simpa [colength, Nat.card_eq_fintype_card, Module.finrank_pi_fintype] using h

end OMA.S_mo_406679.Proof

open OMA.S_mo_406679.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_406679.main := by
  intro N M
  exact ⟨⟨toIdeal, fromIdeal, from_to, to_from⟩, ideal_colength⟩
