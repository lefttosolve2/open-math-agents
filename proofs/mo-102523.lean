import OMAStatements.S_mo_102523

open OMA.S_mo_102523

theorem OMA.solution : type_of% @OMA.S_mo_102523.main := by
  intro k _ m G _ X _ x
  let w : Fin m → G → k := fun i g => (g • x).val i
  let S : Set (Fin m → k) := Set.range (fun g : G => (g • x).val)
  let f : MvPolynomial (Fin m) k →ₐ[k] (G → k) := MvPolynomial.aeval w
  have happly (p : MvPolynomial (Fin m) k) (g : G) :
      f p g = MvPolynomial.eval (g • x).val p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [f]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Pi.mul_apply, hp]
      simp [f, w]
  have hvan (T : Set (Fin m → k)) (p : MvPolynomial (Fin m) k) :
      p ∈ van T ↔ ∀ y ∈ T, MvPolynomial.eval y p = 0 := by
    simp [van, RingHom.mem_ker]
  have hcl : van (zcl S) = van S := by
    apply Ideal.ext
    intro p
    rw [hvan, hvan]
    constructor
    · intro hp y hy
      exact hp y (by
        intro q hq
        exact (hvan S q).mp hq y hy)
    · intro hp y hy
      exact hy p ((hvan S p).mpr hp)
  have hker : van S = RingHom.ker f.toRingHom := by
    apply Ideal.ext
    intro p
    rw [hvan, RingHom.mem_ker]
    change (∀ y ∈ S, MvPolynomial.eval y p = 0) ↔ f p = 0
    constructor
    · intro hp
      funext g
      exact (happly p g).trans (hp _ ⟨g, rfl⟩)
    · intro hp y hy
      rcases hy with ⟨g, rfl⟩
      rw [← happly p g, hp]
      rfl
  have hrange : f.range = Algebra.adjoin k (Set.range w) := by
    apply le_antisymm
    · let A := Algebra.adjoin k (Set.range w)
      let f' : MvPolynomial (Fin m) k →ₐ[k] A :=
        MvPolynomial.aeval fun i => ⟨w i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
      have hf' : A.val.comp f' = f := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [f', f]
      rintro y ⟨p, rfl⟩
      rw [← hf']
      exact (f' p).property
    · apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, by simp [f]⟩
  change Nonempty ((MvPolynomial (Fin m) k ⧸ van (zcl S)) ≃ₐ[k]
    Algebra.adjoin k (Set.range w))
  rw [hcl, hker, ← hrange]
  constructor
  first
  | exact Ideal.quotientKerAlgEquivRange f
  | exact Ideal.quotientKerEquivRangeₐ f
  | exact AlgHom.quotientKerEquivRange f
  | exact AlgHom.quotientKerEquivRangeₐ f
  | exact Ideal.quotientKerAlgEquivRange (R := k) f
  | exact Ideal.quotientKerEquivRange f
  | exact { Ideal.quotientKerEquivRange f.toRingHom with
      commutes' := fun r => by
        apply Subtype.ext
        exact f.commutes r }
  | apply?
