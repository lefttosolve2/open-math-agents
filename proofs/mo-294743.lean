import OMAStatements.S_mo_294743

/- Crux:
  ∀ (K : Type*) [Field K] (D : Fibres K)
    (P : Type*) [CommRing P] [Algebra K P]
    (c : D.Entry → P), D.DualData c →
    ∀ (R : Type*) [CommRing R] [Algebra K R]
      (T : D.Entry → R), D.NaturalFamily T →
      ∀ v : D.Entry →₀ K, linearCombination K c v = 0 → linearCombination K T v = 0.
-/

open OMA.S_mo_294743 Finsupp

noncomputable section

variable {K : Type*} [Field K] {D : Fibres K}
variable {P : Type*} [CommRing P] [Algebra K P]
variable {R : Type*} [CommRing R] [Algebra K R]

private theorem comp_linearCombination {ι M N : Type*}
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    (f : M →ₗ[K] N) (T : ι → M) :
    f.comp (linearCombination K T) = linearCombination K (fun i => f (T i)) := by
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.comp_apply, linearCombination_single, map_smul]

private theorem natural_vanishes_on_ker {c : D.Entry → P} (hc : D.DualData c)
    {T : D.Entry → R} (hT : D.NaturalFamily T)
    (v : D.Entry →₀ K) (hv : linearCombination K c v = 0) :
    linearCombination K T v = 0 := by
  let b := Module.Free.chooseBasis K R
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change b.coord i (linearCombination K T v) = 0
  let T' : D.Entry → K := fun j => b.coord i (T j)
  have hcomp : (b.coord i).comp (linearCombination K T) = linearCombination K T' :=
    comp_linearCombination (b.coord i) T
  have hT' : D.NaturalFamily T' := by
    intro X Y f j k
    rw [← hcomp, LinearMap.comp_apply, hT f j k, map_zero]
  rw [← LinearMap.comp_apply, hcomp]
  exact (hc.equalOnFamilies v).mp hv T' hT'

private theorem commutes_iff_natural (T : D.Entry → R) :
    D.Commutes T ↔ D.NaturalFamily T := by
  unfold Fibres.Commutes Fibres.NaturalFamily
  simp only [Fibres.rel, map_sub, map_sum, linearCombination_single, Algebra.smul_def,
    sub_eq_zero, mul_comm (T _)]

theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c hc R _ _
  have ext_entries (l m : P →ₗ[K] R) (h : ∀ i, l (c i) = m (c i)) : l = m := by
    have hcomp : l.comp (linearCombination K c) = m.comp (linearCombination K c) := by
      rw [comp_linearCombination, comp_linearCombination, funext h]
    apply LinearMap.ext
    intro p
    obtain ⟨v, rfl⟩ := hc.finiteExpansion p
    exact DFunLike.congr_fun hcomp v
  have hlinear (T : D.Entry → R) :
      D.Commutes T ↔ ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
    rw [commutes_iff_natural]
    constructor
    · intro hT
      let q := linearCombination K c
      have hker : LinearMap.ker q ≤ LinearMap.ker (linearCombination K T) := by
        intro v hv
        exact LinearMap.mem_ker.mpr
          (natural_vanishes_on_ker hc hT v (LinearMap.mem_ker.mp hv))
      let e := q.quotKerEquivOfSurjective hc.finiteExpansion
      let l := (q.ker.liftQ (linearCombination K T) hker).comp e.symm.toLinearMap
      have hlq (v : D.Entry →₀ K) : l (q v) = linearCombination K T v := by
        have he : e (Submodule.Quotient.mk v) = q v :=
          q.quotKerEquivOfSurjective_apply_mk hc.finiteExpansion v
        rw [← he]
        change q.ker.liftQ (linearCombination K T) hker
          (e.symm (e (Submodule.Quotient.mk v))) = _
        rw [e.symm_apply_apply, Submodule.liftQ_apply]
      have hl (i : D.Entry) : l (c i) = T i := by
        simpa only [q, linearCombination_single, one_smul] using hlq (single i 1)
      exact ⟨l, hl, fun m hm => ext_entries m l (fun i => (hm i).trans (hl i).symm)⟩
    · rintro ⟨l, hl, _⟩ X Y f i j
      have hrel : linearCombination K c (D.rel f i j) = 0 :=
        (hc.equalOnFamilies _).mpr (fun T hT => hT f i j)
      have hcomp : l.comp (linearCombination K c) = linearCombination K T := by
        rw [comp_linearCombination, funext hl]
      rw [← hcomp, LinearMap.comp_apply, hrel, map_zero]
  refine ⟨hlinear, fun T => ?_⟩
  constructor
  · rintro ⟨hT, ht⟩
    obtain ⟨l, hl, huniq⟩ := (hlinear T).mp hT
    have hone : l 1 = 1 := by
      rw [← hc.counit, hl, ht.1]
    have hmul_entries (i j : D.Entry) : l (c i * c j) = l (c i) * l (c j) := by
      simp only [← hc.coproduct i j, hl, ht.2]
    have extend (x : P) (h : ∀ j, l (x * c j) = l x * l (c j)) (y : P) :
        l (x * y) = l x * l y :=
      DFunLike.congr_fun
        (ext_entries (l.comp (LinearMap.mulLeft K x))
          ((LinearMap.mulLeft K (l x)).comp l) h) y
    have hmul (x y : P) : l (x * y) = l x * l y := by
      rw [mul_comm x y, mul_comm (l x) (l y)]
      apply extend
      intro i
      rw [mul_comm y (c i), mul_comm (l y) (l (c i))]
      exact extend (c i) (hmul_entries i) y
    let χ := AlgHom.ofLinearMap l hone hmul
    refine ⟨χ, hl, ?_⟩
    intro ψ hψ
    exact AlgHom.ext (fun p => DFunLike.congr_fun (huniq ψ.toLinearMap hψ) p)
  · rintro ⟨χ, hχ, _⟩
    refine ⟨(hlinear T).mpr ⟨χ.toLinearMap, hχ, ?_⟩, ?_⟩
    · intro l hl
      exact ext_entries l χ.toLinearMap (fun i => (hl i).trans (hχ i).symm)
    · constructor
      · rw [← hχ D.u, hc.counit, map_one]
      · intro i j
        rw [← hχ (D.prodEntry i j), hc.coproduct, map_mul, hχ, hχ]

end
