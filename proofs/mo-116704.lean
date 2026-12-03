import OMAStatements.S_mo_116704
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_116704

noncomputable section

open scoped BigOperators

variable {k : Type*} [Field k] {n : ℕ}

private abbrev variableIn (t : Bool) (i : Fin n) : Polynomials k n := MvPolynomial.X (t, i)

private theorem smul_variableIn (g : Permutations n) (t : Bool) (i : Fin n) :
    g • variableIn (k := k) t i = variableIn t (g i) :=
  MvPolynomial.rename_X _ _

private theorem variableIn_injective (t : Bool) :
    Function.Injective (variableIn (k := k) (n := n) t) := by
  intro i j h
  exact congrArg Prod.snd (MvPolynomial.X_injective h)

private def blockFactor (t : Bool) (g : Permutations n) (ij : Fin n × Fin n) : Polynomials k n :=
  if ij.1 = ij.2 then 1 else g • variableIn t ij.1 - variableIn t ij.2

private def discriminant (t : Bool) : Polynomials k n := ∏ ij, blockFactor t 1 ij

private theorem discriminant_ne_zero (t : Bool) : discriminant (k := k) (n := n) t ≠ 0 := by
  unfold discriminant
  apply Finset.prod_ne_zero_iff.mpr
  intro ij _
  unfold blockFactor
  split
  · exact one_ne_zero
  · rename_i h
    rw [one_smul, sub_ne_zero]
    exact fun he ↦ h (variableIn_injective t he)

private theorem smul_discriminant (t : Bool) (g : Permutations n) :
    g • discriminant (k := k) (n := n) t = discriminant (k := k) (n := n) t := by
  unfold discriminant
  rw [Finset.smul_prod']
  apply Fintype.prod_equiv (Equiv.prodCongr g g)
  rintro ⟨i, j⟩
  by_cases h : i = j
  · subst j
    simp [blockFactor]
  · have hg : g i ≠ g j := fun he ↦ h (g.injective he)
    simp [blockFactor, h, hg, smul_sub, smul_variableIn]

private theorem prod_blockFactor (t : Bool) (g : Permutations n) :
    (∏ ij, blockFactor (k := k) t g ij) = if g = 1 then discriminant t else 0 := by
  classical
  split
  · rename_i h
    subst g
    rfl
  · rename_i hg
    obtain ⟨i, hi⟩ := not_forall.mp (fun h ↦ hg (Equiv.ext h))
    apply Finset.prod_eq_zero (i := (i, g i)) (Finset.mem_univ _)
    have hj : i ≠ g i := fun h ↦ hi h.symm
    simp [blockFactor, hj, smul_variableIn]

private theorem variable_difference_irreducible (t : Bool) {i j : Fin n} (h : i ≠ j) :
    Irreducible (variableIn (k := k) t i - variableIn t j) := by
  have hcoeff : (variableIn (k := k) t i - variableIn t j).coeff
      (Finsupp.single (t, i) 1) = 1 := by
    simp [variableIn, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, Ne.symm h]
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · apply le_antisymm
    · simpa using MvPolynomial.totalDegree_sub (variableIn (k := k) t i) (variableIn t j)
    · have hmem : Finsupp.single (t, i) 1 ∈
          (variableIn (k := k) t i - variableIn t j).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact one_ne_zero
      simpa using MvPolynomial.le_totalDegree hmem
  · intro a ha
    exact isUnit_iff_dvd_one.mpr (hcoeff ▸ ha (Finsupp.single (t, i) 1))

private theorem discriminants_relPrime :
    IsRelPrime (discriminant (k := k) (n := n) false) (discriminant true) := by
  let specialize : Polynomials k n →+* Polynomials k n :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i ↦ if i.1 then MvPolynomial.X i else 0
  have hy : specialize (discriminant true) = discriminant true := by
    unfold discriminant
    rw [map_prod]
    apply Finset.prod_congr rfl
    rintro ⟨i, j⟩ _
    by_cases h : i = j <;>
      simp [blockFactor, h, specialize, variableIn]
  unfold discriminant at ⊢
  apply IsRelPrime.prod_left
  rintro ⟨i, j⟩ _
  by_cases h : i = j
  · simpa only [blockFactor, if_pos h] using isRelPrime_one_left
  · rw [blockFactor, if_neg h, one_smul]
    apply (variable_difference_irreducible (k := k) false h).isRelPrime_iff_not_dvd.mpr
    intro hd
    have hz : specialize (variableIn false i - variableIn false j) = 0 := by
      simp [specialize, variableIn]
    have hd' := map_dvd specialize hd
    change specialize (variableIn false i - variableIn false j) ∣
      specialize (discriminant true) at hd'
    rw [hz, hy, zero_dvd_iff] at hd'
    exact discriminant_ne_zero true hd'

private def interpolationValue (g : Permutations n)
    (terms : List (Polynomials k n × Polynomials k n)) : Polynomials k n :=
  (terms.map fun p ↦ p.1 * (g • p.2)).sum

private theorem interpolationStep (g : Permutations n) (x y : Polynomials k n)
    (terms : List (Polynomials k n × Polynomials k n)) :
    interpolationValue g
      (terms.map (fun p ↦ (p.1, p.2 * x)) ++ terms.map (fun p ↦ (-(p.1 * y), p.2))) =
      (g • x - y) * interpolationValue g terms := by
  simp only [interpolationValue, List.map_append, List.sum_append, List.map_map]
  induction terms with
  | nil => simp
  | cons p terms ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, smul_mul'] at ih ⊢
    linear_combination ih

/-- Expand the product of the linear interpolation factors as a sum of separated terms. -/
private theorem interpolation (t : Bool) :
    ∃ terms : List (Polynomials k n × Polynomials k n),
      ∀ g : Permutations n, interpolationValue g terms =
        if g = 1 then discriminant t else 0 := by
  classical
  suffices hex : ∀ s : Finset (Fin n × Fin n),
      ∃ terms : List (Polynomials k n × Polynomials k n),
        ∀ g : Permutations n, interpolationValue g terms = ∏ ij ∈ s, blockFactor t g ij by
    obtain ⟨terms, hterms⟩ := hex Finset.univ
    exact ⟨terms, fun g ↦ (hterms g).trans (prod_blockFactor t g)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[(1, 1)], fun g ↦ by simp [interpolationValue]⟩
  | insert ij s hs ih =>
    obtain ⟨terms, hterms⟩ := ih
    by_cases h : ij.1 = ij.2
    · exact ⟨terms, fun g ↦ by rw [Finset.prod_insert hs, blockFactor, if_pos h, one_mul, hterms]⟩
    · refine ⟨terms.map (fun p ↦ (p.1, p.2 * variableIn t ij.1)) ++
          terms.map (fun p ↦ (-(p.1 * variableIn t ij.2), p.2)), fun g ↦ ?_⟩
      rw [interpolationStep, hterms, Finset.prod_insert hs, blockFactor, if_neg h]

private def orbitTrace (p : Polynomials k n) : invariants k n :=
  ⟨∑ g : Permutations n, g • p, fun g ↦ by
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ ↦ rfl)⟩

private theorem traceExpansion (a : Polynomials k n)
    (u : Polynomials k n → Polynomials k n)
    (terms : List (Polynomials k n × Polynomials k n)) :
    (terms.map fun p ↦ (orbitTrace (p.2 * a) : Polynomials k n) * u p.1).sum =
      ∑ g : Permutations n, interpolationValue g (terms.map fun p ↦ (u p.1, p.2)) * (g • a) := by
  induction terms with
  | nil => simp [interpolationValue]
  | cons p terms ih =>
    simp only [List.map_cons, List.sum_cons, interpolationValue] at ih ⊢
    rw [ih]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    change (∑ g : Permutations n, g • (p.2 * a)) * u p.1 = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [smul_mul']
    ring

private theorem map_trace_terms (f : Module.End (invariants k n) (Polynomials k n))
    (a : Polynomials k n) (terms : List (Polynomials k n × Polynomials k n)) :
    f ((terms.map fun p ↦ (orbitTrace (p.2 * a) : Polynomials k n) * p.1).sum) =
      (terms.map fun p ↦ (orbitTrace (p.2 * a) : Polynomials k n) * f p.1).sum := by
  induction terms with
  | nil => simp
  | cons p terms ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    congr 1
    exact f.map_smul (orbitTrace (p.2 * a)) p.1

private theorem denominator_expansion (t : Bool)
    (f : Module.End (invariants k n) (Polynomials k n)) :
    ∃ c : Permutations n → Polynomials k n, ∀ a,
      ∑ g, c g * (g • a) = discriminant t * f a := by
  classical
  obtain ⟨terms, hterms⟩ := interpolation (k := k) (n := n) t
  refine ⟨fun g ↦ interpolationValue g (terms.map fun p ↦ (f p.1, p.2)), fun a ↦ ?_⟩
  have htrace := traceExpansion a id terms
  have hid : (fun p : Polynomials k n × Polynomials k n ↦ (id p.1, p.2)) = id := by
    funext p
    cases p
    rfl
  rw [hid, List.map_id] at htrace
  simp only [id_eq, hterms, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_smul] at htrace
  rw [← traceExpansion a f terms, ← map_trace_terms f a terms, htrace]
  exact f.map_smul (⟨discriminant t, smul_discriminant t⟩ : invariants k n) a

private theorem coefficients_unique {c d : Permutations n → Polynomials k n}
    (h : ∀ a : Polynomials k n, ∑ g, c g * (g • a) = ∑ g, d g * (g • a)) : c = d := by
  have hj : Function.Injective (diagonal k (n := n)) := by
    intro g h hgh
    apply Equiv.ext
    intro i
    apply variableIn_injective (k := k) false
    have he := DFunLike.congr_fun hgh (variableIn (k := k) false i)
    change g • variableIn (k := k) false i = h • variableIn (k := k) false i at he
    simpa only [smul_variableIn] using he
  have hl := (linearIndependent_algHom_toLinearMap k
    (Polynomials k n) (Polynomials k n)).comp (diagonal k) hj
  have hz := Fintype.linearIndependent_iff.mp hl (fun g ↦ c g - d g) (by
    apply LinearMap.ext
    intro a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, LinearMap.zero_apply]
    exact sub_eq_zero.mpr (h a))
  exact funext fun g ↦ sub_eq_zero.mp (hz g)

private def permutationEnd : Permutations n →*
    Module.End (invariants k n) (Polynomials k n) where
  toFun g :=
    { toFun := fun a ↦ g • a
      map_add' := smul_add g
      map_smul' := fun b a ↦ by
        change g • ((b : Polynomials k n) * a) = (b : Polynomials k n) * (g • a)
        rw [smul_mul', b.property g] }
  map_one' := LinearMap.ext fun a ↦ one_smul _ a
  map_mul' g h := LinearMap.ext fun a ↦ mul_smul g h a

private def presentation : SkewMonoidAlgebra (Polynomials k n) (Permutations n) →ₐ[k]
    Module.End (invariants k n) (Polynomials k n) :=
  SkewMonoidAlgebra.liftNCAlgHom
    (Algebra.lsmul k (invariants k n) (Polynomials k n)) permutationEnd <| by
    intro x g
    apply LinearMap.ext
    intro a
    change (g • x) * (g • a) = g • (x * a)
    exact (smul_mul' g x a).symm

private theorem presentation_single (g : Permutations n) (a p : Polynomials k n) :
    presentation (SkewMonoidAlgebra.single g a) p = a * (g • p) := by
  change (SkewMonoidAlgebra.liftNC (Algebra.lsmul k (invariants k n)
    (Polynomials k n)).toAddMonoidHom permutationEnd (SkewMonoidAlgebra.single g a)) p = _
  rw [SkewMonoidAlgebra.liftNC_single]; rfl

private theorem presentation_apply (z : SkewMonoidAlgebra (Polynomials k n) (Permutations n))
    (a : Polynomials k n) : presentation z a = ∑ g, z.coeff g * (g • a) := by
  classical
  have hz : (∑ g, SkewMonoidAlgebra.single g (z.coeff g)) = z := calc
    _ = z.sum SkewMonoidAlgebra.single := by
      rw [SkewMonoidAlgebra.sum_def, Finsupp.sum_fintype _ _ fun g ↦
        SkewMonoidAlgebra.single_zero_right g]
    _ = z := SkewMonoidAlgebra.sum_single z
  calc
    presentation z a = presentation (∑ g, SkewMonoidAlgebra.single g (z.coeff g)) a :=
      congrArg (fun w ↦ presentation w a) hz.symm
    _ = _ := by simp only [map_sum, LinearMap.sum_apply, presentation_single]

private theorem presentation_injective : Function.Injective (presentation (k := k) (n := n)) := by
  intro z w hzw
  have hcoeff : (fun g ↦ z.coeff g) = (fun g ↦ w.coeff g) :=
    coefficients_unique fun a ↦ by
      rw [← presentation_apply, ← presentation_apply, hzw]
  exact SkewMonoidAlgebra.ext (congrFun hcoeff)

private theorem presentation_surjective : Function.Surjective (presentation (k := k) (n := n)) := by
  intro f
  obtain ⟨cx, hx⟩ := denominator_expansion false f
  obtain ⟨cy, hy⟩ := denominator_expansion true f
  have hcross : (fun g ↦ discriminant true * cx g) = (fun g ↦ discriminant false * cy g) :=
    coefficients_unique fun a ↦ calc
      (∑ g, (discriminant true * cx g) * (g • a)) =
          discriminant true * (∑ g, cx g * (g • a)) := by
        rw [Finset.mul_sum]
        simp only [mul_assoc]
      _ = discriminant false * (∑ g, cy g * (g • a)) := by rw [hx, hy]; ring
      _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
  have hdvd (g : Permutations n) : discriminant false ∣ cx g :=
    discriminants_relPrime.dvd_of_dvd_mul_left ⟨cy g, congrFun hcross g⟩
  choose c hc using hdvd
  refine ⟨SkewMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c), LinearMap.ext fun a ↦ ?_⟩
  rw [presentation_apply]
  simp only [SkewMonoidAlgebra.coeff_ofCoeff, Finsupp.equivFunOnFinite_symm_apply_apply]
  apply mul_left_cancel₀ (discriminant_ne_zero false)
  rw [← hx a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [hc g, mul_assoc]

end

end OMA.S_mo_116704

open OMA.S_mo_116704 in
theorem OMA.solution : type_of% @OMA.S_mo_116704.main := by
  intro k _ _ n
  exact ⟨AlgEquiv.ofBijective presentation ⟨presentation_injective, presentation_surjective⟩,
    presentation_single⟩
