import OMAStatements.S_mo_499106
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Crux. For every infinite field k, every n : ℕ, and every ideal I of
MvPolynomial (Fin n) k satisfying
  ∀ f : MvPolynomial (Fin n) k,
    (∀ i : Fin n, ∃ N : ℕ, X i ^ N * f ∈ I) → f ∈ I,
there exists L : MvPolynomial (Fin n) k such that L.IsHomogeneous 1 and
  ∀ f : MvPolynomial (Fin n) k, L * f ∈ I → f ∈ I. -/

namespace OMA
open S_mo_499106 MvPolynomial

universe u
variable {k : Type u} [Field k] {n : ℕ}

private abbrev P (k : Type u) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
private abbrev H (k : Type u) [Field k] (n j : ℕ) := homogeneousSubmodule (Fin n) k j
private abbrev Q (I : Ideal (P k n)) (j : ℕ) := H k n j ⧸ idealDegreePart I j

private instance finiteHomogeneous (j : ℕ) : Module.Finite k (H k n j) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

private theorem exists_regular_linear [Infinite k] (I : Ideal (P k n))
    (hs : IsSaturated I) :
    ∃ l : H k n 1, ∀ f : P k n, (l : P k n) * f ∈ I → f ∈ I := by
  classical
  let A := associatedPrimes (P k n) (P k n ⧸ I)
  letI : Finite A := (associatedPrimes.finite _ _).to_subtype
  let S (p : A) : Submodule k (H k n 1) :=
    (p.1.restrictScalars k).comap (H k n 1).subtype
  have proper (p : A) : S p ≠ ⊤ := by
    intro h
    obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp p.2
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : f ∈ I := hs f fun i => ⟨1, by
      have hi : (⟨X i, isHomogeneous_X k i⟩ : H k n 1) ∈ S p := by rw [h]; trivial
      change X i ∈ p.1 at hi
      rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      change Ideal.Quotient.mk I (X i) * Ideal.Quotient.mk I f = 0 at hi
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hi
      simpa only [pow_one] using hi⟩
    apply hp.ne_top
    rw [hx, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    simp
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S proper
  refine ⟨l, fun f hf => ?_⟩
  by_contra h
  obtain ⟨p, hp, hp'⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (P k n) (Ideal.Quotient.mk I f) (by simpa [Ideal.Quotient.eq_zero_iff_mem] using h)
  apply hl ⟨p, hp⟩
  apply hp'
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk I (l : P k n) * Ideal.Quotient.mk I f = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hf

private noncomputable def linearMul (l : H k n 1) (j : ℕ) : H k n j →ₗ[k] H k n (j + 1) where
  toFun f := ⟨(l : P k n) * f, by
    change ((l : P k n) * (f : P k n)).IsHomogeneous (j + 1)
    simpa only [Nat.add_comm 1 j] using l.property.mul f.property⟩
  map_add' f g := Subtype.ext (mul_add _ _ _)
  map_smul' a f := Subtype.ext (mul_smul_comm _ _ _)

private noncomputable def quotientMul (I : Ideal (P k n)) (l : H k n 1) (j : ℕ) :
    Q I j →ₗ[k] Q I (j + 1) :=
  (idealDegreePart I j).mapQ (idealDegreePart I (j + 1)) (linearMul l j)
    (fun f hf => I.mul_mem_left (l : P k n) hf)

private theorem quotientMul_injective (I : Ideal (P k n)) (l : H k n 1)
    (hl : ∀ f : P k n, (l : P k n) * f ∈ I → f ∈ I) (j : ℕ) :
    Function.Injective (quotientMul I l j) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := (idealDegreePart I j).mkQ_surjective x
  rw [LinearMap.mem_ker] at hx
  have hm : (Submodule.Quotient.mk (linearMul l j f) : Q I (j + 1)) = 0 := hx
  have hmem := (Submodule.Quotient.mk_eq_zero (idealDegreePart I (j + 1))).mp hm
  exact (Submodule.Quotient.mk_eq_zero (idealDegreePart I j)).mpr (hl _ hmem)

private theorem quotientMul_surjective_iff (I : Ideal (P k n)) (l : H k n 1) (j : ℕ) :
    Function.Surjective (quotientMul I l j) ↔
      ∀ f : H k n (j + 1), ∃ g : H k n j, (f : P k n) - (l : P k n) * (g : P k n) ∈ I := by
  constructor
  · intro h f
    obtain ⟨x, hx⟩ := h ((idealDegreePart I (j + 1)).mkQ f)
    obtain ⟨g, rfl⟩ := (idealDegreePart I j).mkQ_surjective x
    exact ⟨g, (Submodule.Quotient.eq (idealDegreePart I (j + 1))).mp hx.symm⟩
  · intro h y
    obtain ⟨f, rfl⟩ := (idealDegreePart I (j + 1)).mkQ_surjective y
    obtain ⟨g, hg⟩ := h f
    exact ⟨(idealDegreePart I j).mkQ g, ((Submodule.Quotient.eq (idealDegreePart I (j + 1))).mpr hg).symm⟩

private theorem split_exp {a : Fin n →₀ ℕ} {j : ℕ} (ha : a.degree = j + 1) :
    ∃ i : Fin n, ∃ b : Fin n →₀ ℕ, b.degree = j ∧ Finsupp.single i 1 + b = a := by
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! h
    have : a = 0 := Finsupp.ext h
    simp [this] at ha
  obtain ⟨i, hi⟩ := hex
  obtain ⟨b, hb⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  refine ⟨i, b, ?_, hb.symm⟩
  rw [hb, map_add, Finsupp.degree_single] at ha
  omega

private theorem quotientMul_surjective_step (I : Ideal (P k n)) (l : H k n 1) (j : ℕ)
    (h : Function.Surjective (quotientMul I l j)) :
    Function.Surjective (quotientMul I l (j + 1)) := by
  classical
  rw [quotientMul_surjective_iff] at h ⊢
  intro f
  have hm (a : Fin n →₀ ℕ) (ha : a ∈ (f : P k n).support) :
      ∃ g : H k n (j + 1), monomial a (coeff a (f : P k n)) - (l : P k n) * (g : P k n) ∈ I := by
    have hd : a.degree = j + 1 + 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact f.property (mem_support_iff.mp ha)
    obtain ⟨i, b, hb, hab⟩ := split_exp hd
    rw [← hab]
    obtain ⟨g, hg⟩ := h ⟨monomial b (coeff (Finsupp.single i 1 + b) (f : P k n)),
      isHomogeneous_monomial _ hb⟩
    refine ⟨⟨X i * (g : P k n), ?_⟩, ?_⟩
    · change (X i * (g : P k n)).IsHomogeneous (j + 1)
      simpa only [Nat.add_comm 1 j] using (isHomogeneous_X k i).mul g.property
    · convert I.mul_mem_left (X i) hg using 1
      simp only [mul_sub, X, monomial_mul, one_mul]
      ring
  choose g hg using hm
  let G (a : Fin n →₀ ℕ) : H k n (j + 1) :=
    if ha : a ∈ (f : P k n).support then g a ha else 0
  refine ⟨∑ a ∈ (f : P k n).support, G a, ?_⟩
  change (f : P k n) - (l : P k n) * ((∑ a ∈ (f : P k n).support, G a : H k n (j + 1)) : P k n) ∈ I
  rw [show ((∑ a ∈ (f : P k n).support, G a : H k n (j + 1)) : P k n) =
    ∑ a ∈ (f : P k n).support, (G a : P k n) from map_sum (H k n (j + 1)).subtype _ _,
    Finset.mul_sum]
  nth_rw 1 [← (f : P k n).support_sum_monomial_coeff]
  rw [← Finset.sum_sub_distrib]
  exact I.sum_mem fun a ha => by simpa only [G, dif_pos ha] using hg a ha

private theorem saturated_bounds [Infinite k] (I : Ideal (P k n)) (c : ℕ)
    (hc : 1 ≤ c) (hs : IsSaturated I) (he : HasConstantHilbertPoly I c) :
    (∀ j, hilbertFunction I j ≤ hilbertFunction I (j + 1)) ∧
    (∀ j, hilbertFunction I j = hilbertFunction I (j + 1) →
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j) ∧
    (∀ j ≥ c - 1, hilbertFunction I j = c) := by
  obtain ⟨l, hl⟩ := exists_regular_linear I hs
  obtain ⟨N, hN⟩ := he
  have hmono (j : ℕ) : hilbertFunction I j ≤ hilbertFunction I (j + 1) :=
    LinearMap.finrank_le_finrank_of_injective (quotientMul_injective I l hl j)
  have hsurj (j : ℕ) :
      hilbertFunction I j = hilbertFunction I (j + 1) ↔
        Function.Surjective (quotientMul I l j) := by
    constructor
    · intro hj
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hj).mp
        (quotientMul_injective I l hl j)
    · intro hj
      exact (LinearEquiv.ofBijective (quotientMul I l j)
        ⟨quotientMul_injective I l hl j, hj⟩).finrank_eq
  have hstep (j : ℕ) (h : hilbertFunction I j = hilbertFunction I (j + 1)) :
      hilbertFunction I (j + 1) = hilbertFunction I (j + 1 + 1) :=
    (hsurj _).mpr (quotientMul_surjective_step I l j ((hsurj j).mp h))
  have hplateau (j : ℕ) (hj : hilbertFunction I j = hilbertFunction I (j + 1))
      (m : ℕ) (hm : j ≤ m) : hilbertFunction I m = hilbertFunction I j := by
    have aux (t : ℕ) : hilbertFunction I (j + t) = hilbertFunction I j ∧
        hilbertFunction I (j + t) = hilbertFunction I (j + t + 1) := by
      induction t with
      | zero => exact ⟨rfl, hj⟩
      | succ t ih => exact ⟨ih.2.symm.trans ih.1, hstep _ ih.2⟩
    simpa only [add_tsub_cancel_of_le hm] using (aux (m - j)).1
  have hle (j : ℕ) : hilbertFunction I j ≤ c := by
    rw [← hN (max N j) (le_max_left ..)]
    exact monotone_nat_of_le_succ hmono (le_max_right ..)
  have htop : (1 : P k n) ∉ I := by
    intro ho
    have hzero (x : Q I N) : x = 0 := by
      obtain ⟨f, rfl⟩ := (idealDegreePart I N).mkQ_surjective x
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change (f : P k n) ∈ I
      simpa only [mul_one] using I.mul_mem_left (f : P k n) ho
    letI : Subsingleton (Q I N) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    have hz : hilbertFunction I N = 0 := Module.finrank_eq_zero_of_subsingleton k (Q I N)
    have := hN N le_rfl
    omega
  have hpos : 0 < hilbertFunction I 0 := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    let one : H k n 0 := ⟨1, isHomogeneous_one _ _⟩
    exact ⟨(idealDegreePart I 0).mkQ one, fun heq =>
      htop ((Submodule.Quotient.mk_eq_zero (idealDegreePart I 0)).mp heq)⟩
  have hlower (j : ℕ) : min (j + 1) c ≤ hilbertFunction I j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : hilbertFunction I j = hilbertFunction I (j + 1)
      · have hp := hplateau j heq (max N j) (le_max_right ..)
        rw [hN _ (le_max_left ..)] at hp
        omega
      · have hm := hmono j
        omega
  exact ⟨hmono, hplateau, fun j hj => by have := hle j; have := hlower j; omega⟩

private abbrev Exp (n : ℕ) := Fin n →₀ ℕ

-- The exponents satisfying good index the monomials that survive in the quotient.
private def monomialIdeal (good : Exp n → Prop)
    (down : ∀ ⦃a b⦄, a ≤ b → good b → good a) : Ideal (P k n) where
  carrier := {f | ∀ a, good a → coeff a f = 0}
  zero_mem' a _ := coeff_zero a
  add_mem' hf hg a ha := by rw [coeff_add, hf a ha, hg a ha, add_zero]
  smul_mem' r f hf a ha := by
    classical
    change coeff a (r * f) = 0
    apply notMem_support_iff.mp
    intro hm
    obtain ⟨b, hb, e, he, rfl⟩ := Finset.mem_add.mp (support_mul r f hm)
    have hle : e ≤ b + e := by
      intro i
      simp [Finsupp.add_apply]
    exact (mem_support_iff.mp he) (hf e (down hle ha))

private theorem monomialIdeal_homogeneous (good : Exp n → Prop)
    (down : ∀ ⦃a b⦄, a ≤ b → good b → good a) :
    IsHomogeneousIdeal (monomialIdeal (k := k) good down) := by
  intro f hf j a ha
  rw [coeff_homogeneousComponent]
  split
  · exact hf a ha
  · rfl

private theorem monomialIdeal_hilbert (good : Exp n → Prop)
    (down : ∀ ⦃a b⦄, a ≤ b → good b → good a)
    (j : ℕ) {ι : Type*} [Fintype ι] (e : ι ≃ {a : Exp n // good a ∧ a.degree = j}) :
    hilbertFunction (monomialIdeal (k := k) good down) j = Fintype.card ι := by
  classical
  let I : Ideal (P k n) := monomialIdeal good down
  let L : H k n j →ₗ[k] (ι → k) := LinearMap.pi fun i =>
    (MvPolynomial.lcoeff k (e i).val).comp (H k n j).subtype
  have hker : idealDegreePart I j = LinearMap.ker L := by
    ext f
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ a, good a → coeff a (f : P k n) = 0) ↔ ∀ i, coeff (e i).val (f : P k n) = 0
    constructor
    · intro h i
      exact h _ (e i).property.1
    · intro h a ha
      by_cases hz : coeff a (f : P k n) = 0
      · exact hz
      have hd : a.degree = j := by
        rw [Finsupp.degree_eq_weight_one]
        exact f.property hz
      simpa only [Equiv.apply_symm_apply] using h (e.symm ⟨a, ha, hd⟩)
  have hsurj : Function.Surjective L := by
    intro v
    let f (i : ι) : H k n j :=
      ⟨monomial (e i).val (v i), isHomogeneous_monomial _ (e i).property.2⟩
    refine ⟨∑ i, f i, funext fun i => ?_⟩
    change coeff (e i).val ((H k n j).subtype (∑ i, f i)) = v i
    rw [map_sum, coeff_sum]
    rw [Finset.sum_eq_single i]
    · simp [f]
    · intro t _ ht
      have hne : (e t).val ≠ (e i).val := fun h => ht (e.injective (Subtype.ext h))
      simp [f, hne]
    · simp
  have hdim := ((Submodule.quotEquivOfEq _ _ hker).trans
    (L.quotKerEquivOfSurjective hsurj)).finrank_eq
  exact hdim.trans (Module.finrank_fintype_fun_eq_card k)

private theorem powerIdeal_span (d : ℕ) :
    let good : Exp n → Prop := fun a => ∀ i, a i < d
    monomialIdeal (k := k) good (fun {_ _} h ha i => (h i).trans_lt (ha i)) =
      Ideal.span (Set.range (fun i : Fin n => (X i : P k n) ^ d)) := by
  classical
  dsimp only
  apply le_antisymm
  · intro f hf
    rw [← f.support_sum_monomial_coeff]
    apply Ideal.sum_mem
    intro a ha
    have hex : ∃ i, d ≤ a i := by
      by_contra! h
      exact (mem_support_iff.mp ha) (hf a h)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨b, hb⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    have heq : monomial a (coeff a f) = monomial b (coeff a f) * X i ^ d := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
      exact congrArg (fun z => monomial z (coeff a f)) (hb.trans (add_comm _ _))
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro f ⟨i, rfl⟩ a ha
    change coeff a ((X i : P k n) ^ d) = 0
    rw [X_pow_eq_monomial, coeff_monomial, if_neg]
    intro h
    have := ha i
    rw [← h, Finsupp.single_eq_same] at this
    exact (lt_irrefl _) this

private theorem powers_example (d : ℕ) (hd : 1 ≤ d) :
    ∃ I : Ideal (P k n),
      IsHomogeneousIdeal I ∧ IsGeneratedInDegLe I d ∧ HasConstantHilbertPoly I 0 ∧
      hilbertFunction I (n * (d - 1)) = 1 ∧
      (∀ j > n * (d - 1), hilbertFunction I j = 0) := by
  classical
  let good : Exp n → Prop := fun a => ∀ i, a i < d
  have down : ∀ ⦃a b⦄, a ≤ b → good b → good a := fun {_ _} h hb i => (h i).trans_lt (hb i)
  let I : Ideal (P k n) := monomialIdeal good down
  let D := n * (d - 1)
  have bound {a : Exp n} (ha : good a) : a.degree ≤ D := by
    rw [Finsupp.degree_eq_sum]
    calc
      ∑ i, a i ≤ ∑ _i : Fin n, (d - 1) :=
        Finset.sum_le_sum fun i _ => by have := ha i; omega
      _ = D := by simp [D]
  have high (j : ℕ) (hj : D < j) : hilbertFunction I j = 0 := by
    haveI : IsEmpty {a : Exp n // good a ∧ a.degree = j} :=
      ⟨fun a => hj.not_ge (a.property.2 ▸ bound a.property.1)⟩
    simpa using monomialIdeal_hilbert (k := k) good down j
      (Equiv.equivOfIsEmpty (α := Fin 0) (β := {a : Exp n // good a ∧ a.degree = j}))
  refine ⟨I, monomialIdeal_homogeneous good down, ?_, ⟨D + 1, fun j hj => high j (by omega)⟩,
    ?_, high⟩
  · refine ⟨Set.range (fun i : Fin n => (X i : P k n) ^ d),
      (powerIdeal_span (k := k) (n := n) d).symm, ?_⟩
    rintro f ⟨i, rfl⟩
    exact ⟨d, le_rfl, isHomogeneous_X_pow i d⟩
  · let a₀ : Exp n := Finsupp.equivFunOnFinite.symm (fun _ => d - 1)
    have ha₀ (i : Fin n) : a₀ i = d - 1 := by simp [a₀]
    have ha : good a₀ ∧ a₀.degree = D := by
      constructor
      · intro i
        rw [ha₀]
        omega
      · simp [Finsupp.degree_eq_sum, ha₀, D]
    let a₁ : {a : Exp n // good a ∧ a.degree = D} := ⟨a₀, ha⟩
    have hu (a : {a : Exp n // good a ∧ a.degree = D}) : a = a₁ := by
      apply Subtype.ext
      ext i
      change a.val i = a₀ i
      by_contra h
      have hlt : (∑ i, a.val i) < ∑ i, a₀ i := by
        apply Finset.sum_lt_sum
        · intro t _
          rw [ha₀]
          have := a.property.1 t
          omega
        · refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [ha₀] at h ⊢
          have := a.property.1 i
          omega
      rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, a.property.2, ha.2] at hlt
      exact (lt_irrefl _) hlt
    let e : Fin 1 ≃ {a : Exp n // good a ∧ a.degree = D} :=
      Equiv.ofBijective (fun _ => a₁) ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, (hu a).symm⟩⟩
    simpa using monomialIdeal_hilbert (k := k) good down D e

private def onPlane (x y : Fin n) (a : Exp n) : Prop :=
  ∀ i, i ≠ x → i ≠ y → a i = 0

private def planeGood (x y : Fin n) (p : ℕ → ℕ → Prop) (a : Exp n) : Prop :=
  onPlane x y a ∧ p (a x) (a y)

private theorem planeGood_down (x y : Fin n) (p : ℕ → ℕ → Prop)
    (hp : ∀ ⦃r s t u : ℕ⦄, r ≤ t → s ≤ u → p t u → p r s) :
    ∀ ⦃a b : Exp n⦄, a ≤ b → planeGood x y p b → planeGood x y p a := by
  intro a b hab hb
  refine ⟨fun i hi hy => ?_, hp (hab x) (hab y) hb.2⟩
  exact Nat.eq_zero_of_le_zero (hb.1 i hi hy ▸ hab i)

private theorem plane_decompose {x y : Fin n} {a : Exp n} (hxy : x ≠ y)
    (ha : onPlane x y a) : Finsupp.single x (a x) + Finsupp.single y (a y) = a := by
  ext i
  by_cases hx : i = x
  · subst i
    simp [Finsupp.add_apply, Finsupp.single_apply, hxy, hxy.symm]
  by_cases hy : i = y
  · subst i
    simp [Finsupp.add_apply, Finsupp.single_apply, hxy, hxy.symm]
  simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hx, Ne.symm hy, ha i hx hy]

private theorem plane_hilbert (x y : Fin n) (hxy : x ≠ y) (p : ℕ → ℕ → Prop)
    (hp : ∀ ⦃r s t u : ℕ⦄, r ≤ t → s ≤ u → p t u → p r s)
    (j : ℕ) {ι : Type*} [Fintype ι] (t : ι → ℕ) (hinj : Function.Injective t)
    (ht : ∀ i, t i ≤ j ∧ p (t i) (j - t i))
    (hs : ∀ b ≤ j, p b (j - b) → ∃ i, t i = b) :
    hilbertFunction (monomialIdeal (k := k) (planeGood x y p) (planeGood_down x y p hp)) j =
      Fintype.card ι := by
  classical
  let a (i : ι) : Exp n := Finsupp.single x (t i) + Finsupp.single y (j - t i)
  have ax (i : ι) : a i x = t i := by
    simp [a, Finsupp.add_apply, Finsupp.single_apply, hxy.symm]
  have ay (i : ι) : a i y = j - t i := by
    simp [a, Finsupp.add_apply, Finsupp.single_apply, hxy]
  have ha (i : ι) : planeGood x y p (a i) ∧ (a i).degree = j := by
    refine ⟨⟨?_, by rw [ax, ay]; exact (ht i).2⟩, ?_⟩
    · intro z hx hy
      simp [a, Finsupp.add_apply, Finsupp.single_apply, hx.symm, hy.symm]
    · simp only [a, map_add, Finsupp.degree_single]
      exact Nat.add_sub_of_le (ht i).1
  let f (i : ι) : {a : Exp n // planeGood x y p a ∧ a.degree = j} := ⟨a i, ha i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i i' h
      apply hinj
      have hh : a i x = a i' x := congrArg (fun b => b.val x) h
      exact (ax i).symm.trans (hh.trans (ax i'))
    · intro b
      have hd : b.val x + b.val y = j := by
        have h := congrArg Finsupp.degree (plane_decompose hxy b.property.1.1)
        simpa only [map_add, Finsupp.degree_single, b.property.2] using h
      have he : j - b.val x = b.val y := by omega
      obtain ⟨i, hi⟩ := hs (b.val x) (by omega) (by rw [he]; exact b.property.1.2)
      refine ⟨i, Subtype.ext ?_⟩
      change a i = b.val
      simpa only [a, hi, he] using plane_decompose hxy b.property.1.1
  exact monomialIdeal_hilbert _ _ j (Equiv.ofBijective f hf)

private theorem two_indices (hn : 2 ≤ n) : ∃ x y : Fin n, x ≠ y := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have hh : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

private theorem saturated_example (hn : 2 ≤ n) (c : ℕ) (hc : 1 ≤ c) :
    ∃ I : Ideal (P k n),
      IsHomogeneousIdeal I ∧ IsSaturated I ∧ HasConstantHilbertPoly I c ∧
      (∀ j < c - 1, hilbertFunction I j = j + 1) ∧
      (∀ j ≥ c - 1, hilbertFunction I j = c) := by
  classical
  obtain ⟨x, y, hxy⟩ := two_indices hn
  let p (r _ : ℕ) : Prop := r < c
  have hp : ∀ ⦃r s t u : ℕ⦄, r ≤ t → s ≤ u → p t u → p r s :=
    fun {_ _ _ _} h _ hh => h.trans_lt hh
  let I : Ideal (P k n) := monomialIdeal (planeGood x y p) (planeGood_down x y p hp)
  have hsat : IsSaturated I := by
    intro f hf a ha
    obtain ⟨N, hN⟩ := hf y
    have ha' : planeGood x y p (Finsupp.single y N + a) := by
      constructor
      · intro i hx hy
        simp [Finsupp.add_apply, Finsupp.single_apply, hy.symm, ha.1 i hx hy]
      · change (Finsupp.single y N + a) x < c
        simpa [Finsupp.add_apply, Finsupp.single_apply, hxy.symm] using ha.2
    have hcoeff := hN _ ha'
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at hcoeff
    exact hcoeff
  have hcount (j : ℕ) : hilbertFunction I j = min c (j + 1) := by
    have h := plane_hilbert (k := k) x y hxy p hp j
      (fun i : Fin (min c (j + 1)) => i.val) Fin.val_injective
      (fun i => by
        have hi := i.isLt
        change i.val ≤ j ∧ i.val < c
        omega)
      (fun b hb hbc => by
        change b < c at hbc
        exact ⟨⟨b, by omega⟩, rfl⟩)
    simpa using h
  have htail (j : ℕ) (hj : c - 1 ≤ j) : hilbertFunction I j = c := by rw [hcount]; omega
  exact ⟨I, monomialIdeal_homogeneous _ _, hsat, ⟨c - 1, htail⟩,
    fun j hj => by rw [hcount]; omega, htail⟩

private theorem delayed_example (hn : 2 ≤ n) (c M : ℕ) :
    ∃ I : Ideal (P k n),
      IsHomogeneousIdeal I ∧ HasConstantHilbertPoly I c ∧
      hilbertFunction I (c + M) = c + 1 ∧
      (∀ j ≥ c + M + 1, hilbertFunction I j = c) := by
  classical
  obtain ⟨x, y, hxy⟩ := two_indices hn
  let D := c + M
  let p (r s : ℕ) : Prop := r < c ∨ (s = 0 ∧ r ≤ D)
  have hp : ∀ ⦃r s t u : ℕ⦄, r ≤ t → s ≤ u → p t u → p r s := by
    intro r s t u h1 h2 h
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (h1.trans_lt h)
    · exact Or.inr ⟨Nat.eq_zero_of_le_zero (h ▸ h2), h1.trans h'⟩
  let I : Ideal (P k n) := monomialIdeal (planeGood x y p) (planeGood_down x y p hp)
  have htail (j : ℕ) (hj : D + 1 ≤ j) : hilbertFunction I j = c := by
    have h := plane_hilbert (k := k) x y hxy p hp j
      (fun i : Fin c => i.val) Fin.val_injective
      (fun i => ⟨by have := i.isLt; dsimp [D] at hj; omega, Or.inl i.isLt⟩)
      (fun b hb h => by
        rcases h with h | ⟨h, h'⟩
        · exact ⟨⟨b, h⟩, rfl⟩
        · omega)
    simpa using h
  refine ⟨I, monomialIdeal_homogeneous _ _, ⟨D + 1, htail⟩, ?_, htail⟩
  let t : Option (Fin c) → ℕ := fun i => i.elim D Fin.val
  have hDc : c ≤ D := by dsimp [D]; omega
  have hinj : Function.Injective t := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hb := b.isLt
        change D = b.val at h
        omega
    | some a =>
      cases b with
      | none =>
        have ha := a.isLt
        change a.val = D at h
        omega
      | some b => exact congrArg some (Fin.val_injective h)
  have ht (i : Option (Fin c)) : t i ≤ D ∧ p (t i) (D - t i) := by
    cases i with
    | none => exact ⟨le_rfl, Or.inr ⟨Nat.sub_self _, le_rfl⟩⟩
    | some i => exact ⟨i.isLt.le.trans hDc, Or.inl i.isLt⟩
  have hs (b : ℕ) (hb : b ≤ D) (h : p b (D - b)) : ∃ i, t i = b := by
    rcases h with h | ⟨h, h'⟩
    · exact ⟨some ⟨b, h⟩, rfl⟩
    · exact ⟨none, by change D = b; omega⟩
  simpa using plane_hilbert (k := k) x y hxy p hp D t hinj ht hs

end OMA

open OMA OMA.S_mo_499106

theorem OMA.solution : type_of% @OMA.S_mo_499106.main := by
  intro k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ n I c _ hc _ hs he
    exact saturated_bounds I c hc hs he
  · intro n c hn hc
    exact saturated_example hn c hc
  · intro n d _ hd
    exact powers_example d hd
  · intro n c M hn _
    exact delayed_example hn c M

