import OMAStatements.S_mo_272700

/-
Crux. Let A and B be any commutative rings, let m be any natural
number, and let v : Fin m → Fin 3 → Aˣ satisfy v s 0 = 1 for every s.
Suppose that for every s ≠ t there exist a b : A such that
  a * (v s 1 - v t 1) + b * (v s 2 - v t 2) = 1
in A. For every f : A →+* B and every i : Fin 3, the i-th chart
ideal of the specialization along f of the intersection over s of
the kernels X_j ↦ v s j * T equals the intersection over s of the
kernels of chart evaluation X_j ↦ f(v s j) / f(v s i) for j ≠ i.
Here the chart evaluation divides by a unit in B.
-/

open OMA.S_mo_272700
open scoped BigOperators
namespace FourPoint

noncomputable section

variable {A : Type*} [CommRing A]

private def coneEval (v : Fin 3 → Aˣ) :
    Coordinates 2 A →ₐ[A] MvPolynomial Unit A :=
  MvPolynomial.aeval fun j => MvPolynomial.C (v j : A) * MvPolynomial.X ()

private def pointIdeal (v : Fin 3 → Aˣ) : Ideal (Coordinates 2 A) :=
  RingHom.ker (coneEval v).toRingHom

private def sectionIdeal {m : ℕ} (v : Fin m → Fin 3 → Aˣ) :
    Ideal (Coordinates 2 A) :=
  ⨅ s, pointIdeal (v s)

private lemma pointIdeal_homogeneous (v : Fin 3 → Aˣ) :
    (pointIdeal v).IsHomogeneous (Grading 2 A) := by
  letI := MvPolynomial.gradedAlgebra (σ := Unit) (R := A)
  let g : Grading 2 A →+*ᵍ MvPolynomial.homogeneousSubmodule Unit A := {
    toRingHom := (coneEval v).toRingHom
    map_mem := by
      intro d p hp
      change (coneEval v p).IsHomogeneous d
      simpa only [coneEval, one_mul] using
        (show p.IsHomogeneous d from hp).aeval
          (fun j => MvPolynomial.C (v j : A) * MvPolynomial.X ())
          (fun j => MvPolynomial.isHomogeneous_C_mul_X (v j : A) ()) }
  exact (HomogeneousIdeal.comap g ⊥).isHomogeneous

private lemma sectionIdeal_homogeneous {m : ℕ} (v : Fin m → Fin 3 → Aˣ) :
    (sectionIdeal v).IsHomogeneous (Grading 2 A) :=
  Ideal.IsHomogeneous.iInf fun _ => pointIdeal_homogeneous _

private lemma sectionIdeal_saturated [IsDomain A] {m : ℕ} (v : Fin m → Fin 3 → Aˣ) :
    IsSaturated (N := 2) (sectionIdeal v) := by
  intro f hf
  apply Ideal.mem_iInf.mpr
  intro s
  obtain ⟨n, hn⟩ := hf 0
  have h : coneEval (v s) (MvPolynomial.X 0 ^ n * f) = 0 :=
    Ideal.mem_iInf.mp hn s
  rw [map_mul, map_pow] at h
  refine (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ?_)
  simp [coneEval, (v s 0).ne_zero]

private abbrev chartRing (A : Type*) [CommRing A] (i : Fin 3) :=
  MvPolynomial {j : Fin 3 // j ≠ i} A

private def chartHom (i : Fin 3) :
    Coordinates 2 A →+* chartRing A i :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

private def chartEval (v : Fin 3 → Aˣ) (i : Fin 3) : chartRing A i →ₐ[A] A :=
  MvPolynomial.aeval fun j => ((v j / v i : Aˣ) : A)

private lemma evalKer_span {σ : Type*} (a : σ → A) :
    RingHom.ker (MvPolynomial.aeval a).toRingHom =
      Ideal.span (Set.range fun j => MvPolynomial.X j - MvPolynomial.C (a j)) := by
  let J : Ideal (MvPolynomial σ A) :=
    Ideal.span (Set.range fun j => MvPolynomial.X j - MvPolynomial.C (a j))
  apply le_antisymm
  · intro f hf
    have h : Ideal.Quotient.mkₐ A J =
        (Algebra.ofId A _).comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      change Ideal.Quotient.mk J (MvPolynomial.X j) =
        Ideal.Quotient.mk J (MvPolynomial.C (a j))
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨j, rfl⟩)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ A J f = 0
    rw [h, AlgHom.comp_apply]
    change MvPolynomial.aeval a f = 0 at hf
    rw [hf, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.aeval a (MvPolynomial.X j - MvPolynomial.C (a j)) = 0
    simp

private lemma chart_pointIdeal (v : Fin 3 → Aˣ) (i : Fin 3) :
    (pointIdeal v).map (chartHom i) = RingHom.ker (chartEval v i).toRingHom := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hh : (chartEval v i).toRingHom.comp (chartHom i) =
        (MvPolynomial.aeval (fun _ : Unit => ((v i)⁻¹ : Aˣ).val)).toRingHom.comp
          (coneEval v).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [chartEval, chartHom, coneEval, RingHom.comp_apply]
      intro j
      by_cases hj : j = i
      · subst j
        simp [chartEval, chartHom, coneEval]
      · simp [chartEval, chartHom, coneEval, hj, div_eq_mul_inv]
    change ((chartEval v i).toRingHom.comp (chartHom i)) f = 0
    rw [hh, RingHom.comp_apply]
    change coneEval v f = 0 at hf
    change (MvPolynomial.aeval (fun _ : Unit => ((v i)⁻¹ : Aˣ).val)).toRingHom (coneEval v f) = 0
    rw [hf, map_zero]
  · rw [chartEval, evalKer_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let f : Coordinates 2 A :=
      MvPolynomial.X j.val - MvPolynomial.C ((v j.val / v i : Aˣ) : A) * MvPolynomial.X i
    have hf : f ∈ pointIdeal v := by
      change coneEval v f = 0
      have hv : ((v j.val / v i : Aˣ) : A) * (v i : A) = (v j.val : A) := by
        rw [← Units.val_mul, div_mul_cancel]
      simp only [f, coneEval, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul, hv, sub_self]
    have h := Ideal.mem_map_of_mem (chartHom i) hf
    simpa [f, chartHom, j.property] using h

private lemma pointIdeal_eq_span (v : Fin 3 → Aˣ) (h0 : v 0 = 1) :
    pointIdeal v =
      Ideal.span (Set.range fun j => MvPolynomial.X j -
        MvPolynomial.C (v j : A) * MvPolynomial.X 0) := by
  let J : Ideal (Coordinates 2 A) :=
    Ideal.span (Set.range fun j => MvPolynomial.X j -
      MvPolynomial.C (v j : A) * MvPolynomial.X 0)
  apply le_antisymm
  · intro f hf
    let lift : MvPolynomial Unit A →ₐ[A] Coordinates 2 A :=
      MvPolynomial.aeval fun _ => MvPolynomial.X 0
    have h : Ideal.Quotient.mkₐ A J = (Ideal.Quotient.mkₐ A J).comp (lift.comp (coneEval v)) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, coneEval, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, lift]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨j, rfl⟩)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ A J f = 0
    rw [h]
    change coneEval v f = 0 at hf
    simp [hf]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change coneEval v (MvPolynomial.X j - MvPolynomial.C (v j : A) * MvPolynomial.X 0) = 0
    simp [coneEval, h0]

private lemma map_pointIdeal {B : Type*} [CommRing B] (f : A →+* B)
    (v : Fin 3 → Aˣ) (h0 : v 0 = 1) :
    (pointIdeal v).map (MvPolynomial.map f) = pointIdeal (fun j => Units.map f.toMonoidHom (v j)) := by
  rw [pointIdeal_eq_span v h0, pointIdeal_eq_span _ (by simp [h0]), Ideal.map_span]
  congr 1
  ext q
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, by simp⟩

private def SectionsSeparated {m : ℕ} (v : Fin m → Fin 3 → Aˣ) : Prop :=
  ∀ ⦃s t⦄, s ≠ t → ∃ a b : A,
    a * ((v s 1 : A) - (v t 1 : A)) + b * ((v s 2 : A) - (v t 2 : A)) = 1

private lemma SectionsSeparated.map {m : ℕ} {B : Type*} [CommRing B]
    {v : Fin m → Fin 3 → Aˣ} (hv : SectionsSeparated v) (f : A →+* B) :
    SectionsSeparated (fun s j => Units.map f.toMonoidHom (v s j)) := by
  intro s t hst
  obtain ⟨a, b, hab⟩ := hv hst
  refine ⟨f a, f b, ?_⟩
  change f a * (f (v s 1 : A) - f (v t 1 : A)) +
    f b * (f (v s 2 : A) - f (v t 2 : A)) = 1
  simpa only [map_add, map_mul, map_sub, map_one] using congrArg f hab

private lemma chart_coprime {m : ℕ} {v : Fin m → Fin 3 → Aˣ}
    (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v) (i : Fin 3) :
    Pairwise fun s t => IsCoprime (RingHom.ker (chartEval (v s) i).toRingHom)
      (RingHom.ker (chartEval (v t) i).toRingHom) := by
  intro s t hst
  let J := RingHom.ker (chartEval (v s) i).toRingHom ⊔
    RingHom.ker (chartEval (v t) i).toRingHom
  let f : A →+* chartRing A i ⧸ J := (Ideal.Quotient.mk J).comp MvPolynomial.C
  have he (j : Fin 3) : Units.map f.toMonoidHom (v s j / v s i) = Units.map f.toMonoidHom (v t j / v t i) := by
    by_cases hj : j = i
    · subst j
      simp
    let j' : {j : Fin 3 // j ≠ i} := ⟨j, hj⟩
    apply Units.ext
    change Ideal.Quotient.mk J (MvPolynomial.C ((v s j / v s i : Aˣ) : A)) =
        Ideal.Quotient.mk J (MvPolynomial.C ((v t j / v t i : Aˣ) : A))
    have hs : MvPolynomial.X j' - MvPolynomial.C ((v s j / v s i : Aˣ) : A) ∈
        RingHom.ker (chartEval (v s) i).toRingHom := by
      change chartEval (v s) i (MvPolynomial.X j' - _) = 0
      simp [chartEval, j']
    have ht : MvPolynomial.X j' - MvPolynomial.C ((v t j / v t i : Aˣ) : A) ∈
        RingHom.ker (chartEval (v t) i).toRingHom := by
      change chartEval (v t) i (MvPolynomial.X j' - _) = 0
      simp [chartEval, j']
    have hs' : _ ∈ J := (le_sup_left : RingHom.ker (chartEval (v s) i).toRingHom ≤ J) hs
    have ht' : _ ∈ J := (le_sup_right : RingHom.ker (chartEval (v t) i).toRingHom ≤ J) ht
    exact (Ideal.Quotient.eq.mpr hs').symm.trans (Ideal.Quotient.eq.mpr ht')
  have hi : Units.map f.toMonoidHom (v s i) = Units.map f.toMonoidHom (v t i) := by
    apply inv_injective
    simpa [h0] using he 0
  have he' (j : Fin 3) : f (v s j : A) = f (v t j : A) := by
    have h := he j
    simp only [map_div, hi, div_left_inj] at h
    exact congrArg Units.val h
  obtain ⟨a, b, hab⟩ := hv hst
  have hone : (0 : chartRing A i ⧸ J) = 1 := by
    simpa only [map_add, map_mul, map_sub, map_one, he', sub_self, mul_zero, add_zero]
      using congrArg f hab
  apply Ideal.isCoprime_iff_sup_eq.mpr
  change J = ⊤
  apply J.eq_top_iff_one.mpr
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk J 1 = 0 by simpa using hone.symm)

-- The product of the point ideals lies in their intersection. Its image in the chart
-- equals the intersection of the image ideals by pairwise comaximality.
private lemma chart_map_sectionIdeal {m : ℕ} {B : Type*} [CommRing B]
    (v : Fin m → Fin 3 → Aˣ) (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v)
    (f : A →+* B) (i : Fin 3) :
    chartIdeal (N := 2) ((sectionIdeal v).map (MvPolynomial.map f)) i =
      ⨅ s, RingHom.ker (chartEval (fun j => Units.map f.toMonoidHom (v s j)) i).toRingHom := by
  let g : Coordinates 2 A →+* chartRing B i := (chartHom i).comp (MvPolynomial.map f)
  change ((sectionIdeal v).map (MvPolynomial.map f)).map (chartHom i) = _
  rw [Ideal.map_map]
  change (sectionIdeal v).map g = _
  have hp (s : Fin m) : (pointIdeal (v s)).map g =
      RingHom.ker (chartEval (fun j => Units.map f.toMonoidHom (v s j)) i).toRingHom := by
    dsimp only [g]
    rw [← Ideal.map_map, map_pointIdeal _ _ (h0 s), chart_pointIdeal]
  apply le_antisymm
  · apply le_iInf
    intro s
    rw [← hp]
    exact Ideal.map_mono (iInf_le _ s)
  · have hc := chart_coprime (i := i)
      (v := fun s j => Units.map f.toMonoidHom (v s j)) (fun s => by simp [h0 s]) (SectionsSeparated.map hv f)
    have hprod : (∏ s, pointIdeal (v s)) ≤ sectionIdeal v := by
      simpa only [sectionIdeal, Finset.inf_univ_eq_iInf] using
        (Ideal.prod_le_inf (s := Finset.univ) (f := fun s => pointIdeal (v s)))
    have hmap := Ideal.map_mono (f := g) hprod
    change Ideal.mapHom g (∏ s, pointIdeal (v s)) ≤ _ at hmap
    rw [map_prod] at hmap
    simp only [Ideal.mapHom_apply, hp] at hmap
    have hex := Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun s => RingHom.ker
        (chartEval (fun j => Units.map f.toMonoidHom (v s j)) i).toRingHom)
      (by intro s _ t _ hst; exact hc hst)
    rw [hex] at hmap
    simpa using hmap

private lemma chart_sectionIdeal {m : ℕ} (v : Fin m → Fin 3 → Aˣ)
    (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v) (i : Fin 3) :
    chartIdeal (N := 2) (sectionIdeal v) i =
      ⨅ s, RingHom.ker (chartEval (v s) i).toRingHom := by
  have hm : (MvPolynomial.map (RingHom.id A) : Coordinates 2 A →+* Coordinates 2 A) =
      RingHom.id _ := RingHom.ext MvPolynomial.map_id
  simpa [hm] using chart_map_sectionIdeal v h0 hv (RingHom.id A) i

private def chartEquiv {m : ℕ} (v : Fin m → Fin 3 → Aˣ) (h0 : ∀ s, v s 0 = 1)
    (hv : SectionsSeparated v) (i : Fin 3) :
    (chartRing A i ⧸ chartIdeal (N := 2) (sectionIdeal v) i) ≃ₐ[A] (Fin m → A) := by
  let F : chartRing A i →ₐ[A] (Fin m → A) := AlgHom.pi fun s => chartEval (v s) i
  have hk : RingHom.ker F.toRingHom = chartIdeal (N := 2) (sectionIdeal v) i := by
    rw [chart_sectionIdeal v h0 hv]
    ext p
    simp [F, Ideal.mem_iInf, RingHom.mem_ker, funext_iff]
  have hs : Function.Surjective F := by
    intro a
    let e (s : Fin m) : (chartRing A i ⧸ RingHom.ker (chartEval (v s) i).toRingHom) ≃ₐ[A] A :=
      Ideal.quotientKerAlgEquivOfSurjective
        (f := chartEval (v s) i) (fun r => ⟨MvPolynomial.C r, by simp⟩)
    obtain ⟨p, hp⟩ := Ideal.pi_quotient_surjective
      (chart_coprime h0 hv i) (fun s => (e s).symm (a s))
    refine ⟨p, funext fun s => ?_⟩
    have hh := congrArg (e s) (hp s)
    rw [AlgEquiv.apply_symm_apply] at hh
    change chartEval (v s) i p = a s
    exact (Ideal.quotientKerAlgEquivOfSurjective_mk _ p).symm.trans hh
  exact (Ideal.quotientEquivAlgOfEq A hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hs)

private lemma homogeneous_unit_zero {d : ℕ} {p : MvPolynomial Unit A}
    (hp : p.IsHomogeneous d)
    (he : MvPolynomial.aeval (fun _ : Unit => (1 : A)) p = 0) : p = 0 := by
  have hform : p = MvPolynomial.monomial (Finsupp.single () d)
      (MvPolynomial.coeff (Finsupp.single () d) p) := by
    ext q
    by_cases hq : q = Finsupp.single () d
    · subst q
      simp
    have heq : MvPolynomial.coeff q p = 0 := by
      by_contra hn
      have hdeg : q.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hp hn
      apply hq
      have hq' := Finsupp.unique_single q
      change q = Finsupp.single () (q ()) at hq'
      conv at hdeg => lhs; rw [hq']
      simpa using hq'.trans (congrArg (Finsupp.single ()) (by simpa using hdeg))
    simpa [MvPolynomial.coeff_monomial, hq, Ne.symm hq] using heq
  rw [hform] at he ⊢
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂Hom_monomial] at he
  rw [he, map_zero]

private def affineEval {m : ℕ} (v : Fin m → Fin 3 → Aˣ) :
    Coordinates 2 A →ₐ[A] (Fin m → A) :=
  AlgHom.pi fun s => MvPolynomial.aeval fun j => (v s j : A)

private lemma affineEval_zero {m d : ℕ} (v : Fin m → Fin 3 → Aˣ)
    {p : Coordinates 2 A} (hp : p.IsHomogeneous d) :
    affineEval v p = 0 ↔ p ∈ sectionIdeal v := by
  have h (s : Fin m) : (MvPolynomial.aeval (fun _ : Unit => (1 : A))).comp
      (coneEval (v s)) = MvPolynomial.aeval (fun j => (v s j : A)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [coneEval]
  have hh (s : Fin m) :
      MvPolynomial.aeval (fun _ : Unit => (1 : A)) (coneEval (v s) p) =
        affineEval v p s := DFunLike.congr_fun (h s) p
  rw [sectionIdeal, Ideal.mem_iInf]
  simp only [funext_iff, Pi.zero_apply]
  apply forall_congr'
  intro s
  change affineEval v p s = 0 ↔ coneEval (v s) p = 0
  rw [← hh]
  refine ⟨homogeneous_unit_zero (d := d) ?_, fun h => by simp [h]⟩
  simpa only [coneEval, one_mul] using hp.aeval _
    (fun j => MvPolynomial.isHomogeneous_C_mul_X (v s j : A) ())

-- Products of linear separators interpolate prescribed values at the sections.
-- Powers of X 0 raise the degree without changing any values.
private lemma affineEval_degree_surjective {m : ℕ} (v : Fin m → Fin 3 → Aˣ)
    (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v) {d : ℕ} (hd : m - 1 ≤ d) :
    Function.Surjective ((affineEval v).toLinearMap.domRestrict (Grading 2 A d)) := by
  classical
  have hex (s t : Fin m) (hst : s ≠ t) :
      ∃ p : Coordinates 2 A, p.IsHomogeneous 1 ∧
        affineEval v p s = 1 ∧ affineEval v p t = 0 := by
    obtain ⟨a, b, hab⟩ := hv hst
    let l (j : Fin 3) : Coordinates 2 A :=
      MvPolynomial.X j - MvPolynomial.C (v t j : A) * MvPolynomial.X 0
    have hl (j : Fin 3) : (l j).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X A j).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
    refine ⟨MvPolynomial.C a * l 1 + MvPolynomial.C b * l 2, ?_, ?_, ?_⟩
    · exact ((hl 1).C_mul _).add ((hl 2).C_mul _)
    · simpa [affineEval, l, h0] using hab
    · simp [affineEval, l, h0]
  let F (s t : Fin m) := if h : s ≠ t then (hex s t h).choose else 0
  have hF {s t : Fin m} (hst : s ≠ t) :
      (F s t).IsHomogeneous 1 ∧ affineEval v (F s t) s = 1 ∧ affineEval v (F s t) t = 0 := by
    simpa [F, hst] using (hex s t hst).choose_spec
  let G (s : Fin m) : Coordinates 2 A :=
    MvPolynomial.X 0 ^ (d - (m - 1)) * ∏ t ∈ Finset.univ.erase s, F s t
  have hG (s : Fin m) : (G s).IsHomogeneous d := by
    have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase s) (F s)
      (fun _ => 1) (fun t ht => (hF (Ne.symm (Finset.mem_erase.mp ht).1)).1)
    have hcard : (Finset.univ.erase s).card = m - 1 := by simp
    have hdeg : ∑ t ∈ Finset.univ.erase s, (1 : ℕ) = m - 1 := by simpa using hcard
    rw [hdeg] at hprod
    exact (Nat.sub_add_cancel hd) ▸ (MvPolynomial.isHomogeneous_X_pow 0 _).mul hprod
  have hval (s t : Fin m) : affineEval v (G s) t = if s = t then 1 else 0 := by
    have hX : affineEval v (MvPolynomial.X 0) t = 1 := by simp [affineEval, h0]
    dsimp only [G]
    rw [map_mul, map_pow, map_prod]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, hX, one_pow, one_mul]
    split_ifs with h
    · subst t
      exact Finset.prod_eq_one fun j hj => (hF (Ne.symm (Finset.mem_erase.mp hj).1)).2.1
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩) (hF h).2.2
  intro a
  refine ⟨⟨∑ s, a s • G s, (Grading 2 A d).sum_mem fun s _ =>
    (Grading 2 A d).smul_mem _ (hG s)⟩, ?_⟩
  funext t
  simp only [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval, mul_ite, mul_one, mul_zero]
  simp

private lemma sectionIdeal_hilbert {m : ℕ} {k : Type*} [Field k]
    (v : Fin m → Fin 3 → kˣ) (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v) :
    HasHilbertPolynomial (N := 2) (sectionIdeal v) (Polynomial.C (m : ℚ)) := by
  refine ⟨m - 1, fun d hd => ?_⟩
  let Q := ((Ideal.Quotient.mkₐ k (sectionIdeal v)).toLinearMap).domRestrict (Grading 2 k d)
  let E := (affineEval v).toLinearMap.domRestrict (Grading 2 k d)
  have hker : LinearMap.ker Q = LinearMap.ker E := by
    ext p
    simp only [LinearMap.mem_ker, Q, E, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      affineEval_zero v (show (p : Coordinates 2 k).IsHomogeneous d from p.2)]
  let e : LinearMap.range Q ≃ₗ[k] (Fin m → k) :=
    (Q.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
      (E.quotKerEquivOfSurjective (affineEval_degree_surjective v h0 hv hd))
  change (Module.finrank k ((Grading 2 k d).map (Ideal.Quotient.mkₐ k (sectionIdeal v)).toLinearMap) : ℚ) = _
  have hdim : Module.finrank k (LinearMap.range Q) = m := by
    simpa [Module.finrank_pi] using e.finrank_eq
  rw [show ((Grading 2 k d).map (Ideal.Quotient.mkₐ k (sectionIdeal v)).toLinearMap) = LinearMap.range Q by exact (LinearMap.range_domRestrict _ _).symm, hdim]
  simp

private def fourPoint {k : Type*} [Field k] (v : Fin 4 → Fin 3 → kˣ)
    (h0 : ∀ s, v s 0 = 1) (hv : SectionsSeparated v) :
    HilbertPoint 2 k (Polynomial.C 4) where
  ideal := sectionIdeal v
  homogeneous := sectionIdeal_homogeneous v
  saturated := sectionIdeal_saturated v
  hilbertPolynomial := by simpa using sectionIdeal_hilbert v h0 hv

universe w

variable {k : Type w} [Field k] [CharZero k]

private abbrev Base (k : Type w) [Field k] := Localization.Away (Polynomial.X : Polynomial k)

private instance : IsDomain (Base k) :=
  IsLocalization.Away.isDomain (Base k) (Polynomial.X_ne_zero (R := k))

private def par : (Base k)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := (Base k)) (Polynomial.X : Polynomial k)).unit

private def two : (Base k)ˣ :=
  Units.map (algebraMap k (Base k)).toMonoidHom (Units.mk0 (2 : k) (by norm_num))

-- Use normalized projective coordinates with X 0 = 1. The moving point has
-- affine coordinates t and 4 / t, so both coordinates are units on the base.
private def sections : Fin 4 → Fin 3 → (Base k)ˣ :=
  ![![1, 1, 1], ![1, 1, two], ![1, two, 1], ![1, par, two ^ 2 / par]]

private lemma sections_zero (s : Fin 4) : (sections (k := k)) s 0 = 1 := by
  fin_cases s <;> rfl

private lemma sections_sep : SectionsSeparated (sections (k := k)) := by
  have hh : ∀ (s t : Fin 4), s < t → ∃ a b : (Base k),
      a * (((sections (k := k)) s 1 : (Base k)) - ((sections (k := k)) t 1 : (Base k))) +
      b * (((sections (k := k)) s 2 : (Base k)) - ((sections (k := k)) t 2 : (Base k))) = 1 := by
    intro s t hst
    have htwo : (two (k := k) : Base k) = 2 := by
      change (algebraMap k (Base k)) (2 : k) = 2
      exact map_ofNat (algebraMap k (Base k)) 2
    have hmul : (par (k := k) : Base k) * ((two ^ 2 / par : (Base k)ˣ) : (Base k)) = 4 := by
      rw [← Units.val_mul]
      simp [div_eq_mul_inv, mul_left_comm, htwo]
      ring
    let c : k →+* (Base k) := algebraMap k (Base k)
    have hc3 : c (-1 / 3) * (-3) = 1 := by
      rw [← map_ofNat c 3, ← map_neg, ← map_mul]
      rw [show (-1 / 3 : k) * (-3) = 1 by norm_num, map_one]
    have hc2 : c (-1 / 2) * (-2) = 1 := by
      rw [← map_ofNat c 2, ← map_neg, ← map_mul]
      rw [show (-1 / 2 : k) * (-2) = 1 by norm_num, map_one]
    let w : (Base k) := ((two ^ 2 / par : (Base k)ˣ) : (Base k))
    let z : Base k := par (k := k)
    have hzw : z * w = 4 := hmul
    fin_cases s <;> fin_cases t <;> try (exfalso; exact (by decide : ¬ _ < _) hst)
    · use 0, -1
      change 0 * (1 - 1) + (-1) * (1 - (two (k := k) : Base k)) = 1
      rw [htwo]
      ring
    · use -1, 0
      change (-1) * (1 - (two (k := k) : Base k)) + 0 * (1 - 1) = 1
      rw [htwo]
      ring
    · use c (-1 / 3) * w, c (-1 / 3)
      change c (-1 / 3) * w * (1 - z) + c (-1 / 3) * (1 - w) = 1
      linear_combination hc3 - c (-1 / 3) * hzw
    · use -1, 0
      change (-1) * (1 - (two (k := k) : Base k)) + 0 * ((two (k := k) : Base k) - 1) = 1
      rw [htwo]
      ring
    · use c (-1 / 2) * w, c (-1 / 2)
      change c (-1 / 2) * w * (1 - z) + c (-1 / 2) * ((two (k := k) : Base k) - w) = 1
      rw [htwo]
      linear_combination hc2 - c (-1 / 2) * hzw
    · use c (-1 / 2) * w, c (-1 / 2) * 2
      change c (-1 / 2) * w * ((two (k := k) : Base k) - z) + c (-1 / 2) * 2 * (1 - w) = 1
      rw [htwo]
      linear_combination hc2 - c (-1 / 2) * hzw
  intro s t hst
  rcases lt_or_gt_of_ne hst with h | h
  · exact hh s t h
  · obtain ⟨a, b, hab⟩ := hh t s h
    refine ⟨-a, -b, ?_⟩
    simpa only [neg_mul, ← mul_neg, neg_sub] using hab

private def parameter (c : k) (hc : c ≠ 0) : (Base k) →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (S := (Base k)) (Polynomial.X : Polynomial k)
    (f := Polynomial.aeval c) (by simpa using isUnit_iff_ne_zero.mpr hc)

private lemma parameter_par (c : k) (hc : c ≠ 0) :
    parameter c hc (par (k := k) : Base k) = c := by
  rw [par, IsUnit.unit_spec, parameter, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X c

private def fiberCoord (p : (Base k) →ₐ[k] k) (s : Fin 4) (j : Fin 3) : kˣ :=
  Units.map p.toRingHom.toMonoidHom ((sections (k := k)) s j)

private def fibers : HilbertFamily 2 k (Base k) (Polynomial.C 4) where
  finiteType := inferInstance
  ideal := sectionIdeal (sections (k := k))
  homogeneous := sectionIdeal_homogeneous (sections (k := k))
  flat i := Module.Flat.of_linearEquiv (chartEquiv (sections (k := k)) (sections_zero (k := k)) (sections_sep (k := k)) i).toLinearEquiv
  fiber p := fourPoint (fiberCoord p)
    (by intro s; simp [fiberCoord, (sections_zero (k := k))])
    (SectionsSeparated.map (sections_sep (k := k)) p.toRingHom)
  fiber_eq p i := by
    change chartIdeal (N := 2) (sectionIdeal (fiberCoord p)) i =
      chartIdeal (N := 2) ((sectionIdeal (sections (k := k))).map (MvPolynomial.map p.toRingHom)) i
    rw [chart_map_sectionIdeal (sections (k := k)) (sections_zero (k := k)) (sections_sep (k := k)),
      chart_sectionIdeal (fiberCoord p) (fun s => by simp [fiberCoord, (sections_zero (k := k))])
        (SectionsSeparated.map (sections_sep (k := k)) p.toRingHom)]
    rfl

private lemma fiber_smooth (p : (Base k) →ₐ[k] k) : IsSmooth ((fibers (k := k)).fiber p) := by
  intro i
  haveI : Algebra.Smooth k (Fin 4 → k) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact Algebra.Smooth.of_equiv (chartEquiv (fiberCoord p)
    (fun s => by simp [fiberCoord, (sections_zero (k := k))])
    (SectionsSeparated.map (sections_sep (k := k)) p.toRingHom) i).symm

private lemma rationalPoints_irreducible (k B : Type w) [Field k] [IsAlgClosed k]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (p₀ : B →ₐ[k] k) : IsIrreducible (Set.univ : Set (B →ₐ[k] k)) := by
  let f : (B →ₐ[k] k) → PrimeSpectrum B :=
    fun p => PrimeSpectrum.comap p.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  have hR : IsIrreducible (Set.range f) := by
    have hclosed : closedPoints (PrimeSpectrum B) ⊆ Set.range f := by
      intro q hq
      letI : q.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (mem_closedPoints_iff.mp hq)
      letI := Ideal.Quotient.field q.asIdeal
      letI : Module.Finite k (B ⧸ q.asIdeal) :=
        finite_of_finite_type_of_isJacobsonRing k _
      let e : k ≃ₐ[k] (B ⧸ q.asIdeal) :=
        AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
      refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q.asIdeal), ?_⟩
      apply PrimeSpectrum.ext
      ext a
      change e.symm (Ideal.Quotient.mk q.asIdeal a) ∈ (⊥ : Ideal k) ↔ a ∈ q.asIdeal
      rw [Ideal.mem_bot, map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
    letI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
    have hr : closure (Set.range f) = Set.univ :=
      Set.eq_univ_of_univ_subset (by
        have hh : closure (closedPoints (PrimeSpectrum B)) ⊆ closure (Set.range f) :=
          closure_mono hclosed
        rwa [closure_closedPoints (X := PrimeSpectrum B)] at hh)
    rw [← isIrreducible_iff_closure, hr]
    exact ⟨Set.univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
  refine ⟨⟨p₀, Set.mem_univ _⟩, ?_⟩
  intro U V hU hV hUn hVn
  have hU' : @IsOpen _ (TopologicalSpace.induced f inferInstance) U := hU
  have hV' : @IsOpen _ (TopologicalSpace.induced f inferInstance) V := hV
  obtain ⟨U', hUo, hUeq⟩ := isOpen_induced_iff.mp hU'
  obtain ⟨V', hVo, hVeq⟩ := isOpen_induced_iff.mp hV'
  subst U
  subst V
  obtain ⟨p, -, hp⟩ := hUn
  obtain ⟨q, -, hq⟩ := hVn
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ :=
    hR.2 U' V' hUo hVo ⟨f p, ⟨p, rfl⟩, hp⟩ ⟨f q, ⟨q, rfl⟩, hq⟩
  exact ⟨r, Set.mem_univ r, hr⟩

private lemma fibers_same_component [IsAlgClosed k] (p q : (Base k) →ₐ[k] k) :
    ∃ H ∈ irreducibleComponents (HilbertPoint 2 k (Polynomial.C 4)),
      (fibers (k := k)).fiber p ∈ H ∧ (fibers (k := k)).fiber q ∈ H := by
  have hcont : Continuous (fibers (k := k)).fiber :=
    continuous_def.mpr fun _ hU => hU (Base k) (fibers (k := k))
  have hirr : IsIrreducible (Set.range (fibers (k := k)).fiber) := by
    rw [← Set.image_univ]
    exact (rationalPoints_irreducible k (Base k) p).image _ hcont.continuousOn
  obtain ⟨H, hH, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  exact ⟨H, hH, hsub ⟨p, rfl⟩, hsub ⟨q, rfl⟩⟩


private abbrev R (k : Type w) [Field k] := Coordinates 2 k

private def line (j : Fin 3) (a : k) : (R k) :=
  MvPolynomial.X j - MvPolynomial.C a * MvPolynomial.X 0

private def cut (j : Fin 3) (a : k) : (R k) →ₐ[k] (R k) :=
  MvPolynomial.aeval fun i => if i = j then MvPolynomial.C a * MvPolynomial.X 0
    else MvPolynomial.X i

private lemma line_hom (j : Fin 3) (a : k) : (line j a).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X k j).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)

private lemma cut_hom (j : Fin 3) (a : k) {p : (R k)} {d : ℕ} (hp : p.IsHomogeneous d) :
    (cut j a p).IsHomogeneous d := by
  have h (i : Fin 3) : (if i = j then MvPolynomial.C a * MvPolynomial.X 0
      else (MvPolynomial.X i : (R k))).IsHomogeneous 1 := by
    split_ifs
    · exact MvPolynomial.isHomogeneous_C_mul_X _ _
    · exact MvPolynomial.isHomogeneous_X _ _
  simpa only [cut, one_mul] using hp.aeval _ h

private lemma line_ne_zero {j : Fin 3} (hj : j ≠ 0) (a : k) : line j a ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = j then (1 : k) else 0)) h
  simpa [line, Ne.symm hj] using he

private lemma cut_line_same {j : Fin 3} (hj : j ≠ 0) (a b : k) :
    cut j a (line j b) = MvPolynomial.C (a - b) * MvPolynomial.X 0 := by
  simp [cut, line, Ne.symm hj, sub_mul]

private lemma cut_line_other {i j : Fin 3} (hi : i ≠ 0) (hij : j ≠ i) (a b : k) :
    cut i a (line j b) = line j b := by
  simp [cut, line, Ne.symm hi, hij]

private lemma cut_line_zero {j : Fin 3} (hj : j ≠ 0) (a : k) :
    cut j a (line j a) = 0 := by simp [cut_line_same hj]

private lemma cut_mk_eq (j : Fin 3) (a : k) :
    Ideal.Quotient.mkₐ k (Ideal.span {line j a}) =
      (Ideal.Quotient.mkₐ k (Ideal.span {line j a})).comp (cut j a) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i = j
  · subst i
    simp only [AlgHom.comp_apply, cut, MvPolynomial.aeval_X, if_true,
      Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  · simp [cut, h]

private lemma cut_dvd_sub (j : Fin 3) (a : k) (p : (R k)) :
    line j a ∣ p - cut j a p := by
  apply Ideal.mem_span_singleton.mp
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun (cut_mk_eq j a) p)

private lemma line_dvd_iff {j : Fin 3} (hj : j ≠ 0) (a : k) (p : (R k)) :
    line j a ∣ p ↔ cut j a p = 0 := by
  refine ⟨?_, fun h => by simpa [h] using cut_dvd_sub j a p⟩
  rintro ⟨b, rfl⟩
  simp [cut_line_zero hj]

private lemma line_prime {j : Fin 3} (hj : j ≠ 0) (a : k) : Prime (line j a) := by
  apply (Ideal.span_singleton_prime (line_ne_zero hj a)).mp
  have h : Ideal.span {line j a} = RingHom.ker (cut j a).toRingHom := by
    ext p
    exact Ideal.mem_span_singleton.trans (line_dvd_iff hj a p)
  rw [h]
  exact Ideal.isPrime_bot.comap _

private lemma line_not_dvd_same {j : Fin 3} (hj : j ≠ 0) {a b : k} (hab : a ≠ b) :
    ¬ line j a ∣ line j b := by
  rw [line_dvd_iff hj, cut_line_same hj]
  intro h
  have hc : MvPolynomial.C (a - b) = (0 : (R k)) :=
    (mul_eq_zero.mp h).resolve_right (MvPolynomial.X_ne_zero _)
  exact hab (sub_eq_zero.mp (MvPolynomial.C_injective (Fin 3) k (hc.trans MvPolynomial.C_0.symm)))

private lemma line_not_dvd_other {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : j ≠ i) (a b : k) : ¬ line i a ∣ line j b := by
  rw [line_dvd_iff hi, cut_line_other hi hij]
  exact line_ne_zero hj b

private lemma line_not_dvd_z {j : Fin 3} (hj : j ≠ 0) (a : k) :
    ¬ line j a ∣ (MvPolynomial.X 0 : (R k)) := by
  rw [line_dvd_iff hj]
  simp [cut, Ne.symm hj]

private lemma mul_dvd_of_prime {p q f : (R k)} (hq : Prime q) (hqp : ¬ q ∣ p)
    (hp : p ∣ f) (hf : q ∣ f) : p * q ∣ f := by
  obtain ⟨b, rfl⟩ := hp
  obtain ⟨c, rfl⟩ := (hq.dvd_mul.mp hf).resolve_left hqp
  exact ⟨c, by rw [mul_assoc]⟩

private lemma cut_point_dvd (v : Fin 3 → kˣ) (h0 : v 0 = 1) {p : (R k)}
    (hp : p ∈ pointIdeal v) : line 2 (v 2 : k) ∣ cut 1 (v 1 : k) p := by
  rw [pointIdeal_eq_span _ h0] at hp
  apply Ideal.mem_span_singleton.mp
  have hle : Ideal.span (Set.range fun j => line j (v j : k)) ≤
      (Ideal.span {line 2 (v 2 : k)}).comap (cut 1 (v 1 : k)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change cut 1 (v 1 : k) (line j (v j : k)) ∈ Ideal.span {line 2 (v 2 : k)}
    fin_cases j
    · simp [line, h0]
    · change cut 1 (v 1 : k) (line 1 (v 1 : k)) ∈ _
      rw [cut_line_zero (by decide : (1 : Fin 3) ≠ 0)]
      exact Ideal.zero_mem _
    · change cut 1 (v 1 : k) (line 2 (v 2 : k)) ∈ _
      rw [cut_line_other (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      exact Ideal.subset_span (Set.mem_singleton _)
  exact hle hp

private def good : (Base k) →ₐ[k] k := parameter 2 (by norm_num)
private def bad : (Base k) →ₐ[k] k := parameter 1 (by norm_num)

private lemma fiberCoord_zero (p : (Base k) →ₐ[k] k) (s : Fin 4) : fiberCoord p s 0 = 1 := by
  simp [fiberCoord, sections_zero]

private lemma parameter_two (a : k) (ha : a ≠ 0) : parameter a ha (two (k := k) : Base k) = 2 := by
  change parameter a ha (algebraMap k (Base k) (2 : k)) = 2
  exact (parameter a ha).commutes 2

private lemma parameter_last (a : k) (ha : a ≠ 0) :
    parameter a ha ((two ^ 2 / par : (Base k)ˣ) : (Base k)) = 4 / a := by
  let f := parameter a ha
  have h : f (par (k := k) : Base k) * f ((two ^ 2 / par : (Base k)ˣ) : (Base k)) = 4 := by
    rw [← map_mul, ← Units.val_mul]
    have hprod : par (k := k) * (two ^ 2 / par) = two ^ 2 := by
      simp [div_eq_mul_inv, mul_left_comm]
    rw [hprod]
    change f ((two (k := k) : Base k) ^ 2) = 4
    rw [map_pow, show f (two (k := k) : Base k) = 2 from parameter_two a ha]
    norm_num
  rw [show f (par (k := k) : Base k) = a from parameter_par a ha] at h
  exact (eq_div_iff ha).mpr (by simpa [mul_comm] using h)

private lemma good_coord1 (s : Fin 4) :
    (fiberCoord (good (k := k)) s 1 : k) = (![1, 1, 2, 2] : Fin 4 → k) s := by
  fin_cases s <;> simp [fiberCoord, sections, good, parameter_two, parameter_par]

private lemma good_coord2 (s : Fin 4) :
    (fiberCoord (good (k := k)) s 2 : k) = (![1, 2, 1, 2] : Fin 4 → k) s := by
  fin_cases s
  · change (good (k := k)) 1 = 1
    exact map_one (good (k := k))
  · exact parameter_two _ _
  · change (good (k := k)) 1 = 1
    exact map_one (good (k := k))
  · change parameter 2 _ ((two ^ 2 / par : (Base k)ˣ) : (Base k)) = 2
    rw [parameter_last]
    norm_num

private lemma bad_coord1 (s : Fin 4) :
    (fiberCoord (bad (k := k)) s 1 : k) = (![1, 1, 2, 1] : Fin 4 → k) s := by
  fin_cases s <;> simp [fiberCoord, sections, bad, parameter_two, parameter_par]

private lemma bad_coord2 (s : Fin 4) :
    (fiberCoord (bad (k := k)) s 2 : k) = (![1, 2, 1, 4] : Fin 4 → k) s := by
  fin_cases s
  · change (bad (k := k)) 1 = 1
    exact map_one (bad (k := k))
  · exact parameter_two _ _
  · change (bad (k := k)) 1 = 1
    exact map_one (bad (k := k))
  · change parameter 1 _ ((two ^ 2 / par : (Base k)ˣ) : (Base k)) = 4
    rw [parameter_last, div_one]

private abbrev xLine (a : k) := line 1 a
private abbrev yLine (a : k) := line 2 a
private def F : (R k) := xLine 1 * xLine 2
private def G : (R k) := yLine 1 * yLine 2
private def K : (R k) := xLine 1 * yLine 1

private lemma F_hom : (F (k := k)).IsHomogeneous 2 := (line_hom _ _).mul (line_hom _ _)
private lemma G_hom : (G (k := k)).IsHomogeneous 2 := (line_hom _ _).mul (line_hom _ _)
private lemma K_hom : (K (k := k)).IsHomogeneous 2 := (line_hom _ _).mul (line_hom _ _)

private lemma good_F : (F (k := k)) ∈ sectionIdeal (fiberCoord (good (k := k))) := by
  apply (affineEval_zero _ F_hom).mp
  funext s
  simp only [F, affineEval, AlgHom.pi_apply, map_mul, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, line, fiberCoord_zero, Units.val_one, mul_one, Pi.zero_apply,
    good_coord1]
  fin_cases s <;> simp

private lemma good_G : (G (k := k)) ∈ sectionIdeal (fiberCoord (good (k := k))) := by
  apply (affineEval_zero _ G_hom).mp
  funext s
  simp only [G, affineEval, AlgHom.pi_apply, map_mul, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, line, fiberCoord_zero, Units.val_one, mul_one, Pi.zero_apply,
    good_coord2]
  fin_cases s <;> simp

-- On the grid, restricting to either vertical line leaves a multiple of G.
-- Subtract one restriction and repeat the argument on the remaining factor.
private lemma good_ideal : sectionIdeal (fiberCoord (good (k := k))) = Ideal.ofList [(F (k := k)), (G (k := k))] := by
  apply le_antisymm
  · intro p hp
    have hcut (a b : k) (s : Fin 4)
        (hs1 : (fiberCoord (good (k := k)) s 1 : k) = a)
        (hs2 : (fiberCoord (good (k := k)) s 2 : k) = b) :
        yLine b ∣ cut 1 a p := by
      simpa only [hs1, hs2] using cut_point_dvd _ (fiberCoord_zero (good (k := k)) s)
        (Ideal.mem_iInf.mp hp s)
    have hG₁ : (G (k := k)) ∣ cut 1 1 p := by
      exact mul_dvd_of_prime (line_prime (by decide) _) (line_not_dvd_same (by decide) (by norm_num))
        (hcut 1 1 0 (by simp [good_coord1]) (by simp [good_coord2]))
        (hcut 1 2 1 (by simp [good_coord1]) (by simp [good_coord2]))
    have hG₂ : (G (k := k)) ∣ cut 1 2 p := by
      exact mul_dvd_of_prime (line_prime (by decide) _) (line_not_dvd_same (by decide) (by norm_num))
        (hcut 2 1 2 (by simp [good_coord1]) (by simp [good_coord2]))
        (hcut 2 2 3 (by simp [good_coord1]) (by simp [good_coord2]))
    obtain ⟨c, hc⟩ := cut_dvd_sub 1 1 p
    obtain ⟨b, hb⟩ := hG₁
    have hp' : p = xLine 1 * c + (G (k := k)) * b := by
      linear_combination hc + hb
    have hGz : (G (k := k)) ∣ MvPolynomial.X 0 * cut 1 2 c := by
      rw [hp', map_add, map_mul, map_mul, cut_line_same (by decide)] at hG₂
      have hfix : cut 1 2 (G (k := k)) = (G (k := k)) := by simp [G, cut_line_other (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 1)]
      rw [hfix] at hG₂
      have h := dvd_sub hG₂ (dvd_mul_right (G (k := k)) (cut 1 2 b))
      have ht : (2 - 1 : k) = 1 := by norm_num
      simpa only [add_sub_cancel_right, ht, MvPolynomial.C_1, one_mul] using h
    have hGc : (G (k := k)) ∣ cut 1 2 c := by
      unfold G at hGz ⊢
      apply mul_dvd_of_prime (line_prime (by decide) _) (line_not_dvd_same (by decide) (by norm_num))
      · exact ((line_prime (by decide) 1).dvd_mul.mp
          ((dvd_mul_right _ _).trans hGz)).resolve_left (line_not_dvd_z (by decide) _)
      · exact ((line_prime (by decide) 2).dvd_mul.mp
          ((dvd_mul_left _ _).trans hGz)).resolve_left (line_not_dvd_z (by decide) _)
    obtain ⟨d, hd⟩ := cut_dvd_sub 1 2 c
    obtain ⟨e, he⟩ := hGc
    have hc' : c = xLine 2 * d + (G (k := k)) * e := by linear_combination hd + he
    have hF : (F (k := k)) ∈ Ideal.ofList [(F (k := k)), (G (k := k))] := Ideal.subset_span (by simp)
    have hG : (G (k := k)) ∈ Ideal.ofList [(F (k := k)), (G (k := k))] := Ideal.subset_span (by simp)
    have hfin : p = d * (F (k := k)) + (xLine 1 * e + b) * (G (k := k)) := by rw [hp', hc', F]; ring
    rw [hfin]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hF) (Ideal.mul_mem_left _ _ hG)
  · apply Ideal.span_le.mpr
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact good_F
    · obtain rfl := List.mem_singleton.mp hq
      exact good_G

private lemma good_CI : IsCompleteIntersection ((fibers (k := k)).fiber (good (k := k))) := by
  refine ⟨[(F (k := k)), (G (k := k))], ?_, ?_, good_ideal⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨2, by decide, F_hom⟩
    · obtain rfl := List.mem_singleton.mp hf
      exact ⟨2, by decide, G_hom⟩
  · refine ⟨?_, ?_⟩
    · apply (RingTheory.Sequence.isWeaklyRegular_iff_Fin (R k) _).mpr
      intro i
      fin_cases i
      · have h0 : (Ideal.ofList ([] : List (R k)) • (⊤ : Submodule (R k) (R k)) : Submodule (R k) (R k)) = ⊥ := by
          change (Ideal.ofList ([] : List (R k)) * (⊤ : Ideal (R k)) : Ideal (R k)) = ⊥
          simp
        have hh : IsSMulRegular ((R k) ⧸ (Ideal.ofList ([] : List (R k)) • ⊤ : Submodule (R k) (R k))) (F (k := k)) := by
          rw [h0, isSMulRegular_on_quot_iff_lsmul_comap_le]
          intro p hp
          change (F (k := k)) * p = 0 at hp
          exact (mul_eq_zero.mp hp).resolve_left
            (mul_ne_zero (line_ne_zero (by decide) _) (line_ne_zero (by decide) _))
        exact hh
      · suffices hh : IsSMulRegular ((R k) ⧸ (Ideal.ofList [(F (k := k))] • ⊤ : Submodule (R k) (R k))) (G (k := k)) from hh
        have h1 : (Ideal.ofList [(F (k := k))] • (⊤ : Submodule (R k) (R k)) : Submodule (R k) (R k)) =
            (Ideal.span {(F (k := k))} : Ideal (R k)) := by
          change (Ideal.ofList [(F (k := k))] * (⊤ : Ideal (R k)) : Ideal (R k)) = Ideal.span {(F (k := k))}
          rw [Ideal.mul_top, Ideal.ofList_singleton]
        rw [h1, isSMulRegular_on_quot_iff_lsmul_comap_le]
        intro p hp
        change (G (k := k)) * p ∈ Ideal.span {(F (k := k))} at hp
        apply Ideal.mem_span_singleton.mpr
        have h := Ideal.mem_span_singleton.mp hp
        unfold F at h ⊢
        apply mul_dvd_of_prime (line_prime (by decide) _) (line_not_dvd_same (by decide) (by norm_num))
        · apply ((line_prime (by decide) 1).dvd_mul.mp ((dvd_mul_right _ _).trans h)).resolve_left
          exact fun h => ((line_prime (by decide) 1).dvd_mul.mp h).elim
            (line_not_dvd_other (by decide) (by decide) (by decide) _ _)
            (line_not_dvd_other (by decide) (by decide) (by decide) _ _)
        · apply ((line_prime (by decide) 2).dvd_mul.mp ((dvd_mul_left _ _).trans h)).resolve_left
          exact fun h => ((line_prime (by decide) 2).dvd_mul.mp h).elim
            (line_not_dvd_other (by decide) (by decide) (by decide) _ _)
            (line_not_dvd_other (by decide) (by decide) (by decide) _ _)
    · change (⊤ : Ideal (R k)) ≠ Ideal.ofList [(F (k := k)), (G (k := k))] * ⊤
      rw [Ideal.mul_top, ← good_ideal]
      intro h
      have h1 : (1 : (R k)) ∈ sectionIdeal (fiberCoord (good (k := k))) := h ▸ Submodule.mem_top
      have hh : coneEval (fiberCoord (good (k := k)) 0) (1 : (R k)) = 0 := Ideal.mem_iInf.mp h1 0
      simpa using hh

private lemma component_mul_hom {b : (R k)} {d : ℕ} (hb : b.IsHomogeneous d)
    (a : (R k)) (n : ℕ) :
    MvPolynomial.homogeneousComponent n (a * b) =
      if d ≤ n then MvPolynomial.homogeneousComponent (n - d) a * b else 0 := by
  classical
  calc
    _ = ∑ i ∈ Finset.range (a.totalDegree + 1),
          MvPolynomial.homogeneousComponent n (MvPolynomial.homogeneousComponent i a * b) := by
      rw [← map_sum, ← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
    _ = _ := by
      simp only [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous _ _).mul hb)]
      by_cases hd : d ≤ n
      · have he (i : ℕ) : n = i + d ↔ i = n - d := by omega
        simp only [he, if_pos hd]
        rw [Finset.sum_ite_eq']
        by_cases hi : n - d ∈ Finset.range (a.totalDegree + 1)
        · simp [hi]
        · have hlt : a.totalDegree < n - d := by simp only [Finset.mem_range, not_lt] at hi; omega
          simp [hi, MvPolynomial.homogeneousComponent_eq_zero _ _ hlt]
      · have he (i : ℕ) : n ≠ i + d := by omega
        simp [hd, he]

-- Restriction to X 1 = X 0 gives three distinct linear factors. In degree at
-- most two the restriction vanishes, so the original polynomial has that line as a factor.
private lemma bad_low_dvd {p : (R k)} {d : ℕ} (hp : p.IsHomogeneous d)
    (hmem : p ∈ sectionIdeal (fiberCoord (bad (k := k)))) (hd : d ≤ 2) : xLine 1 ∣ p := by
  have hcut (b : k) (s : Fin 4)
      (hs1 : (fiberCoord (bad (k := k)) s 1 : k) = 1)
      (hs2 : (fiberCoord (bad (k := k)) s 2 : k) = b) :
      yLine b ∣ cut 1 1 p := by
    simpa only [hs1, hs2] using cut_point_dvd _ (fiberCoord_zero (bad (k := k)) s)
      (Ideal.mem_iInf.mp hmem s)
  have h1 := hcut 1 0 (by simp [bad_coord1]) (by simp [bad_coord2])
  have h2 := hcut 2 1 (by simp [bad_coord1]) (by simp [bad_coord2])
  have h4 := hcut 4 3 (by simp [bad_coord1]) (by simp [bad_coord2])
  have h12 := mul_dvd_of_prime (line_prime (by decide) _)
    (line_not_dvd_same (by decide) (by norm_num)) h1 h2
  have hnd : ¬ yLine (4 : k) ∣ yLine 1 * yLine 2 := fun h =>
    ((line_prime (j := 2) (by decide) (4 : k)).dvd_mul.mp h).elim
      (line_not_dvd_same (by decide) (by norm_num))
      (line_not_dvd_same (by decide) (by norm_num))
  obtain ⟨q, hq⟩ := mul_dvd_of_prime (line_prime (by decide) _) hnd h12 h4
  apply (line_dvd_iff (by decide) 1 p).mpr
  by_contra hn
  have hq0 : q ≠ 0 := fun ez => hn (by simp [hq, ez])
  have hpoly : (yLine (1 : k) * yLine 2 * yLine 4).IsHomogeneous 3 :=
    ((line_hom _ _).mul (line_hom _ _)).mul (line_hom _ _)
  have hnpoly : yLine (1 : k) * yLine 2 * yLine 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (line_ne_zero (by decide) _) (line_ne_zero (by decide) _))
      (line_ne_zero (by decide) _)
  have he := (cut_hom 1 1 hp).totalDegree hn
  rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hnpoly hq0, hpoly.totalDegree hnpoly] at he
  omega

private lemma bad_linear_zero {p : (R k)} (hp : p.IsHomogeneous 1)
    (hmem : p ∈ sectionIdeal (fiberCoord (bad (k := k)))) : p = 0 := by
  obtain ⟨q, hq⟩ := bad_low_dvd hp hmem (by decide)
  have he := congrArg (MvPolynomial.homogeneousComponent 1) hq
  rw [MvPolynomial.homogeneousComponent_eq_self hp, mul_comm, component_mul_hom (line_hom 1 1)] at he
  simp only [le_refl, if_true, Nat.sub_self, MvPolynomial.homogeneousComponent_zero] at he
  have hz := congrFun ((affineEval_zero _ hp).mpr hmem) (2 : Fin 4)
  rw [he] at hz
  have hc : (fiberCoord (bad (k := k)) 2 1 : k) = 2 := bad_coord1 2
  norm_num [affineEval, line, hc, fiberCoord_zero] at hz
  simp [he, hz]

private lemma bad_F : (F (k := k)) ∈ sectionIdeal (fiberCoord (bad (k := k))) := by
  apply (affineEval_zero _ F_hom).mp
  funext s
  simp only [F, affineEval, AlgHom.pi_apply, map_mul, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, line, fiberCoord_zero, Units.val_one, mul_one, Pi.zero_apply,
    bad_coord1]
  fin_cases s <;> simp

private lemma bad_K : (K (k := k)) ∈ sectionIdeal (fiberCoord (bad (k := k))) := by
  apply (affineEval_zero _ K_hom).mp
  funext s
  simp only [K, affineEval, AlgHom.pi_apply, map_mul, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, line, fiberCoord_zero, Units.val_one, mul_one, Pi.zero_apply,
    bad_coord1, bad_coord2]
  fin_cases s <;> simp

private lemma F_not_dvd_K : ¬ (F (k := k)) ∣ (K (k := k)) := by
  rintro ⟨q, hq⟩
  have he : yLine 1 = xLine 2 * q := mul_left_cancel₀ (line_ne_zero (by decide : (1 : Fin 3) ≠ 0) 1)
    (by simpa only [K, F, mul_assoc] using hq)
  exact line_not_dvd_other (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 1) 2 1 ⟨q, he⟩

-- Two quadratic equations with a common linear factor give a linear annihilator
-- for the later equation modulo the earlier ones. With at most one quadratic
-- equation, the degree-two part cannot contain both F and K.
private lemma bad_nonCI : ¬ IsCompleteIntersection ((fibers (k := k)).fiber (bad (k := k))) := by
  rintro ⟨rs, hhom, hreg, hideal⟩
  change sectionIdeal (fiberCoord (bad (k := k))) = Ideal.ofList rs at hideal
  have hr (i : Fin rs.length) : rs[i] ∈ sectionIdeal (fiberCoord (bad (k := k))) := by
    rw [hideal]
    exact Ideal.subset_span (List.getElem_mem i.isLt)
  have huniq (i j : Fin rs.length) (hij : i < j)
      (hi : rs[i].IsHomogeneous 2) (hj : rs[j].IsHomogeneous 2) : rs[i] = 0 := by
    obtain ⟨a, ha⟩ := bad_low_dvd hi (hr i) (by decide)
    obtain ⟨b, hb⟩ := bad_low_dvd hj (hr j) (by decide)
    let a' := MvPolynomial.homogeneousComponent 1 a
    let b' := MvPolynomial.homogeneousComponent 1 b
    have ha' : rs[i] = a' * xLine 1 := by
      have h := congrArg (MvPolynomial.homogeneousComponent 2) ha
      rw [MvPolynomial.homogeneousComponent_eq_self hi, mul_comm, component_mul_hom (line_hom 1 1)] at h
      exact h
    have hb' : rs[j] = b' * xLine 1 := by
      have h := congrArg (MvPolynomial.homogeneousComponent 2) hb
      rw [MvPolynomial.homogeneousComponent_eq_self hj, mul_comm, component_mul_hom (line_hom 1 1)] at h
      exact h
    let J : Ideal (R k) := Ideal.ofList (rs.take j)
    have hprefix : rs[i] ∈ J := by
      apply Ideal.subset_span
      have hi' : (i : ℕ) < (rs.take j).length := by
        rw [List.length_take]
        omega
      have hh := List.getElem_mem (l := rs.take j) hi'
      simpa using hh
    have hreg' := (RingTheory.Sequence.isWeaklyRegular_iff_Fin (R k) rs).mp hreg.toIsWeaklyRegular j
    have heq : (J • (⊤ : Submodule (R k) (R k)) : Submodule (R k) (R k)) = J := by
      change (J * (⊤ : Ideal (R k)) : Ideal (R k)) = J
      exact Ideal.mul_top (I := J)
    rw [show (Ideal.ofList (rs.take j) • (⊤ : Submodule (R k) (R k)) : Submodule (R k) (R k)) = J from heq,
      isSMulRegular_on_quot_iff_lsmul_comap_le] at hreg'
    have hprod : rs[j] * a' ∈ J := by
      have he : rs[j] * a' = b' * rs[i] := by rw [ha', hb']; ring
      rw [he]
      exact Ideal.mul_mem_left _ _ hprefix
    have hamem : a' ∈ J := hreg' hprod
    have hsub : J ≤ Ideal.ofList rs := Ideal.span_mono (fun _ h => List.mem_of_mem_take h)
    have hzero := bad_linear_zero (MvPolynomial.homogeneousComponent_isHomogeneous 1 a)
      (hideal ▸ hsub hamem)
    simp [ha', show a' = 0 from hzero]
  have hex : ∃ e : (R k), e.IsHomogeneous 2 ∧
      ∀ r ∈ rs, r.IsHomogeneous 2 → r = 0 ∨ r = e := by
    by_cases h : ∃ i : Fin rs.length, rs[i] ≠ 0 ∧ rs[i].IsHomogeneous 2
    · obtain ⟨i, hi, hi'⟩ := h
      refine ⟨rs[i], hi', ?_⟩
      intro r hr' hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
      let j' : Fin rs.length := ⟨j, hj⟩
      rcases lt_trichotomy j' i with hlt | heq | hgt
      · exact Or.inl (huniq j' i hlt hd hi')
      · exact Or.inr (by simpa using congrArg (fun l : Fin rs.length => rs[l]) heq)
      · exact (hi (huniq i j' hgt hi' hd)).elim
    · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ 2, ?_⟩
      intro r hr' hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
      exact Or.inl (not_ne_iff.mp fun hn => h ⟨⟨j, hj⟩, hn, hd⟩)
  obtain ⟨e, he, hre⟩ := hex
  have hcomp {p : (R k)} (hp : p ∈ Ideal.ofList rs) :
      ∀ a : (R k), MvPolynomial.homogeneousComponent 2 (a * p) ∈ Ideal.span {e} := by
    induction hp using Submodule.span_induction with
    | mem r hr' =>
      intro a
      obtain ⟨d, hd, hrd⟩ := hhom r hr'
      by_cases h2 : d ≤ 2
      · interval_cases d
        · have hz := bad_linear_zero hrd (by rw [hideal]; exact Ideal.subset_span hr')
          simp [hz]
        · rcases hre r hr' hrd with hz | rfl
          · simp [hz]
          · rw [component_mul_hom he, if_pos le_rfl]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [component_mul_hom hrd, if_neg h2]
        exact Ideal.zero_mem _
    | zero => simp
    | add p q _ _ hp hq =>
      intro a
      simp only [mul_add, map_add]
      exact Ideal.add_mem _ (hp a) (hq a)
    | smul a p _ hp =>
      intro b
      simpa only [smul_eq_mul, mul_assoc] using hp (b * a)
  have hF : e ∣ (F (k := k)) := by
    apply Ideal.mem_span_singleton.mp
    have h := hcomp (hideal ▸ bad_F) 1
    rw [one_mul, MvPolynomial.homogeneousComponent_eq_self F_hom] at h
    exact h
  have hK : e ∣ (K (k := k)) := by
    apply Ideal.mem_span_singleton.mp
    have h := hcomp (hideal ▸ bad_K) 1
    rw [one_mul, MvPolynomial.homogeneousComponent_eq_self K_hom] at h
    exact h
  obtain ⟨c, hc⟩ := hF
  have hc' := congrArg (MvPolynomial.homogeneousComponent 2) hc
  rw [MvPolynomial.homogeneousComponent_eq_self F_hom, mul_comm, component_mul_hom he] at hc'
  simp only [le_refl, if_true, Nat.sub_self, MvPolynomial.homogeneousComponent_zero] at hc'
  let a := MvPolynomial.coeff 0 c
  have hFne : (F (k := k)) ≠ 0 := mul_ne_zero (line_ne_zero (by decide) _) (line_ne_zero (by decide) _)
  have ha : a ≠ 0 := fun h => hFne (by simp [hc', show MvPolynomial.coeff 0 c = 0 from h])
  apply F_not_dvd_K (dvd_trans ?_ hK)
  use MvPolynomial.C a⁻¹
  rw [hc']
  change e = (MvPolynomial.C a * e) * MvPolynomial.C a⁻¹
  calc
    e = MvPolynomial.C (a * a⁻¹) * e := by simp [ha]
    _ = _ := by rw [map_mul]; ac_rfl


private instance : CharZero (ULift.{w} ℚ) where
  cast_injective a b h := Nat.cast_injective (R := ℚ) (congrArg ULift.down h)

private lemma contradiction (L : Type w) [Field L] [CharZero L] [IsAlgClosed L]
    (h : ∀ X : HilbertPoint 2 L (Polynomial.C 4), IsSmooth X → IsCompleteIntersection X →
      ∀ H ∈ irreducibleComponents (HilbertPoint 2 L (Polynomial.C 4)),
        X ∈ H → ∀ Y ∈ H, IsCompleteIntersection Y) : False := by
  obtain ⟨H, hH, hg, hb⟩ := fibers_same_component (good (k := L)) (bad (k := L))
  exact bad_nonCI (h _ (fiber_smooth good) good_CI H hH hg _ hb)

end
end FourPoint

open FourPoint in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272700.main) := by
  intro h
  exact contradiction (AlgebraicClosure (ULift ℚ)) (@h 2 _ _ _ (Polynomial.C 4))
