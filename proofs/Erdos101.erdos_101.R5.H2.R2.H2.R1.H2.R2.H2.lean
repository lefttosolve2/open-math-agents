import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Qualitative plane Bézout by elimination in both coordinates. -/

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

-- The coordinate equivalence and resultant calculation adapt the open-arc
-- argument of @eskrishnaram-ai to an arbitrary common zero set.
private lemma algEquiv_irreducible_iff {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (e : A ≃ₐ[ℝ] B) (x : A) :
    Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit (hu.map e.toRingHom), fun a b hab => ?_⟩
    have hab' : e x = e a * e b := by rw [← map_mul, hab]
    rcases h.isUnit_or_isUnit hab' with ha | hb
    · left
      simpa using ha.map e.symm.toRingHom
    · right
      simpa using hb.map e.symm.toRingHom
  · intro h
    refine ⟨fun hu => h.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun a b hab => ?_⟩
    have hab' : x = e.symm a * e.symm b := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hab]
    rcases h.isUnit_or_isUnit hab' with ha | hb
    · left
      simpa using ha.map e.toRingHom
    · right
      simpa using hb.map e.toRingHom

private lemma firstCoordinateRoots (F P : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hn : ¬ F ∣ P) :
    ∃ T : Finset ℝ, ∀ x y : ℝ, eval (fun i => !₂[x,y] i) F = 0 →
      eval (fun i => !₂[x,y] i) P = 0 → x ∈ T := by
  let E : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
    (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans
      ((MvPolynomial.finSuccEquiv ℝ 1).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1))))
  have hevalE (Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
      ((E Q).map (Polynomial.evalRingHom x)).eval y = eval (fun i => !₂[x, y] i) Q := by
    let lhs : MvPolynomial (Fin 2) ℝ →+* ℝ :=
      (Polynomial.evalRingHom y).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom x)).comp E.toRingHom)
    let rhs : MvPolynomial (Fin 2) ℝ →+* ℝ := eval (fun i => !₂[x, y] i)
    change lhs Q = rhs Q
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      have hCr : E (C r) = Polynomial.C (Polynomial.C r) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      change Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom x) (E (C r))) =
        eval (fun i => !₂[x, y] i) (C r)
      rw [hCr]
      simp
    · intro i
      fin_cases i <;> dsimp
      · have hX0 : E (X 0) = Polynomial.C Polynomial.X := by
          dsimp [E]
          have hsw : renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) (X 0) = X 1 := by
            simp [renameEquiv_apply, rename_X]
          rw [hsw, show (1 : Fin 2) = Fin.succ 0 by rfl, finSuccEquiv_X_succ]
          change Polynomial.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom
            (Polynomial.C (X 0)) = Polynomial.C Polynomial.X
          rw [Polynomial.map_C]
          congr 1
          change (uniqueAlgEquiv ℝ (Fin 1)) (monomial (Finsupp.single 0 1) 1) = Polynomial.X
          rw [MvPolynomial.uniqueAlgEquiv_monomial]
          ext k
          simp [Polynomial.coeff_monomial, Polynomial.coeff_X, eq_comm]
        change Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom x) (E (X 0))) =
          eval (fun i => !₂[x, y] i) (X 0)
        rw [hX0]
        simp
      · have hX1 : E (X 1) = Polynomial.X := by
          dsimp [E]
          have hsw : renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) (X 1) = X 0 := by
            simp [renameEquiv_apply, rename_X]
          rw [hsw, finSuccEquiv_X_zero]
          simp
        change Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom x) (E (X 1))) =
          eval (fun i => !₂[x, y] i) (X 1)
        rw [hX1]
        simp
  let F₁ : Polynomial (Polynomial ℝ) := E F
  let P₁ : Polynomial (Polynomial ℝ) := E P
  have hF₁_irr : Irreducible F₁ := (algEquiv_irreducible_iff E F).mpr hF
  by_cases hzero : F₁.natDegree = 0
  · let r := F₁.coeff 0
    have hFr : F₁ = Polynomial.C r := Polynomial.eq_C_of_natDegree_eq_zero hzero
    have hr : r ≠ 0 := by
      intro h
      exact hF₁_irr.ne_zero (by rw [hFr, h, Polynomial.C_0])
    refine ⟨r.roots.toFinset, fun x y hf _ => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr]
    rw [← hevalE F x y] at hf
    change (F₁.map (Polynomial.evalRingHom x)).eval y = 0 at hf
    simpa [hFr] using hf
  have hF₁_deg := Nat.pos_of_ne_zero hzero
  have hprim : F₁.IsPrimitive := hF₁_irr.isPrimitive hF₁_deg.ne'
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) :=
    algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hFK : Irreducible (F₁.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hF₁_irr
  have hndvd : ¬ (F₁.map ι ∣ P₁.map ι) := by
    intro hdvd
    have hdvd1 : F₁ ∣ P₁ := hprim.dvd_of_fraction_map_dvd_fraction_map hdvd
    have hFP : F ∣ P := by
      obtain ⟨Q₁, hQ₁⟩ := hdvd1
      refine ⟨E.symm Q₁, ?_⟩
      apply E.injective
      rw [map_mul, E.apply_symm_apply, ← hQ₁]
    exact hn hFP
  have hcop : IsCoprime (F₁.map ι) (P₁.map ι) :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hFK).coprime_iff_not_dvd.mpr hndvd
  let R : Polynomial ℝ := F₁.resultant P₁
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hinj := FaithfulSMul.algebraMap_injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
    have hres : (F₁.map ι).resultant (P₁.map ι) = 0 := by
      have hm : (F₁.map ι).natDegree = F₁.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj F₁
      have hn : (P₁.map ι).natDegree = P₁.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj P₁
      change (F₁.map ι).resultant (P₁.map ι) (F₁.map ι).natDegree (P₁.map ι).natDegree = 0
      rw [hm, hn, Polynomial.resultant_map_map]
      change ι R = 0
      rw [hR0, map_zero]
    exact (Polynomial.resultant_ne_zero _ _ hcop) hres
  obtain ⟨u, v, _, _, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant F₁ P₁ le_rfl le_rfl (Or.inl hF₁_deg.ne')
  refine ⟨R.roots.toFinset, fun x y hf hp => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
  let φx := Polynomial.evalRingHom x
  have hmul := congrArg (fun W => (W.map φx).eval y) huv
  have hF0 : (F₁.map φx).eval y = 0 := (hevalE F x y).trans hf
  have hP0 : (P₁.map φx).eval y = 0 := (hevalE P x y).trans hp
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
    Polynomial.eval_mul, hF0, hP0, zero_mul, add_zero, Polynomial.map_C,
    Polynomial.eval_C] at hmul
  exact hmul.symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro F P hF hinf
  by_contra hn
  obtain ⟨T, ht⟩ := firstCoordinateRoots F P hF hn
  let e := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  have hn' : ¬ e F ∣ e P := fun h => hn (by simpa using map_dvd e.symm.toRingHom h)
  obtain ⟨U, hu⟩ := firstCoordinateRoots (e F) (e P)
    ((algEquiv_irreducible_iff e F).mpr hF) hn'
  apply hinf
  refine ((T.finite_toSet.prod U.finite_toSet).image
    (fun p : ℝ × ℝ => (!₂[p.1,p.2] : ℝ²))).subset ?_
  intro p hp
  change eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0 at hp
  have heq : (!₂[p 0,p 1] : ℝ²) = p := by ext i; fin_cases i <;> rfl
  have hs : (fun i => (!₂[p 1,p 0] : ℝ²) i) ∘ Equiv.swap (0 : Fin 2) 1 = fun i => p i := by
    funext i
    fin_cases i <;> simp
  refine ⟨(p 0,p 1), ⟨ht (p 0) (p 1) (by rw [heq]; exact hp.1) (by rw [heq]; exact hp.2),
    hu (p 1) (p 0) ?_ ?_⟩, heq⟩
  · simpa [e, renameEquiv_apply, eval_rename, hs] using hp.1
  · simpa [e, renameEquiv_apply, eval_rename, hs] using hp.2
