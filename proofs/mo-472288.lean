import OMAStatements.S_mo_472288

/-!
# Proof of Galois Ascent: Varieties, Morphisms, and Cauchy–Riemann Equivalence (MathOverflow 472288)

Complete proof of all four pillars of `OMA.S_mo_472288.main`:
1. Shapiro / Galois descent bijection for `GalProd` on any semilinear $G$-algebra.
2. Exact diagonal / $\mathrm{pr}_1$-factorization criterion for $G$-equivariant morphisms
   between conjugate-product functors (plus uniqueness when $Y_1$ is pointwise nonempty).
3. Four-way equivalence in characteristic $0$ between polynomial Galois ascent,
   coordinate-free $L$-linearity of differentials, basis matrix Cauchy–Riemann equations,
   and Galois-coordinate partial derivative vanishing.
4. Concrete characteristic-$2$ counterexample over $\mathbb{F}_4 / \mathbb{F}_2$ showing
   that the purely differential Cauchy–Riemann converse fails in positive characteristic.
-/

namespace OMA.P_mo_472288

open OMA.S_mo_472288

/-! ### Helper Lemmas for `LAlg` and `LFunctor` -/

private theorem lalgHom_ext {L : Type} [CommRing L] {T₁ T₂ : LAlg L}
    {f g : LAlgHom T₁ T₂} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private def lalgHomId {L : Type} [CommRing L] (T : LAlg L) : LAlgHom T T :=
  ⟨id, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

private def lalgHomComp {L : Type} [CommRing L] {T₁ T₂ T₃ : LAlg L}
    (f : LAlgHom T₁ T₂) (g : LAlgHom T₂ T₃) : LAlgHom T₁ T₃ :=
  ⟨g.toFun ∘ f.toFun,
    (congrArg g.toFun f.map_one).trans g.map_one,
    fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul (f.toFun a) (f.toFun b)),
    (congrArg g.toFun f.map_zero).trans g.map_zero,
    fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add (f.toFun a) (f.toFun b)),
    fun l => (congrArg g.toFun (f.commutes l)).trans (g.commutes l)⟩

private theorem twistLAlg_one_eq {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (T : LAlg L) :
    twistLAlg gal 1 T = T := by
  cases T with
  | mk carrier ring struct =>
    change LAlg.mk carrier ring (struct.comp (gal.act 1).toRingHom) = LAlg.mk carrier ring struct
    congr 1
    ext l
    exact congrArg struct (gal.act_one l)

private theorem lfunctor_map_id_heq {L : Type} [CommRing L] (Y : LFunctor L)
    {T₁ T₂ : LAlg L} (hT : T₁ = T₂) (f : LAlgHom T₁ T₂)
    (hf : ∀ x, HEq (f.toFun x) x) (x : Y.obj T₁) :
    HEq (Y.map f x) x := by
  subst hT
  have hf' : f = lalgHomId T₁ := lalgHom_ext fun a => eq_of_heq (hf a)
  rw [hf']
  exact heq_of_eq (Y.map_id T₁ x)

private theorem lfunctor_map_eq_of_heq {L : Type} [CommRing L] (Y : LFunctor L)
    {T₁ T₂ T₃ : LAlg L} (hT : T₁ = T₂) (f : LAlgHom T₁ T₃) (g : LAlgHom T₂ T₃)
    (hfg : ∀ a₁ a₂, HEq a₁ a₂ → f.toFun a₁ = g.toFun a₂)
    {x₁ : Y.obj T₁} {x₂ : Y.obj T₂} (hx : HEq x₁ x₂) :
    Y.map f x₁ = Y.map g x₂ := by
  subst hT
  cases eq_of_heq hx
  have hfg' : f = g := lalgHom_ext fun a => hfg a a HEq.rfl
  rw [hfg']

private theorem fun_apply_heq {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α}
    (h : a₁ = a₂) : HEq (f a₁) (f a₂) := by
  subst h
  rfl

/-! ### Pillar 1: Galois Ascent for Varieties (Shapiro / Galois Descent Bijection) -/

private def semilinearTwistHom {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (R : SemilinearGAlg gal) (τ σ : G) :
    LAlgHom (twistLAlg gal σ R.alg) (twistLAlg gal σ (twistLAlg gal τ R.alg)) where
  toFun := (R.gmap τ).toFun
  map_one := (R.gmap τ).map_one
  map_mul := (R.gmap τ).map_mul
  map_zero := (R.gmap τ).map_zero
  map_add := (R.gmap τ).map_add
  commutes l := (R.gmap τ).commutes (gal.act σ l)

private theorem pillar1 (K L G : Type) [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal) :
    Nonempty ({ x : GalProd gal Y R.alg // ∀ τ : G, galProdDiagAct gal Y R τ x = x } ≃
      Y.obj R.alg) := by
  refine ⟨{
    toFun := fun x => Y.map (twistOneHom gal R.alg) (x.1 1)
    invFun := fun y =>
      ⟨fun σ => Y.map (R.gmap σ) y, fun τ => by
        funext σ
        change Y.map (twistInvMulHom gal τ σ R.alg)
          (Y.map (semilinearTwistHom gal R τ (τ⁻¹ * σ))
            (Y.map (R.gmap (τ⁻¹ * σ)) y)) =
          Y.map (R.gmap σ) y
        rw [← Y.map_comp, ← Y.map_comp]
        congr 1
        apply lalgHom_ext
        intro a
        change (R.gmap τ).toFun ((R.gmap (τ⁻¹ * σ)).toFun a) = (R.gmap σ).toFun a
        rw [← R.gmap_mul τ (τ⁻¹ * σ) a, mul_inv_cancel_left]⟩
    left_inv := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      funext σ
      have hσ := congrFun (hx σ) σ
      change Y.map (R.gmap σ) (Y.map (twistOneHom gal R.alg) (x 1)) = x σ
      rw [← hσ]
      change Y.map (R.gmap σ) (Y.map (twistOneHom gal R.alg) (x 1)) =
        Y.map (twistInvMulHom gal σ σ R.alg)
          (Y.map (semilinearTwistHom gal R σ (σ⁻¹ * σ)) (x (σ⁻¹ * σ)))
      rw [← Y.map_comp, ← Y.map_comp]
      have h1 : σ⁻¹ * σ = 1 := inv_mul_cancel σ
      have hT : twistLAlg gal (σ⁻¹ * σ) R.alg = twistLAlg gal 1 R.alg :=
        congrArg (fun g => twistLAlg gal g R.alg) h1
      symm
      apply lfunctor_map_eq_of_heq Y hT _ _
      · intro a₁ a₂ ha
        cases eq_of_heq ha
        rfl
      · exact fun_apply_heq x h1
    right_inv := fun y => by
      change Y.map (twistOneHom gal R.alg) (Y.map (R.gmap 1) y) = y
      rw [← Y.map_comp]
      have hid : lalgHomComp (R.gmap 1) (twistOneHom gal R.alg) = lalgHomId R.alg := by
        apply lalgHom_ext
        intro a
        exact R.gmap_one a
      change Y.map (lalgHomComp (R.gmap 1) (twistOneHom gal R.alg)) y = y
      rw [hid]
      exact Y.map_id R.alg y
  }⟩

/-! ### Pillar 2: Galois Ascent for Morphisms -/

private def twistMulSymmHom {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (τ ρ : G) (T : LAlg L) :
    LAlgHom (twistLAlg gal (τ * ρ) T) (twistLAlg gal ρ (twistLAlg gal τ T)) where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  commutes l := congrArg T.struct (gal.act_mul τ ρ l)

private theorem pillar2 (K L G : Type) [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (F : ∀ T : LAlg L, GalProd gal Y₁ T → GalProd gal Y₂ T)
    (hF : IsGalEquivMor gal Y₁ Y₂ F) :
    ((∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T, F = diagMor gal Y₁ Y₂ g) ↔
      ∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T,
        ∀ (T : LAlg L) (x : GalProd gal Y₁ T),
          Y₂.map (twistOneHom gal T) (F T x 1) =
            g T (Y₁.map (twistOneHom gal T) (x 1))) ∧
    ((∀ T : LAlg L, Nonempty (Y₁.obj T)) →
      ∀ (g₁ g₂ : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T),
        diagMor gal Y₁ Y₂ g₁ = diagMor gal Y₁ Y₂ g₂ → g₁ = g₂) := by
  constructor
  · constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g, fun T x => ?_⟩
      change Y₂.map (twistOneHom gal T) (g (twistLAlg gal 1 T) (x 1)) =
        g T (Y₁.map (twistOneHom gal T) (x 1))
      have hT : twistLAlg gal 1 T = T := twistLAlg_one_eq gal T
      have h1 : HEq (Y₁.map (twistOneHom gal T) (x 1)) (x 1) :=
        lfunctor_map_id_heq Y₁ hT (twistOneHom gal T) (fun _ => HEq.rfl) (x 1)
      have h2 : HEq (Y₂.map (twistOneHom gal T) (g (twistLAlg gal 1 T) (x 1)))
          (g (twistLAlg gal 1 T) (x 1)) :=
        lfunctor_map_id_heq Y₂ hT (twistOneHom gal T) (fun _ => HEq.rfl)
          (g (twistLAlg gal 1 T) (x 1))
      have h3 : HEq (g (twistLAlg gal 1 T) (x 1)) (g T (Y₁.map (twistOneHom gal T) (x 1))) := by
        have hstep : ∀ (T' : LAlg L) (h : T' = T) (v : Y₁.obj T') (w : Y₁.obj T),
            HEq v w → HEq (g T' v) (g T w) := by
          intro T' h v w hvw
          subst h
          cases eq_of_heq hvw
          rfl
        exact hstep (twistLAlg gal 1 T) hT (x 1) (Y₁.map (twistOneHom gal T) (x 1)) h1.symm
      exact eq_of_heq (h2.trans h3)
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      funext T y τ
      let x : GalProd gal Y₁ (twistLAlg gal τ T) :=
        fun ρ => Y₁.map (twistMulSymmHom gal τ ρ T) (y (τ * ρ))
      have hshift : galProdShift gal Y₁ τ T x = y := by
        funext σ
        change Y₁.map (twistInvMulHom gal τ σ T)
          (Y₁.map (twistMulSymmHom gal τ (τ⁻¹ * σ) T) (y (τ * (τ⁻¹ * σ)))) = y σ
        rw [← Y₁.map_comp]
        have hmul : τ * (τ⁻¹ * σ) = σ := mul_inv_cancel_left τ σ
        have hT : twistLAlg gal (τ * (τ⁻¹ * σ)) T = twistLAlg gal σ T :=
          congrArg (fun k => twistLAlg gal k T) hmul
        have h1 : HEq (Y₁.map (lalgHomComp (twistMulSymmHom gal τ (τ⁻¹ * σ) T)
            (twistInvMulHom gal τ σ T)) (y (τ * (τ⁻¹ * σ)))) (y (τ * (τ⁻¹ * σ))) :=
          lfunctor_map_id_heq Y₁ hT _ (fun _ => HEq.rfl) (y (τ * (τ⁻¹ * σ)))
        exact eq_of_heq (h1.trans (fun_apply_heq y hmul))
      have heq := congrFun (hF τ T x) τ
      rw [hshift] at heq
      rw [heq]
      change Y₂.map (twistInvMulHom gal τ τ T) (F (twistLAlg gal τ T) x (τ⁻¹ * τ)) =
        g (twistLAlg gal τ T) (y τ)
      have hinv : τ⁻¹ * τ = 1 := inv_mul_cancel τ
      have hT1 : twistLAlg gal (τ⁻¹ * τ) (twistLAlg gal τ T) =
          twistLAlg gal 1 (twistLAlg gal τ T) :=
        congrArg (fun k => twistLAlg gal k (twistLAlg gal τ T)) hinv
      have hstep : Y₂.map (twistInvMulHom gal τ τ T) (F (twistLAlg gal τ T) x (τ⁻¹ * τ)) =
          Y₂.map (twistOneHom gal (twistLAlg gal τ T)) (F (twistLAlg gal τ T) x 1) := by
        apply lfunctor_map_eq_of_heq Y₂ hT1 _ _
        · intro a₁ a₂ ha
          exact eq_of_heq ha
        · exact fun_apply_heq (F (twistLAlg gal τ T) x) hinv
      rw [hstep, hg (twistLAlg gal τ T) x]
      congr 1
      change Y₁.map (twistOneHom gal (twistLAlg gal τ T))
        (Y₁.map (twistMulSymmHom gal τ 1 T) (y (τ * 1))) = y τ
      rw [← Y₁.map_comp]
      have hmul1 : τ * 1 = τ := mul_one τ
      have hT2 : twistLAlg gal (τ * 1) T = twistLAlg gal τ T :=
        congrArg (fun k => twistLAlg gal k T) hmul1
      have h2 : HEq (Y₁.map (lalgHomComp (twistMulSymmHom gal τ 1 T)
          (twistOneHom gal (twistLAlg gal τ T))) (y (τ * 1))) (y (τ * 1)) :=
        lfunctor_map_id_heq Y₁ hT2 _ (fun _ => HEq.rfl) (y (τ * 1))
      exact eq_of_heq (h2.trans (fun_apply_heq y hmul1))
  · intro hne g₁ g₂ heq
    classical
    funext T v
    have hT : twistLAlg gal 1 T = T := twistLAlg_one_eq gal T
    let x : GalProd gal Y₁ T := fun σ =>
      if h : σ = 1 then
        cast (congrArg Y₁.obj (hT.symm.trans (congrArg (fun k => twistLAlg gal k T) h.symm))) v
      else Classical.choice (hne (twistLAlg gal σ T))
    have h1 := congrFun (congrFun (congrFun heq T) x) 1
    change g₁ (twistLAlg gal 1 T) (x 1) = g₂ (twistLAlg gal 1 T) (x 1) at h1
    have hx1 : HEq (x 1) v := by
      have hxdef : x 1 = cast (congrArg Y₁.obj hT.symm) v := by
        change (if h : (1 : G) = 1 then _ else _) = _
        rw [dif_pos rfl]
      rw [hxdef]
      exact cast_heq _ v
    have hstep : ∀ (T' : LAlg L) (h : T' = T) (w : Y₁.obj T'),
        HEq w v → g₁ T' w = g₂ T' w → g₁ T v = g₂ T v := by
      intro T' h w hw hgw
      subst h
      cases eq_of_heq hw
      exact hgw
    exact hstep (twistLAlg gal 1 T) hT (x 1) hx1 h1

/-! ### Pillar 3: 4-Way Cauchy–Riemann & Galois-Ascent Equivalence in Characteristic 0 -/

private theorem pderiv_map_algebra {K L : Type} {d : ℕ}
    [CommRing K] [CommRing L] [Algebra K L]
    (j : Fin d) (p : MvPolynomial (Fin d) K) :
    MvPolynomial.pderiv j (MvPolynomial.map (algebraMap K L) p) =
      MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, hp,
      MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, map_add]
    split_ifs <;> simp

private theorem pderiv_polyLift {K L : Type} {d : ℕ}
    [CommRing K] [CommRing L] [Algebra K L]
    (β : Fin d → L) (P : Fin d → MvPolynomial (Fin d) K) (j : Fin d) :
    MvPolynomial.pderiv j (polyLift β P) =
      ∑ i : Fin d, MvPolynomial.C (β i) * MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j (P i)) := by
  unfold polyLift
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      pderiv_map_algebra]

private theorem pderiv_polynomial_aeval {L : Type} {σ : Type} [CommRing L] [DecidableEq σ]
    (j : σ) (Z : MvPolynomial σ L) (Q : Polynomial L) :
    MvPolynomial.pderiv j (Polynomial.aeval Z Q) =
      MvPolynomial.pderiv j Z * Polynomial.aeval Z (Polynomial.derivative Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simp only [MvPolynomial.algebraMap_eq]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        Derivation.leibniz_pow, smul_eq_mul]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, nsmul_eq_mul, map_mul, map_add, map_natCast,
        map_one]
      ring

private theorem pderiv_galoisLinearForm {K L G : Type} {d : ℕ}
    [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (β : Fin d → L) (σ : G) (j : Fin d) :
    MvPolynomial.pderiv j (galoisLinearForm gal β σ) = MvPolynomial.C (gal.act σ (β j)) := by
  unfold galoisLinearForm
  rw [map_sum]
  calc
    ∑ k : Fin d, MvPolynomial.pderiv j (MvPolynomial.C (gal.act σ (β k)) * MvPolynomial.X k)
      = ∑ k : Fin d, MvPolynomial.C (gal.act σ (β k)) * MvPolynomial.pderiv j (MvPolynomial.X k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
    _ = MvPolynomial.C (gal.act σ (β j)) := by
        simp only [MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem pderiv_aeval_chain {L G : Type} {d : ℕ}
    [CommRing L] [Fintype G] [DecidableEq G]
    (f : G → MvPolynomial (Fin d) L) (j : Fin d) (H : MvPolynomial G L) :
    MvPolynomial.pderiv j (MvPolynomial.aeval f H) =
      ∑ σ : G, MvPolynomial.pderiv j (f σ) * MvPolynomial.aeval f (MvPolynomial.pderiv σ H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p τ hp =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, MvPolynomial.aeval_X]
    simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      map_add, map_mul, MvPolynomial.aeval_X]
    rw [Finset.mul_sum]
    have hsplit :
        ∑ σ : G, MvPolynomial.pderiv j (f σ) *
          (MvPolynomial.aeval f p * MvPolynomial.aeval f (if τ = σ then (1 : MvPolynomial G L) else 0) +
            f τ * MvPolynomial.aeval f (MvPolynomial.pderiv σ p)) =
        (∑ σ : G, MvPolynomial.pderiv j (f σ) *
          (MvPolynomial.aeval f p * MvPolynomial.aeval f (if τ = σ then (1 : MvPolynomial G L) else 0))) +
        (∑ σ : G, f τ * (MvPolynomial.pderiv j (f σ) * MvPolynomial.aeval f (MvPolynomial.pderiv σ p))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte, map_one, mul_one]
      ring
    · intro σ _ hστ
      simp [Ne.symm hστ]
    · intro hτ
      exact absurd (Finset.mem_univ τ) hτ

private noncomputable def galoisCoordEquiv {K L G : Type} {d : ℕ}
    [Field K] [Field L] [Algebra K L] [Group G] [Fintype G] [DecidableEq G]
    (B : FiniteGaloisBasis K L G d) :
    MvPolynomial G L ≃ₐ[L] MvPolynomial (Fin d) L := by
  let M : Matrix G G L :=
    (Matrix.of fun (σ : G) (j : Fin d) => B.gal.act σ (B.β j)).submatrix id B.idxEquiv
  let Minv : Matrix G G L := M⁻¹
  have hM_mul : M * Minv = 1 := Matrix.mul_nonsing_inv M B.charMat_unit
  have hMinv_mul : Minv * M = 1 := Matrix.nonsing_inv_mul M B.charMat_unit
  let invForms : Fin d → MvPolynomial G L := fun j =>
    ∑ σ : G, MvPolynomial.C (Minv (B.idxEquiv.symm j) σ) * MvPolynomial.X σ
  exact AlgEquiv.ofAlgHom
    (galoisCoordMap B.gal B.β)
    (MvPolynomial.aeval invForms)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, invForms,
        galoisCoordMap, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      unfold galoisLinearForm
      simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      calc
        ∑ k : Fin d, ∑ σ : G,
            MvPolynomial.C (Minv (B.idxEquiv.symm j) σ * B.gal.act σ (B.β k)) * MvPolynomial.X k
          = ∑ k : Fin d,
              MvPolynomial.C (∑ σ : G, Minv (B.idxEquiv.symm j) σ * M σ (B.idxEquiv.symm k)) *
                MvPolynomial.X k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul, ← map_sum]
            congr 2
            refine Finset.sum_congr rfl fun σ _ => ?_
            change Minv (B.idxEquiv.symm j) σ * B.gal.act σ (B.β k) =
              Minv (B.idxEquiv.symm j) σ * B.gal.act σ (B.β (B.idxEquiv (B.idxEquiv.symm k)))
            rw [Equiv.apply_symm_apply]
        _ = ∑ k : Fin d, MvPolynomial.C ((Minv * M) (B.idxEquiv.symm j) (B.idxEquiv.symm k)) *
              MvPolynomial.X k := by
            refine Finset.sum_congr rfl fun k _ => by rfl
        _ = MvPolynomial.X j := by
            rw [hMinv_mul, Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              have hne : B.idxEquiv.symm j ≠ B.idxEquiv.symm k :=
                fun h => hkj (B.idxEquiv.symm.injective h).symm
              simp [hne]
            · intro hj
              exact absurd (Finset.mem_univ j) hj)
    (by
      apply MvPolynomial.algHom_ext
      intro σ
      simp only [AlgHom.comp_apply, AlgHom.id_apply, galoisCoordMap, MvPolynomial.aeval_X]
      unfold galoisLinearForm
      simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, invForms]
      simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      calc
        ∑ τ : G, ∑ j : Fin d,
            MvPolynomial.C (B.gal.act σ (B.β j) * Minv (B.idxEquiv.symm j) τ) * MvPolynomial.X τ
          = ∑ τ : G,
              MvPolynomial.C (∑ ρ : G, M σ ρ * Minv ρ τ) * MvPolynomial.X τ := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.sum_mul, ← map_sum]
            congr 2
            refine Fintype.sum_equiv B.idxEquiv.symm _ _ fun j => ?_
            change B.gal.act σ (B.β j) * Minv (B.idxEquiv.symm j) τ =
              B.gal.act σ (B.β (B.idxEquiv (B.idxEquiv.symm j))) * Minv (B.idxEquiv.symm j) τ
            rw [Equiv.apply_symm_apply]
        _ = ∑ τ : G, MvPolynomial.C ((M * Minv) σ τ) * MvPolynomial.X τ := by
            refine Finset.sum_congr rfl fun τ _ => by rfl
        _ = MvPolynomial.X σ := by
            rw [hM_mul, Finset.sum_eq_single σ]
            · simp
            · intro τ _ hτσ
              simp [hτσ.symm]
            · intro hσ
              exact absurd (Finset.mem_univ σ) hσ)

private theorem mvpoly_eq_poly_of_pderiv_zero {L G : Type}
    [Field L] [CharZero L] [Group G] [DecidableEq G]
    (H : MvPolynomial G L) (hH : ∀ σ : G, σ ≠ 1 → MvPolynomial.pderiv σ H = 0) :
    H = Polynomial.aeval (MvPolynomial.X (1 : G))
      (MvPolynomial.aeval (fun σ : G => if σ = 1 then Polynomial.X else (0 : Polynomial L)) H) := by
  let Q : Polynomial L :=
    MvPolynomial.aeval (fun σ : G => if σ = 1 then Polynomial.X else (0 : Polynomial L)) H
  have hsupp : ∀ m : G →₀ ℕ, m ∈ H.support → ∀ σ : G, σ ≠ 1 → m σ = 0 := by
    intro m hm σ hσ
    by_contra hne
    have hpos : 0 < m σ := Nat.pos_of_ne_zero hne
    let m' : G →₀ ℕ := m - Finsupp.single σ 1
    have hm_eq : m' + Finsupp.single σ 1 = m := by
      ext τ
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, m']
      by_cases hτ : σ = τ
      · subst hτ
        simp only [↓reduceIte]
        exact Nat.sub_add_cancel hpos
      · simp [hτ]
    have hcoeff := MvPolynomial.coeff_pderiv (i := σ) H m'
    rw [hH σ hσ, MvPolynomial.coeff_zero, hm_eq] at hcoeff
    have hnz : ((m' σ : L) + 1) ≠ 0 := by
      have : ((m' σ : L) + 1) = ((m' σ + 1 : ℕ) : L) := by push_cast; rfl
      rw [this]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hm0 : MvPolynomial.coeff m H = 0 := (mul_eq_zero.mp hcoeff.symm).resolve_right hnz
    exact (MvPolynomial.mem_support_iff.mp hm) hm0
  have hH_sum : H = ∑ m ∈ H.support, MvPolynomial.C (MvPolynomial.coeff m H) *
      MvPolynomial.X (1 : G) ^ (m 1) := by
    conv_lhs => rw [MvPolynomial.as_sum H]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    by_cases h1 : (1 : G) ∈ m.support
    · rw [Finset.prod_eq_single (1 : G)]
      · intro σ hσm hσ1
        exact absurd (hsupp m hm σ hσ1) (Finsupp.mem_support_iff.mp hσm)
      · intro h1'
        exact absurd h1 h1'
    · have hm1 : m 1 = 0 := Finsupp.notMem_support_iff.mp h1
      rw [hm1, pow_zero]
      apply Finset.prod_eq_one
      intro σ hσm
      by_cases hσ1 : σ = 1
      · subst hσ1
        exact absurd hσm h1
      · exact absurd (hsupp m hm σ hσ1) (Finsupp.mem_support_iff.mp hσm)
  have hQ_eq : Polynomial.aeval (MvPolynomial.X (1 : G)) Q =
      MvPolynomial.aeval (fun σ : G => if σ = 1 then MvPolynomial.X (1 : G) else (0 : MvPolynomial G L)) H := by
    change (Polynomial.aeval (MvPolynomial.X (1 : G))).comp
      (MvPolynomial.aeval (fun σ : G => if σ = 1 then Polynomial.X else (0 : Polynomial L))) H = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro σ
    by_cases hσ : σ = 1
    · simp [hσ]
    · simp [hσ]
  rw [hQ_eq]
  conv_rhs => rw [hH_sum]
  rw [map_sum]
  conv_lhs => rw [hH_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

private theorem pillar3 (K L G : Type) (d : ℕ) [Field K] [Field L] [Algebra K L] [CharZero L]
    [Group G] [Fintype G] [DecidableEq G]
    (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K) :
    ((∃! Q : Polynomial L,
        polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔
      (∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D)) ∧
    ((∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
      (∀ j i : Fin d,
        MvPolynomial.pderiv j (P i) =
          ∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k))) ∧
    ((∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
      (∃ H : MvPolynomial G L,
        galoisCoordMap B.gal B.β H = polyLift B.β P ∧
        ∀ σ : G, σ ≠ 1 → MvPolynomial.pderiv σ H = 0)) := by
  let Ψ := galoisCoordEquiv B
  have hΨ_apply : ∀ H, Ψ H = galoisCoordMap B.gal B.β H := fun _ => rfl
  have hZ1 : Ψ (MvPolynomial.X (1 : G)) = galoisLinearForm B.gal B.β (1 : G) := by
    change MvPolynomial.aeval (galoisLinearForm B.gal B.β) (MvPolynomial.X (1 : G)) = _
    exact MvPolynomial.aeval_X _ _
  have hΨ_poly : ∀ R : Polynomial L,
      Ψ (Polynomial.aeval (MvPolynomial.X (1 : G)) R) =
        Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, map_mul, AlgEquiv.commutes, map_pow, hZ1]
  -- Equivalence 3: (CR) ↔ (Galois-coordinate vanishing)
  have hCR_iff_gal :
      (∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
      (∃ H : MvPolynomial G L,
        galoisCoordMap B.gal B.β H = polyLift B.β P ∧
        ∀ σ : G, σ ≠ 1 → MvPolynomial.pderiv σ H = 0) := by
    constructor
    · rintro ⟨D, hD⟩
      let H := Ψ.symm (polyLift B.β P)
      refine ⟨H, Ψ.apply_symm_apply (polyLift B.β P), fun σ hσ => ?_⟩
      let M : Matrix G G L :=
        (Matrix.of fun (τ : G) (j : Fin d) => B.gal.act τ (B.β j)).submatrix id B.idxEquiv
      let Minv : Matrix G G L := M⁻¹
      have hM_mul : M * Minv = 1 := Matrix.mul_nonsing_inv M B.charMat_unit
      have hchain : ∀ j : Fin d,
          ∑ τ : G, MvPolynomial.C (B.gal.act τ (B.β j)) * Ψ (MvPolynomial.pderiv τ H) =
            MvPolynomial.C (B.β j) * D := by
        intro j
        have h1 := hD j
        rw [← Ψ.apply_symm_apply (polyLift B.β P)] at h1
        change MvPolynomial.pderiv j (MvPolynomial.aeval (galoisLinearForm B.gal B.β) H) = _ at h1
        rw [pderiv_aeval_chain] at h1
        simp only [pderiv_galoisLinearForm] at h1
        exact h1
      have hzero : Ψ (MvPolynomial.pderiv σ H) = 0 := by
        have hsum2 :
            ∑ ρ : G, MvPolynomial.C (Minv ρ σ) *
              (∑ τ : G, MvPolynomial.C (M τ ρ) * Ψ (MvPolynomial.pderiv τ H)) =
            ∑ ρ : G, MvPolynomial.C (Minv ρ σ) *
              (MvPolynomial.C (M 1 ρ) * D) := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have hj := hchain (B.idxEquiv ρ)
          have hM1 : M 1 ρ = B.β (B.idxEquiv ρ) := by
            simp [M, B.gal.act_one]
          rw [hM1]
          simpa [M] using congrArg (fun x => MvPolynomial.C (Minv ρ σ) * x) hj
        have hLHS :
            ∑ ρ : G, MvPolynomial.C (Minv ρ σ) *
              (∑ τ : G, MvPolynomial.C (M τ ρ) * Ψ (MvPolynomial.pderiv τ H)) =
            Ψ (MvPolynomial.pderiv σ H) := by
          simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
          rw [Finset.sum_comm]
          calc
            ∑ τ : G, ∑ ρ : G, MvPolynomial.C (Minv ρ σ * M τ ρ) * Ψ (MvPolynomial.pderiv τ H)
              = ∑ τ : G, MvPolynomial.C (∑ ρ : G, M τ ρ * Minv ρ σ) * Ψ (MvPolynomial.pderiv τ H) := by
                refine Finset.sum_congr rfl fun τ _ => ?_
                rw [← Finset.sum_mul, ← map_sum]
                congr 2
                refine Finset.sum_congr rfl fun ρ _ => mul_comm _ _
            _ = ∑ τ : G, MvPolynomial.C ((M * Minv) τ σ) * Ψ (MvPolynomial.pderiv τ H) := rfl
            _ = Ψ (MvPolynomial.pderiv σ H) := by
                rw [hM_mul, Finset.sum_eq_single σ]
                · simp
                · intro τ _ hτσ
                  simp [hτσ]
                · intro hmem
                  exact absurd (Finset.mem_univ σ) hmem
        have hRHS :
            ∑ ρ : G, MvPolynomial.C (Minv ρ σ) * (MvPolynomial.C (M 1 ρ) * D) = 0 := by
          simp_rw [← mul_assoc, ← MvPolynomial.C_mul]
          rw [← Finset.sum_mul, ← map_sum]
          have h0 : ∑ ρ : G, Minv ρ σ * M 1 ρ = (M * Minv) 1 σ := by
            change ∑ ρ : G, Minv ρ σ * M 1 ρ = ∑ ρ : G, M 1 ρ * Minv ρ σ
            refine Finset.sum_congr rfl fun ρ _ => mul_comm _ _
          rw [h0, hM_mul, Matrix.one_apply_ne (Ne.symm hσ), map_zero, zero_mul]
        rw [hLHS, hRHS] at hsum2
        exact hsum2
      exact Ψ.injective (hzero.trans (map_zero Ψ).symm)
    · rintro ⟨H, hH_eq, hH_deriv⟩
      refine ⟨Ψ (MvPolynomial.pderiv (1 : G) H), fun j => ?_⟩
      rw [← hH_eq]
      change MvPolynomial.pderiv j (MvPolynomial.aeval (galoisLinearForm B.gal B.β) H) = _
      rw [pderiv_aeval_chain]
      rw [Finset.sum_eq_single (1 : G)]
      · rw [pderiv_galoisLinearForm, B.gal.act_one]
        rfl
      · intro σ _ hσ1
        rw [hH_deriv σ hσ1, map_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (1 : G)) hmem
  -- Equivalence 1: (∃! Q, polyLift = aeval Z_1 Q) ↔ (CR)
  have hQ_iff_CR :
      (∃! Q : Polynomial L,
        polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔
      (∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) := by
    constructor
    · rintro ⟨Q, hQ, _⟩
      refine ⟨Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) (Polynomial.derivative Q),
        fun j => ?_⟩
      rw [hQ, pderiv_polynomial_aeval, pderiv_galoisLinearForm, B.gal.act_one]
    · intro hCR
      rcases hCR_iff_gal.mp hCR with ⟨H, hH_eq, hH_deriv⟩
      let Q : Polynomial L :=
        MvPolynomial.aeval (fun σ : G => if σ = 1 then Polynomial.X else (0 : Polynomial L)) H
      have hH_poly : H = Polynomial.aeval (MvPolynomial.X (1 : G)) Q :=
        mvpoly_eq_poly_of_pderiv_zero H hH_deriv
      have hQ_eq : polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q := by
        rw [← hH_eq, ← hΨ_apply, hH_poly, hΨ_poly Q]
      refine ⟨Q, hQ_eq, fun Q' hQ' => ?_⟩
      have heq_alg : Ψ (Polynomial.aeval (MvPolynomial.X (1 : G)) Q') =
          Ψ (Polynomial.aeval (MvPolynomial.X (1 : G)) Q) := by
        rw [hΨ_poly Q', hΨ_poly Q, ← hQ', hQ_eq]
      have hXeq : Polynomial.aeval (MvPolynomial.X (1 : G)) Q' =
          Polynomial.aeval (MvPolynomial.X (1 : G)) Q := Ψ.injective heq_alg
      let ev : MvPolynomial G L →ₐ[L] Polynomial L :=
        MvPolynomial.aeval (fun σ : G => if σ = 1 then Polynomial.X else (0 : Polynomial L))
      have hev : ∀ R : Polynomial L, ev (Polynomial.aeval (MvPolynomial.X (1 : G)) R) = R := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n a =>
          simp [ev, Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
      calc
        Q' = ev (Polynomial.aeval (MvPolynomial.X (1 : G)) Q') := (hev Q').symm
        _ = ev (Polynomial.aeval (MvPolynomial.X (1 : G)) Q) := congrArg ev hXeq
        _ = Q := hev Q
  -- Equivalence 2: (CR) ↔ (Basis Matrix CR)
  have hCR_iff_mat :
      (∃ D : MvPolynomial (Fin d) L,
        ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
      (∀ j i : Fin d,
        MvPolynomial.pderiv j (P i) =
          ∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
    have hmul_expand : ∀ j : Fin d,
        MvPolynomial.C (B.β j) * MvPolynomial.pderiv ⟨0, B.hd⟩ (polyLift B.β P) =
          ∑ i : Fin d, MvPolynomial.C (B.β i) *
            MvPolynomial.map (algebraMap K L)
              (∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
      intro j
      rw [pderiv_polyLift, Finset.mul_sum]
      calc
        ∑ k : Fin d, MvPolynomial.C (B.β j) *
            (MvPolynomial.C (B.β k) * MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)))
          = ∑ k : Fin d, MvPolynomial.C (B.β j * B.β k) *
              MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
            refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← MvPolynomial.C_mul]
        _ = ∑ k : Fin d, (∑ i : Fin d, MvPolynomial.C (algebraMap K L (B.mulMat j i k) * B.β i)) *
              MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
            refine Finset.sum_congr rfl fun k _ => by rw [B.mulMat_spec j k, map_sum]
        _ = ∑ i : Fin d, MvPolynomial.C (B.β i) *
              MvPolynomial.map (algebraMap K L)
                (∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [map_mul, MvPolynomial.map_C]
            ring
    constructor
    · rintro ⟨D, hD⟩ j i
      have hD0 : D = MvPolynomial.pderiv ⟨0, B.hd⟩ (polyLift B.β P) := by
        have h0 := hD ⟨0, B.hd⟩
        rw [B.β_zero, map_one, one_mul] at h0
        exact h0.symm
      have heq := hD j
      rw [hD0, hmul_expand j, pderiv_polyLift] at heq
      ext m
      have hcoeff := congrArg (MvPolynomial.coeff m) heq
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
      have hdiff : ∑ r : Fin d,
          algebraMap K L (MvPolynomial.coeff m (MvPolynomial.pderiv j (P r)) -
            MvPolynomial.coeff m (∑ k : Fin d, MvPolynomial.C (B.mulMat j r k) *
              MvPolynomial.pderiv ⟨0, B.hd⟩ (P k))) * B.β r = 0 := by
        have hcoeff_rw :
            ∑ r : Fin d, B.β r * algebraMap K L (MvPolynomial.coeff m (MvPolynomial.pderiv j (P r))) =
            ∑ r : Fin d, B.β r * algebraMap K L (MvPolynomial.coeff m
              (∑ k : Fin d, MvPolynomial.C (B.mulMat j r k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k))) := by
          simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] using hcoeff
        calc
          _ = (∑ r : Fin d, B.β r * algebraMap K L (MvPolynomial.coeff m (MvPolynomial.pderiv j (P r)))) -
              (∑ r : Fin d, B.β r * algebraMap K L (MvPolynomial.coeff m
                (∑ k : Fin d, MvPolynomial.C (B.mulMat j r k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_sub]
            ring
          _ = 0 := sub_eq_zero.mpr hcoeff_rw
      exact sub_eq_zero.mp (B.β_linIndep _ hdiff i)
    · intro hmat
      refine ⟨MvPolynomial.pderiv ⟨0, B.hd⟩ (polyLift B.β P), fun j => ?_⟩
      rw [hmul_expand j, pderiv_polyLift]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmat j i]
  exact ⟨hQ_iff_CR, hCR_iff_mat, hCR_iff_gal⟩

/-! ### Pillar 4: Concrete Characteristic-2 Counterexample ($\mathbb{F}_4 / \mathbb{F}_2$) -/

private inductive F2 where
  | z | o
  deriving DecidableEq

private def f2Add : F2 → F2 → F2
  | .z, x => x
  | x, .z => x
  | .o, .o => .z

private def f2Mul : F2 → F2 → F2
  | .o, .o => .o
  | _, _ => .z

private instance : Zero F2 := ⟨.z⟩
private instance : One F2 := ⟨.o⟩
private instance : Add F2 := ⟨f2Add⟩
private instance : Neg F2 := ⟨id⟩
private instance : Sub F2 := ⟨f2Add⟩
private instance : Mul F2 := ⟨f2Mul⟩
private instance : Inv F2 := ⟨id⟩

private instance : Field F2 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨.z, .o, by decide⟩
  mul_inv_cancel a ha := by cases a with | z => exact absurd rfl ha | o => rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

private inductive F4 where
  | z | o | w | w2
  deriving DecidableEq

private def f4Add : F4 → F4 → F4
  | .z, x => x
  | x, .z => x
  | .o, .o => .z
  | .o, .w => .w2
  | .o, .w2 => .w
  | .w, .o => .w2
  | .w, .w => .z
  | .w, .w2 => .o
  | .w2, .o => .w
  | .w2, .w => .o
  | .w2, .w2 => .z

private def f4Mul : F4 → F4 → F4
  | .z, _ => .z
  | _, .z => .z
  | .o, x => x
  | x, .o => x
  | .w, .w => .w2
  | .w, .w2 => .o
  | .w2, .w => .o
  | .w2, .w2 => .w

private def f4Inv : F4 → F4
  | .z => .z
  | .o => .o
  | .w => .w2
  | .w2 => .w

private instance : Zero F4 := ⟨.z⟩
private instance : One F4 := ⟨.o⟩
private instance : Add F4 := ⟨f4Add⟩
private instance : Neg F4 := ⟨id⟩
private instance : Sub F4 := ⟨f4Add⟩
private instance : Mul F4 := ⟨f4Mul⟩
private instance : Inv F4 := ⟨f4Inv⟩

private instance : Field F4 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨.z, .o, by decide⟩
  mul_inv_cancel a ha := by cases a with | z => exact absurd rfl ha | o => rfl | w => rfl | w2 => rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

private def f2ToF4 : F2 →+* F4 where
  toFun | .z => .z | .o => .o
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> rfl
  map_zero' := rfl
  map_add' a b := by cases a <;> cases b <;> rfl

private instance : Algebra F2 F4 := f2ToF4.toAlgebra

private def frobF4 : F4 → F4
  | .z => .z
  | .o => .o
  | .w => .w2
  | .w2 => .w

private def frobF4Equiv : F4 ≃ₐ[F2] F4 where
  toFun := frobF4
  invFun := frobF4
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl
  map_mul' a b := by cases a <;> cases b <;> rfl
  map_add' a b := by cases a <;> cases b <;> rfl
  commutes' a := by cases a <;> rfl

private inductive C2 where
  | id | sw
  deriving DecidableEq

private instance : Fintype C2 where
  elems := {.id, .sw}
  complete x := by cases x <;> simp

private instance : Group C2 where
  mul | .id, x => x | x, .id => x | .sw, .sw => .id
  one := .id
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

private def f4GalAction : GaloisAction F2 F4 C2 where
  act | .id => AlgEquiv.refl | .sw => frobF4Equiv
  act_one _ := rfl
  act_mul σ τ l := by cases σ <;> cases τ <;> cases l <;> rfl

private def c2EquivFin2 : C2 ≃ Fin 2 where
  toFun | .id => 0 | .sw => 1
  invFun | ⟨0, _⟩ => .id | ⟨1, _⟩ => .sw
  left_inv | .id => rfl | .sw => rfl
  right_inv i := by fin_cases i <;> rfl

private def f4Basis : FiniteGaloisBasis F2 F4 C2 2 where
  gal := f4GalAction
  β | ⟨0, _⟩ => .o | ⟨1, _⟩ => .w
  hd := Nat.zero_lt_two
  β_zero := rfl
  β_linIndep c hc := by
    have hsum : algebraMap F2 F4 (c 0) * F4.o + algebraMap F2 F4 (c 1) * F4.w = (0 : F4) := by
      simpa [Fin.sum_univ_two] using hc
    intro i
    fin_cases i
    · cases h0 : c 0 with
      | z => exact h0
      | o =>
        cases h1 : c 1 with
        | z => rw [h0, h1] at hsum; cases hsum
        | o => rw [h0, h1] at hsum; cases hsum
    · cases h1 : c 1 with
      | z => exact h1
      | o =>
        cases h0 : c 0 with
        | z => rw [h0, h1] at hsum; cases hsum
        | o => rw [h0, h1] at hsum; cases hsum
  mulMat
    | ⟨0, _⟩ => !![.o, .z; .z, .o]
    | ⟨1, _⟩ => !![.z, .o; .o, .o]
  mulMat_spec j k := by
    fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> rfl
  idxEquiv := c2EquivFin2
  charMat_unit := by
    let M : Matrix C2 C2 F4 :=
      (Matrix.of fun (σ : C2) (j : Fin 2) =>
        f4GalAction.act σ (match j with | ⟨0, _⟩ => F4.o | ⟨1, _⟩ => F4.w)).submatrix
          id c2EquivFin2
    have hdet : M.det = (1 : F4) := by
      rw [← Matrix.det_reindex_self c2EquivFin2 M, Matrix.det_fin_two]
      rfl
    rw [hdet]
    exact isUnit_one

private theorem pillar4 :
    ∃ (K L G : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L)
      (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (B : FiniteGaloisBasis K L G 2) (P : Fin 2 → MvPolynomial (Fin 2) K),
      (1 + 1 : K) = 0 ∧
      (∀ j i : Fin 2,
        MvPolynomial.pderiv j (P i) =
          ∑ k : Fin 2, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) ∧
      (¬ ∃ Q : Polynomial L,
        polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) := by
  let P : Fin 2 → MvPolynomial (Fin 2) F2 := fun i => MvPolynomial.X i ^ 2
  have hchar2 : (1 + 1 : F2) = 0 := rfl
  have hpderiv_zero : ∀ j i : Fin 2, MvPolynomial.pderiv j (P i) = 0 := by
    intro j i
    change MvPolynomial.pderiv j (MvPolynomial.X i ^ 2) = 0
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    have h2 : (2 : MvPolynomial (Fin 2) F2) = 0 := by
      calc
        (2 : MvPolynomial (Fin 2) F2) = MvPolynomial.C (1 + 1 : F2) := by
          rw [map_add, map_one]; norm_num
        _ = 0 := by rw [hchar2, map_zero]
    rw [Nat.cast_ofNat, h2, zero_mul]
  refine ⟨F2, F4, C2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f4Basis, P, hchar2, ?_, ?_⟩
  · intro j i
    simp [hpderiv_zero]
  · rintro ⟨Q, hQ⟩
    let ev : MvPolynomial (Fin 2) F4 →ₐ[F4] Polynomial F4 :=
      MvPolynomial.aeval (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Polynomial.C F4.w * Polynomial.X | ⟨1, _⟩ => Polynomial.X)
    have hev_Z1 : ev (galoisLinearForm f4Basis.gal f4Basis.β (1 : C2)) = 0 := by
      unfold galoisLinearForm
      rw [Fin.sum_univ_two]
      simp only [map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, ev, f4Basis, f4GalAction]
      change Polynomial.C F4.o * (Polynomial.C F4.w * Polynomial.X) +
        Polynomial.C F4.w * Polynomial.X = 0
      have hw : F4.o * F4.w + F4.w = (0 : F4) := rfl
      calc
        Polynomial.C F4.o * (Polynomial.C F4.w * Polynomial.X) +
            Polynomial.C F4.w * Polynomial.X
          = Polynomial.C (F4.o * F4.w + F4.w) * Polynomial.X := by
            simp only [map_add, map_mul]
            ring
        _ = 0 := by rw [hw, map_zero, zero_mul]
    have hev_RHS : ev (Polynomial.aeval (galoisLinearForm f4Basis.gal f4Basis.β (1 : C2)) Q) =
        Polynomial.C (Q.coeff 0) := by
      have hcomp : ∀ R : Polynomial F4,
          ev (Polynomial.aeval (galoisLinearForm f4Basis.gal f4Basis.β (1 : C2)) R) =
            Polynomial.C (R.coeff 0) := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n a =>
          simp only [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, hev_Z1,
            Polynomial.coeff_monomial]
          cases n with
          | zero => simp
          | succ m => simp
      exact hcomp Q
    have hev_LHS : ev (polyLift f4Basis.β P) = Polynomial.X ^ 2 := by
      unfold polyLift
      rw [Fin.sum_univ_two]
      simp only [P, map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, ev, f4Basis]
      have hw : F4.o * (F4.w * F4.w) + F4.w = (1 : F4) := rfl
      calc
        Polynomial.C F4.o * (Polynomial.C F4.w * Polynomial.X) ^ 2 + Polynomial.C F4.w * Polynomial.X ^ 2
          = Polynomial.C (F4.o * (F4.w * F4.w) + F4.w) * Polynomial.X ^ 2 := by
            simp only [map_add, map_mul]
            ring
        _ = Polynomial.X ^ 2 := by rw [hw, map_one, one_mul]
    have heq := congrArg ev hQ
    rw [hev_LHS, hev_RHS] at heq
    have hc2 := congrArg (fun p : Polynomial F4 => p.coeff 2) heq
    simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C,
      show (2 : ℕ) ≠ 0 by decide] at hc2
    cases hc2

end OMA.P_mo_472288

theorem OMA.solution : type_of% @OMA.S_mo_472288.main :=
  ⟨OMA.P_mo_472288.pillar1,
   OMA.P_mo_472288.pillar2,
   OMA.P_mo_472288.pillar3,
   OMA.P_mo_472288.pillar4⟩
