import OMAStatements.S_mo_385322
import Mathlib.Tactic
import Mathlib.Data.ZMod.QuotientRing

/-
Crux. For every commutative ring D, every natural d and m, every
E : FreeAlgData D d, every commutative ring B, every ψ : D →+* B,
every x : Fin m × Fin d → B, every
p : MvPolynomial (Fin m) (BaseChange E (RingHom.id D)), and every l : Fin d,
  MvPolynomial.eval₂ ψ x
    ((MvPolynomial.eval₂ (baseChangeMap E MvPolynomial.C)
      (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) p).coord l)
  =
  (MvPolynomial.eval₂ (baseChangeMap E ψ)
    (fun i => ⟨fun k => x (i, k)⟩) p).coord l.
All ring types and polynomial coefficient types are in universe u.
-/

namespace OMA

open S_mo_385322

universe u v

private theorem specializeCoord {D B : Type u} [CommRing D] [CommRing B]
    {d m : ℕ} (E : FreeAlgData D d) (ψ : D →+* B) (x : Fin m × Fin d → B)
    (p : MvPolynomial (Fin m) (BaseChange E (RingHom.id D))) (l : Fin d) :
    MvPolynomial.eval₂ ψ x
        ((MvPolynomial.eval₂ (baseChangeMap E MvPolynomial.C)
          (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) p).coord l) =
      (MvPolynomial.eval₂ (baseChangeMap E ψ) (fun i => ⟨fun k => x (i, k)⟩) p).coord l := by
  let F := MvPolynomial.eval₂Hom ψ x
  have hF : F.comp MvPolynomial.C = ψ := by
    ext a
    exact MvPolynomial.eval₂Hom_C ψ x a
  let G := baseChangeFunctorMap E MvPolynomial.C ψ F hF
  let U := MvPolynomial.eval₂Hom (baseChangeMap E MvPolynomial.C)
    (fun (i : Fin m) => ⟨fun k => MvPolynomial.X (i, k)⟩)
  let V := MvPolynomial.eval₂Hom (baseChangeMap E ψ) (fun (i : Fin m) => ⟨fun k => x (i, k)⟩)
  have huv : G.comp U = V := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change G (U (MvPolynomial.C a)) = V (MvPolynomial.C a)
      dsimp only [U, V]
      simp only [MvPolynomial.eval₂Hom_C]
      apply congrArg BaseChange.mk
      funext k
      exact MvPolynomial.eval₂Hom_C ψ x (a.coord k)
    · intro i
      change G (U (MvPolynomial.X i)) = V (MvPolynomial.X i)
      dsimp only [U, V]
      simp only [MvPolynomial.eval₂Hom_X']
      apply congrArg BaseChange.mk
      funext k
      exact MvPolynomial.eval₂Hom_X' ψ x (i, k)
  exact congrArg (fun f : MvPolynomial (Fin m) (BaseChange E (RingHom.id D)) →+*
    BaseChange E ψ => (f p).coord l) huv

private theorem changeExt {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    {E : FreeAlgData D d} {ψ : D →+* B} {x y : BaseChange E ψ}
    (h : ∀ k, x.coord k = y.coord k) : x = y := by
  cases x
  cases y
  exact congrArg BaseChange.mk (funext h)

private theorem quotientPolynomialExt {A B : Type u} [CommRing A] [CommRing B]
    {σ : Type v} (I : Ideal (MvPolynomial σ A)) {f g : MvPolynomial σ A ⧸ I →+* B}
    (hc : f.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C) =
      g.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C))
    (hx : ∀ i, f (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      g (Ideal.Quotient.mk I (MvPolynomial.X i))) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' hc hx)

private noncomputable def polynomialPoints {A B : Type u} [CommRing A] [CommRing B]
    {σ : Type v} (s : Set (MvPolynomial σ A)) (f : A →+* B) :
    {α : (MvPolynomial σ A ⧸ Ideal.span s) →+* B //
      α.comp ((Ideal.Quotient.mk (Ideal.span s)).comp MvPolynomial.C) = f} ≃
    {x : σ → B // ∀ p ∈ s, MvPolynomial.eval₂ f x p = 0} where
  toFun α := by
    let x := fun i => α.1 (Ideal.Quotient.mk (Ideal.span s) (MvPolynomial.X i))
    have hEval : MvPolynomial.eval₂Hom f x = α.1.comp (Ideal.Quotient.mk (Ideal.span s)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [MvPolynomial.eval₂Hom_C]
        exact (congrArg (fun g : A →+* B => g a) α.2).symm
      · intro i
        exact MvPolynomial.eval₂Hom_X' f x i
    refine ⟨x, fun p hp => ?_⟩
    change MvPolynomial.eval₂Hom f x p = 0
    rw [hEval, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]
  invFun x := by
    let g := MvPolynomial.eval₂Hom f x.1
    have hs : Ideal.span s ≤ RingHom.ker g :=
      Ideal.span_le.mpr (fun p hp => RingHom.mem_ker.mpr (x.2 p hp))
    let lift := Ideal.Quotient.lift (Ideal.span s) g (fun p hp => RingHom.mem_ker.mp (hs hp))
    refine ⟨lift, RingHom.ext fun a => ?_⟩
    change lift (Ideal.Quotient.mk (Ideal.span s) (MvPolynomial.C a)) = f a
    rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C]
  left_inv α := by
    apply Subtype.ext
    apply quotientPolynomialExt (Ideal.span s)
    · apply RingHom.ext
      intro a
      change MvPolynomial.eval₂Hom f _ (MvPolynomial.C a) =
        α.1 (Ideal.Quotient.mk (Ideal.span s) (MvPolynomial.C a))
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg (fun g : A →+* B => g a) α.2).symm
    · intro i
      exact MvPolynomial.eval₂Hom_X' _ _ _
  right_inv x := by
    apply Subtype.ext
    funext i
    exact MvPolynomial.eval₂Hom_X' _ _ _

section Adjunction

variable {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
  (E : FreeAlgData D d) (P : AffinePres (BaseChange E (RingHom.id D)) m r)
  (ψ : D →+* B)

private noncomputable def assignmentEquiv :
    {x : Fin m × Fin d → B //
      ∀ p ∈ {p | ∃ j l, p = weilRel E P j l}, MvPolynomial.eval₂ ψ x p = 0} ≃
    {y : Fin m → BaseChange E ψ //
      ∀ p ∈ Set.range P.rels, MvPolynomial.eval₂ (baseChangeMap E ψ) y p = 0} where
  toFun x := ⟨fun i => ⟨fun k => x.1 (i, k)⟩, by
    rintro p ⟨j, rfl⟩
    apply changeExt
    intro l
    exact (specializeCoord E ψ x.1 (P.rels j) l).symm.trans
      (x.2 _ ⟨j, l, rfl⟩)⟩
  invFun y := ⟨fun i => (y.1 i.1).coord i.2, by
    rintro p ⟨j, l, rfl⟩
    exact (specializeCoord E ψ _ (P.rels j) l).trans
      (congrArg (fun z : BaseChange E ψ => z.coord l) (y.2 _ ⟨j, rfl⟩))⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

private noncomputable def adjunction :
    {α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ} ≃
    {β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ} := by
  unfold weilStructMap coordStructMap weilIdeal presIdeal
  exact (polynomialPoints (σ := Fin m × Fin d)
    {p | ∃ (j : Fin r) (l : Fin d), p = weilRel E P j l} ψ).trans
    ((assignmentEquiv E P ψ).trans
      (polynomialPoints (σ := Fin m) (Set.range P.rels) (baseChangeMap E ψ)).symm)

private theorem adjunction_coord
    (α : {α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ})
    (i : Fin m) (k : Fin d) :
    ((adjunction E P ψ α).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
      α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k))) := by
  change (MvPolynomial.eval₂Hom (baseChangeMap E ψ)
    (fun i => ⟨fun k => α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))⟩)
    (MvPolynomial.X i)).coord k = _
  rw [MvPolynomial.eval₂Hom_X']

end Adjunction

private theorem adjunction_natural {D B₁ B₂ : Type u}
    [CommRing D] [CommRing B₁] [CommRing B₂] {d m r : ℕ}
    (E : FreeAlgData D d) (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂) (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂)
    (α : {α : WeilCoordRing E P →+* B₁ // α.comp (weilStructMap E P) = ψ₁}) :
    (adjunction E P ψ₂ ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩).1 =
      (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp (adjunction E P ψ₁ α).1 := by
  let α₂ : {α : WeilCoordRing E P →+* B₂ // α.comp (weilStructMap E P) = ψ₂} :=
    ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩
  change (adjunction E P ψ₂ α₂).1 = _
  apply quotientPolynomialExt (presIdeal P)
  · change (adjunction E P ψ₂ α₂).1.comp (coordStructMap P) =
      ((baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp
        (adjunction E P ψ₁ α).1).comp (coordStructMap P)
    rw [(adjunction E P ψ₂ α₂).2, RingHom.comp_assoc, (adjunction E P ψ₁ α).2]
    apply RingHom.ext
    intro a
    apply changeExt
    intro k
    exact (congrArg (fun f : D →+* B₂ => f (a.coord k)) hcomm).symm
  · intro i
    apply changeExt
    intro k
    rw [adjunction_coord]
    change h (α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))) =
      h (((adjunction E P ψ₁ α).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k)
    rw [adjunction_coord]

private theorem adjunction_eq_of_coords {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d) (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B)
    (α : {α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ})
    (β : CoordRing P →+* BaseChange E ψ)
    (hβ : β.comp (coordStructMap P) = baseChangeMap E ψ)
    (h : ∀ i k, (β (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
      α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))) :
    β = (adjunction E P ψ α).1 := by
  apply quotientPolynomialExt (presIdeal P)
  · exact hβ.trans (adjunction E P ψ α).2.symm
  · intro i
    apply changeExt
    intro k
    exact (h i k).trans (adjunction_coord E P ψ α i k).symm

private theorem gaussian_mul_real {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (x y : BaseChange gaussianAlgData ψ) :
    (x * y).coord 0 = x.coord 0 * y.coord 0 - x.coord 1 * y.coord 1 := by
  change (∑ a : Fin 2, ∑ b : Fin 2, x.coord a * y.coord b *
    ψ (gaussianAlgData.mulConst a b 0)) = _
  simp only [Fin.sum_univ_two]
  change (x.coord 0 * y.coord 0 * ψ 1 + x.coord 0 * y.coord 1 * ψ 0) +
    (x.coord 1 * y.coord 0 * ψ 0 + x.coord 1 * y.coord 1 * ψ (-1)) = _
  simp [sub_eq_add_neg]

private theorem gaussian_mul_imag {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (x y : BaseChange gaussianAlgData ψ) :
    (x * y).coord 1 = x.coord 0 * y.coord 1 + x.coord 1 * y.coord 0 := by
  change (∑ a : Fin 2, ∑ b : Fin 2, x.coord a * y.coord b *
    ψ (gaussianAlgData.mulConst a b 1)) = _
  simp only [Fin.sum_univ_two]
  change (x.coord 0 * y.coord 0 * ψ 0 + x.coord 0 * y.coord 1 * ψ 1) +
    (x.coord 1 * y.coord 0 * ψ 1 + x.coord 1 * y.coord 1 * ψ 0) = _
  simp

private theorem gaussian_eval_real {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (y : Fin 2 → BaseChange gaussianAlgData ψ) (j : Fin 1) :
    (MvPolynomial.eval₂ (baseChangeMap gaussianAlgData ψ) y (gmGaussianPres.rels j)).coord 0 =
      (y 0).coord 0 * (y 1).coord 0 - (y 0).coord 1 * (y 1).coord 1 - 1 := by
  change ((MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ψ) y)
    (MvPolynomial.X 0 * MvPolynomial.X 1 - 1)).coord 0 = _
  simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X']
  rw [sub_eq_add_neg (y 0 * y 1)]
  change (y 0 * y 1).coord 0 + -(ψ 1) = _
  rw [← sub_eq_add_neg, gaussian_mul_real, map_one]

private theorem gaussian_eval_imag {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (y : Fin 2 → BaseChange gaussianAlgData ψ) (j : Fin 1) :
    (MvPolynomial.eval₂ (baseChangeMap gaussianAlgData ψ) y (gmGaussianPres.rels j)).coord 1 =
      (y 0).coord 0 * (y 1).coord 1 + (y 0).coord 1 * (y 1).coord 0 := by
  change ((MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ψ) y)
    (MvPolynomial.X 0 * MvPolynomial.X 1 - 1)).coord 1 = _
  simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X']
  rw [sub_eq_add_neg (y 0 * y 1)]
  change (y 0 * y 1).coord 1 + -(ψ 0) = _
  rw [gaussian_mul_imag, map_zero, neg_zero, add_zero]

private abbrev FTwo := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)

private def modTwo : ℤ →+* FTwo := Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))

private theorem gaussian_nilpotent :
    let eps : BaseChange gaussianAlgData modTwo := ⟨fun _ => (1 : FTwo)⟩
    eps ≠ 0 ∧ eps * eps = 0 := by
  dsimp only
  let eps : BaseChange gaussianAlgData modTwo := ⟨fun _ => 1⟩
  change eps ≠ 0 ∧ eps * eps = 0
  constructor
  · intro h
    have h01 : (1 : FTwo) = 0 := congrArg (fun x : BaseChange gaussianAlgData modTwo => x.coord 0) h
    have impossible : (1 : ZMod 2) = 0 := by
      simpa only [map_one, map_zero] using congrArg (Int.quotientSpanNatEquivZMod 2) h01
    exact one_ne_zero impossible
  · apply changeExt
    intro l
    fin_cases l
    · change (eps * eps).coord 0 = 0
      rw [gaussian_mul_real]
      exact sub_self _
    · change (eps * eps).coord 1 = 0
      rw [gaussian_mul_imag]
      have htwo : modTwo 2 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 2))
      have hsum : modTwo (1 + 1) = 0 :=
        (congrArg modTwo (show (1 : ℤ) + 1 = 2 by decide)).trans htwo
      simpa only [eps, one_mul, map_add, map_one] using hsum

private def GaussianSolutions (B : Type) [CommRing B] :=
  {x : Fin 2 × Fin 2 → B //
    x (0, 0) * x (1, 0) - x (0, 1) * x (1, 1) = 1 ∧
    x (0, 0) * x (1, 1) + x (0, 1) * x (1, 0) = 0}

private noncomputable def gaussianPoints {B : Type} [CommRing B] (ψ : ℤ →+* B) :
    {α : WeilCoordRing gaussianAlgData gmGaussianPres →+* B //
      α.comp (weilStructMap gaussianAlgData gmGaussianPres) = ψ} ≃ GaussianSolutions B := by
  let relations : Set (MvPolynomial (Fin 2 × Fin 2) ℤ) :=
    {p | ∃ (j : Fin 1) (k : Fin 2), p = weilRel gaussianAlgData gmGaussianPres j k}
  have hiff (x : Fin 2 × Fin 2 → B) :
      (∀ p ∈ relations, MvPolynomial.eval₂ ψ x p = 0) ↔
        x (0, 0) * x (1, 0) - x (0, 1) * x (1, 1) = 1 ∧
        x (0, 0) * x (1, 1) + x (0, 1) * x (1, 0) = 0 := by
    let y : Fin 2 → BaseChange gaussianAlgData ψ := fun i => ⟨fun k => x (i, k)⟩
    have heval (j : Fin 1) (k : Fin 2) :
        MvPolynomial.eval₂ ψ x (weilRel gaussianAlgData gmGaussianPres j k) =
          (MvPolynomial.eval₂ (baseChangeMap gaussianAlgData ψ) y (gmGaussianPres.rels j)).coord k :=
      specializeCoord gaussianAlgData ψ x (gmGaussianPres.rels j) k
    constructor
    · intro h
      have hreal := h _ ⟨0, 0, rfl⟩
      have himag := h _ ⟨0, 1, rfl⟩
      rw [heval, gaussian_eval_real, sub_eq_zero] at hreal
      rw [heval, gaussian_eval_imag] at himag
      exact ⟨hreal, himag⟩
    · rintro ⟨hr, hi⟩ _ ⟨j, k, rfl⟩
      rw [heval]
      fin_cases k
      · exact (gaussian_eval_real ψ y j).trans (sub_eq_zero.mpr hr)
      · exact (gaussian_eval_imag ψ y j).trans hi
  exact (polynomialPoints relations ψ).trans (Equiv.subtypeEquivRight hiff)

private def gaussianTuple {B : Type} (a b c d : B) : Fin 2 × Fin 2 → B
  | (⟨0, _⟩, ⟨0, _⟩) => a
  | (⟨0, _⟩, _) => b
  | (_, ⟨0, _⟩) => c
  | (_, _) => d

private theorem gaussianTuple_ext {B : Type} {x y : Fin 2 × Fin 2 → B}
    (ha : x (0, 0) = y (0, 0)) (hb : x (0, 1) = y (0, 1))
    (hc : x (1, 0) = y (1, 0)) (hd : x (1, 1) = y (1, 1)) : x = y := by
  funext p
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem gaussian_int_norm_one (a b : ℤ) (h : a ^ 2 + b ^ 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have hna := sq_nonneg a
  have hnb := sq_nonneg b
  have ha : a ^ 2 = 0 ∨ a ^ 2 = 1 := by omega
  rcases ha with ha | ha
  · have ha' : a = 0 := by simpa [pow_two] using ha
    have hb : b * b = 1 := by simpa [ha', pow_two] using h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hb with hb | hb
    · exact Or.inr (Or.inr (Or.inl ⟨ha', hb.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha', hb.1⟩))
  · have hb : b ^ 2 = 0 := by omega
    have hb' : b = 0 := by simpa [pow_two] using hb
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by simpa [pow_two] using ha) with ha' | ha'
    · exact Or.inl ⟨ha'.1, hb'⟩
    · exact Or.inr (Or.inl ⟨ha'.1, hb'⟩)

private def intGaussianTuple : Fin 4 → Fin 2 × Fin 2 → ℤ
  | ⟨0, _⟩ => gaussianTuple 1 0 1 0
  | ⟨1, _⟩ => gaussianTuple (-1) 0 (-1) 0
  | ⟨2, _⟩ => gaussianTuple 0 1 0 (-1)
  | ⟨3, _⟩ => gaussianTuple 0 (-1) 0 1

private def intGaussianPoint (i : Fin 4) : GaussianSolutions ℤ :=
  ⟨intGaussianTuple i, by fin_cases i <;> decide⟩

private noncomputable def intGaussianPointsEquiv : Fin 4 ≃ GaussianSolutions ℤ :=
  Equiv.ofBijective intGaussianPoint (by
    constructor
    · have h : ∀ i j : Fin 4, intGaussianTuple i (0, 0) = intGaussianTuple j (0, 0) →
          intGaussianTuple i (0, 1) = intGaussianTuple j (0, 1) → i = j := by decide
      intro i j hij
      exact h i j (congrArg (fun x : GaussianSolutions ℤ => x.1 (0, 0)) hij)
        (congrArg (fun x : GaussianSolutions ℤ => x.1 (0, 1)) hij)
    · intro x
      let a := x.1 (0, 0)
      let b := x.1 (0, 1)
      let c := x.1 (1, 0)
      let d := x.1 (1, 1)
      have hr : a * c - b * d = 1 := x.2.1
      have hi : a * d + b * c = 0 := x.2.2
      have hn : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 1 := by
        calc
          _ = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring
          _ = 1 := by rw [hr, hi]; norm_num
      have hab : a ^ 2 + b ^ 2 = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hn with h | h
        · exact h.1
        · nlinarith [h.1, sq_nonneg a, sq_nonneg b]
      rcases gaussian_int_norm_one a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hc : c = 1 := by simpa [ha, hb] using hr
        have hd : d = 0 := by simpa [ha, hb] using hi
        exact ⟨0, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩
      · have hc : c = -1 := by simp [ha, hb] at hr; omega
        have hd : d = 0 := by simpa [ha, hb] using hi
        exact ⟨1, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩
      · have hc : c = 0 := by simpa [ha, hb] using hi
        have hd : d = -1 := by simp [ha, hb] at hr; omega
        exact ⟨2, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩
      · have hc : c = 0 := by simpa [ha, hb] using hi
        have hd : d = 1 := by simp [ha, hb] at hr; omega
        exact ⟨3, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩)

private def mapGaussianSolutions {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (x : GaussianSolutions A) : GaussianSolutions B :=
  ⟨fun i => f (x.1 i), by
    constructor
    · simpa only [map_sub, map_mul, map_one] using congrArg f x.2.1
    · simpa only [map_add, map_mul, map_zero] using congrArg f x.2.2⟩

private def gaussianSolutionsCongr {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) : GaussianSolutions A ≃ GaussianSolutions B where
  toFun := mapGaussianSolutions e.toRingHom
  invFun := mapGaussianSolutions e.symm.toRingHom
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.1 i))
  right_inv x := Subtype.ext (funext fun i => e.apply_symm_apply (x.1 i))

private def modTwoGaussianTuple : Fin 2 → Fin 2 × Fin 2 → ZMod 2
  | ⟨0, _⟩ => gaussianTuple 1 0 1 0
  | ⟨1, _⟩ => gaussianTuple 0 1 0 1

private def modTwoGaussianPoint (i : Fin 2) : GaussianSolutions (ZMod 2) :=
  ⟨modTwoGaussianTuple i, by fin_cases i <;> decide⟩

private noncomputable def modTwoGaussianPointsEquiv : Fin 2 ≃ GaussianSolutions (ZMod 2) :=
  Equiv.ofBijective modTwoGaussianPoint (by
    constructor
    · have h : ∀ i j : Fin 2, modTwoGaussianTuple i (0, 0) = modTwoGaussianTuple j (0, 0) →
          i = j := by decide
      intro i j hij
      exact h i j (congrArg (fun x : GaussianSolutions (ZMod 2) => x.1 (0, 0)) hij)
    · intro x
      have h : ∀ a b c d : ZMod 2, a * c - b * d = 1 → a * d + b * c = 0 →
          (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) := by decide
      rcases h _ _ _ _ x.2.1 x.2.2 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exact ⟨0, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩
      · exact ⟨1, Subtype.ext (gaussianTuple_ext ha.symm hb.symm hc.symm hd.symm)⟩)

end OMA

open OMA OMA.S_mo_385322

theorem OMA.solution : type_of% @OMA.S_mo_385322.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ d m r E P
    exact ⟨fun B _ ψ => adjunction E P ψ, fun B₁ B₂ _ _ ψ₁ ψ₂ h hh α =>
      adjunction_natural E P ψ₁ ψ₂ h hh α⟩
  · intro D _ d E m₁ r₁ m₂ r₂ P₁ P₂ φ hφ
    let W := WeilCoordRing E P₂
    let ω := weilStructMap E P₂
    let idPoint : {α : W →+* W // α.comp ω = ω} := ⟨RingHom.id W, RingHom.id_comp _⟩
    let universal := adjunction E P₂ ω idPoint
    let pulled : {β : CoordRing P₁ →+* BaseChange E ω //
        β.comp (coordStructMap P₁) = baseChangeMap E ω} :=
      ⟨universal.1.comp φ, by rw [RingHom.comp_assoc, hφ, universal.2]⟩
    let res := (adjunction E P₁ ω).symm pulled
    have hres : adjunction E P₁ ω res = pulled := (adjunction E P₁ ω).apply_symm_apply pulled
    have generator (i : Fin m₁) (k : Fin d) :
        (universal.1 (φ (Ideal.Quotient.mk (presIdeal P₁) (MvPolynomial.X i)))).coord k =
          res.1 (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k))) := by
      have h := adjunction_coord E P₁ ω res i k
      rw [hres] at h
      exact h
    refine ⟨res.1, ⟨res.2, ?_⟩, ?_⟩
    · intro B _ ψ α hα β hβ hcoord i k
      have heq := adjunction_eq_of_coords E P₂ ψ ⟨α, hα⟩ β hβ hcoord
      have hpost : (adjunction E P₂ ψ ⟨α, hα⟩).1 =
          (baseChangeFunctorMap E ω ψ α hα).comp universal.1 := by
        have hid : (⟨α.comp idPoint.1, by rw [RingHom.comp_assoc, idPoint.2, hα]⟩ :
            {f : WeilCoordRing E P₂ →+* B // f.comp ω = ψ}) = ⟨α, hα⟩ :=
          Subtype.ext (RingHom.comp_id α)
        rw [← hid]
        exact adjunction_natural E P₂ ω ψ α hα idPoint
      rw [heq, hpost]
      change α ((universal.1 (φ (Ideal.Quotient.mk (presIdeal P₁) (MvPolynomial.X i)))).coord k) =
        α (res.1 (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k))))
      rw [generator]
    · intro other hother
      apply quotientPolynomialExt (weilIdeal E P₁)
      · exact hother.1.trans res.2.symm
      · rintro ⟨i, k⟩
        have h := hother.2 W ω (RingHom.id W) (RingHom.id_comp _) universal.1 universal.2
          (adjunction_coord E P₂ ω idPoint) i k
        exact h.symm.trans (generator i k)
  · refine ⟨gaussian_nilpotent, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact gaussian_eval_real (MvPolynomial.C (σ := Fin 2 × Fin 2) (R := ℤ))
        (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) 0
    · exact gaussian_eval_imag (MvPolynomial.C (σ := Fin 2 × Fin 2) (R := ℤ))
        (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) 0
    · exact ⟨(gaussianPoints (RingHom.id ℤ)).trans intGaussianPointsEquiv.symm⟩
    · exact ⟨(gaussianPoints modTwo).trans
        ((gaussianSolutionsCongr (Int.quotientSpanNatEquivZMod 2)).trans
          modTwoGaussianPointsEquiv.symm)⟩
