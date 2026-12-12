import OMAStatements.S_mo_385322
import Mathlib

-- Problem: mo-385322
-- Upstream: https://mathoverflow.net/questions/385322
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_385322
open OMA.S_mo_385322 MvPolynomial
noncomputable section
universe u
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
variable {ι : Type} (s : Set (MvPolynomial ι A)) (f : A →+* B)

abbrev Points :=
  {g : (MvPolynomial ι A ⧸ Ideal.span s) →+* B //
    g.comp ((Ideal.Quotient.mk (Ideal.span s)).comp C) = f}

def tuple (g : Points s f) (i : ι) := g.val (Ideal.Quotient.mk _ (X i))

lemma recover (g : Points s f) :
    eval₂Hom f (tuple s f g) = g.val.comp (Ideal.Quotient.mk _) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [eval₂Hom_C]
    exact DFunLike.congr_fun g.property.symm a
  · intro i
    exact eval₂_X _ _ _

def pointsEquiv : Points s f ≃
    {x : ι → B // ∀ p ∈ s, eval₂Hom f x p = 0} where
  toFun g := ⟨tuple s f g, by
    intro p hp
    rw [recover, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span hp), map_zero]⟩
  invFun x := by
    have h : Ideal.span s ≤ RingHom.ker (eval₂Hom f x.val) :=
      Ideal.span_le.mpr fun p hp => x.property p hp
    refine ⟨Ideal.Quotient.lift _ (eval₂Hom f x.val) (fun p hp => h hp), ?_⟩
    ext a
    exact eval₂Hom_C _ _ _
  left_inv g := by
    apply Subtype.ext
    apply Ideal.Quotient.ringHom_ext
    exact recover s f g
  right_inv x := by
    apply Subtype.ext
    funext i
    exact eval₂_X _ _ _

variable {d m r : ℕ} (E : FreeAlgData D d)
  (P : AffinePres (BaseChange E (RingHom.id D)) m r) (ψ : D →+* B)

def ws := {p | ∃ j l, p = weilRel E P j l}

def pack : ((Fin m × Fin d) → B) ≃ (Fin m → BaseChange E ψ) where
  toFun x i := ⟨fun k => x (i,k)⟩
  invFun y ik := (y ik.1).coord ik.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma specialize (x : Fin m × Fin d → B) (j : Fin r) (k : Fin d) :
    eval₂Hom ψ x (weilRel E P j k) =
    (eval₂Hom (baseChangeMap E ψ) (pack E ψ x) (P.rels j)).coord k := by
  let c : D →+* MvPolynomial (Fin m × Fin d) D := C
  let y : Fin m → BaseChange E c := fun i => ⟨fun l => X (i,l)⟩
  have hc : (eval₂Hom ψ x).comp c = ψ := by
    ext a
    exact eval₂Hom_C _ _ _
  have he : (baseChangeFunctorMap E c ψ (eval₂Hom ψ x) hc).comp
      (eval₂Hom (baseChangeMap E c) y) = eval₂Hom (baseChangeMap E ψ) (pack E ψ x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
      apply congrArg BaseChange.mk
      funext l
      exact eval₂Hom_C _ _ _
    · intro i
      simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
      apply congrArg BaseChange.mk
      funext l
      exact eval₂_X _ _ _
  exact congrArg (fun z => z.coord k) (DFunLike.congr_fun he (P.rels j))

def adj : Points (ws E P) ψ ≃ Points (Set.range P.rels) (baseChangeMap E ψ) :=
  (pointsEquiv _ _).trans ((Equiv.subtypeEquiv (pack E ψ) (by
    intro x
    constructor
    · rintro h _ ⟨j,rfl⟩
      apply congrArg BaseChange.mk
      funext k
      exact (specialize E P ψ x j k).symm.trans (h _ ⟨j,k,rfl⟩)
    · rintro h _ ⟨j,k,rfl⟩
      rw [specialize, h _ ⟨j,rfl⟩]
      rfl)).trans (pointsEquiv _ _).symm)

abbrev W := Points (ws E P) ψ
abbrev T := Points (Set.range P.rels) (baseChangeMap E ψ)

lemma coords (a : W E P ψ) (i : Fin m) (k : Fin d) :
    (tuple _ _ (adj E P ψ a) i).coord k = tuple _ _ a (i,k) := by
  unfold adj
  simp only [Equiv.trans_apply]
  exact congrArg (fun z => (z.val i).coord k)
    ((pointsEquiv (Set.range P.rels) (baseChangeMap E ψ)).apply_symm_apply _)

lemma uniqueT (a : W E P ψ) (b : T E P ψ)
    (h : ∀ i k, (tuple _ _ b i).coord k = tuple _ _ a (i,k)) :
    b = adj E P ψ a := by
  apply (pointsEquiv _ _).injective
  apply Subtype.ext
  funext i
  apply congrArg BaseChange.mk
  funext k
  exact (h i k).trans (coords E P ψ a i k).symm

lemma natural {B₁ : Type u} [CommRing B₁] (ψ₁ : D →+* B₁)
    (h : B₁ →+* B) (hc : h.comp ψ₁ = ψ) (a : W E P ψ₁) :
    (adj E P ψ ⟨h.comp a.val, by rw [RingHom.comp_assoc, a.property, hc]⟩).val =
    (baseChangeFunctorMap E ψ₁ ψ h hc).comp (adj E P ψ₁ a).val := by
  let b := adj E P ψ₁ a
  have hb : ((baseChangeFunctorMap E ψ₁ ψ h hc).comp b.val).comp (coordStructMap P) =
      baseChangeMap E ψ := by
    erw [RingHom.comp_assoc, show b.val.comp (coordStructMap P) = _ from b.property]
    ext x
    apply congrArg BaseChange.mk
    funext l
    exact DFunLike.congr_fun hc (x.coord l)
  symm
  exact congrArg Subtype.val (uniqueT E P ψ ⟨h.comp a.val, by rw [RingHom.comp_assoc, a.property, hc]⟩ ⟨_,hb⟩
    (fun i k => congrArg h (coords E P ψ₁ a i k)))

def unitPoint : W E P (weilStructMap E P) := ⟨RingHom.id _, rfl⟩

lemma functorial {n t : ℕ} (Q : AffinePres (BaseChange E (RingHom.id D)) n t)
    (φ : CoordRing P →+* CoordRing Q)
    (hp : φ.comp (coordStructMap P) = coordStructMap Q) :
    ∃! g : WeilCoordRing E P →+* WeilCoordRing E Q,
      g.comp (weilStructMap E P) = weilStructMap E Q ∧
      ∀ (R : Type u) [CommRing R] (f : D →+* R)
        (a : WeilCoordRing E Q →+* R), a.comp (weilStructMap E Q) = f →
        ∀ b : CoordRing Q →+* BaseChange E f,
          b.comp (coordStructMap Q) = baseChangeMap E f →
          (∀ i k, (b (Ideal.Quotient.mk (presIdeal Q) (X i))).coord k =
            a (Ideal.Quotient.mk (weilIdeal E Q) (X (i,k)))) →
          ∀ i k, ((b.comp φ) (Ideal.Quotient.mk (presIdeal P) (X i))).coord k =
            (a.comp g) (Ideal.Quotient.mk (weilIdeal E P) (X (i,k))) := by
  let w := weilStructMap E Q
  let b := adj E Q w (unitPoint E Q)
  have hb : b.val.comp (coordStructMap Q) = baseChangeMap E w := b.property
  let c : T E P w := ⟨b.val.comp φ, by
    change (b.val.comp φ).comp (coordStructMap P) = _
    erw [RingHom.comp_assoc, hp, hb]⟩
  let g := (adj E P w).symm c
  have hg (i : Fin m) (k : Fin d) :
      (tuple _ _ c i).coord k = tuple _ _ g (i,k) := by
    rw [← coords E P w g, show adj E P w g = c from Equiv.apply_symm_apply _ _]
  refine ⟨g.val, ⟨g.property, ?_⟩, ?_⟩
  · intro R _ f a ha z hz he i k
    have eq := uniqueT E Q f ⟨a,ha⟩ ⟨z,hz⟩ he
    have ez : z = (baseChangeFunctorMap E w f a ha).comp b.val :=
      (congrArg Subtype.val eq).trans (natural E Q f w a ha (unitPoint E Q))
    rw [ez]
    exact congrArg a (hg i k)
  · rintro z ⟨hz,he⟩
    have e := he _ w (RingHom.id _) rfl b.val hb (coords E Q w (unitPoint E Q))
    apply congrArg (fun v : W E P w => v.val) (a₁ := ⟨z,hz⟩) (a₂ := g)
    apply (adj E P w).injective
    rw [show adj E P w g = c from Equiv.apply_symm_apply _ _]
    exact (uniqueT E P w ⟨z,hz⟩ c e).symm

variable {R : Type} [CommRing R] {f : ℤ →+* R}
lemma mulG (x y : BaseChange gaussianAlgData f) :
    (x*y).coord 0 = x.coord 0 * y.coord 0 - x.coord 1 * y.coord 1 ∧
    (x*y).coord 1 = x.coord 0 * y.coord 1 + x.coord 1 * y.coord 0 := by
  let z := fun l => ∑ a : Fin 2, ∑ b : Fin 2,
    x.coord a * y.coord b * f (gaussianAlgData.mulConst a b l)
  change z 0 = _ ∧ z 1 = _
  simp only [z, Fin.sum_univ_two]
  change x.coord 0*y.coord 0*f 1 + x.coord 0*y.coord 1*f 0 +
    (x.coord 1*y.coord 0*f 0 + x.coord 1*y.coord 1*f (-1)) = _ ∧
    x.coord 0*y.coord 0*f 0 + x.coord 0*y.coord 1*f 1 +
    (x.coord 1*y.coord 0*f 1 + x.coord 1*y.coord 1*f 0) = _
  simp [sub_eq_add_neg]

abbrev Quad (R : Type) := R × R × R × R
def good (x : Quad R) :=
  x.1*x.2.2.1 - x.2.1*x.2.2.2 = 1 ∧ x.1*x.2.2.2 + x.2.1*x.2.2.1 = 0

def quad (f : ℤ →+* R) : (Fin 2 → BaseChange gaussianAlgData f) ≃ Quad R where
  toFun x := ((x 0).coord 0, (x 0).coord 1, (x 1).coord 0, (x 1).coord 1)
  invFun x := ![⟨![x.1,x.2.1]⟩, ⟨![x.2.2.1,x.2.2.2]⟩]
  left_inv x := by
    funext i
    apply congrArg BaseChange.mk
    funext k
    fin_cases i <;> fin_cases k <;> rfl
  right_inv _ := rfl

def gauss (f : ℤ →+* R) :
    W gaussianAlgData gmGaussianPres f ≃ {x : Quad R // good x} :=
  (adj _ _ _).trans ((pointsEquiv _ _).trans (Equiv.subtypeEquiv (quad f) (by
    intro x
    have e : (∀ p ∈ Set.range gmGaussianPres.rels,
        eval₂Hom (baseChangeMap gaussianAlgData f) x p = 0) ↔ x 0 * x 1 = 1 := by
      simp only [Set.forall_mem_range, gmGaussianPres, map_sub, map_mul, map_one]
      simp only [coe_eval₂Hom, eval₂_X, sub_eq_zero]
      exact ⟨fun h => h 0, fun h _ => h⟩
    rw [e]
    have h0 : (1 : BaseChange gaussianAlgData f).coord 0 = 1 := map_one f
    have h1 : (1 : BaseChange gaussianAlgData f).coord 1 = 0 := map_zero f
    change _ ↔ (x 0).coord 0 * (x 1).coord 0 - (x 0).coord 1 * (x 1).coord 1 = 1 ∧
      (x 0).coord 0 * (x 1).coord 1 + (x 0).coord 1 * (x 1).coord 0 = 0
    rw [← (mulG _ _).1, ← (mulG _ _).2, ← h0, ← h1]
    constructor
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩
    · intro h
      apply congrArg BaseChange.mk
      funext i
      fin_cases i
      · exact h.1
      · exact h.2)))

def four : Fin 4 → {x : Quad ℤ // good x} :=
  ![⟨(1,0,1,0), by unfold good; decide⟩, ⟨(-1,0,-1,0), by unfold good; decide⟩,
    ⟨(0,1,0,-1), by unfold good; decide⟩, ⟨(0,-1,0,1), by unfold good; decide⟩]

lemma fourBij : Function.Bijective four := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨⟨a,b,c,d⟩,h⟩
    change a*c-b*d = 1 ∧ a*d+b*c = 0 at h
    have hn : (a^2+b^2)*(c^2+d^2) = 1 := by
      calc
        _ = (a*c-b*d)^2+(a*d+b*c)^2 := by ring
        _ = 1 := by rw [h.1,h.2]; norm_num
    have hp : 0 < c^2+d^2 := by
      by_contra! hh
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a^2+b^2 by positivity) hh]
    have hl : a^2+b^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ a^2+b^2 by positivity) (show 0 ≤ c^2+d^2-1 by omega)]
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    interval_cases a <;> interval_cases b <;> (try norm_num at hl) <;> norm_num at h
    all_goals first
      | exact ⟨0, Subtype.ext (by change ((1,0,1,0) : Quad ℤ) = _; simp; omega)⟩
      | exact ⟨1, Subtype.ext (by change ((-1,0,-1,0) : Quad ℤ) = _; simp; omega)⟩
      | exact ⟨2, Subtype.ext (by change ((0,1,0,-1) : Quad ℤ) = _; simp; omega)⟩
      | exact ⟨3, Subtype.ext (by change ((0,-1,0,1) : Quad ℤ) = _; simp; omega)⟩

abbrev F := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)
def iso : F ≃+* ZMod 2 := Int.quotientSpanEquivZMod 2

def reduceQuad : {x : Quad F // good x} ≃ {x : Quad (ZMod 2) // good x} :=
  Equiv.subtypeEquiv (iso.toEquiv.prodCongr (iso.toEquiv.prodCongr
    (iso.toEquiv.prodCongr iso.toEquiv))) (by
      rintro ⟨a,b,c,d⟩
      change _ ↔ iso a * iso c - iso b * iso d = 1 ∧ iso a * iso d + iso b * iso c = 0
      rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← map_mul, ← map_add,
        ← map_one iso, ← map_zero iso, iso.injective.eq_iff, iso.injective.eq_iff]
      rfl)

def two : Fin 2 → {x : Quad (ZMod 2) // good x} :=
  ![⟨(1,0,1,0), by unfold good; decide⟩, ⟨(0,1,0,1), by unfold good; decide⟩]

lemma twoBij : Function.Bijective two := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨x,h⟩
    have e : ∀ x : Quad (ZMod 2), good x → ∃ i, (two i).val = x := by
      unfold Quad good
      decide
    obtain ⟨i,hi⟩ := e x h
    exact ⟨i,Subtype.ext hi⟩

lemma gmRel (k : Fin 2) :
    weilRel gaussianAlgData gmGaussianPres 0 k =
    let c : ℤ →+* MvPolynomial (Fin 2 × Fin 2) ℤ := C
    let y : Fin 2 → BaseChange gaussianAlgData c := fun i => ⟨fun l => X (i,l)⟩
    (y 0 * y 1).coord k - c (gaussianAlgData.oneCoord k) := by
  let c : ℤ →+* MvPolynomial (Fin 2 × Fin 2) ℤ := C
  let y : Fin 2 → BaseChange gaussianAlgData c := fun i => ⟨fun l => X (i,l)⟩
  change (eval₂Hom (baseChangeMap gaussianAlgData c) y (X 0 * X 1 - 1)).coord k = _
  rw [map_sub, map_mul, map_one]
  simp only [coe_eval₂Hom, eval₂_X, sub_eq_add_neg]
  rfl

end
end OMA.Aux_mo_385322

open OMA.S_mo_385322 OMA.Aux_mo_385322 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_385322.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ d m r E P
    refine ⟨fun _ _ ψ => adj E P ψ, ?_⟩
    intro B₁ B₂ _ _ ψ₁ ψ₂ h hc a
    exact natural E P ψ₂ ψ₁ h hc a
  · intro D _ d E m r n t P Q φ hp
    exact functorial E P Q φ hp
  · intro F2 mod2
    refine ⟨?_, ?_, ⟨(gauss (RingHom.id ℤ)).trans (Equiv.ofBijective four fourBij).symm⟩,
      ⟨(gauss mod2).trans (reduceQuad.trans (Equiv.ofBijective two twoBij).symm)⟩⟩
    · intro eps
      constructor
      · intro h
        have he : iso 1 = iso 0 := congrArg (fun x => iso (x.coord 0)) h
        rw [map_one, map_zero] at he
        exact one_ne_zero he
      · apply congrArg BaseChange.mk
        funext k
        have e (i : Fin 2) : eps.coord i = 1 := rfl
        fin_cases k
        · change (eps*eps).coord 0 = 0
          rw [(mulG _ _).1, e, sub_self]
        · change (eps*eps).coord 1 = 0
          rw [(mulG _ _).2, e, one_mul]
          apply iso.injective
          rw [map_add, map_one, map_zero]
          decide
    · change weilRel gaussianAlgData gmGaussianPres 0 0 = _ ∧
        weilRel gaussianAlgData gmGaussianPres 0 1 = _
      rw [gmRel, gmRel]
      dsimp only
      rw [(mulG _ _).1, (mulG _ _).2]
      have h0 : gaussianAlgData.oneCoord 0 = 1 := rfl
      have h1 : gaussianAlgData.oneCoord 1 = 0 := rfl
      rw [h0, h1, map_one, map_zero, sub_zero]
      exact ⟨rfl,rfl⟩
