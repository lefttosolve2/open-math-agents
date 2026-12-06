import OMAStatements.S_mo_391970
import Mathlib

/-!
Disproof of https://mathoverflow.net/questions/391970:
We take `A_•` to be the constant simplicial ring `ℤ` and `B_• = ℤ ⊕ W_•` (square-zero extension),
where `W_• = Γ₀(C)` is the Dold-Kan simplicial abelian group associated to the acyclic chain complex
`C : ⋯ → 0 → ℤ ─(×2)→ ℤ ─(mod 2)→ ℤ/2ℤ → 0`.
Then `A_• → B_•` is a quasi-isomorphism (since `H_*(W_•) = 0`), while `H_2(Ω^1_{B_•/A_•})` has a
nonzero quotient `ℤ/4ℤ` detected by an explicit `ℤ`-linear functional `φ : Ω^1_{B_2/ℤ} →+ ZMod 4`.
-/

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan

namespace OMA.P_mo_391970

open OMA.S_mo_391970

/-! ## Part 1: Acyclic chain complex `C` and `W = Γ₀.obj C` -/

def CX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (ZMod 2)
  | 1 => AddCommGrpCat.of ℤ
  | 2 => AddCommGrpCat.of ℤ
  | _ + 3 => AddCommGrpCat.of PUnit

def Cd : (i j : ℕ) → CX i ⟶ CX j
  | 2, 1 => AddCommGrpCat.ofHom (2 • AddMonoidHom.id ℤ)
  | 1, 0 => AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  | _, _ => 0

def C : ChainComplex AddCommGrpCat.{0} ℕ where
  X := CX
  d := Cd
  shape i j hij := by
    change ¬ (j + 1 = i) at hij
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    all_goals first | rfl | exact absurd rfl hij
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    rcases k with _ | _ | k
    · ext (x : ℤ)
      change ((2 * x : ℤ) : ZMod 2) = 0
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    · rw [show Cd (1 + 1 + 1) (1 + 1) = 0 from rfl, Limits.zero_comp]
    · rw [show Cd (k + 2 + 1 + 1) (k + 2 + 1) = 0 from rfl, Limits.zero_comp]

lemma C_exact (n : ℕ) : C.ExactAt n := by
  rcases n with _ | _ | _ | n
  · rw [C.exactAt_iff' 1 0 0
      ((ComplexShape.down ℕ).prev_eq' (rfl : (ComplexShape.down ℕ).Rel 1 0))
      ((ComplexShape.down ℕ).next_eq_self 0 (fun h => Nat.succ_ne_zero _ h)),
      ShortComplex.ab_exact_iff]
    intro (x : ZMod 2) _
    refine ⟨(x.val : ℤ), ?_⟩
    change Int.castAddHom (ZMod 2) (x.val : ℤ) = x
    simp
  · rw [C.exactAt_iff' 2 1 0
      ((ComplexShape.down ℕ).prev_eq' (rfl : (ComplexShape.down ℕ).Rel 2 1))
      ((ComplexShape.down ℕ).next_eq' (rfl : (ComplexShape.down ℕ).Rel 1 0)),
      ShortComplex.ab_exact_iff]
    intro (x : ℤ) hx
    change Int.castAddHom (ZMod 2) x = 0 at hx
    rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    rcases hx with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change (2 • AddMonoidHom.id ℤ) k = 2 * k
    simp
  · rw [C.exactAt_iff' 3 2 1
      ((ComplexShape.down ℕ).prev_eq' (rfl : (ComplexShape.down ℕ).Rel 3 2))
      ((ComplexShape.down ℕ).next_eq' (rfl : (ComplexShape.down ℕ).Rel 2 1)),
      ShortComplex.ab_exact_iff]
    intro (x : ℤ) hx
    change (2 • AddMonoidHom.id ℤ) x = 0 at hx
    rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero] at hx
    rcases hx with h2 | rfl
    · exact absurd h2 (by decide)
    · exact ⟨PUnit.unit, rfl⟩
  · rw [C.exactAt_iff' (n + 4) (n + 3) (n + 2)
      ((ComplexShape.down ℕ).prev_eq' (rfl : (ComplexShape.down ℕ).Rel (n + 4) (n + 3)))
      ((ComplexShape.down ℕ).next_eq' (rfl : (ComplexShape.down ℕ).Rel (n + 3) (n + 2))),
      ShortComplex.ab_exact_iff]
    intro (x : PUnit) _
    cases x
    exact ⟨PUnit.unit, rfl⟩

lemma C_homology_isZero (n : ℕ) : Limits.IsZero (C.homology n) :=
  (C.exactAt_iff_isZero_homology n).mp (C_exact n)

noncomputable abbrev W : SimplicialObject AddCommGrpCat.{0} := Γ₀.obj C

lemma W_homology_isZero (n : ℕ) :
    Limits.IsZero (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj W).homology n) := by
  let K := (alternatingFaceMapComplex AddCommGrpCat.{0}).obj W
  let e := N₁Γ₀.app C
  have hcomp : e.hom.f ≫ e.inv.f = PInfty (X := W) := by
    rw [← Idempotents.Karoubi.comp_f, e.hom_inv_id]
    exact N₁_obj_p W
  have hid : HomologicalComplex.homologyMap e.hom.f n ≫
      HomologicalComplex.homologyMap e.inv.f n = 𝟙 (K.homology n) := by
    rw [← HomologicalComplex.homologyMap_comp, hcomp]
    have hho := Homotopy.homologyMap_eq (homotopyPInftyToId W) n
    change HomologicalComplex.homologyMap PInfty n =
      HomologicalComplex.homologyMap (𝟙 K) n at hho
    rwa [HomologicalComplex.homologyMap_id] at hho
  have hsm : IsSplitMono (HomologicalComplex.homologyMap e.hom.f n) :=
    IsSplitMono.mk' ⟨HomologicalComplex.homologyMap e.inv.f n, hid⟩
  have hmono : Mono (HomologicalComplex.homologyMap e.hom.f n) :=
    @IsSplitMono.mono _ _ _ _ (HomologicalComplex.homologyMap e.hom.f n) hsm
  exact @Limits.IsZero.of_mono _ _ _ _ _ (HomologicalComplex.homologyMap e.hom.f n) hmono
    (C_homology_isZero n)

/-! ## Part 2: Square-zero extension `ℤ ⊕ W` and quasi-isomorphism `A ⟶ B` -/

structure SqZero (M : Type 0) where
  fst : ℤ
  snd : M

private lemma SqZero.ext {M : Type 0} {x y : SqZero M}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; subst h1; subst h2; rfl

section SqZeroRing

variable {M : Type 0} [AddCommGroup M]

instance : Zero (SqZero M) := ⟨⟨0, 0⟩⟩
instance : One (SqZero M) := ⟨⟨1, 0⟩⟩
instance : Add (SqZero M) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (SqZero M) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (SqZero M) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (SqZero M) := ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

@[simp] lemma sqZero_zero_fst : (0 : SqZero M).fst = 0 := rfl
@[simp] lemma sqZero_zero_snd : (0 : SqZero M).snd = 0 := rfl
@[simp] lemma sqZero_one_fst : (1 : SqZero M).fst = 1 := rfl
@[simp] lemma sqZero_one_snd : (1 : SqZero M).snd = 0 := rfl
@[simp] lemma sqZero_add_fst (x y : SqZero M) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma sqZero_add_snd (x y : SqZero M) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma sqZero_neg_fst (x : SqZero M) : (-x).fst = -x.fst := rfl
@[simp] lemma sqZero_neg_snd (x : SqZero M) : (-x).snd = -x.snd := rfl
@[simp] lemma sqZero_sub_fst (x y : SqZero M) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sqZero_sub_snd (x y : SqZero M) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma sqZero_mul_fst (x y : SqZero M) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma sqZero_mul_snd (x y : SqZero M) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

instance : CommRing (SqZero M) where
  add := (· + ·)
  add_assoc a b c := by apply SqZero.ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply SqZero.ext <;> simp
  add_zero a := by apply SqZero.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply SqZero.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply SqZero.ext <;> simp
  add_comm a b := by apply SqZero.ext <;> simp [add_comm]
  mul := (· * ·)
  mul_assoc a b c := by
    apply SqZero.ext
    · simp [mul_assoc]
    · simp only [sqZero_mul_fst, sqZero_mul_snd, smul_add, ← mul_zsmul]
      rw [mul_comm c.fst a.fst, mul_comm c.fst b.fst]
      abel
  one := 1
  one_mul a := by apply SqZero.ext <;> simp
  mul_one a := by apply SqZero.ext <;> simp
  zero_mul a := by apply SqZero.ext <;> simp
  mul_zero a := by apply SqZero.ext <;> simp
  left_distrib a b c := by
    apply SqZero.ext
    · simp [mul_add]
    · simp only [sqZero_mul_snd, sqZero_add_fst, sqZero_add_snd, smul_add, add_zsmul]
      abel
  right_distrib a b c := by
    apply SqZero.ext
    · simp [add_mul]
    · simp only [sqZero_mul_snd, sqZero_add_fst, sqZero_add_snd, smul_add, add_zsmul]
      abel
  mul_comm a b := by
    apply SqZero.ext
    · simp [mul_comm]
    · simp only [sqZero_mul_snd]
      abel

end SqZeroRing

def sqZeroMap {M N : AddCommGrpCat.{0}} (g : M ⟶ N) : SqZero M →+* SqZero N where
  toFun x := ⟨x.fst, g.hom x.snd⟩
  map_one' := by apply SqZero.ext <;> simp
  map_mul' x y := by
    apply SqZero.ext
    · simp
    · simp only [sqZero_mul_snd, map_add, map_zsmul]
  map_zero' := by apply SqZero.ext <;> simp
  map_add' x y := by apply SqZero.ext <;> simp

def sqZeroFunctor : AddCommGrpCat.{0} ⥤ CommRingCat.{0} where
  obj M := CommRingCat.of (SqZero M)
  map g := CommRingCat.ofHom (sqZeroMap g)
  map_id M := by ext x; apply SqZero.ext <;> rfl
  map_comp g h := by ext x; apply SqZero.ext <;> rfl

def sqZeroInl (M : Type 0) [AddCommGroup M] : ℤ →+* SqZero M where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply SqZero.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply SqZero.ext <;> simp

abbrev A_simplicial : SimplicialObject CommRingCat.{0} :=
  (CategoryTheory.Functor.const _).obj (CommRingCat.of ℤ)

noncomputable def B_simplicial : SimplicialObject CommRingCat.{0} :=
  W ⋙ sqZeroFunctor

noncomputable def f_simplicial : A_simplicial ⟶ B_simplicial where
  app n := CommRingCat.ofHom (sqZeroInl (W.obj n))
  naturality x y g := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (SqZero.ext rfl (map_zero (W.map g).hom).symm :
      (A_simplicial.map g ≫ CommRingCat.ofHom (sqZeroInl (W.obj y))).hom a =
      (CommRingCat.ofHom (sqZeroInl (W.obj x)) ≫ B_simplicial.map g).hom a)

private noncomputable abbrev algB (n : ℕ) :
    Algebra (A_simplicial.obj (Opposite.op (SimplexCategory.mk n)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk n))) :=
  (f_simplicial.app (Opposite.op (SimplexCategory.mk n))).hom.toAlgebra

private noncomputable abbrev bElem {n : ℕ} (a : ℤ)
    (w : W.obj (Opposite.op (SimplexCategory.mk n))) :
    B_simplicial.obj (Opposite.op (SimplexCategory.mk n)) :=
  (⟨a, w⟩ : SqZero (W.obj (Opposite.op (SimplexCategory.mk n))))

private def projHom (M : AddCommGrpCat.{0}) :
    forgetCommRingToAddCommGrp.obj (sqZeroFunctor.obj M) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom
    { toFun := fun x => x.fst
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private def inrHom (M : AddCommGrpCat.{0}) :
    M ⟶ forgetCommRingToAddCommGrp.obj (sqZeroFunctor.obj M) :=
  AddCommGrpCat.ofHom
    { toFun := fun w => ⟨0, w⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private def sndHom (M : AddCommGrpCat.{0}) :
    forgetCommRingToAddCommGrp.obj (sqZeroFunctor.obj M) ⟶ M :=
  AddCommGrpCat.ofHom
    { toFun := fun x => x.snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private noncomputable def p_ab :
    B_simplicial ⋙ forgetCommRingToAddCommGrp ⟶ A_simplicial ⋙ forgetCommRingToAddCommGrp where
  app n := projHom (W.obj n)
  naturality _ _ _ := rfl

private noncomputable def i_W :
    W ⟶ B_simplicial ⋙ forgetCommRingToAddCommGrp where
  app n := inrHom (W.obj n)
  naturality _ _ _ := rfl

private noncomputable def q_W :
    B_simplicial ⋙ forgetCommRingToAddCommGrp ⟶ W where
  app n := sndHom (W.obj n)
  naturality _ _ _ := rfl

lemma f_isQuasiIso : isQuasiIso f_simplicial := by
  rw [isQuasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let f_ab := CategoryTheory.Functor.whiskerRight f_simplicial forgetCommRingToAddCommGrp
  let f_ch := (alternatingFaceMapComplex AddCommGrpCat.{0}).map f_ab
  let p_ch := (alternatingFaceMapComplex AddCommGrpCat.{0}).map p_ab
  let i_ch := (alternatingFaceMapComplex AddCommGrpCat.{0}).map i_W
  let q_ch := (alternatingFaceMapComplex AddCommGrpCat.{0}).map q_W
  have h1 : f_ab ≫ p_ab = 𝟙 _ := by
    ext n x
    rfl
  have h2 : p_ab ≫ f_ab + q_W ≫ i_W = 𝟙 _ := by
    ext n : 2
    apply AddMonoidHom.ext
    intro x
    rcases x with ⟨a, w⟩
    change (⟨a, (0 : W.obj n)⟩ : SqZero (W.obj n)) + ⟨0, w⟩ = ⟨a, w⟩
    apply SqZero.ext <;> simp
  have h1' : HomologicalComplex.homologyMap f_ch n ≫
      HomologicalComplex.homologyMap p_ch n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp, h1,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  have h2_ch : p_ch ≫ f_ch + q_ch ≫ i_ch = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add, h2, CategoryTheory.Functor.map_id]
  have h2' : HomologicalComplex.homologyMap p_ch n ≫ HomologicalComplex.homologyMap f_ch n +
      HomologicalComplex.homologyMap q_ch n ≫ HomologicalComplex.homologyMap i_ch n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add, h2_ch, HomologicalComplex.homologyMap_id]
  have hq0 : HomologicalComplex.homologyMap q_ch n = 0 :=
    (W_homology_isZero n).eq_of_tgt _ 0
  rw [hq0, Limits.zero_comp, add_zero] at h2'
  exact ⟨⟨HomologicalComplex.homologyMap p_ch n, h1', h2'⟩⟩

/-! ## Part 3: Explicit cycle `z` and `ZMod 4` obstruction on `Ω^1_{B_•/A_•}` -/

private noncomputable abbrev idxMk {k n : ℕ} (e : SimplexCategory.mk n ⟶ SimplexCategory.mk k)
    [Epi e] : SimplicialObject.Splitting.IndexSet (Opposite.op (SimplexCategory.mk n)) :=
  SimplicialObject.Splitting.IndexSet.mk e

private noncomputable def wInj {k n : ℕ} (e : SimplexCategory.mk n ⟶ SimplexCategory.mk k)
    [Epi e] : CX k ⟶ W.obj (Opposite.op (SimplexCategory.mk n)) :=
  ((Γ₀.splitting C).cofan (Opposite.op (SimplexCategory.mk n))).inj (idxMk e)

-- Concrete epimorphisms [2] ↠ [1], [2] ↠ [2], [1] ↠ [1], [2] ↠ [0], [1] ↠ [0]:
private def e21_a : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩
private def e21_b : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩
private def e22 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 2 := 𝟙 (SimplexCategory.mk 2)
private def e11 : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 1 := 𝟙 (SimplexCategory.mk 1)
private def e20 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨![0, 0, 0], by decide⟩
private def e10 : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨![0, 0], by decide⟩

private instance : Epi e21_a := by
  rw [SimplexCategory.epi_iff_surjective]
  decide
private instance : Epi e21_b := by
  rw [SimplexCategory.epi_iff_surjective]
  decide
private instance : Epi e22 := inferInstanceAs (Epi (𝟙 (SimplexCategory.mk 2)))
private instance : Epi e11 := inferInstanceAs (Epi (𝟙 (SimplexCategory.mk 1)))
private instance : Epi e20 := by
  rw [SimplexCategory.epi_iff_surjective]
  decide
private instance : Epi e10 := by
  rw [SimplexCategory.epi_iff_surjective]
  decide

private noncomputable def v1 : W.obj (Opposite.op (SimplexCategory.mk 2)) :=
  (wInj e21_a).hom (1 : ℤ)

private noncomputable def v3 : W.obj (Opposite.op (SimplexCategory.mk 2)) :=
  (wInj e22).hom (1 : ℤ)

private noncomputable def w11 : W.obj (Opposite.op (SimplexCategory.mk 1)) :=
  (wInj e11).hom (1 : ℤ)

private lemma map_on_summand_apply {k n m : ℕ}
    (e : SimplexCategory.mk n ⟶ SimplexCategory.mk k) [Epi e]
    (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {k' : ℕ} (e' : SimplexCategory.mk m ⟶ SimplexCategory.mk k') [Epi e']
    (i : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) [hi : Mono i]
    (fac : e' ≫ i = θ ≫ e) (x : CX k) :
    (W.map θ.op).hom ((wInj e).hom x) = (wInj e').hom ((Γ₀.Obj.Termwise.mapMono C i).hom x) := by
  have h := @Γ₀.Obj.map_on_summand _ _ _ C _ (Opposite.op (SimplexCategory.mk n))
    (Opposite.op (SimplexCategory.mk m)) (SimplicialObject.Splitting.IndexSet.mk e) θ.op
    (SimplexCategory.mk k') e' i _ hi fac
  have hpt := congrArg (fun f => f.hom x) h
  dsimp [W, wInj, idxMk] at hpt ⊢
  exact hpt

private lemma w_delta0_v1 : W.δ 0 v1 = w11 := by
  have fac : e11 ≫ 𝟙 (SimplexCategory.mk 1) = SimplexCategory.δ (0 : Fin 3) ≫ e21_a := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have h := map_on_summand_apply e21_a (SimplexCategory.δ 0) e11 (𝟙 _) fac (1 : ℤ)
  change (W.map (SimplexCategory.δ 0).op).hom v1 = w11
  rw [v1, h, Γ₀.Obj.Termwise.mapMono_id]
  rfl

private lemma w_delta0_v3 : W.δ 0 v3 = (2 : ℤ) • w11 := by
  have fac : e11 ≫ SimplexCategory.δ (0 : Fin 3) = SimplexCategory.δ (0 : Fin 3) ≫ e22 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have h := map_on_summand_apply e22 (SimplexCategory.δ 0) e11 (SimplexCategory.δ 0) fac (1 : ℤ)
  rw [Γ₀.Obj.Termwise.mapMono_δ₀] at h
  change (W.map (SimplexCategory.δ 0).op).hom v3 = (2 : ℤ) • w11
  rw [v3, h]
  have hd : (C.d 2 1).hom (1 : ℤ) = (2 : ℤ) := by
    change (2 • AddMonoidHom.id ℤ) (1 : ℤ) = 2
    simp
  dsimp only [CX] at hd ⊢
  rw [hd]
  change (wInj e11).hom ((1 : ℤ) + (1 : ℤ)) = (2 : ℤ) • (wInj e11).hom (1 : ℤ)
  have hadd : (wInj e11).hom ((1 : ℤ) + (1 : ℤ)) =
      (wInj e11).hom (1 : ℤ) + (wInj e11).hom (1 : ℤ) :=
    AddMonoidHom.map_add (wInj e11).hom (1 : ℤ) (1 : ℤ)
  rw [hadd, ← two_zsmul]

private lemma w_delta1_v3 : W.δ 1 v3 = 0 := by
  have fac : e11 ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.δ (1 : Fin 3) ≫ e22 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have h := map_on_summand_apply e22 (SimplexCategory.δ 1) e11 (SimplexCategory.δ 1) fac (1 : ℤ)
  have hne : SimplexCategory.mk 2 ≠ SimplexCategory.mk 1 := fun h =>
    absurd (congrArg SimplexCategory.len h) (by decide)
  have hnot : ¬ Isδ₀ (SimplexCategory.δ (1 : Fin 3)) := by
    rintro ⟨_, h0⟩
    exact h0 rfl
  rw [Γ₀.Obj.Termwise.mapMono_eq_zero C (SimplexCategory.δ 1) hne hnot] at h
  change (W.map (SimplexCategory.δ 1).op).hom v3 = 0
  rw [v3, h]
  change (wInj e11).hom 0 = 0
  exact map_zero _

private lemma w_delta2_v1 : W.δ 2 v1 = 0 := by
  have fac : e10 ≫ SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ (2 : Fin 3) ≫ e21_a := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have h := map_on_summand_apply e21_a (SimplexCategory.δ 2) e10 (SimplexCategory.δ 1) fac (1 : ℤ)
  have hne : SimplexCategory.mk 1 ≠ SimplexCategory.mk 0 := fun h =>
    absurd (congrArg SimplexCategory.len h) (by decide)
  have hnot : ¬ Isδ₀ (SimplexCategory.δ (1 : Fin 2)) := by
    rintro ⟨_, h0⟩
    exact h0 rfl
  rw [Γ₀.Obj.Termwise.mapMono_eq_zero C (SimplexCategory.δ 1) hne hnot] at h
  change (W.map (SimplexCategory.δ 2).op).hom v1 = 0
  rw [v1, h]
  change (wInj e10).hom 0 = 0
  exact map_zero _

private lemma kaehlerHom_D {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (x : B.obj m) :
    let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
    let _ : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
    (kaehlerAddHom f g) (KaehlerDifferential.D (A.obj m) (B.obj m) x) =
      KaehlerDifferential.D (A.obj n) (B.obj n) ((B.map g).hom x) := by
  let _ : Algebra (A.obj m) (A.obj n) := (A.map g).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
  let _ : Algebra (B.obj m) (B.obj n) := (B.map g).hom.toAlgebra
  let _ : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj n) := (A.map g ≫ f.app n).hom.toAlgebra
  have _ : IsScalarTower (A.obj m) (A.obj n) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun y =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) y
  exact KaehlerDifferential.map_D (A.obj m) (A.obj n) (B.obj m) (B.obj n) x

private lemma kaehlerHom_smul {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (r : B.obj m)
    (x : @KaehlerDifferential (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra)) :
    (kaehlerAddHom f g) (r • x) = ((B.map g).hom r) • (kaehlerAddHom f g x) := by
  let _ : Algebra (A.obj m) (A.obj n) := (A.map g).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
  let _ : Algebra (B.obj m) (B.obj n) := (B.map g).hom.toAlgebra
  let _ : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj n) := (A.map g ≫ f.app n).hom.toAlgebra
  have _ : IsScalarTower (A.obj m) (A.obj n) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun y =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) y
  exact (KaehlerDifferential.map (A.obj m) (A.obj n) (B.obj m) (B.obj n)).map_smulₛₗ r x

private noncomputable def z_cycle :
    ↑((kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 2))) :=
  letI := algB 2
  (bElem 0 v1) • KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 2)))
    (B_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) (bElem 0 v3)

private lemma kaehler_delta_smul_D {n : ℕ} (i : Fin (n + 2))
    (r b : B_simplicial.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    let _ := algB (n + 1)
    let _ := algB n
    ((kaehlerSimplicial f_simplicial).δ i).hom
        (r • KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk (n + 1))))
          (B_simplicial.obj (Opposite.op (SimplexCategory.mk (n + 1)))) b) =
      (bElem r.fst (W.δ i r.snd)) •
        KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk n)))
          (B_simplicial.obj (Opposite.op (SimplexCategory.mk n))) (bElem b.fst (W.δ i b.snd)) := by
  let _ := algB (n + 1)
  let _ := algB n
  change (kaehlerAddHom f_simplicial (SimplexCategory.δ i).op)
      (r • KaehlerDifferential.D _ _ b) = _
  rw [kaehlerHom_smul, kaehlerHom_D]
  rfl

private lemma d2_z_eq_zero :
    (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f_simplicial)).d 2 1).hom
      z_cycle = 0 := by
  let _ := algB 1
  rw [alternatingFaceMapComplex_obj_d]
  change (∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ) •
      (kaehlerSimplicial f_simplicial).δ i)).hom z_cycle = 0
  rw [Fin.sum_univ_three]
  simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul, AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply]
  have hd0 : ((kaehlerSimplicial f_simplicial).δ 0).hom z_cycle = 0 := by
    have hk := kaehler_delta_smul_D (n := 1) 0 (bElem 0 v1) (bElem 0 v3)
    dsimp only [Nat.reduceAdd, bElem] at hk
    have hw3 : W.δ 0 v3 = w11 + w11 := by rw [w_delta0_v3, two_zsmul]
    rw [z_cycle, hk, w_delta0_v1, hw3]
    have hmul : (bElem 0 w11) * (bElem 0 w11) = 0 :=
      SqZero.ext rfl (by change (0 : ℤ) • w11 + (0 : ℤ) • w11 = 0; simp)
    have hD : KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 1)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 1)))
        ((bElem 0 w11) * (bElem 0 w11)) = 0 := by
      rw [hmul, map_zero]
    rw [Derivation.leibniz] at hD
    have h2 : bElem 0 (w11 + w11) = bElem 0 w11 + bElem 0 w11 :=
      SqZero.ext rfl rfl
    change (bElem 0 w11) • KaehlerDifferential.D _ _ (bElem 0 (w11 + w11)) = 0
    rw [h2, map_add, smul_add]
    exact hD
  have hd1 : ((kaehlerSimplicial f_simplicial).δ 1).hom z_cycle = 0 := by
    have hk := kaehler_delta_smul_D (n := 1) 1 (bElem 0 v1) (bElem 0 v3)
    dsimp only [Nat.reduceAdd, bElem] at hk
    rw [z_cycle, hk, w_delta1_v3]
    have hD0 : KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 1)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 1))) 0 = 0 := map_zero _
    change (bElem 0 (W.δ 1 v1)) • KaehlerDifferential.D _ _ (bElem 0 0) = 0
    rw [show bElem 0 (0 : W.obj (Opposite.op (SimplexCategory.mk 1))) = 0 from rfl, hD0]
    exact smul_zero _
  have hd2 : ((kaehlerSimplicial f_simplicial).δ 2).hom z_cycle = 0 := by
    have hk := kaehler_delta_smul_D (n := 1) 2 (bElem 0 v1) (bElem 0 v3)
    dsimp only [Nat.reduceAdd, bElem] at hk
    rw [z_cycle, hk, w_delta2_v1]
    have h0 : bElem 0 (0 : W.obj (Opposite.op (SimplexCategory.mk 1))) = 0 := rfl
    change (bElem 0 0) • KaehlerDifferential.D _ _ _ = 0
    rw [h0]
    exact zero_smul _ _
  rw [hd0, hd1, hd2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

-- Coordinates on `W_2`
private noncomputable def coord1_fn
    (A : SimplicialObject.Splitting.IndexSet (Opposite.op (SimplexCategory.mk 2))) :
    CX A.fst.unop.len ⟶ AddCommGrpCat.of ℤ :=
  if h : A.fst.unop.len = 1 then
    if (A.e.toOrderHom 1 : ℕ) = 0 then eqToHom (congrArg CX h) else 0
  else 0

private noncomputable def coord2_fn
    (A : SimplicialObject.Splitting.IndexSet (Opposite.op (SimplexCategory.mk 2))) :
    CX A.fst.unop.len ⟶ AddCommGrpCat.of ℤ :=
  if h : A.fst.unop.len = 1 then
    if (A.e.toOrderHom 1 : ℕ) = 1 then eqToHom (congrArg CX h) else 0
  else 0

private noncomputable def coord3_fn
    (A : SimplicialObject.Splitting.IndexSet (Opposite.op (SimplexCategory.mk 2))) :
    CX A.fst.unop.len ⟶ AddCommGrpCat.of ℤ :=
  if h : A.fst.unop.len = 2 then eqToHom (congrArg CX h) else 0

private noncomputable def coord1_W2 : W.obj (Opposite.op (SimplexCategory.mk 2)) ⟶ AddCommGrpCat.of ℤ :=
  (Γ₀.splitting C).desc (Opposite.op (SimplexCategory.mk 2)) coord1_fn

private noncomputable def coord2_W2 : W.obj (Opposite.op (SimplexCategory.mk 2)) ⟶ AddCommGrpCat.of ℤ :=
  (Γ₀.splitting C).desc (Opposite.op (SimplexCategory.mk 2)) coord2_fn

private noncomputable def coord3_W2 : W.obj (Opposite.op (SimplexCategory.mk 2)) ⟶ AddCommGrpCat.of ℤ :=
  (Γ₀.splitting C).desc (Opposite.op (SimplexCategory.mk 2)) coord3_fn

private lemma coord_inj_eq_zero_len0
    (e : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 0) [Epi e] (x : CX 0) :
    coord1_W2.hom ((wInj e).hom x) = 0 ∧
      coord2_W2.hom ((wInj e).hom x) = 0 ∧
      coord3_W2.hom ((wInj e).hom x) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hι : wInj e ≫ coord1_W2 = coord1_fn (idxMk e) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord1_fn (idxMk e)
    dsimp only [coord1_fn] at hι
    rw [dif_neg (show (idxMk e).fst.unop.len ≠ 1 from by change (0 : ℕ) ≠ 1; decide)] at hι
    change (wInj e ≫ coord1_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e ≫ coord2_W2 = coord2_fn (idxMk e) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord2_fn (idxMk e)
    dsimp only [coord2_fn] at hι
    rw [dif_neg (show (idxMk e).fst.unop.len ≠ 1 from by change (0 : ℕ) ≠ 1; decide)] at hι
    change (wInj e ≫ coord2_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e ≫ coord3_W2 = coord3_fn (idxMk e) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord3_fn (idxMk e)
    dsimp only [coord3_fn] at hι
    rw [dif_neg (show (idxMk e).fst.unop.len ≠ 2 from by change (0 : ℕ) ≠ 2; decide)] at hι
    change (wInj e ≫ coord3_W2).hom x = 0
    rw [hι]
    rfl

private lemma coord_inj_e21_a (x : ℤ) :
    coord1_W2.hom ((wInj e21_a).hom x) = x ∧
      coord2_W2.hom ((wInj e21_a).hom x) = 0 ∧
      coord3_W2.hom ((wInj e21_a).hom x) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hι : wInj e21_a ≫ coord1_W2 = coord1_fn (idxMk e21_a) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord1_fn (idxMk e21_a)
    dsimp only [coord1_fn] at hι
    rw [dif_pos (show (idxMk e21_a).fst.unop.len = 1 from rfl),
      if_pos (show ((idxMk e21_a).e.toOrderHom 1 : ℕ) = 0 from rfl)] at hι
    change (wInj e21_a ≫ coord1_W2).hom x = x
    rw [hι]
    erw [eqToHom_refl]
    rfl
  · have hι : wInj e21_a ≫ coord2_W2 = coord2_fn (idxMk e21_a) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord2_fn (idxMk e21_a)
    dsimp only [coord2_fn] at hι
    rw [dif_pos (show (idxMk e21_a).fst.unop.len = 1 from rfl),
      if_neg (show ((idxMk e21_a).e.toOrderHom 1 : ℕ) ≠ 1 from Nat.zero_ne_one)] at hι
    change (wInj e21_a ≫ coord2_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e21_a ≫ coord3_W2 = coord3_fn (idxMk e21_a) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord3_fn (idxMk e21_a)
    dsimp only [coord3_fn] at hι
    rw [dif_neg (show (idxMk e21_a).fst.unop.len ≠ 2 from by decide)] at hι
    change (wInj e21_a ≫ coord3_W2).hom x = 0
    rw [hι]
    rfl

private lemma coord_inj_e21_b (x : ℤ) :
    coord1_W2.hom ((wInj e21_b).hom x) = 0 ∧
      coord2_W2.hom ((wInj e21_b).hom x) = x ∧
      coord3_W2.hom ((wInj e21_b).hom x) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hι : wInj e21_b ≫ coord1_W2 = coord1_fn (idxMk e21_b) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord1_fn (idxMk e21_b)
    dsimp only [coord1_fn] at hι
    rw [dif_pos (show (idxMk e21_b).fst.unop.len = 1 from rfl),
      if_neg (show ((idxMk e21_b).e.toOrderHom 1 : ℕ) ≠ 0 from Nat.one_ne_zero)] at hι
    change (wInj e21_b ≫ coord1_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e21_b ≫ coord2_W2 = coord2_fn (idxMk e21_b) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord2_fn (idxMk e21_b)
    dsimp only [coord2_fn] at hι
    rw [dif_pos (show (idxMk e21_b).fst.unop.len = 1 from rfl),
      if_pos (show ((idxMk e21_b).e.toOrderHom 1 : ℕ) = 1 from rfl)] at hι
    change (wInj e21_b ≫ coord2_W2).hom x = x
    rw [hι]
    erw [eqToHom_refl]
    rfl
  · have hι : wInj e21_b ≫ coord3_W2 = coord3_fn (idxMk e21_b) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord3_fn (idxMk e21_b)
    dsimp only [coord3_fn] at hι
    rw [dif_neg (show (idxMk e21_b).fst.unop.len ≠ 2 from by decide)] at hι
    change (wInj e21_b ≫ coord3_W2).hom x = 0
    rw [hι]
    rfl

private lemma coord_inj_e22 (x : ℤ) :
    coord1_W2.hom ((wInj e22).hom x) = 0 ∧
      coord2_W2.hom ((wInj e22).hom x) = 0 ∧
      coord3_W2.hom ((wInj e22).hom x) = x := by
  refine ⟨?_, ?_, ?_⟩
  · have hι : wInj e22 ≫ coord1_W2 = coord1_fn (idxMk e22) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord1_fn (idxMk e22)
    dsimp only [coord1_fn] at hι
    rw [dif_neg (show (idxMk e22).fst.unop.len ≠ 1 from by decide)] at hι
    change (wInj e22 ≫ coord1_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e22 ≫ coord2_W2 = coord2_fn (idxMk e22) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord2_fn (idxMk e22)
    dsimp only [coord2_fn] at hι
    rw [dif_neg (show (idxMk e22).fst.unop.len ≠ 1 from by decide)] at hι
    change (wInj e22 ≫ coord2_W2).hom x = 0
    rw [hι]
    rfl
  · have hι : wInj e22 ≫ coord3_W2 = coord3_fn (idxMk e22) :=
      (Γ₀.splitting C).ι_desc (Opposite.op (SimplexCategory.mk 2)) coord3_fn (idxMk e22)
    dsimp only [coord3_fn] at hι
    rw [dif_pos (show (idxMk e22).fst.unop.len = 2 from rfl)] at hι
    change (wInj e22 ≫ coord3_W2).hom x = x
    rw [hι]
    erw [eqToHom_refl]
    rfl

private noncomputable def betaFn (w w' : W.obj (Opposite.op (SimplexCategory.mk 2))) : ZMod 4 :=
  ((coord1_W2.hom w * coord2_W2.hom w' - coord2_W2.hom w * coord1_W2.hom w' +
    2 * (coord1_W2.hom w * coord3_W2.hom w' - coord3_W2.hom w * coord1_W2.hom w') : ℤ) : ZMod 4)

private lemma beta_add_left (w₁ w₂ w' : W.obj (Opposite.op (SimplexCategory.mk 2))) :
    betaFn (w₁ + w₂) w' = betaFn w₁ w' + betaFn w₂ w' := by
  simp only [betaFn, map_add, ← Int.cast_add]
  congr 1
  ring

private lemma beta_add_right (w w₁ w₂ : W.obj (Opposite.op (SimplexCategory.mk 2))) :
    betaFn w (w₁ + w₂) = betaFn w w₁ + betaFn w w₂ := by
  simp only [betaFn, map_add, ← Int.cast_add]
  congr 1
  ring

private lemma beta_zsmul_left (a : ℤ) (w w' : W.obj (Opposite.op (SimplexCategory.mk 2))) :
    betaFn (a • w) w' = a • betaFn w w' := by
  simp only [betaFn, map_zsmul, zsmul_eq_mul]
  push_cast
  ring

private lemma beta_zsmul_right (a : ℤ) (w w' : W.obj (Opposite.op (SimplexCategory.mk 2))) :
    betaFn w (a • w') = a • betaFn w w' := by
  simp only [betaFn, map_zsmul, zsmul_eq_mul]
  push_cast
  ring

private lemma beta_skew (w w' : W.obj (Opposite.op (SimplexCategory.mk 2))) :
    betaFn w w' + betaFn w' w = 0 := by
  simp only [betaFn, ← Int.cast_add]
  rw [show (coord1_W2.hom w * coord2_W2.hom w' - coord2_W2.hom w * coord1_W2.hom w' +
      2 * (coord1_W2.hom w * coord3_W2.hom w' - coord3_W2.hom w * coord1_W2.hom w')) +
      (coord1_W2.hom w' * coord2_W2.hom w - coord2_W2.hom w' * coord1_W2.hom w +
      2 * (coord1_W2.hom w' * coord3_W2.hom w - coord3_W2.hom w' * coord1_W2.hom w)) = 0 by ring]
  simp

private lemma beta_v1_v3 : betaFn v1 v3 = 2 := by
  have h1 := coord_inj_e21_a 1
  have h3 := coord_inj_e22 1
  simp only [betaFn, v1, v3, h1.1, h1.2.1, h1.2.2, h3.1, h3.2.1, h3.2.2]
  norm_num

private structure ObstMod (M : Type 0) where
  fst : M
  snd : ZMod 4

private lemma ObstMod.ext {M : Type 0} {x y : ObstMod M}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; subst h1; subst h2; rfl

section ObstModInst

private noncomputable abbrev W₂ := W.obj (Opposite.op (SimplexCategory.mk 2))

noncomputable instance : Zero (ObstMod W₂) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (ObstMod W₂) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
noncomputable instance : Neg (ObstMod W₂) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
noncomputable instance : Sub (ObstMod W₂) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] lemma obstMod_zero_fst : (0 : ObstMod W₂).fst = 0 := rfl
@[simp] lemma obstMod_zero_snd : (0 : ObstMod W₂).snd = 0 := rfl
@[simp] lemma obstMod_add_fst (x y : ObstMod W₂) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma obstMod_add_snd (x y : ObstMod W₂) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma obstMod_neg_fst (x : ObstMod W₂) : (-x).fst = -x.fst := rfl
@[simp] lemma obstMod_neg_snd (x : ObstMod W₂) : (-x).snd = -x.snd := rfl
@[simp] lemma obstMod_sub_fst (x y : ObstMod W₂) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma obstMod_sub_snd (x y : ObstMod W₂) : (x - y).snd = x.snd - y.snd := rfl

noncomputable instance : AddCommGroup (ObstMod W₂) where
  add := (· + ·)
  add_assoc a b c := by apply ObstMod.ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply ObstMod.ext <;> simp
  add_zero a := by apply ObstMod.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply ObstMod.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply ObstMod.ext <;> simp
  add_comm a b := by apply ObstMod.ext <;> simp [add_comm]

noncomputable instance : Module (B_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) (ObstMod W₂) where
  smul r m := ⟨r.fst • m.fst, r.fst • m.snd + betaFn r.snd m.fst⟩
  one_smul m := by
    have hb0 : ∀ y, betaFn 0 y = 0 := fun y => by simpa using beta_zsmul_left 0 0 y
    apply ObstMod.ext
    · change (1 : ℤ) • m.fst = m.fst; simp
    · change (1 : ℤ) • m.snd + betaFn 0 m.fst = m.snd; simp [hb0]
  mul_smul r s m := by
    apply ObstMod.ext
    · change (r.fst * s.fst) • m.fst = r.fst • (s.fst • m.fst); simp [mul_zsmul]
    · change (r.fst * s.fst) • m.snd + betaFn (r.fst • s.snd + s.fst • r.snd) m.fst =
        r.fst • (s.fst • m.snd + betaFn s.snd m.fst) + betaFn r.snd (s.fst • m.fst)
      simp only [mul_zsmul, beta_add_left, beta_zsmul_left, beta_zsmul_right, smul_add]
      abel
  smul_zero r := by
    have hb0 : ∀ x, betaFn x 0 = 0 := fun x => by simpa using beta_zsmul_right 0 x 0
    apply ObstMod.ext
    · change r.fst • (0 : W₂) = 0; simp
    · change r.fst • (0 : ZMod 4) + betaFn r.snd 0 = 0; simp [hb0]
  smul_add r m n := by
    apply ObstMod.ext
    · change r.fst • (m.fst + n.fst) = r.fst • m.fst + r.fst • n.fst; simp [smul_add]
    · change r.fst • (m.snd + n.snd) + betaFn r.snd (m.fst + n.fst) =
        (r.fst • m.snd + betaFn r.snd m.fst) + (r.fst • n.snd + betaFn r.snd n.fst)
      simp only [smul_add, beta_add_right]
      abel
  add_smul r s m := by
    apply ObstMod.ext
    · change (r.fst + s.fst) • m.fst = r.fst • m.fst + s.fst • m.fst; simp [add_zsmul]
    · change (r.fst + s.fst) • m.snd + betaFn (r.snd + s.snd) m.fst =
        (r.fst • m.snd + betaFn r.snd m.fst) + (s.fst • m.snd + betaFn s.snd m.fst)
      simp only [add_zsmul, beta_add_left]
      abel
  zero_smul m := by
    have hb0 : ∀ y, betaFn 0 y = 0 := fun y => by simpa using beta_zsmul_left 0 0 y
    apply ObstMod.ext
    · change (0 : ℤ) • m.fst = 0; simp
    · change (0 : ℤ) • m.snd + betaFn 0 m.fst = 0; simp [hb0]

private noncomputable abbrev instModIntObst :
    Module (A_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) (ObstMod W₂) :=
  @AddCommGroup.toIntModule (ObstMod W₂) inferInstance

private def obstFstHom : ObstMod W₂ →+ W₂ where
  toFun := fun x => x.fst
  map_zero' := obstMod_zero_fst
  map_add' := obstMod_add_fst

private def obstSndHom : ObstMod W₂ →+ ZMod 4 where
  toFun := fun x => x.snd
  map_zero' := obstMod_zero_snd
  map_add' := obstMod_add_snd

private lemma b_sqZeroInl_mul_fst (M : Type 0) [AddCommGroup M] (a : ℤ) (r : SqZero M) :
    (sqZeroInl M a * r).fst = a * r.fst := by
  change (⟨a, (0 : M)⟩ * r).fst = a * r.fst
  simp [sqZero_mul_fst]

private lemma b_sqZeroInl_mul_snd (M : Type 0) [AddCommGroup M] (a : ℤ) (r : SqZero M) :
    (sqZeroInl M a * r).snd = a • r.snd := by
  change (⟨a, (0 : M)⟩ * r).snd = a • r.snd
  simp [sqZero_mul_snd]

private lemma obstTower :
    @IsScalarTower (A_simplicial.obj (Opposite.op (SimplexCategory.mk 2)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) (ObstMod W₂)
      (algB 2).toSMul inferInstance instModIntObst.toSMul := by
  let _ := algB 2
  let _ := instModIntObst
  refine ⟨fun a r m => ?_⟩
  let aZ : ℤ := a
  let aB : B_simplicial.obj (Opposite.op (SimplexCategory.mk 2)) := sqZeroInl W₂ aZ
  let ab : B_simplicial.obj (Opposite.op (SimplexCategory.mk 2)) := ⟨aZ * r.fst, aZ • r.snd⟩
  change (aB * r) • m = aZ • (r • m)
  have ha : aB * r = ab :=
    SqZero.ext (b_sqZeroInl_mul_fst W₂ aZ r) (b_sqZeroInl_mul_snd W₂ aZ r)
  rw [ha]
  apply ObstMod.ext
  · change (ab • m).fst = obstFstHom (aZ • (r • m))
    rw [obstFstHom.map_zsmul]
    change (aZ * r.fst) • m.fst = aZ • (r.fst • m.fst)
    simp [mul_zsmul]
  · change (ab • m).snd = obstSndHom (aZ • (r • m))
    rw [obstSndHom.map_zsmul]
    change (aZ * r.fst) • m.snd + betaFn (aZ • r.snd) m.fst =
      aZ • (r.fst • m.snd + betaFn r.snd m.fst)
    simp only [mul_zsmul, beta_zsmul_left, zsmul_add]

private noncomputable def obstDeriv :
    @Derivation (A_simplicial.obj (Opposite.op (SimplexCategory.mk 2)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) (ObstMod W₂)
      inferInstance inferInstance inferInstance (algB 2) inferInstance instModIntObst :=
  letI := algB 2
  letI := instModIntObst
  letI := obstTower
  { toFun := fun x => ⟨x.snd, 0⟩
    map_add' := fun x y => by apply ObstMod.ext <;> rfl
    map_smul' := fun c x => by
      let cZ : ℤ := c
      let x' : SqZero W₂ := x
      apply ObstMod.ext
      · change (sqZeroInl W₂ cZ * x').snd = obstFstHom (cZ • (⟨x.snd, 0⟩ : ObstMod W₂))
        rw [obstFstHom.map_zsmul]
        exact b_sqZeroInl_mul_snd W₂ cZ x'
      · change (0 : ZMod 4) = obstSndHom (cZ • (⟨x.snd, 0⟩ : ObstMod W₂))
        rw [obstSndHom.map_zsmul]
        change (0 : ZMod 4) = cZ • (0 : ZMod 4)
        simp
    map_one_eq_zero' := rfl
    leibniz' := fun x y => by
      have hx : x • (⟨y.snd, 0⟩ : ObstMod W₂) = ⟨x.fst • y.snd, betaFn x.snd y.snd⟩ := by
        apply ObstMod.ext
        · change x.fst • y.snd = x.fst • y.snd; rfl
        · change x.fst • (0 : ZMod 4) + betaFn x.snd y.snd = betaFn x.snd y.snd; simp
      have hy : y • (⟨x.snd, 0⟩ : ObstMod W₂) = ⟨y.fst • x.snd, betaFn y.snd x.snd⟩ := by
        apply ObstMod.ext
        · change y.fst • x.snd = y.fst • x.snd; rfl
        · change y.fst • (0 : ZMod 4) + betaFn y.snd x.snd = betaFn y.snd x.snd; simp
      apply ObstMod.ext
      · change (x * y).snd = (x • (⟨y.snd, 0⟩ : ObstMod W₂)).fst + (y • (⟨x.snd, 0⟩ : ObstMod W₂)).fst
        rw [hx, hy]
        let x' : SqZero W₂ := x
        let y' : SqZero W₂ := y
        exact sqZero_mul_snd x' y'
      · change (0 : ZMod 4) = (x • (⟨y.snd, 0⟩ : ObstMod W₂)).snd + (y • (⟨x.snd, 0⟩ : ObstMod W₂)).snd
        rw [hx, hy]
        simp [beta_skew] }

private noncomputable def phiObst :
    ↑((kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 2))) →+ ZMod 4 :=
  letI := algB 2
  letI := instModIntObst
  letI := obstTower
  { toFun := fun ω => (@Derivation.liftKaehlerDifferential _ _ _ _ (algB 2) _ _ instModIntObst _ obstTower obstDeriv ω).snd
    map_zero' := by erw [LinearMap.map_zero]; rfl
    map_add' := fun x y => by erw [LinearMap.map_add]; rfl }

private lemma phiObst_smul_D
    (r b : B_simplicial.obj (Opposite.op (SimplexCategory.mk 2))) :
    let _ := algB 2
    phiObst (r • KaehlerDifferential.D _ _ b) = betaFn r.snd b.snd := by
  let _ := algB 2
  let _ := instModIntObst
  let _ := obstTower
  change (@Derivation.liftKaehlerDifferential _ _ _ _ (algB 2) _ _ instModIntObst _ obstTower obstDeriv
    (r • KaehlerDifferential.D _ _ b)).snd = _
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change (r.fst • (0 : ZMod 4)) + betaFn r.snd b.snd = betaFn r.snd b.snd
  simp

private lemma phiObst_z_cycle : phiObst z_cycle = 2 := by
  rw [z_cycle, phiObst_smul_D]
  exact beta_v1_v3

end ObstModInst

/-! ## Part 4: Vanishing of `phiObst ∘ d_3` via the 6 generators of `W_3` -/

private def e31_a : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk ⟨![0, 0, 0, 1], by decide⟩
private def e31_b : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk ⟨![0, 0, 1, 1], by decide⟩
private def e31_c : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk ⟨![0, 1, 1, 1], by decide⟩
private def e32_a : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2 :=
  SimplexCategory.Hom.mk ⟨![0, 0, 1, 2], by decide⟩
private def e32_b : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2 :=
  SimplexCategory.Hom.mk ⟨![0, 1, 1, 2], by decide⟩
private def e32_c : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2 :=
  SimplexCategory.Hom.mk ⟨![0, 1, 2, 2], by decide⟩

private instance : Epi e31_a := by rw [SimplexCategory.epi_iff_surjective]; decide
private instance : Epi e31_b := by rw [SimplexCategory.epi_iff_surjective]; decide
private instance : Epi e31_c := by rw [SimplexCategory.epi_iff_surjective]; decide
private instance : Epi e32_a := by rw [SimplexCategory.epi_iff_surjective]; decide
private instance : Epi e32_b := by rw [SimplexCategory.epi_iff_surjective]; decide
private instance : Epi e32_c := by rw [SimplexCategory.epi_iff_surjective]; decide

private lemma epi_mk3_mk1_cases (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1) [Epi e] :
    e = e31_a ∨ e = e31_b ∨ e = e31_c := by
  have hsurj : Function.Surjective e.toOrderHom := SimplexCategory.epi_iff_surjective.mp inferInstance
  rcases hsurj 0 with ⟨i0, hi0⟩
  rcases hsurj 1 with ⟨i1, hi1⟩
  have h0 : e.toOrderHom 0 = 0 := by
    have hm := e.toOrderHom.monotone (Fin.zero_le i0)
    rw [hi0] at hm
    exact le_antisymm hm (Fin.zero_le _)
  have h3 : e.toOrderHom 3 = 1 := by
    have hm := e.toOrderHom.monotone (Fin.le_last i1 : i1 ≤ 3)
    rw [hi1] at hm
    exact le_antisymm (Fin.le_last _) hm
  have hm12 : (e.toOrderHom 1 : ℕ) ≤ (e.toOrderHom 2 : ℕ) :=
    e.toOrderHom.monotone (by decide : (1 : Fin 4) ≤ 2)
  have h1lt : (e.toOrderHom 1 : ℕ) < 2 := (e.toOrderHom 1).isLt
  have h2lt : (e.toOrderHom 2 : ℕ) < 2 := (e.toOrderHom 2).isLt
  have h1v : (e.toOrderHom 1 : ℕ) = 0 ∨ (e.toOrderHom 1 : ℕ) = 1 := by omega
  have h2v : (e.toOrderHom 2 : ℕ) = 0 ∨ (e.toOrderHom 2 : ℕ) = 1 := by omega
  rcases h1v with h1 | h1 <;> rcases h2v with h2 | h2
  · left; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e31_a, h0, h1, h2, h3]
  · right; left; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e31_b, h0, h1, h2, h3]
  · exfalso; omega
  · right; right; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e31_c, h0, h1, h2, h3]

private lemma epi_mk3_mk2_cases (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2) [Epi e] :
    e = e32_a ∨ e = e32_b ∨ e = e32_c := by
  have hsurj : Function.Surjective e.toOrderHom := SimplexCategory.epi_iff_surjective.mp inferInstance
  rcases hsurj 0 with ⟨i0, hi0⟩
  rcases hsurj 1 with ⟨i1, hi1⟩
  rcases hsurj 2 with ⟨i2, hi2⟩
  have h0 : e.toOrderHom 0 = 0 := by
    have hm := e.toOrderHom.monotone (Fin.zero_le i0)
    rw [hi0] at hm
    exact le_antisymm hm (Fin.zero_le _)
  have h3 : e.toOrderHom 3 = 2 := by
    have hm := e.toOrderHom.monotone (Fin.le_last i2 : i2 ≤ 3)
    rw [hi2] at hm
    exact le_antisymm (Fin.le_last _) hm
  have hm12 : (e.toOrderHom 1 : ℕ) ≤ (e.toOrderHom 2 : ℕ) :=
    e.toOrderHom.monotone (by decide : (1 : Fin 4) ≤ 2)
  have h1lt : (e.toOrderHom 1 : ℕ) < 3 := (e.toOrderHom 1).isLt
  have h2lt : (e.toOrderHom 2 : ℕ) < 3 := (e.toOrderHom 2).isLt
  fin_cases i1
  · simp [h0] at hi1
  · have h1 : (e.toOrderHom 1 : ℕ) = 1 := congrArg Fin.val hi1
    have h2v : (e.toOrderHom 2 : ℕ) = 0 ∨ (e.toOrderHom 2 : ℕ) = 1 ∨ (e.toOrderHom 2 : ℕ) = 2 := by omega
    rcases h2v with h2 | h2 | h2
    · exfalso; omega
    · right; left; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e32_b, h0, h1, h2, h3]
    · right; right; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e32_c, h0, h1, h2, h3]
  · have h2 : (e.toOrderHom 2 : ℕ) = 1 := congrArg Fin.val hi1
    have h1v : (e.toOrderHom 1 : ℕ) = 0 ∨ (e.toOrderHom 1 : ℕ) = 1 ∨ (e.toOrderHom 1 : ℕ) = 2 := by omega
    rcases h1v with h1 | h1 | h1
    · left; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e32_a, h0, h1, h2, h3]
    · right; left; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> simp [e32_b, h0, h1, h2, h3]
    · exfalso; omega
  · simp [h3] at hi1

private lemma coords_delta_of_len0 (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 0) [Epi e]
    (fi : Fin 4) (x : CX 0) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have fac : e20 ≫ 𝟙 (SimplexCategory.mk 0) = SimplexCategory.δ fi ≫ e := by
    apply SimplexCategory.Hom.ext
    exact OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e20 (𝟙 _) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_id]
  exact coord_inj_eq_zero_len0 e20 x

private lemma coords_delta_eq_e21_a (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1) [Epi e]
    (fi : Fin 4) (fac : e21_a ≫ 𝟙 _ = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = x ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e21_a (𝟙 _) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_id]
  exact coord_inj_e21_a x

private lemma coords_delta_eq_e21_b (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1) [Epi e]
    (fi : Fin 4) (fac : e21_b ≫ 𝟙 _ = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = x ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e21_b (𝟙 _) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_id]
  exact coord_inj_e21_b x

private lemma coords_delta_eq_e20_1 (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 1) [Epi e]
    (fi : Fin 4) (i : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1) [Mono i]
    (fac : e20 ≫ i = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e20 i fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h]
  exact coord_inj_eq_zero_len0 e20 _

private lemma coords_delta_eq_e22 (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2) [Epi e]
    (fi : Fin 4) (fac : e22 ≫ 𝟙 _ = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = x := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e22 (𝟙 _) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_id]
  exact coord_inj_e22 x

private lemma coords_delta_eq_zero_of_not_d0 {k' : ℕ} (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2) [Epi e]
    (fi : Fin 4) (e' : SimplexCategory.mk 2 ⟶ SimplexCategory.mk k') [Epi e']
    (i : SimplexCategory.mk k' ⟶ SimplexCategory.mk 2) [Mono i]
    (hne : SimplexCategory.mk 2 ≠ SimplexCategory.mk k') (hnot : ¬ Isδ₀ i)
    (fac : e' ≫ i = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e' i fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  have hz : (wInj e').hom ((Γ₀.Obj.Termwise.mapMono C i).hom x) = 0 := by
    rw [Γ₀.Obj.Termwise.mapMono_eq_zero C i hne hnot]
    change (wInj e').hom 0 = 0
    exact map_zero _
  rw [h, hz, map_zero, map_zero, map_zero]
  exact ⟨rfl, rfl, rfl⟩

private lemma coords_delta_e32_d0_a (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2) [Epi e]
    (fi : Fin 4) (fac : e21_a ≫ SimplexCategory.δ 0 = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 2 * x ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e21_a (SimplexCategory.δ 0) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_δ₀]
  have hd : (C.d 2 1).hom x = 2 * x := by
    change (2 • AddMonoidHom.id ℤ) x = 2 * x
    simp
  rw [hd]
  exact coord_inj_e21_a (2 * x)

private lemma coords_delta_e32_d0_b (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 2) [Epi e]
    (fi : Fin 4) (fac : e21_b ≫ SimplexCategory.δ 0 = SimplexCategory.δ fi ≫ e) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
      coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 2 * x ∧
      coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 := by
  have h := map_on_summand_apply e (SimplexCategory.δ fi) e21_b (SimplexCategory.δ 0) fac x
  change (W.δ fi) ((wInj e).hom x) = _ at h
  rw [h, Γ₀.Obj.Termwise.mapMono_δ₀]
  have hd : (C.d 2 1).hom x = 2 * x := by
    change (2 • AddMonoidHom.id ℤ) x = 2 * x
    simp
  rw [hd]
  exact coord_inj_e21_b (2 * x)

private def vecGen (g : Fin 6) (fi : Fin 4) : ℤ × ℤ × ℤ :=
  match g, fi with
  | 0, 0 => (1, 0, 0) | 0, 1 => (1, 0, 0) | 0, 2 => (1, 0, 0) | 0, 3 => (0, 0, 0)
  | 1, 0 => (0, 1, 0) | 1, 1 => (0, 1, 0) | 1, 2 => (1, 0, 0) | 1, 3 => (1, 0, 0)
  | 2, 0 => (0, 0, 0) | 2, 1 => (0, 1, 0) | 2, 2 => (0, 1, 0) | 2, 3 => (0, 1, 0)
  | 3, 0 => (0, 0, 1) | 3, 1 => (0, 0, 1) | 3, 2 => (0, 0, 0) | 3, 3 => (0, 0, 0)
  | 4, 0 => (2, 0, 0) | 4, 1 => (0, 0, 1) | 4, 2 => (0, 0, 1) | 4, 3 => (0, 0, 0)
  | 5, 0 => (0, 2, 0) | 5, 1 => (0, 0, 0) | 5, 2 => (0, 0, 1) | 5, 3 => (0, 0, 1)

private noncomputable def wGenInj (g : Fin 6) :
    AddCommGrpCat.of ℤ ⟶ W.obj (Opposite.op (SimplexCategory.mk 3)) :=
  match g with
  | 0 => wInj e31_a
  | 1 => wInj e31_b
  | 2 => wInj e31_c
  | 3 => wInj e32_a
  | 4 => wInj e32_b
  | 5 => wInj e32_c

private lemma coords_delta_gen (g : Fin 6) (fi : Fin 4) (x : ℤ) :
    coord1_W2.hom (W.δ fi ((wGenInj g).hom x)) = x * (vecGen g fi).1 ∧
      coord2_W2.hom (W.δ fi ((wGenInj g).hom x)) = x * (vecGen g fi).2.1 ∧
      coord3_W2.hom (W.δ fi ((wGenInj g).hom x)) = x * (vecGen g fi).2.2 := by
  have hnot1 : ¬ Isδ₀ (SimplexCategory.δ (1 : Fin 3)) := fun ⟨_, h0⟩ => h0 rfl
  have hnot2 : ¬ Isδ₀ (SimplexCategory.δ (2 : Fin 3)) := fun ⟨_, h0⟩ => h0 rfl
  have hne21 : SimplexCategory.mk 2 ≠ SimplexCategory.mk 1 := fun h =>
    absurd (congrArg SimplexCategory.len h) (by decide)
  fin_cases g <;> fin_cases fi <;> dsimp [wGenInj, vecGen] <;> simp only [mul_one, mul_zero]
  · convert coords_delta_eq_e21_a e31_a 0 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_a e31_a 1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_a e31_a 2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e20_1 e31_a 3 (SimplexCategory.δ 1) (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_b e31_b 0 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_b e31_b 1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_a e31_b 2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_a e31_b 3 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e20_1 e31_c 0 (SimplexCategory.δ 0) (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_b e31_c 1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_b e31_c 2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e21_b e31_c 3 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_a 0 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_a 1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_zero_of_not_d0 e32_a 2 e21_a (SimplexCategory.δ 1) hne21 hnot1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_zero_of_not_d0 e32_a 3 e21_a (SimplexCategory.δ 2) hne21 hnot2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · rw [mul_comm]; convert coords_delta_e32_d0_a e32_b 0 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_b 1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_b 2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_zero_of_not_d0 e32_b 3 e21_b (SimplexCategory.δ 2) hne21 hnot2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · rw [mul_comm]; convert coords_delta_e32_d0_b e32_c 0 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_zero_of_not_d0 e32_c 1 e21_b (SimplexCategory.δ 1) hne21 hnot1 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_c 2 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl
  · convert coords_delta_eq_e22 e32_c 3 (by apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl) x <;> try rfl

private def qVecSum (g₁ g₂ : Fin 6) : ZMod 4 :=
  ∑ fi : Fin 4, ((-1 : ℤ) ^ (fi : ℕ) : ZMod 4) *
    (((vecGen g₁ fi).1 * (vecGen g₂ fi).2.1 - (vecGen g₁ fi).2.1 * (vecGen g₂ fi).1 +
      2 * ((vecGen g₁ fi).1 * (vecGen g₂ fi).2.2 - (vecGen g₁ fi).2.2 * (vecGen g₂ fi).1) : ℤ) : ZMod 4)

private lemma qVecSum_eq_zero : ∀ g₁ g₂ : Fin 6, qVecSum g₁ g₂ = 0 := by decide

private noncomputable def qForm (w w' : W.obj (Opposite.op (SimplexCategory.mk 3))) : ZMod 4 :=
  ∑ fi : Fin 4, ((-1 : ℤ) ^ (fi : ℕ)) • betaFn (W.δ fi w) (W.δ fi w')

private lemma qForm_gen (g₁ g₂ : Fin 6) (x y : ℤ) :
    qForm ((wGenInj g₁).hom x) ((wGenInj g₂).hom y) = 0 := by
  have h : qForm ((wGenInj g₁).hom x) ((wGenInj g₂).hom y) = ((x * y : ℤ) : ZMod 4) * qVecSum g₁ g₂ := by
    simp only [qForm, qVecSum, betaFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fi _ => ?_
    have h1 := coords_delta_gen g₁ fi x
    have h2 := coords_delta_gen g₂ fi y
    rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
    rw [zsmul_eq_mul]
    norm_cast
    ring
  rw [h, qVecSum_eq_zero g₁ g₂, mul_zero]

private lemma qForm_add_left (w₁ w₂ w' : W.obj (Opposite.op (SimplexCategory.mk 3))) :
    qForm (w₁ + w₂) w' = qForm w₁ w' + qForm w₂ w' := by
  simp only [qForm, map_add, beta_add_left, smul_add, Finset.sum_add_distrib]

private lemma qForm_add_right (w w₁ w₂ : W.obj (Opposite.op (SimplexCategory.mk 3))) :
    qForm w (w₁ + w₂) = qForm w w₁ + qForm w w₂ := by
  simp only [qForm, map_add, beta_add_right, smul_add, Finset.sum_add_distrib]

private lemma qForm_eq_zero (w w' : W.obj (Opposite.op (SimplexCategory.mk 3))) :
    qForm w w' = 0 := by
  have hb0R : ∀ z, betaFn z 0 = 0 := fun z => by simpa using beta_zsmul_right 0 z 0
  have hb0L : ∀ z, betaFn 0 z = 0 := fun z => by simpa using beta_zsmul_left 0 0 z
  have hdZero : ∀ (fi : Fin 4), (W.δ fi) (0 : W.obj (Opposite.op (SimplexCategory.mk 3))) = 0 :=
    fun fi => map_zero (W.δ fi).hom
  have qZeroR : ∀ u, qForm u 0 = 0 := fun u => by
    simp only [qForm]
    refine Finset.sum_eq_zero fun fi _ => ?_
    change ((-1 : ℤ) ^ (fi : ℕ)) • betaFn ((W.δ fi) u) ((W.δ fi) 0) = 0
    rw [hdZero fi, hb0R, smul_zero]
  have qZeroL : ∀ v, qForm 0 v = 0 := fun v => by
    simp only [qForm]
    refine Finset.sum_eq_zero fun fi _ => ?_
    change ((-1 : ℤ) ^ (fi : ℕ)) • betaFn ((W.δ fi) 0) ((W.δ fi) v) = 0
    rw [hdZero fi, hb0L, smul_zero]
  have hZeroLen0 : ∀ (e : SimplexCategory.mk 3 ⟶ SimplexCategory.mk 0) [Epi e] (x : CX 0)
      (fi : Fin 4),
      coord1_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
        coord2_W2.hom (W.δ fi ((wInj e).hom x)) = 0 ∧
        coord3_W2.hom (W.δ fi ((wInj e).hom x)) = 0 :=
    fun e _ x fi => coords_delta_of_len0 e fi x
  have hRight : ∀ (u : W.obj (Opposite.op (SimplexCategory.mk 3))),
      (∀ (g₂ : Fin 6) (y : ℤ), qForm u ((wGenInj g₂).hom y) = 0) →
      ∀ v, qForm u v = 0 := by
    intro u hu v
    let φ : W.obj (Opposite.op (SimplexCategory.mk 3)) ⟶ AddCommGrpCat.of (ZMod 4) :=
      AddCommGrpCat.ofHom
        { toFun := fun z => qForm u z
          map_zero' := qZeroR u
          map_add' := fun z₁ z₂ => qForm_add_right u z₁ z₂ }
    have hφ : φ = 0 := by
      refine ((Γ₀.splitting C).isColimit (Opposite.op (SimplexCategory.mk 3))).hom_ext fun A => ?_
      rcases A with ⟨⟨⟨_ | _ | _ | k⟩⟩, e, hepi⟩
      · ext x
        change qForm u ((wInj e).hom x) = 0
        have hb : ∀ fi : Fin 4, betaFn (W.δ fi u) (W.δ fi ((wInj e).hom x)) = 0 := by
          intro fi
          have h0 := hZeroLen0 e x fi
          simp [betaFn, h0.1, h0.2.1, h0.2.2]
        simp [qForm, hb]
      · ext x
        rcases epi_mk3_mk1_cases e with rfl | rfl | rfl
        · exact hu 0 x
        · exact hu 1 x
        · exact hu 2 x
      · ext x
        rcases epi_mk3_mk2_cases e with rfl | rfl | rfl
        · exact hu 3 x
        · exact hu 4 x
        · exact hu 5 x
      · ext x
        cases x
        change qForm u (((Γ₀.splitting C).cofan (Opposite.op (SimplexCategory.mk 3))).inj
          ⟨Opposite.op (SimplexCategory.mk (k + 3)), ⟨e, hepi⟩⟩ |>.hom (0 : CX (k + 3))) = 0
        have h0 : (((Γ₀.splitting C).cofan (Opposite.op (SimplexCategory.mk 3))).inj
            ⟨Opposite.op (SimplexCategory.mk (k + 3)), ⟨e, hepi⟩⟩).hom (0 : CX (k + 3)) = 0 :=
          map_zero _
        rw [h0]
        exact qZeroR u
    exact congrArg (fun f => f.hom v) hφ
  have hLeft : ∀ (g₂ : Fin 6) (y : ℤ) (u : W.obj (Opposite.op (SimplexCategory.mk 3))),
      qForm u ((wGenInj g₂).hom y) = 0 := by
    intro g₂ y u
    let ψ : W.obj (Opposite.op (SimplexCategory.mk 3)) ⟶ AddCommGrpCat.of (ZMod 4) :=
      AddCommGrpCat.ofHom
        { toFun := fun z => qForm z ((wGenInj g₂).hom y)
          map_zero' := qZeroL ((wGenInj g₂).hom y)
          map_add' := fun z₁ z₂ => qForm_add_left z₁ z₂ ((wGenInj g₂).hom y) }
    have hψ : ψ = 0 := by
      refine ((Γ₀.splitting C).isColimit (Opposite.op (SimplexCategory.mk 3))).hom_ext fun A => ?_
      rcases A with ⟨⟨⟨_ | _ | _ | k⟩⟩, e, hepi⟩
      · ext x
        change qForm ((wInj e).hom x) ((wGenInj g₂).hom y) = 0
        have hb : ∀ fi : Fin 4, betaFn (W.δ fi ((wInj e).hom x)) (W.δ fi ((wGenInj g₂).hom y)) = 0 := by
          intro fi
          have h0 := hZeroLen0 e x fi
          simp [betaFn, h0.1, h0.2.1, h0.2.2]
        simp [qForm, hb]
      · ext x
        rcases epi_mk3_mk1_cases e with rfl | rfl | rfl
        · exact qForm_gen 0 g₂ x y
        · exact qForm_gen 1 g₂ x y
        · exact qForm_gen 2 g₂ x y
      · ext x
        rcases epi_mk3_mk2_cases e with rfl | rfl | rfl
        · exact qForm_gen 3 g₂ x y
        · exact qForm_gen 4 g₂ x y
        · exact qForm_gen 5 g₂ x y
      · ext x
        cases x
        change qForm (((Γ₀.splitting C).cofan (Opposite.op (SimplexCategory.mk 3))).inj
          ⟨Opposite.op (SimplexCategory.mk (k + 3)), ⟨e, hepi⟩⟩ |>.hom (0 : CX (k + 3)))
          ((wGenInj g₂).hom y) = 0
        have h0 : (((Γ₀.splitting C).cofan (Opposite.op (SimplexCategory.mk 3))).inj
            ⟨Opposite.op (SimplexCategory.mk (k + 3)), ⟨e, hepi⟩⟩).hom (0 : CX (k + 3)) = 0 :=
          map_zero _
        rw [h0]
        exact qZeroL ((wGenInj g₂).hom y)
    exact congrArg (fun f => f.hom u) hψ
  exact hRight w (fun g₂ y => hLeft g₂ y w) w'

private lemma kaehler_d3_apply
    (y : ↑((kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 3)))) :
    ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).d 3 2).hom y) =
    ((kaehlerSimplicial f_simplicial).δ 0).hom y -
    ((kaehlerSimplicial f_simplicial).δ 1).hom y +
    ((kaehlerSimplicial f_simplicial).δ 2).hom y -
    ((kaehlerSimplicial f_simplicial).δ 3).hom y := by
  rw [alternatingFaceMapComplex_obj_d]
  change (∑ fi : Fin 4, ((-1 : ℤ) ^ (fi : ℕ) •
    (kaehlerSimplicial f_simplicial).δ fi)).hom y = _
  rw [Fin.sum_univ_four]
  simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul, AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply]
  simp [sub_eq_add_neg]

private noncomputable def kaehlerδ3 (fi : Fin 4) :
    (kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 3)) ⟶
    (kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 2)) :=
  (kaehlerSimplicial f_simplicial).δ fi

private lemma phiObst_d3_apply
    (y : @KaehlerDifferential (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) _ _ (algB 3)) :
    phiObst ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).d 3 2).hom y) =
    phiObst ((kaehlerδ3 0).hom y) -
    phiObst ((kaehlerδ3 1).hom y) +
    phiObst ((kaehlerδ3 2).hom y) -
    phiObst ((kaehlerδ3 3).hom y) := by
  let y' : ↑((kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 3))) := y
  change phiObst ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
    (kaehlerSimplicial f_simplicial)).d 3 2).hom y') =
    phiObst (((kaehlerSimplicial f_simplicial).δ 0).hom y') -
    phiObst (((kaehlerSimplicial f_simplicial).δ 1).hom y') +
    phiObst (((kaehlerSimplicial f_simplicial).δ 2).hom y') -
    phiObst (((kaehlerSimplicial f_simplicial).δ 3).hom y')
  rw [kaehler_d3_apply, map_sub, map_add, map_sub]

private lemma phiObst_kaehlerδ3_smul_D (fi : Fin 4)
    (r b : B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) :
    phiObst ((kaehlerδ3 fi).hom
      (letI : Algebra (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
          (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) := algB 3;
        r • KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
          (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) b)) =
    betaFn (W.δ fi r.snd) (W.δ fi b.snd) := by
  have hk := kaehler_delta_smul_D (n := 2) fi r b
  dsimp only [Nat.reduceAdd] at hk
  have h1 : (kaehlerδ3 fi).hom = ((kaehlerSimplicial f_simplicial).δ fi).hom := rfl
  rw [h1, hk]
  exact phiObst_smul_D _ _

private lemma qForm_sub (u v : W.obj (Opposite.op (SimplexCategory.mk 3))) :
    betaFn (W.δ 0 u) (W.δ 0 v) - betaFn (W.δ 1 u) (W.δ 1 v) +
    betaFn (W.δ 2 u) (W.δ 2 v) - betaFn (W.δ 3 u) (W.δ 3 v) = 0 := by
  have hq := qForm_eq_zero u v
  rw [qForm, Fin.sum_univ_four] at hq
  have h0 : ((-1 : ℤ) ^ ((0 : Fin 4) : ℕ)) = 1 := by decide
  have h1 : ((-1 : ℤ) ^ ((1 : Fin 4) : ℕ)) = -1 := by decide
  have h2 : ((-1 : ℤ) ^ ((2 : Fin 4) : ℕ)) = 1 := by decide
  have h3 : ((-1 : ℤ) ^ ((3 : Fin 4) : ℕ)) = -1 := by decide
  rw [h0, h1, h2, h3, one_zsmul, neg_one_zsmul] at hq
  simpa [sub_eq_add_neg, add_assoc] using hq

private lemma phiObst_d3_eq_zero
    (x : ↑((kaehlerSimplicial f_simplicial).obj (Opposite.op (SimplexCategory.mk 3)))) :
    phiObst ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).d 3 2).hom x) = 0 := by
  let instAlg3 : Algebra (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) := algB 3
  let F : @KaehlerDifferential (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) _ _ (algB 3) →+ ZMod 4 :=
    phiObst.comp (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).d 3 2).hom
  let x' : @KaehlerDifferential (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) _ _ (algB 3) := x
  change F x' = 0
  have hx : x' ∈ Submodule.span (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (Set.range (KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  have phi_smul_D : ∀ (r b : B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))),
      F (r • KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) b) = 0 := by
    intro r b
    have hF : ∀ y : @KaehlerDifferential (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) _ _ (algB 3),
        F y = phiObst ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
          (kaehlerSimplicial f_simplicial)).d 3 2).hom y) := fun _ => rfl
    rw [hF, phiObst_d3_apply, phiObst_kaehlerδ3_smul_D 0, phiObst_kaehlerδ3_smul_D 1,
      phiObst_kaehlerδ3_smul_D 2, phiObst_kaehlerδ3_smul_D 3]
    exact qForm_sub r.snd b.snd
  have hMain : ∀ y ∈ Submodule.span (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
      (Set.range (KaehlerDifferential.D (A_simplicial.obj (Opposite.op (SimplexCategory.mk 3)))
        (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))))),
      ∀ r : B_simplicial.obj (Opposite.op (SimplexCategory.mk 3)), F (r • y) = 0 := by
    intro y hy
    refine Submodule.span_induction (fun z hz => ?_) ?_ (fun z₁ z₂ _ _ hz₁ hz₂ => ?_)
      (fun s z _ hz => ?_) hy
    · rcases hz with ⟨b, rfl⟩
      intro r
      exact phi_smul_D r b
    · intro r
      rw [smul_zero, map_zero]
    · intro r
      rw [smul_add, map_add, hz₁ r, hz₂ r, add_zero]
    · intro r
      rw [← mul_smul]
      exact hz (r * s)
  have h1 := hMain x' hx 1
  exact (congrArg F (one_smul (B_simplicial.obj (Opposite.op (SimplexCategory.mk 3))) x')).symm.trans h1

theorem main_proof :
    ¬ ∀ (A B : SimplicialObject CommRingCat.{0}) (f : A ⟶ B),
      isQuasiIso f → isAcyclic (kaehlerSimplicial f) := by
  intro hAll
  have hAc := hAll A_simplicial B_simplicial f_simplicial f_isQuasiIso
  have hZero2 := hAc 2
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).exactAt_iff' 3 2 1
      ((ComplexShape.down ℕ).prev_eq' (rfl : (ComplexShape.down ℕ).Rel 3 2))
      ((ComplexShape.down ℕ).next_eq' (rfl : (ComplexShape.down ℕ).Rel 2 1)),
    ShortComplex.ab_exact_iff] at hZero2
  rcases hZero2 z_cycle d2_z_eq_zero with ⟨x, hx⟩
  have h0 : phiObst ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
      (kaehlerSimplicial f_simplicial)).d 3 2).hom x) = 0 := phiObst_d3_eq_zero x
  have hcontra : (0 : ZMod 4) = 2 := by
    calc (0 : ZMod 4) = phiObst _ := h0.symm
    _ = phiObst z_cycle := congrArg phiObst hx
    _ = 2 := phiObst_z_cycle
  exact absurd hcontra (by decide)

end OMA.P_mo_391970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391970.main) := OMA.P_mo_391970.main_proof
