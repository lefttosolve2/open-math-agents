import OMAStatements.S_mo_356252

open CategoryTheory Topology
open OMA.S_mo_356252

namespace OMA.P_mo_356252

private lemma act_base {X : TopCat.{0}} (P : PointedIntervalAction X) (s : unitInterval) :
    P.act (s, P.x₀) = P.x₀ := by
  calc
    P.act (s, P.x₀) = P.act (s, P.act (0, P.x₀)) := by rw [P.act_zero]
    _ = P.act (s * 0, P.x₀) := P.act_mul s 0 P.x₀
    _ = P.act (0, P.x₀) := by rw [mul_zero]
    _ = P.x₀ := P.act_zero P.x₀

private def algToActionObj (A : CategoryTheory.Monad.Algebra coneMonad) :
    PointedIntervalActionSpace where
  carrier := A.A
  str :=
    { x₀ := A.a (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit))
      act :=
        { toFun := fun p =>
            A.a (Quotient.mk (joinSetoid PUnit.{1} A.A)
              (Sum.inr (Sum.inl (PUnit.unit, p.1, p.2))))
          continuous_toFun :=
            A.a.hom.continuous.comp
              (continuous_quotient_mk'.comp
                (continuous_inr.comp
                  (continuous_inl.comp
                    (Continuous.prodMk continuous_const
                      (Continuous.prodMk continuous_fst continuous_snd))))) }
      act_one := fun x => by
        have hrel :
            Quotient.mk (joinSetoid PUnit.{1} A.A)
              (Sum.inr (Sum.inl (PUnit.unit, 1, x))) =
            Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inr (Sum.inr x)) :=
          Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.right PUnit.unit x))
        change A.a (Quotient.mk (joinSetoid PUnit.{1} A.A)
          (Sum.inr (Sum.inl (PUnit.unit, 1, x)))) = x
        rw [hrel]
        exact ConcreteCategory.congr_hom A.unit x
      act_zero := fun x => by
        have hrel :
            Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit) =
            Quotient.mk (joinSetoid PUnit.{1} A.A)
              (Sum.inr (Sum.inl (PUnit.unit, 0, x))) :=
          Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.left PUnit.unit x))
        change A.a (Quotient.mk (joinSetoid PUnit.{1} A.A)
          (Sum.inr (Sum.inl (PUnit.unit, 0, x)))) =
          A.a (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit))
        rw [← hrel]
      act_mul := fun s t x => by
        let inner : coneFunctor.obj A.A :=
          Quotient.mk (joinSetoid PUnit.{1} A.A)
            (Sum.inr (Sum.inl (PUnit.unit, t, x)))
        let outer : coneFunctor.obj (coneFunctor.obj A.A) :=
          Quotient.mk (joinSetoid PUnit.{1} (coneFunctor.obj A.A))
            (Sum.inr (Sum.inl (PUnit.unit, s, inner)))
        have hassoc := ConcreteCategory.congr_hom A.assoc outer
        exact hassoc.symm }

private def algToAction :
    CategoryTheory.Monad.Algebra coneMonad ⥤ PointedIntervalActionSpace where
  obj := algToActionObj
  map {A B} f :=
    { toHom := f.f
      map_base := by
        have h := ConcreteCategory.congr_hom f.h
          (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit))
        exact h.symm
      map_act := fun s x => by
        have h := ConcreteCategory.congr_hom f.h
          (Quotient.mk (joinSetoid PUnit.{1} A.A)
            (Sum.inr (Sum.inl (PUnit.unit, s, x))))
        exact h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private def actionToAlgMap (P : PointedIntervalActionSpace) :
    coneFunctor.obj P.carrier ⟶ P.carrier :=
  TopCat.ofHom
    { toFun := Quotient.lift
        (Sum.elim (fun _ => P.str.x₀)
          (Sum.elim (fun q => P.str.act (q.2.1, q.2.2)) id))
        (by
          intro a b h
          induction h with
          | rel a b hab =>
            cases hab with
            | left x y => exact (P.str.act_zero y).symm
            | right x y => exact P.str.act_one y
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      continuous_toFun := by
        apply Continuous.quotient_lift
        refine Continuous.sumElim continuous_const (Continuous.sumElim ?_ continuous_id)
        exact P.str.act.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_snd)) }

private def actionToAlgObj (P : PointedIntervalActionSpace) :
    CategoryTheory.Monad.Algebra coneMonad where
  A := P.carrier
  a := actionToAlgMap P
  unit := by
    ext x
    rfl
  assoc := by
    ext z
    refine Quotient.inductionOn z fun a => ?_
    rcases a with x | ⟨⟨x, s, w⟩⟩ | w
    · rfl
    · refine Quotient.inductionOn w fun b => ?_
      rcases b with x' | ⟨⟨x', t, y⟩⟩ | y
      · exact (act_base P.str s).symm
      · exact (P.str.act_mul s t y).symm
      · rfl
    · rfl

private def actionToAlg :
    PointedIntervalActionSpace ⥤ CategoryTheory.Monad.Algebra coneMonad where
  obj := actionToAlgObj
  map {P Q} f :=
    { f := f.toHom
      h := by
        ext z
        refine Quotient.inductionOn z fun a => ?_
        rcases a with x | ⟨⟨x, s, y⟩⟩ | y
        · exact f.map_base.symm
        · exact (f.map_act s y).symm
        · rfl }
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

private def algEquivAction :
    CategoryTheory.Monad.Algebra coneMonad ≌ PointedIntervalActionSpace :=
  CategoryTheory.Equivalence.mk algToAction actionToAlg
    (NatIso.ofComponents
      (fun A =>
        CategoryTheory.Monad.Algebra.isoMk (Iso.refl A.A) (by
          ext z
          refine Quotient.inductionOn z fun a => ?_
          rcases a with x | ⟨⟨x, s, y⟩⟩ | y
          · cases x
            rfl
          · cases x
            rfl
          · exact (ConcreteCategory.congr_hom A.unit y).symm))
      (fun _ => by
        ext x
        rfl))
    (NatIso.ofComponents
      (fun P =>
        { hom := ⟨𝟙 P.carrier, rfl, fun _ _ => rfl⟩
          inv := ⟨𝟙 P.carrier, rfl, fun _ _ => rfl⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl))

private def actionToSLObj (P : PointedIntervalActionSpace) : StraightLineSpace where
  carrier := P.carrier
  str :=
    { x₀ := P.str.x₀
      h :=
        { toFun := fun p => P.str.act (unitInterval.symm p.1, p.2)
          continuous_toFun :=
            P.str.act.continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
      h_zero := fun x => by
        simpa using P.str.act_one x
      h_one := fun x => by
        simpa using P.str.act_zero x
      h_assoc := fun t t' x => by
        change P.str.act (unitInterval.symm t, P.str.act (unitInterval.symm t', x)) =
          P.str.act (unitInterval.symm ⟨t.1 + (1 - t.1) * t'.1, _⟩, x)
        rw [P.str.act_mul]
        refine congrArg P.str.act (Prod.ext ?_ rfl)
        apply Subtype.ext
        change (1 - t.1) * (1 - t'.1) = 1 - (t.1 + (1 - t.1) * t'.1)
        ring }

private def actionToSL : PointedIntervalActionSpace ⥤ StraightLineSpace where
  obj := actionToSLObj
  map f :=
    { toHom := f.toHom
      map_base := f.map_base
      map_h := fun t x => f.map_act (unitInterval.symm t) x }
  map_id _ := rfl
  map_comp _ _ := rfl

private def slToActionObj (S : StraightLineSpace) : PointedIntervalActionSpace where
  carrier := S.carrier
  str :=
    { x₀ := S.str.x₀
      act :=
        { toFun := fun p => S.str.h (unitInterval.symm p.1, p.2)
          continuous_toFun :=
            S.str.h.continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
      act_one := fun x => by
        simpa using S.str.h_zero x
      act_zero := fun x => by
        simpa using S.str.h_one x
      act_mul := fun s t x => by
        change S.str.h (unitInterval.symm s, S.str.h (unitInterval.symm t, x)) =
          S.str.h (unitInterval.symm (s * t), x)
        rw [S.str.h_assoc]
        refine congrArg S.str.h (Prod.ext ?_ rfl)
        apply Subtype.ext
        change (1 - s.1) + (1 - (1 - s.1)) * (1 - t.1) = 1 - s.1 * t.1
        ring }

private def slToAction : StraightLineSpace ⥤ PointedIntervalActionSpace where
  obj := slToActionObj
  map f :=
    { toHom := f.toHom
      map_base := f.map_base
      map_act := fun s x => f.map_h (unitInterval.symm s) x }
  map_id _ := rfl
  map_comp _ _ := rfl

private def actionEquivSL : PointedIntervalActionSpace ≌ StraightLineSpace :=
  CategoryTheory.Equivalence.mk actionToSL slToAction
    (NatIso.ofComponents
      (fun P =>
        { hom :=
            { toHom := 𝟙 P.carrier
              map_base := rfl
              map_act := fun s x => by
                change P.str.act (s, x) = P.str.act (unitInterval.symm (unitInterval.symm s), x)
                rw [unitInterval.symm_symm] }
          inv :=
            { toHom := 𝟙 P.carrier
              map_base := rfl
              map_act := fun s x => by
                change P.str.act (unitInterval.symm (unitInterval.symm s), x) = P.str.act (s, x)
                rw [unitInterval.symm_symm] }
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl))
    (NatIso.ofComponents
      (fun S =>
        { hom :=
            { toHom := 𝟙 S.carrier
              map_base := rfl
              map_h := fun t x => by
                change S.str.h (unitInterval.symm (unitInterval.symm t), x) = S.str.h (t, x)
                rw [unitInterval.symm_symm] }
          inv :=
            { toHom := 𝟙 S.carrier
              map_base := rfl
              map_h := fun t x => by
                change S.str.h (t, x) = S.str.h (unitInterval.symm (unitInterval.symm t), x)
                rw [unitInterval.symm_symm] }
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl))

private lemma action_props {X : TopCat.{0}} (P : PointedIntervalAction X) :
    Nonempty X ∧
    ContractibleSpace X ∧
    ∃ (x₀ : X),
      (∀ (U : Set X), IsOpen U → x₀ ∈ U →
        ∃ (W : Set X), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W ∧
          Nonempty (ContractibleSpace W)) := by
  refine ⟨⟨P.x₀⟩, ?_, P.x₀, ?_⟩
  · rw [contractible_iff_id_nullhomotopic]
    refine ⟨P.x₀, ⟨{
      toContinuousMap :=
        { toFun := fun p => P.act (unitInterval.symm p.1, p.2)
          continuous_toFun :=
            P.act.continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
      map_zero_left := fun x => by simpa using P.act_one x
      map_one_left := fun x => by simpa using P.act_zero x }⟩⟩
  · intro U hU hx₀U
    let W : Set X := { y | ∀ s : unitInterval, P.act (s, y) ∈ U }
    have hW_open : IsOpen W := by
      rw [isOpen_iff_forall_mem_open]
      intro y hy
      have hpre : IsOpen (P.act ⁻¹' U) := hU.preimage P.act.continuous
      choose J V hJ hV hsJ hyV hsub using
        fun s : unitInterval => isOpen_prod_iff.mp hpre s y (hy s)
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover J hJ
        (fun s _ => Set.mem_iUnion.mpr ⟨s, hsJ s⟩)
      refine ⟨⋂ s ∈ t, V s, ?_, ?_, ?_⟩
      · intro z hz s
        obtain ⟨s', hs't, hss'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
        exact hsub s' (show (s, z) ∈ J s' ×ˢ V s' from ⟨hss', Set.mem_iInter₂.mp hz s' hs't⟩)
      · exact t.finite_toSet.isOpen_biInter fun s _ => hV s
      · exact Set.mem_iInter₂.mpr fun s _ => hyV s
    have hx₀W : P.x₀ ∈ W := fun s => by
      rw [act_base P s]
      exact hx₀U
    have hW_sub : W ⊆ U := fun y hy => by
      simpa [P.act_one] using hy 1
    have hW_inv : ∀ (s : unitInterval) (y : X), y ∈ W → P.act (s, y) ∈ W := by
      intro s y hy r
      rw [P.act_mul]
      exact hy (r * s)
    have hW_pc : IsPathConnected W := by
      refine ⟨P.x₀, hx₀W, ?_⟩
      intro y hy
      refine ⟨{
        toFun := fun s => P.act (s, y)
        continuous_toFun := P.act.continuous.comp (continuous_id.prodMk continuous_const)
        source' := P.act_zero y
        target' := P.act_one y }, ?_⟩
      intro s
      exact hW_inv s y hy
    have hW_contr : ContractibleSpace W := by
      rw [contractible_iff_id_nullhomotopic]
      refine ⟨⟨P.x₀, hx₀W⟩, ⟨{
        toContinuousMap :=
          { toFun := fun p => ⟨P.act (unitInterval.symm p.1, p.2.1),
              hW_inv (unitInterval.symm p.1) p.2.1 p.2.2⟩
            continuous_toFun :=
              Continuous.subtype_mk
                (P.act.continuous.comp
                  ((unitInterval.continuous_symm.comp continuous_fst).prodMk
                    (continuous_subtype_val.comp continuous_snd)))
                _ }
        map_zero_left := fun y => Subtype.ext (by simpa using P.act_one y.1)
        map_one_left := fun y => Subtype.ext (by simpa using P.act_zero y.1) }⟩⟩
    exact ⟨W, hW_open, hx₀W, hW_sub, hW_pc, ⟨hW_contr⟩⟩

private def CombSet : Set (ℝ × ℝ) :=
  { p | (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0) ∨
        (0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (p.1 = 0 ∨ ∃ k : ℕ, p.1 = 1 / ((k : ℝ) + 1))) }

private abbrev CombSpace : Type := CombSet

private def combBad : CombSpace :=
  ⟨(0, 1), Or.inr ⟨zero_le_one, le_rfl, Or.inl rfl⟩⟩

private lemma comb_fst_bounds (p : CombSpace) : 0 ≤ p.1.1 ∧ p.1.1 ≤ 1 := by
  rcases p.2 with ⟨h0, h1, _⟩ | ⟨_, _, h0 | ⟨k, hk⟩⟩
  · exact ⟨h0, h1⟩
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [hk]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity, div_le_one_of_le₀ hk1 (by linarith)⟩

private def combAlpha (t : unitInterval) : ℝ := max 0 (1 - 3 * t.1)
private def combBeta (t : unitInterval) : ℝ := min 1 (max 0 (2 - 3 * t.1))
private def combGamma (t : unitInterval) : ℝ := max 0 (3 * t.1 - 2)

private def combHomotopyFun (p : unitInterval × CombSpace) : CombSpace :=
  ⟨(combBeta p.1 * p.2.1.1, combAlpha p.1 * p.2.1.2 + combGamma p.1), by
    have ht0 : 0 ≤ p.1.1 := p.1.2.1
    have ht1 : p.1.1 ≤ 1 := p.1.2.2
    obtain ⟨hx0, hx1⟩ := comb_fst_bounds p.2
    by_cases h1 : p.1.1 ≤ 1 / 3
    · have hα : combAlpha p.1 = 1 - 3 * p.1.1 := max_eq_right (by linarith)
      have hβ : combBeta p.1 = 1 := by
        simp only [combBeta, max_eq_right (show (0 : ℝ) ≤ 2 - 3 * p.1.1 by linarith),
          min_eq_left (show (1 : ℝ) ≤ 2 - 3 * p.1.1 by linarith)]
      have hγ : combGamma p.1 = 0 := max_eq_left (by linarith)
      rw [hα, hβ, hγ, one_mul, add_zero]
      rcases p.2.2 with ⟨h0, h1', hy0⟩ | ⟨hy0, hy1, hx⟩
      · left; exact ⟨h0, h1', by rw [hy0, mul_zero]⟩
      · right
        refine ⟨by nlinarith, by nlinarith, hx⟩
    · by_cases h2 : p.1.1 ≤ 2 / 3
      · have hα : combAlpha p.1 = 0 := max_eq_left (by linarith)
        have hβ : combBeta p.1 = 2 - 3 * p.1.1 := by
          simp only [combBeta, max_eq_right (show (0 : ℝ) ≤ 2 - 3 * p.1.1 by linarith),
            min_eq_right (show 2 - 3 * p.1.1 ≤ (1 : ℝ) by linarith)]
        have hγ : combGamma p.1 = 0 := max_eq_left (by linarith)
        rw [hα, hβ, hγ, zero_mul, add_zero]
        left
        exact ⟨by nlinarith, by nlinarith, rfl⟩
      · have hα : combAlpha p.1 = 0 := max_eq_left (by linarith)
        have hβ : combBeta p.1 = 0 := by
          simp only [combBeta, max_eq_left (show 2 - 3 * p.1.1 ≤ (0 : ℝ) by linarith),
            min_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
        have hγ : combGamma p.1 = 3 * p.1.1 - 2 := max_eq_right (by linarith)
        rw [hα, hβ, hγ, zero_mul, zero_mul, zero_add]
        right
        exact ⟨by linarith, by linarith, Or.inl rfl⟩⟩

private lemma continuous_combHomotopyFun : Continuous combHomotopyFun := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · have hβ : Continuous (fun p : unitInterval × CombSpace => combBeta p.1) := by
      unfold combBeta
      fun_prop
    have hx : Continuous (fun p : unitInterval × CombSpace => p.2.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    exact hβ.mul hx
  · have hα : Continuous (fun p : unitInterval × CombSpace => combAlpha p.1) := by
      unfold combAlpha
      fun_prop
    have hy : Continuous (fun p : unitInterval × CombSpace => p.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hγ : Continuous (fun p : unitInterval × CombSpace => combGamma p.1) := by
      unfold combGamma
      fun_prop
    exact (hα.mul hy).add hγ

private lemma combHomotopyFun_zero (p : CombSpace) : combHomotopyFun (0, p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> simp [combHomotopyFun, combAlpha, combBeta, combGamma]

private lemma combHomotopyFun_one (p : CombSpace) : combHomotopyFun (1, p) = combBad := by
  apply Subtype.ext
  apply Prod.ext <;> simp [combHomotopyFun, combAlpha, combBeta, combGamma, combBad] <;> norm_num

private def ramp (n : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 ((2 : ℝ) ^ (n + 1) * t.1 - ((2 : ℝ) ^ (n + 1) - 2))), by
    constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_ramp (n : ℕ) : Continuous (ramp n) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

private lemma ramp_zero (n : ℕ) : ramp n 0 = 0 := by
  apply Subtype.ext
  simp only [ramp, Set.Icc.coe_zero, mul_zero, zero_sub]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n + 1) := by
        exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  have hle : min (1 : ℝ) (-((2 : ℝ) ^ (n + 1) - 2)) ≤ 0 :=
    le_trans (min_le_right _ _) (by linarith)
  exact max_eq_left hle

private lemma ramp_one (n : ℕ) : ramp n 1 = 1 := by
  apply Subtype.ext
  simp only [ramp, Set.Icc.coe_one, mul_one]
  have heq : (2 : ℝ) ^ (n + 1) - ((2 : ℝ) ^ (n + 1) - 2) = 2 := by ring
  rw [heq]
  norm_num

private lemma ramp_eq_zero_of_le {n : ℕ} {t : unitInterval}
    (ht : t.1 ≤ 1 - (1 / 2 : ℝ) ^ n) : ramp n t = 0 := by
  apply Subtype.ext
  simp only [ramp, Set.Icc.coe_zero]
  have hpow : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n = 2 := by
    rw [pow_succ, one_div, inv_pow]
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
  have hle : (2 : ℝ) ^ (n + 1) * t.1 - ((2 : ℝ) ^ (n + 1) - 2) ≤ 0 := by
    have hmul : (2 : ℝ) ^ (n + 1) * t.1 ≤ (2 : ℝ) ^ (n + 1) * (1 - (1 / 2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left ht hpos
    linarith [mul_sub ((2 : ℝ) ^ (n + 1)) (1 : ℝ) ((1 / 2 : ℝ) ^ n)]
  exact max_eq_left (le_trans (min_le_right _ _) hle)

private def CounterSet : Set (ℕ → CombSpace) :=
  { x | ∃ N : ℕ, ∀ n ≥ N, x n = combBad }

private abbrev CounterSpace : Type := CounterSet

private abbrev counterTop : TopCat.{0} := TopCat.of CounterSpace

private def counterBase : CounterSpace :=
  ⟨fun _ => combBad, ⟨0, fun _ _ => rfl⟩⟩

private lemma counter_contractible : ContractibleSpace CounterSpace := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨counterBase, ⟨{
    toContinuousMap :=
      { toFun := fun p =>
          ⟨fun n => combHomotopyFun (ramp n p.1, p.2.1 n), by
            by_cases ht1 : p.1 = 1
            · refine ⟨0, fun n _ => ?_⟩
              dsimp only
              rw [ht1, ramp_one, combHomotopyFun_one]
            · have hlt : p.1.1 < 1 := lt_of_le_of_ne p.1.2.2 (fun h => ht1 (Subtype.ext h))
              have hpos : 0 < 1 - p.1.1 := by linarith
              obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
              obtain ⟨N, hN⟩ := p.2.2
              refine ⟨max N M, fun n hn => ?_⟩
              have hnN : N ≤ n := le_trans (le_max_left _ _) hn
              have hnM : M ≤ n := le_trans (le_max_right _ _) hn
              have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ M :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
              have hle : p.1.1 ≤ 1 - (1 / 2 : ℝ) ^ n := by linarith
              dsimp only
              rw [ramp_eq_zero_of_le hle, combHomotopyFun_zero, hN n hnN]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
          exact continuous_combHomotopyFun.comp
            (((continuous_ramp n).comp continuous_fst).prodMk
              ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))) }
    map_zero_left := fun x => by
      apply Subtype.ext
      funext n
      simp [ramp_zero, combHomotopyFun_zero]
    map_one_left := fun x => by
      apply Subtype.ext
      funext n
      simp [ramp_one, combHomotopyFun_one, counterBase, ContinuousMap.const_apply] }⟩⟩

private lemma counter_not_lpc :
    ∀ (x₀ : CounterSpace),
      ¬ (∀ (U : Set CounterSpace), IsOpen U → x₀ ∈ U →
        ∃ (W : Set CounterSpace), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W ∧
          Nonempty (ContractibleSpace W)) := by
  intro x₀ hlpc
  obtain ⟨N, hN⟩ := x₀.2
  have hx₀N : x₀.1 N = combBad := hN N le_rfl
  let U : Set CounterSpace := { x | (1 / 2 : ℝ) < (x.1 N).1.2 }
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun x : CounterSpace => (x.1 N).1.2) :=
      continuous_snd.comp
        ((continuous_subtype_val : Continuous (Subtype.val : CombSpace → ℝ × ℝ)).comp
          ((continuous_apply N).comp
            (continuous_subtype_val : Continuous (Subtype.val : CounterSpace → ℕ → CombSpace))))
    exact isOpen_Ioi.preimage hcont
  have hx₀U : x₀ ∈ U := by
    change (1 / 2 : ℝ) < (x₀.1 N).1.2
    rw [hx₀N]
    norm_num [combBad]
  obtain ⟨W, hW_open, hx₀W, hW_sub, hW_pc, _⟩ := hlpc U hU_open hx₀U
  rw [isOpen_induced_iff] at hW_open
  obtain ⟨W', hW'_open, hW_eq⟩ := hW_open
  have hx₀W' : x₀.1 ∈ W' := by
    rw [← hW_eq] at hx₀W
    exact hx₀W
  rw [isOpen_pi_iff] at hW'_open
  obtain ⟨F, V, hV_mem_open, hF_sub⟩ := hW'_open x₀.1 hx₀W'
  let VN : Set CombSpace := if h : N ∈ F then V N else Set.univ
  have hVN_open : IsOpen VN := by
    by_cases h : N ∈ F
    · simp only [VN, dif_pos h]
      exact (hV_mem_open N h).1
    · simp only [VN, dif_neg h]
      exact isOpen_univ
  have hbVN : combBad ∈ VN := by
    by_cases h : N ∈ F
    · simp only [VN, dif_pos h]
      rw [← hx₀N]
      exact (hV_mem_open N h).2
    · simp only [VN, dif_neg h]
      trivial
  obtain ⟨ε, hε0, hε_ball⟩ := Metric.isOpen_iff.mp hVN_open combBad hbVN
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε0
  let pk : CombSpace :=
    ⟨(1 / ((k : ℝ) + 1), 1), Or.inr ⟨zero_le_one, le_rfl, Or.inr ⟨k, rfl⟩⟩⟩
  have hpk_VN : pk ∈ VN := by
    apply hε_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simp only [pk, combBad, Real.dist_eq, sub_zero, sub_self, abs_zero]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
    exact max_lt hk hε0
  let y : counterTop :=
    ⟨Function.update x₀.1 N pk, by
      refine ⟨N + 1, fun n hn => ?_⟩
      have hne : n ≠ N := by omega
      rw [Function.update_of_ne hne]
      exact hN n (by omega)⟩
  have hyW : y ∈ W := by
    rw [← hW_eq]
    apply hF_sub
    intro i hi
    by_cases hiN : i = N
    · subst hiN
      have hmem : pk ∈ V i := by
        have h' : pk ∈ if _ : i ∈ F then V i else Set.univ := hpk_VN
        rw [dif_pos (Finset.mem_coe.mp hi)] at h'
        exact h'
      simpa [y] using hmem
    · simp only [y, Function.update_of_ne hiN]
      exact (hV_mem_open i hi).2
  obtain ⟨γ, hγW⟩ := hW_pc.joinedIn x₀ hx₀W y hyW
  let f : ℝ → ℝ := fun t => ((γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)).1 N).1.1
  have hf_cont : Continuous f :=
    continuous_fst.comp (continuous_subtype_val.comp
      ((continuous_apply N).comp (continuous_subtype_val.comp
        (γ.continuous.comp continuous_projIcc))))
  have hf0 : f 0 = 0 := by
    simp [f, hx₀N, combBad]
  have hf1 : f 1 = 1 / ((k : ℝ) + 1) := by
    simp [f, y, pk]
  let c : ℝ := 2 / (2 * (k : ℝ) + 3)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 / ((k : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    rw [div_le_div_iff₀ h2k_pos hk_pos]
    linarith
  have hc_mem : c ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    exact ⟨hc0, hc1⟩
  obtain ⟨t, ht_mem, hft⟩ :=
    intermediate_value_Icc zero_le_one hf_cont.continuousOn hc_mem
  let s : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
  have hγsU : γ s ∈ U := hW_sub (hγW s)
  have hγs_snd_ne : ((γ s).1 N).1.2 ≠ 0 := by
    have hgt : (1 / 2 : ℝ) < ((γ s).1 N).1.2 := hγsU
    linarith
  have hγs_fst : ((γ s).1 N).1.1 = c := hft
  rcases ((γ s).1 N).2 with ⟨_, _, hy0⟩ | ⟨_, _, hx0 | ⟨m, hm⟩⟩
  · exact hγs_snd_ne hy0
  · have hc_pos : (0 : ℝ) < c := by positivity
    linarith
  · rw [hγs_fst] at hm
    have h1 : (2 : ℝ) / (2 * (k : ℝ) + 3) = 1 / ((m : ℝ) + 1) := hm
    have h2 : (2 : ℝ) * ((m : ℝ) + 1) = 2 * (k : ℝ) + 3 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
      field_simp [hm_pos.ne', hk_pos.ne'] at h1
      linarith
    have hnat : 2 * (m + 1) = 2 * k + 3 := by
      exact_mod_cast h2
    omega

private lemma counter_isEmpty_action : IsEmpty (PointedIntervalAction counterTop) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨_, _, x₀, hlpc⟩ := action_props P
  exact counter_not_lpc x₀ hlpc

private lemma counter_isEmpty_sl : IsEmpty (StraightLineHomotopy counterTop) := by
  refine ⟨fun S => ?_⟩
  exact counter_isEmpty_action.false (slToActionObj ⟨counterTop, S⟩).str

private lemma counter_no_alg :
    ¬ ∃ (A : CategoryTheory.Monad.Algebra coneMonad), Nonempty (A.A ≅ counterTop) := by
  rintro ⟨A, ⟨e⟩⟩
  let P : PointedIntervalAction A.A := (algToActionObj A).str
  let Q : PointedIntervalAction counterTop :=
    { x₀ := e.hom P.x₀
      act :=
        { toFun := fun p => e.hom (P.act (p.1, e.inv p.2))
          continuous_toFun :=
            e.hom.hom.continuous.comp
              (P.act.continuous.comp
                (continuous_fst.prodMk (e.inv.hom.continuous.comp continuous_snd))) }
      act_one := fun x => by
        change e.hom (P.act (1, e.inv x)) = x
        rw [P.act_one]
        exact ConcreteCategory.congr_hom e.inv_hom_id x
      act_zero := fun x => by
        change e.hom (P.act (0, e.inv x)) = e.hom P.x₀
        rw [P.act_zero]
      act_mul := fun s t x => by
        change e.hom (P.act (s, e.inv (e.hom (P.act (t, e.inv x))))) =
          e.hom (P.act (s * t, e.inv x))
        have hinv : e.inv (e.hom (P.act (t, e.inv x))) = P.act (t, e.inv x) :=
          ConcreteCategory.congr_hom e.hom_inv_id (P.act (t, e.inv x))
        rw [hinv, P.act_mul] }
  exact counter_isEmpty_action.false Q

end OMA.P_mo_356252

theorem OMA.solution : type_of% @OMA.S_mo_356252.main := by
  refine ⟨⟨OMA.P_mo_356252.algEquivAction.trans OMA.P_mo_356252.actionEquivSL⟩,
    ⟨OMA.P_mo_356252.algEquivAction⟩, ?_, ?_⟩
  · intro A
    exact OMA.P_mo_356252.action_props (OMA.P_mo_356252.algToActionObj A).str
  · exact ⟨OMA.P_mo_356252.counterTop, ⟨OMA.P_mo_356252.counterBase⟩, inferInstance,
      OMA.P_mo_356252.counter_contractible, OMA.P_mo_356252.counter_isEmpty_sl,
      OMA.P_mo_356252.counter_isEmpty_action, OMA.P_mo_356252.counter_no_alg⟩
