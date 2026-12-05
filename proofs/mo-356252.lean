import OMAStatements.S_mo_356252

open CategoryTheory Topology OMA.S_mo_356252

namespace OMA.P_mo_356252

private def algebraToActionObj (A : CategoryTheory.Monad.Algebra coneMonad) :
    PointedIntervalActionSpace where
  carrier := A.A
  str :=
    { x₀ := A.a (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit))
      act :=
        { toFun := fun p =>
            A.a (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inr (Sum.inl (PUnit.unit, p.1, p.2))))
          continuous_toFun :=
            A.a.hom.continuous.comp (continuous_quotient_mk'.comp (continuous_inr.comp
              (continuous_inl.comp (Continuous.prodMk continuous_const
                (Continuous.prodMk continuous_fst continuous_snd))))) }
      act_one := fun x => by
        have h1 : Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inr (Sum.inl (PUnit.unit, 1, x))) =
            coneMonad.η.app A.A x :=
          Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.right PUnit.unit x))
        dsimp
        rw [h1]
        exact ConcreteCategory.congr_hom A.unit x
      act_zero := fun x => by
        dsimp
        exact congrArg A.a
          (Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.left PUnit.unit x))).symm
      act_mul := fun s t x => by
        let z : coneFunctor.obj (coneFunctor.obj A.A) :=
          Quotient.mk (joinSetoid PUnit.{1} (coneFunctor.obj A.A))
            (Sum.inr (Sum.inl (PUnit.unit, s,
              Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inr (Sum.inl (PUnit.unit, t, x))))))
        have h := ConcreteCategory.congr_hom A.assoc z
        exact h.symm }

private def coneMonadToAction :
    CategoryTheory.Monad.Algebra coneMonad ⥤ PointedIntervalActionSpace where
  obj A := algebraToActionObj A
  map {A B} g :=
    { toHom := g.f
      map_base := by
        have h := ConcreteCategory.congr_hom g.h (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inl PUnit.unit))
        exact h.symm
      map_act := fun s x => by
        have h := ConcreteCategory.congr_hom g.h
          (Quotient.mk (joinSetoid PUnit.{1} A.A) (Sum.inr (Sum.inl (PUnit.unit, s, x))))
        exact h.symm }
  map_id A := rfl
  map_comp f g := rfl

private def actionToAlgebraMap (B : PointedIntervalActionSpace) :
    coneFunctor.obj B.carrier ⟶ B.carrier :=
  TopCat.ofHom
    { toFun := Quotient.lift
        (Sum.elim
          (fun _ => B.str.x₀)
          (Sum.elim
            (fun q => B.str.act (q.2.1, q.2.2))
            id))
        (by
          intro a b h
          induction h with
          | rel a b hab =>
            cases hab with
            | left x y => exact (B.str.act_zero y).symm
            | right x y => exact B.str.act_one y
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      continuous_toFun := by
        apply Continuous.quotient_lift
        refine Continuous.sumElim continuous_const (Continuous.sumElim ?_ continuous_id)
        exact B.str.act.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)) }

private def actionToAlgebraObj (B : PointedIntervalActionSpace) :
    CategoryTheory.Monad.Algebra coneMonad where
  A := B.carrier
  a := actionToAlgebraMap B
  unit := by
    ext x
    rfl
  assoc := by
    ext z
    refine Quotient.inductionOn z fun a => ?_
    rcases a with x | ⟨⟨x, u, z'⟩⟩ | z'
    · rfl
    · refine Quotient.inductionOn z' fun b => ?_
      rcases b with x' | ⟨⟨x', u', y⟩⟩ | y
      · dsimp [coneFunctor, coneMu, coneMulSlice, coneMulAux]
        calc
          B.str.x₀ = B.str.act (0, B.str.x₀) := (B.str.act_zero _).symm
          _ = B.str.act (u * 0, B.str.x₀) := by rw [mul_zero]
          _ = B.str.act (u, B.str.act (0, B.str.x₀)) := (B.str.act_mul u 0 _).symm
          _ = B.str.act (u, B.str.x₀) := by rw [B.str.act_zero]
      · exact (B.str.act_mul u u' y).symm
      · rfl
    · rfl

private def actionToConeMonad :
    PointedIntervalActionSpace ⥤ CategoryTheory.Monad.Algebra coneMonad where
  obj B := actionToAlgebraObj B
  map {B₁ B₂} φ :=
    { f := φ.toHom
      h := by
        ext z
        refine Quotient.inductionOn z fun a => ?_
        rcases a with x | ⟨⟨x, u, y⟩⟩ | y
        · exact φ.map_base.symm
        · exact (φ.map_act u y).symm
        · rfl }
  map_id B := by
    apply CategoryTheory.Monad.Algebra.Hom.ext
    rfl
  map_comp f g := by
    apply CategoryTheory.Monad.Algebra.Hom.ext
    rfl

private def equivConeAction :
    CategoryTheory.Monad.Algebra coneMonad ≌ PointedIntervalActionSpace :=
  CategoryTheory.Equivalence.mk coneMonadToAction actionToConeMonad
    (NatIso.ofComponents
      (fun A => CategoryTheory.Monad.Algebra.isoMk (Iso.refl A.A) (by
        ext z
        refine Quotient.inductionOn z fun a => ?_
        rcases a with x | ⟨⟨x, u, y⟩⟩ | y
        · cases x; rfl
        · cases x; rfl
        · exact (ConcreteCategory.congr_hom A.unit y).symm))
      (fun f => by
        apply CategoryTheory.Monad.Algebra.Hom.ext
        rfl))
    (NatIso.ofComponents
      (fun B =>
        { hom := ⟨𝟙 B.carrier, rfl, fun _ _ => rfl⟩
          inv := ⟨𝟙 B.carrier, rfl, fun _ _ => rfl⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun f => rfl))

private def straightOfAction (X : TopCat.{0}) (P : PointedIntervalAction X) :
    StraightLineHomotopy X where
  x₀ := P.x₀
  h :=
    { toFun := fun p => P.act (unitInterval.symm p.1, p.2)
      continuous_toFun :=
        P.act.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
  h_zero x := by
    dsimp
    rw [unitInterval.symm_zero, P.act_one]
  h_one x := by
    dsimp
    rw [unitInterval.symm_one, P.act_zero]
  h_assoc t t' x := by
    dsimp
    rw [P.act_mul]
    congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    dsimp [unitInterval.symm]
    ring

private def actionOfStraight (X : TopCat.{0}) (S : StraightLineHomotopy X) :
    PointedIntervalAction X where
  x₀ := S.x₀
  act :=
    { toFun := fun p => S.h (unitInterval.symm p.1, p.2)
      continuous_toFun :=
        S.h.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
  act_one x := by
    dsimp
    rw [unitInterval.symm_one, S.h_zero]
  act_zero x := by
    dsimp
    rw [unitInterval.symm_zero, S.h_one]
  act_mul s t x := by
    dsimp
    rw [S.h_assoc]
    congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    dsimp [unitInterval.symm]
    ring

private def actionToStraightFunctor : PointedIntervalActionSpace ⥤ StraightLineSpace where
  obj B := ⟨B.carrier, straightOfAction B.carrier B.str⟩
  map φ := ⟨φ.toHom, φ.map_base, fun t x => φ.map_act (unitInterval.symm t) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def straightToActionFunctor : StraightLineSpace ⥤ PointedIntervalActionSpace where
  obj S := ⟨S.carrier, actionOfStraight S.carrier S.str⟩
  map φ := ⟨φ.toHom, φ.map_base, fun s x => φ.map_h (unitInterval.symm s) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def equivActionStraight : PointedIntervalActionSpace ≌ StraightLineSpace :=
  CategoryTheory.Equivalence.mk actionToStraightFunctor straightToActionFunctor
    (NatIso.ofComponents
      (fun B =>
        { hom := ⟨𝟙 B.carrier, rfl, fun s x => by
            change B.str.act (s, x) = B.str.act (unitInterval.symm (unitInterval.symm s), x)
            rw [unitInterval.symm_symm]⟩
          inv := ⟨𝟙 B.carrier, rfl, fun s x => by
            change B.str.act (unitInterval.symm (unitInterval.symm s), x) = B.str.act (s, x)
            rw [unitInterval.symm_symm]⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl))
    (NatIso.ofComponents
      (fun S =>
        { hom := ⟨𝟙 S.carrier, rfl, fun t x => by
            change S.str.h (unitInterval.symm (unitInterval.symm t), x) = S.str.h (t, x)
            rw [unitInterval.symm_symm]⟩
          inv := ⟨𝟙 S.carrier, rfl, fun t x => by
            change S.str.h (t, x) = S.str.h (unitInterval.symm (unitInterval.symm t), x)
            rw [unitInterval.symm_symm]⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl))

private lemma contractible_of_pointedAction (X : TopCat.{0}) (P : PointedIntervalAction X) :
    ContractibleSpace X := by
  let he : ContinuousMap.HomotopyEquiv X Unit :=
    { toFun := ContinuousMap.const X ()
      invFun := ContinuousMap.const Unit P.x₀
      left_inv :=
        ⟨{ toFun := fun p => P.act (p.1, p.2)
           continuous_toFun := P.act.continuous
           map_zero_left := fun x => P.act_zero x
           map_one_left := fun x => P.act_one x }⟩
      right_inv :=
        ⟨{ toFun := fun _ => ()
           continuous_toFun := continuous_const
           map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl }⟩ }
  exact ⟨⟨he⟩⟩

private lemma pointedAction_local_props (X : TopCat.{0}) (P : PointedIntervalAction X) :
    Nonempty X ∧ ContractibleSpace X ∧
    ∃ (x₀ : X), ∀ (U : Set X), IsOpen U → x₀ ∈ U →
      ∃ (W : Set X), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W ∧
        Nonempty (ContractibleSpace W) := by
  refine ⟨⟨P.x₀⟩, contractible_of_pointedAction X P, P.x₀, fun U hU hx₀U => ?_⟩
  let W : Set X := { x | ∀ s : unitInterval, P.act (s, x) ∈ U }
  have hfix : ∀ s : unitInterval, P.act (s, P.x₀) = P.x₀ := fun s => by
    calc
      P.act (s, P.x₀) = P.act (s, P.act (0, P.x₀)) := by rw [P.act_zero]
      _ = P.act (s * 0, P.x₀) := P.act_mul s 0 P.x₀
      _ = P.act (0, P.x₀) := by rw [mul_zero]
      _ = P.x₀ := P.act_zero P.x₀
  have hx₀W : P.x₀ ∈ W := fun s => by rw [hfix s]; exact hx₀U
  have hWU : W ⊆ U := fun x hx => by
    have := hx 1
    rwa [P.act_one] at this
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hpre : IsOpen (P.act ⁻¹' U) := hU.preimage P.act.continuous
    choose Jf Vf hJf hVf hsJ hxV hsub using
      fun s : unitInterval => isOpen_prod_iff.mp hpre s x (hx s)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Jf hJf
      (fun s _ => Set.mem_iUnion.mpr ⟨s, hsJ s⟩)
    refine ⟨⋂ s ∈ t, Vf s, ?_, ?_, ?_⟩
    · intro y hy s
      obtain ⟨s', hs't, hss'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
      exact hsub s' (show (s, y) ∈ Jf s' ×ˢ Vf s' from ⟨hss', Set.mem_iInter₂.mp hy s' hs't⟩)
    · exact t.finite_toSet.isOpen_biInter fun s _ => hVf s
    · exact Set.mem_iInter₂.mpr fun s _ => hxV s
  have hinv : ∀ (s : unitInterval) {x : X}, x ∈ W → P.act (s, x) ∈ W := by
    intro s x hx s'
    rw [P.act_mul]
    exact hx (s' * s)
  have hW_pc : IsPathConnected W := by
    refine ⟨P.x₀, hx₀W, fun {y} hy => ?_⟩
    refine ⟨{ toFun := fun t => P.act (t, y)
              continuous_toFun := P.act.continuous.comp (continuous_id.prodMk continuous_const)
              source' := P.act_zero y
              target' := P.act_one y }, ?_⟩
    intro t
    exact hinv t hy
  have hW_contract : Nonempty (ContractibleSpace W) := by
    let he : ContinuousMap.HomotopyEquiv W Unit :=
      { toFun := ContinuousMap.const W ()
        invFun := ContinuousMap.const Unit ⟨P.x₀, hx₀W⟩
        left_inv :=
          ⟨{ toFun := fun p => ⟨P.act (p.1, p.2.1), hinv _ p.2.2⟩
             continuous_toFun := Continuous.subtype_mk
               (P.act.continuous.comp
                 (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
             map_zero_left := fun w => Subtype.ext (P.act_zero w.1)
             map_one_left := fun w => Subtype.ext (P.act_one w.1) }⟩
        right_inv :=
          ⟨{ toFun := fun _ => ()
             continuous_toFun := continuous_const
             map_zero_left := fun _ => rfl
             map_one_left := fun _ => rfl }⟩ }
    exact ⟨⟨⟨he⟩⟩⟩
  exact ⟨W, hW_open, hx₀W, hWU, hW_pc, hW_contract⟩

private def fanSet : Set (ℝ × ℝ) :=
  { p | ∃ (r : unitInterval) (q : ℚ), (q : ℝ) ∈ unitInterval ∧ p = (r.1, r.1 * (q : ℝ)) }

private abbrev Fan := ↥fanSet

private def fanApex : Fan :=
  ⟨(0, 0), 0, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

private def fanBase : Fan :=
  ⟨(1, 0), 1, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

private noncomputable def fanPath (s : unitInterval) (z : Fan) : Fan :=
  if h : s.1 ≤ 1 / 2 then
    ⟨(1 - 2 * s.1) • z.1, by
      rcases z.2 with ⟨r, q, hq, hzp⟩
      refine ⟨⟨(1 - 2 * s.1) * r.1, ?_⟩, q, hq, ?_⟩
      · constructor
        · nlinarith [s.2.1, r.2.1, r.2.2]
        · nlinarith [s.2.1, r.2.1, r.2.2]
      · rw [hzp]
        refine Prod.ext rfl ?_
        dsimp
        ring⟩
  else
    ⟨(2 * s.1 - 1) • fanBase.1, by
      refine ⟨⟨2 * s.1 - 1, ?_⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
      · have hs : 1 / 2 < s.1 := lt_of_not_ge h
        constructor
        · nlinarith [s.2.2]
        · nlinarith [s.2.2]
      · dsimp [fanBase]
        ext <;> simp⟩

private lemma continuous_fanPath : Continuous (fun p : unitInterval × Fan => fanPath p.1 p.2) := by
  have hfun : (fun p : unitInterval × Fan => (fanPath p.1 p.2).1) =
      fun p => if (p.1 : ℝ) ≤ 1 / 2 then (1 - 2 * (p.1 : ℝ)) • p.2.1
        else (2 * (p.1 : ℝ) - 1) • fanBase.1 := by
    funext p
    dsimp [fanPath]
    split_ifs <;> rfl
  have h1 : Continuous (fun p : unitInterval × Fan => (1 - 2 * (p.1 : ℝ)) • p.2.1) :=
    (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
      (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun p : unitInterval × Fan => (2 * (p.1 : ℝ) - 1) • fanBase.1) :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).smul
      continuous_const
  have hcont_val : Continuous (fun p : unitInterval × Fan => (fanPath p.1 p.2).1) := by
    rw [hfun]
    refine Continuous.if_le h1 h2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp
    have hs : (p.1 : ℝ) = 1 / 2 := hp
    simp [hs]
  exact hcont_val.subtype_mk _

private def cexSet : Set (ℕ → Fan) := { x | x ≠ fun _ => fanApex }

private abbrev CexSpace : TopCat.{0} := TopCat.of ↥cexSet

private def sigmaK (k : ℕ) (t : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 ((2 : ℝ) ^ (k + 1) * t.1 - 1)), by
    constructor
    · exact le_min zero_le_one (le_max_left _ _)
    · exact min_le_left _ _⟩

private lemma continuous_sigmaK (k : ℕ) : Continuous (sigmaK k) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.min (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))

private lemma cexContractible : ContractibleSpace CexSpace := by
  have hx0 : (fun _ : ℕ => fanBase) ∈ cexSet := by
    intro h
    have h0 := congrFun h 0
    have h0' := congrArg (fun z : Fan => z.1.1) h0
    dsimp [fanBase, fanApex] at h0'
    norm_num at h0'
  let x₀ : CexSpace := ⟨fun _ => fanBase, hx0⟩
  have hH_mem : ∀ (t : unitInterval) (x : CexSpace),
      (fun k => fanPath (sigmaK k t) (x.1 k)) ∈ cexSet := by
    intro t x h
    by_cases ht : t.1 = 0
    · apply x.2
      funext k
      have hk := congrFun h k
      have hs : sigmaK k t = 0 := by
        apply Subtype.ext
        dsimp [sigmaK]
        rw [ht]
        norm_num
      rw [hs] at hk
      dsimp [fanPath] at hk
      rw [dif_pos (by norm_num)] at hk
      simpa using hk
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one htpos (show (1 / 2 : ℝ) < 1 by norm_num)
      have hge : 1 ≤ (2 : ℝ) ^ (k + 1) * t.1 - 1 := by
        have hk' : 1 ≤ (2 : ℝ) ^ k * t.1 := by
          have : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
          rw [this] at hk
          have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [inv_lt_iff_one_lt_mul₀ hpos, mul_comm] at hk
          exact le_of_lt hk
        have hpow : (2 : ℝ) ^ (k + 1) * t.1 = 2 * ((2 : ℝ) ^ k * t.1) := by
          rw [pow_succ', mul_assoc]
        linarith
      have hsig : sigmaK k t = 1 := by
        apply Subtype.ext
        dsimp [sigmaK]
        rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
      have hk0 := congrFun h k
      rw [hsig] at hk0
      dsimp [fanPath] at hk0
      rw [dif_neg (by norm_num)] at hk0
      have hval := congrArg (fun z : Fan => z.1.1) hk0
      simp [fanBase, fanApex] at hval
      norm_num at hval
  have hH_cont : Continuous (fun p : unitInterval × CexSpace =>
      (⟨fun k => fanPath (sigmaK k (unitInterval.symm p.1)) (p.2.1 k),
        hH_mem (unitInterval.symm p.1) p.2⟩ : CexSpace)) := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact continuous_fanPath.comp
      (((continuous_sigmaK k).comp (unitInterval.continuous_symm.comp continuous_fst)).prodMk
        ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)))
  let he : ContinuousMap.HomotopyEquiv CexSpace Unit :=
    { toFun := ContinuousMap.const CexSpace ()
      invFun := ContinuousMap.const Unit x₀
      left_inv :=
        ⟨{ toFun := fun p => ⟨fun k => fanPath (sigmaK k (unitInterval.symm p.1)) (p.2.1 k),
             hH_mem (unitInterval.symm p.1) p.2⟩
           continuous_toFun := hH_cont
           map_zero_left := fun x => Subtype.ext (funext fun k => by
             have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * 1 - 1 := by
               have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
               rw [pow_succ']
               linarith
             have h1 : sigmaK k 1 = 1 := by
               apply Subtype.ext
               dsimp [sigmaK]
               rw [max_eq_right (le_trans zero_le_one hpow), min_eq_left hpow]
             have hres : fanPath (sigmaK k (unitInterval.symm 0)) (x.1 k) = x₀.1 k := by
               rw [unitInterval.symm_zero, h1]
               dsimp [fanPath, x₀]
               rw [dif_neg (by norm_num)]
               apply Subtype.ext
               change (2 * ((1 : unitInterval) : ℝ) - 1) • fanBase.1 = fanBase.1
               rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
               norm_num
             exact hres)
           map_one_left := fun x => Subtype.ext (funext fun k => by
             have h0 : sigmaK k 0 = 0 := by
               apply Subtype.ext
               dsimp [sigmaK]
               norm_num
             have hres : fanPath (sigmaK k (unitInterval.symm 1)) (x.1 k) = x.1 k := by
               rw [unitInterval.symm_one, h0]
               dsimp [fanPath]
               rw [dif_pos (by norm_num)]
               simp
             exact hres) }⟩
      right_inv :=
        ⟨{ toFun := fun _ => ()
           continuous_toFun := continuous_const
           map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl }⟩ }
  exact ⟨⟨he⟩⟩

private lemma cex_no_local_pc (x₀ : CexSpace) :
    ∃ (U : Set CexSpace), IsOpen U ∧ x₀ ∈ U ∧
      ¬ ∃ (W : Set CexSpace), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W := by
  have hk_ex : ∃ k : ℕ, x₀.1 k ≠ fanApex := by
    by_contra h
    push Not at h
    exact x₀.2 (funext h)
  obtain ⟨k, hk⟩ := hk_ex
  rcases (x₀.1 k).2 with ⟨r₀, q₀, hq₀, hxk⟩
  have hr₀_pos : 0 < r₀.1 := by
    refine lt_of_le_of_ne r₀.2.1 ?_
    intro hr0
    apply hk
    apply Subtype.ext
    rw [hxk, ← hr0]
    simp [fanApex]
  let U : Set CexSpace := { x | 0 < (x.1 k).1.1 }
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (continuous_fst.comp (continuous_subtype_val.comp
      ((continuous_apply k).comp continuous_subtype_val)))
  have hx₀U : x₀ ∈ U := by
    dsimp [U]
    rw [hxk]
    exact hr₀_pos
  refine ⟨U, hU_open, hx₀U, ?_⟩
  rintro ⟨W, hW_open, hx₀W, hWU, hW_pc⟩
  rw [isOpen_induced_iff] at hW_open
  obtain ⟨V, hV_open, rfl⟩ := hW_open
  rw [isOpen_pi_iff] at hV_open
  obtain ⟨S, O, hO, hx₀O⟩ := hV_open x₀.1 hx₀W
  have hk_nhd : IsOpen (if k ∈ S then O k else Set.univ) := by
    by_cases h : k ∈ S
    · simp [h, (hO k h).1]
    · simp [h]
  have hx₀k_mem : x₀.1 k ∈ (if k ∈ S then O k else Set.univ) := by
    by_cases h : k ∈ S
    · simp [h, (hO k h).2]
    · simp [h]
  rw [Metric.isOpen_iff] at hk_nhd
  obtain ⟨ε, hε, hball⟩ := hk_nhd (x₀.1 k) hx₀k_mem
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
    (div_pos hε hr₀_pos))
  let δ : ℚ := 1 / (N + 1 : ℚ)
  have hδ_pos : (0 : ℝ) < δ := by positivity
  have hδ_lt_half : (δ : ℝ) < 1 / 2 := by
    have : (δ : ℝ) = 1 / (N + 1 : ℝ) := by push_cast [δ]; rfl
    rw [this]
    exact lt_of_lt_of_le hN (min_le_left _ _)
  have hδ_lt_eps : (δ : ℝ) < ε / r₀.1 := by
    have : (δ : ℝ) = 1 / (N + 1 : ℝ) := by push_cast [δ]; rfl
    rw [this]
    exact lt_of_lt_of_le hN (min_le_right _ _)
  let q₁ : ℚ := if (q₀ : ℝ) ≤ 1 / 2 then q₀ + δ else q₀ - δ
  have hq₁_ne : q₁ ≠ q₀ := by
    by_cases hq : (q₀ : ℝ) ≤ 1 / 2
    · simp only [q₁, hq, ↓reduceIte, ne_eq, add_eq_left]
      intro hd
      have : (δ : ℝ) = 0 := by exact_mod_cast hd
      linarith
    · simp only [q₁, hq, ↓reduceIte, ne_eq, sub_eq_self]
      intro hd
      have : (δ : ℝ) = 0 := by exact_mod_cast hd
      linarith
  have hq₁_mem : (q₁ : ℝ) ∈ unitInterval := by
    by_cases hq : (q₀ : ℝ) ≤ 1 / 2
    · simp only [q₁, hq, ↓reduceIte, Rat.cast_add]
      constructor <;> linarith [hq₀.1, hδ_pos, hδ_lt_half]
    · have hq' : 1 / 2 < (q₀ : ℝ) := lt_of_not_ge hq
      simp only [q₁, hq, ↓reduceIte, Rat.cast_sub]
      constructor <;> linarith [hq₀.2, hδ_pos, hδ_lt_half]
  let z₁ : Fan := ⟨(r₀.1, r₀.1 * (q₁ : ℝ)), r₀, q₁, hq₁_mem, rfl⟩
  have hz₁_dist : dist z₁ (x₀.1 k) < ε := by
    change dist (z₁.1) (x₀.1 k).1 < ε
    rw [hxk, Prod.dist_eq, max_lt_iff]
    constructor
    · simp [z₁, hε]
    · have hdif : r₀.1 * (q₁ : ℝ) - r₀.1 * (q₀ : ℝ) = r₀.1 * ((q₁ : ℝ) - (q₀ : ℝ)) := by ring
      rw [Real.dist_eq, hdif, abs_mul, abs_of_pos hr₀_pos]
      have habs : |(q₁ : ℝ) - (q₀ : ℝ)| = (δ : ℝ) := by
        dsimp [q₁]
        split_ifs
        · simp [abs_of_pos hδ_pos]
        · simp [abs_of_neg (neg_lt_zero.mpr hδ_pos)]
      rw [habs]
      exact (lt_div_iff₀' hr₀_pos).mp hδ_lt_eps
  let m : ℕ := (insert k S).sup id + 1
  have hm_ne : m ≠ k := by
    intro h
    have hle : k ≤ (insert k S).sup id := Finset.le_sup (f := id) (Finset.mem_insert_self k S)
    omega
  have hm_nmem : m ∉ S := by
    intro h
    have hle : m ≤ (insert k S).sup id :=
      Finset.le_sup (f := id) (Finset.mem_insert_of_mem h)
    omega
  let yFun : ℕ → Fan := fun i => if i = k then z₁ else if i = m then fanBase else x₀.1 i
  have hy_mem : yFun ∈ cexSet := by
    intro h
    have hm0 := congrArg (fun z : Fan => z.1.1) (congrFun h m)
    dsimp [yFun, fanBase, fanApex] at hm0
    rw [if_neg hm_ne, if_pos rfl] at hm0
    norm_num at hm0
  let y : CexSpace := ⟨yFun, hy_mem⟩
  have hyW : y ∈ Subtype.val ⁻¹' V := by
    apply hx₀O
    intro i hi
    dsimp [y, yFun]
    by_cases hik : i = k
    · subst hik
      have hi' : i ∈ S := hi
      have hzk := hball hz₁_dist
      rw [if_pos hi'] at hzk
      rw [if_pos rfl]
      exact hzk
    · have him : i ≠ m := fun h => hm_nmem (h ▸ hi)
      simp only [hik, him, ↓reduceIte]
      exact (hO i hi).2
  obtain ⟨γ, hγ⟩ := hW_pc.joinedIn x₀ hx₀W y hyW
  let φ : unitInterval → ℝ := fun t => ((γ t).1 k).1.2 / ((γ t).1 k).1.1
  have hden_pos : ∀ t : unitInterval, 0 < ((γ t).1 k).1.1 := fun t => hWU (hγ t)
  have hφ_cont : Continuous φ :=
    (continuous_snd.comp (continuous_subtype_val.comp ((continuous_apply k).comp
      (continuous_subtype_val.comp γ.continuous)))).div
      (continuous_fst.comp (continuous_subtype_val.comp ((continuous_apply k).comp
        (continuous_subtype_val.comp γ.continuous))))
      (fun t => ne_of_gt (hden_pos t))
  have hφ_rat : ∀ t : unitInterval, ∃ q : ℚ, φ t = (q : ℝ) := fun t => by
    rcases ((γ t).1 k).2 with ⟨r, q, _, hrq⟩
    have hrpos : r.1 ≠ 0 := by
      have hpos := hden_pos t
      rw [hrq] at hpos
      exact ne_of_gt hpos
    refine ⟨q, ?_⟩
    dsimp [φ]
    rw [hrq]
    field_simp [hrpos]
  have hφ0 : φ 0 = (q₀ : ℝ) := by
    dsimp [φ]
    rw [γ.source]
    have hxkr : ((x₀.1 k).1).1 = r₀.1 := by rw [hxk]
    have hxky : ((x₀.1 k).1).2 = r₀.1 * (q₀ : ℝ) := by rw [hxk]
    rw [hxkr, hxky]
    have hrne : r₀.1 ≠ 0 := ne_of_gt hr₀_pos
    field_simp [hrne]
  have hφ1 : φ 1 = (q₁ : ℝ) := by
    dsimp [φ]
    rw [γ.target]
    dsimp [y, yFun]
    rw [if_pos rfl]
    dsimp [z₁]
    have hrne : r₀.1 ≠ 0 := ne_of_gt hr₀_pos
    field_simp [hrne]
  let α : ℝ := Real.sqrt 2 - 1
  have hα0 : 0 < α := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hα1 : α < 1 := by
    have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show Real.sqrt 4 = 2 by norm_num] at hlt
    linarith
  let w : ℝ := (q₀ : ℝ) + α * ((q₁ : ℝ) - (q₀ : ℝ))
  have hw_irr : Irrational w := by
    intro ⟨q, hq⟩
    have hqne : ((q₁ : ℝ) - (q₀ : ℝ)) ≠ 0 := by
      intro h
      apply hq₁_ne
      exact_mod_cast sub_eq_zero.mp h
    have hsq : Real.sqrt 2 = ((1 + (q - q₀) / (q₁ - q₀) : ℚ) : ℝ) := by
      have hq' : (q : ℝ) = (q₀ : ℝ) + (Real.sqrt 2 - 1) * ((q₁ : ℝ) - (q₀ : ℝ)) := hq
      push_cast
      field_simp [hqne]
      linarith
    exact irrational_sqrt_two ⟨1 + (q - q₀) / (q₁ - q₀), hsq.symm⟩
  have hw_mem : w ∈ Set.uIcc (φ 0) (φ 1) := by
    rw [hφ0, hφ1, Set.mem_uIcc]
    by_cases hle : (q₀ : ℝ) ≤ (q₁ : ℝ)
    · left
      constructor <;> nlinarith [hα0, hα1]
    · right
      have hlt : (q₁ : ℝ) < (q₀ : ℝ) := lt_of_not_ge hle
      constructor <;> nlinarith [hα0, hα1]
  let g : ℝ → ℝ := fun x => φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_cont : Continuous g := hφ_cont.comp continuous_projIcc
  have hg0 : g 0 = φ 0 := by simp [g]
  have hg1 : g 1 = φ 1 := by simp [g]
  have hw_mem_g : w ∈ Set.uIcc (g 0) (g 1) := by rwa [hg0, hg1]
  have hw_img := intermediate_value_uIcc hg_cont.continuousOn hw_mem_g
  obtain ⟨x, _, hx⟩ := hw_img
  obtain ⟨q, hq⟩ := hφ_rat (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  exact hw_irr ⟨q, by rw [← hq, ← hx]⟩

end OMA.P_mo_356252

open CategoryTheory Topology OMA.S_mo_356252 OMA.P_mo_356252

theorem OMA.solution : type_of% @OMA.S_mo_356252.main := by
  refine ⟨⟨equivConeAction.trans equivActionStraight⟩, ⟨equivConeAction⟩, ?_, ?_⟩
  · intro A
    exact pointedAction_local_props A.A (coneMonadToAction.obj A).str
  · refine ⟨CexSpace, ?_, inferInstance, cexContractible, ?_, ?_, ?_⟩
    · refine ⟨⟨fun _ => fanBase, ?_⟩⟩
      intro h
      have h0 := congrArg (fun z : Fan => z.1.1) (congrFun h 0)
      dsimp [fanBase, fanApex] at h0
      norm_num at h0
    · refine ⟨fun S => ?_⟩
      let P := actionOfStraight CexSpace S
      obtain ⟨x₀, hpc⟩ := (pointedAction_local_props CexSpace P).2.2
      obtain ⟨U, hU, hx₀U, hno⟩ := cex_no_local_pc x₀
      obtain ⟨W, hW, hx₀W, hWU, hWpc, _⟩ := hpc U hU hx₀U
      exact hno ⟨W, hW, hx₀W, hWU, hWpc⟩
    · refine ⟨fun P => ?_⟩
      obtain ⟨x₀, hpc⟩ := (pointedAction_local_props CexSpace P).2.2
      obtain ⟨U, hU, hx₀U, hno⟩ := cex_no_local_pc x₀
      obtain ⟨W, hW, hx₀W, hWU, hWpc, _⟩ := hpc U hU hx₀U
      exact hno ⟨W, hW, hx₀W, hWU, hWpc⟩
    · rintro ⟨A, ⟨e⟩⟩
      let P := (coneMonadToAction.obj A).str
      obtain ⟨x₀, hpc⟩ := (pointedAction_local_props A.A P).2.2
      let homeo := TopCat.homeoOfIso e
      obtain ⟨U, hU, hx₀U, hno⟩ := cex_no_local_pc (homeo x₀)
      obtain ⟨W, hW, hx₀W, hWU, hWpc, _⟩ :=
        hpc (homeo ⁻¹' U) (hU.preimage homeo.continuous) (by simpa using hx₀U)
      refine hno ⟨homeo '' W, homeo.isOpenMap W hW, ⟨x₀, hx₀W, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hWU hy
      · exact hWpc.image homeo.continuous
