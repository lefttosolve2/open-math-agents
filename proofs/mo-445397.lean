import OMAStatements.S_mo_445397

namespace OMA.P_mo_445397

open OMA.S_mo_445397

private theorem simpHom_ext {I : TerminalIndex} {M : MonoidalModelCat}
    {X Y : SimpObj I M} {φ ψ : SimpHom X Y} (h : ∀ n, φ.app n = ψ.app n) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext n
  exact h n

private def constEv0Equiv (I : TerminalIndex) (M : MonoidalModelCat)
    (X : M.Obj) (Y : SimpObj I M) :
    Equiv (SimpHom (constObj I M X) Y) (M.Hom X (ev0Obj Y)) where
  toFun φ := φ.app I.zero
  invFun f := {
    app := fun n => M.comp (f : M.Hom X (Y.obj I.zero)) (Y.map (I.toZero n))
    naturality := fun {m n} α => by
      let f' : M.Hom X (Y.obj I.zero) := f
      change M.comp (M.id X) (M.comp f' (Y.map (I.toZero m))) =
        M.comp (M.comp f' (Y.map (I.toZero n))) (Y.map α)
      rw [M.id_comp, M.comp_assoc, ← Y.map_comp, I.toZero_unique (I.comp α (I.toZero n))]
  }
  left_inv φ := by
    apply simpHom_ext
    intro n
    dsimp only
    have hnat := φ.naturality (I.toZero n)
    let fn : M.Hom X (Y.obj n) := φ.app n
    let f0 : M.Hom X (Y.obj I.zero) := φ.app I.zero
    change M.comp (M.id X) fn = M.comp f0 (Y.map (I.toZero n)) at hnat
    rw [M.id_comp] at hnat
    exact hnat.symm
  right_inv f := by
    let f' : M.Hom X (Y.obj I.zero) := f
    change M.comp f' (Y.map (I.toZero I.zero)) = f'
    rw [← I.toZero_unique (I.id I.zero), Y.map_id, M.comp_id]

private theorem part1 (I : TerminalIndex) (M : MonoidalModelCat)
    (X : M.Obj) (Y : SimpObj I M) :
    Nonempty (Equiv (SimpHom (constObj I M X) Y) (M.Hom X (ev0Obj Y))) :=
  ⟨constEv0Equiv I M X Y⟩

private theorem constObj_tensor (I : TerminalIndex) (M : MonoidalModelCat) (X Y : M.Obj) :
    constObj I M (M.tensorObj X Y) =
    levelwiseTensor (constObj I M X) (constObj I M Y) := by
  dsimp only [constObj, levelwiseTensor]
  congr
  funext m n α
  exact (M.tensor_id X Y).symm

private theorem part2 (I : TerminalIndex) (M : MonoidalModelCat) :
    (∀ X Y : M.Obj,
       constObj I M (M.tensorObj X Y) =
       levelwiseTensor (constObj I M X) (constObj I M Y)) ∧
    constObj I M M.unitObj = levelwiseUnit I M ∧
    (∀ Y Z : SimpObj I M,
       ev0Obj (levelwiseTensor Y Z) = M.tensorObj (ev0Obj Y) (ev0Obj Z)) ∧
    ev0Obj (levelwiseUnit I M) = M.unitObj ∧
    (∀ (Y Z : SimpObj I M) (n : I.Obj),
       (adjCounit (levelwiseTensor Y Z)).app n =
       M.tensorHom ((adjCounit Y).app n) ((adjCounit Z).app n)) ∧
    (∀ n : I.Obj,
       (adjCounit (levelwiseUnit I M)).app n = M.id M.unitObj) :=
  ⟨constObj_tensor I M, rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩

private theorem part3 (I : TerminalIndex) (M : MonoidalModelCat) :
    (∀ {X Y : M.Obj} (f : M.Hom X Y),
       IsLevelwiseWE (constHom I M f) ↔ M.IsWE f) ∧
    (∀ {X Y : SimpObj I M} (φ : SimpHom X Y),
       IsLevelwiseWE φ → M.IsWE (ev0Hom φ)) ∧
    (∀ {Y₁ Z₁ Y₂ Z₂ : SimpObj I M} (φ : SimpHom Y₁ Z₁) (ψ : SimpHom Y₂ Z₂),
       IsLevelwiseWE φ → IsLevelwiseWE ψ → IsLevelwiseWE (levelwiseTensorHom φ ψ)) :=
  ⟨fun _ => ⟨fun h => h I.zero, fun h _ => h⟩,
   fun _ h => h I.zero,
   fun _ _ h₁ h₂ n => M.we_tensor (h₁ n) (h₂ n)⟩

private theorem part4_nontriv :
    ∃ φ ψ : SimpHom (levelwiseUnit DeltaIndex F2MonoidalCat)
      (levelwiseUnit DeltaIndex F2MonoidalCat), φ ≠ ψ := by
  let f0 : F2MonoidalCat.Hom F2MonoidalCat.unitObj F2MonoidalCat.unitObj :=
    ⟨false, Or.inr rfl⟩
  let f1 : F2MonoidalCat.Hom F2MonoidalCat.unitObj F2MonoidalCat.unitObj :=
    ⟨true, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨constHom DeltaIndex F2MonoidalCat f0, constHom DeltaIndex F2MonoidalCat f1, ?_⟩
  intro h
  have h0 := congrArg (fun (η : SimpHom (levelwiseUnit DeltaIndex F2MonoidalCat)
      (levelwiseUnit DeltaIndex F2MonoidalCat)) => (η.app DeltaIndex.zero).val) h
  cases h0

private theorem ordinalDayConvAux_unit_left (F : Nat → Bool) :
    ∀ p n : Nat, ordinalDayConvAux ordinalDayUnit F p n = F n := by
  intro p
  induction p with
  | zero =>
    intro n
    exact Bool.true_and (F n)
  | succ p ih =>
    intro n
    dsimp only [ordinalDayConvAux, ordinalDayUnit]
    rw [Bool.false_and, Bool.false_or]
    exact ih n

private theorem ordinalDayConv_unit_left (F : Nat → Bool) :
    ordinalDayConv ordinalDayUnit F = F := by
  funext n
  exact ordinalDayConvAux_unit_left F n n

private theorem ordinalDayUnit_sub_pos {p n : Nat} (h : p < n) :
    ordinalDayUnit (n - p) = false := by
  have hpos : 0 < n - p := Nat.sub_pos_of_lt h
  cases hsub : n - p with
  | zero => rw [hsub] at hpos; exact False.elim (Nat.not_lt_zero 0 hpos)
  | succ _ => rfl

private theorem ordinalDayConvAux_unit_right_lt (F : Nat → Bool) :
    ∀ p n : Nat, p < n → ordinalDayConvAux F ordinalDayUnit p n = false := by
  intro p
  induction p with
  | zero =>
    intro n h
    dsimp only [ordinalDayConvAux]
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero 0 h)
    | succ _ =>
      dsimp only [ordinalDayUnit]
      exact Bool.and_false _
  | succ p ih =>
    intro n h
    dsimp only [ordinalDayConvAux]
    rw [ordinalDayUnit_sub_pos h, Bool.and_false, Bool.false_or]
    exact ih n (Nat.lt_trans (Nat.lt_succ_self p) h)

private theorem ordinalDayConv_unit_right (F : Nat → Bool) :
    ordinalDayConv F ordinalDayUnit = F := by
  funext n
  cases n with
  | zero =>
    dsimp only [ordinalDayConv, ordinalDayConvAux, ordinalDayUnit]
    exact Bool.and_true (F 0)
  | succ m =>
    dsimp only [ordinalDayConv, ordinalDayConvAux]
    rw [Nat.sub_self, ordinalDayConvAux_unit_right_lt F m (m + 1) (Nat.lt_succ_self m)]
    dsimp only [ordinalDayUnit]
    rw [Bool.and_true, Bool.or_false]

private theorem constBool_ne_ordinalDayUnit : constBool true ≠ ordinalDayUnit := by
  intro h
  have h1 := congrFun h 1
  cases h1

end OMA.P_mo_445397

theorem OMA.solution : type_of% @OMA.S_mo_445397.main :=
  ⟨OMA.P_mo_445397.part1,
   OMA.P_mo_445397.part2,
   OMA.P_mo_445397.part3,
   ⟨Nat.zero_ne_one,
    OMA.P_mo_445397.part4_nontriv,
    OMA.P_mo_445397.ordinalDayConv_unit_left,
    OMA.P_mo_445397.ordinalDayConv_unit_right,
    OMA.P_mo_445397.constBool_ne_ordinalDayUnit⟩⟩
