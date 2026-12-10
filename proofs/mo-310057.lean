import OMAStatements.S_mo_310057

open OMA.S_mo_310057

/-! ### Part 1: Heart Ext-Vanishing Duality -/

private theorem shiftN_shift (C : PreTriangCat) (n : Nat) (X : C.Obj) :
    C.shiftN n (C.shift X) = C.shift (C.shiftN n X) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [PreTriangCat.shiftN]
    rw [ih]

private theorem unshiftN_unshift (C : PreTriangCat) (n : Nat) (X : C.Obj) :
    C.unshiftN n (C.unshift X) = C.unshift (C.unshiftN n X) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [PreTriangCat.unshiftN]
    rw [ih]

private theorem weight_ge1_shiftN {C : PreTriangCat} (W : WeightStructure C)
    (n : Nat) {Y : C.Obj} (hY : W.ge1 Y) :
    W.ge1 (C.shiftN n Y) := by
  induction n with
  | zero => exact hY
  | succ k ih => exact W.ge1_shift ih

private theorem tstruct_ge1_unshiftN {C : PreTriangCat} (T : TStructure C)
    (n : Nat) {Y : C.Obj} (hY : T.ge1 Y) :
    T.ge1 (C.unshiftN n Y) := by
  induction n with
  | zero => exact hY
  | succ k ih => exact T.ge1_unshift ih

private theorem weight_heart_pos_ext {C : PreTriangCat} (W : WeightStructure C)
    {X Y : C.Obj} (hX : W.heart X) (hY : W.heart Y) (n : Nat) :
    C.HomZero X (C.shiftN (n + 1) Y) := by
  have h1 : W.ge1 (C.shiftN n (C.shift Y)) := weight_ge1_shiftN W n hY.2
  rw [shiftN_shift] at h1
  exact W.ortho hX.1 h1

private theorem tstruct_heart_neg_ext {C : PreTriangCat} (T : TStructure C)
    {X Y : C.Obj} (hX : T.heart X) (hY : T.heart Y) (n : Nat) :
    C.HomZero X (C.unshiftN (n + 1) Y) := by
  have h1 : T.ge1 (C.unshiftN n (C.unshift Y)) := tstruct_ge1_unshiftN T n hY.2
  rw [unshiftN_unshift] at h1
  exact T.ortho hX.1 h1

/-! ### Part 2: Bondarko's Orthogonality Characterization (Prop. 1.3.3) -/

private theorem weight_le0_iff {C : PreTriangCat} (W : WeightStructure C) (X : C.Obj) :
    W.le0 X ↔ ∀ Y, W.ge1 Y → C.HomZero X Y := by
  constructor
  · exact fun hX Y hY => W.ortho hX hY
  · intro h
    rcases W.trunc X with ⟨A, B, u, v, hA, hB, htri⟩
    have hv : v = C.zero X B := h B hB v
    have hcomp : C.comp (C.id X) v = C.zero X B := by rw [C.id_comp, hv]
    rcases C.tri_exact_left htri (C.id X) hcomp with ⟨s, hs⟩
    exact W.le0_retract ⟨s, u, hs⟩ hA

private theorem weight_ge1_iff {C : PreTriangCat} (W : WeightStructure C) (X : C.Obj) :
    W.ge1 X ↔ ∀ Y, W.le0 Y → C.HomZero Y X := by
  constructor
  · exact fun hX Y hY => W.ortho hY hX
  · intro h
    rcases W.trunc X with ⟨A, B, u, v, hA, hB, htri⟩
    have hu : u = C.zero A X := h A hA u
    have hcomp : C.comp u (C.id X) = C.zero A X := by rw [C.comp_id, hu]
    rcases C.tri_exact_right htri (C.id X) hcomp with ⟨r, hr⟩
    exact W.ge1_retract ⟨v, r, hr⟩ hB

private theorem tstruct_le0_iff {C : PreTriangCat} (T : TStructure C) (X : C.Obj) :
    T.le0 X ↔ ∀ Y, T.ge1 Y → C.HomZero X Y := by
  constructor
  · exact fun hX Y hY => T.ortho hX hY
  · intro h
    rcases T.trunc X with ⟨A, B, u, v, hA, hB, htri⟩
    have hv : v = C.zero X B := h B hB v
    have hcomp : C.comp (C.id X) v = C.zero X B := by rw [C.id_comp, hv]
    rcases C.tri_exact_left htri (C.id X) hcomp with ⟨s, hs⟩
    exact T.le0_retract ⟨s, u, hs⟩ hA

private theorem tstruct_ge1_iff {C : PreTriangCat} (T : TStructure C) (X : C.Obj) :
    T.ge1 X ↔ ∀ Y, T.le0 Y → C.HomZero Y X := by
  constructor
  · exact fun hX Y hY => T.ortho hY hX
  · intro h
    rcases T.trunc X with ⟨A, B, u, v, hA, hB, htri⟩
    have hu : u = C.zero A X := h A hA u
    have hcomp : C.comp u (C.id X) = C.zero A X := by rw [C.comp_id, hu]
    rcases C.tri_exact_right htri (C.id X) hcomp with ⟨r, hr⟩
    exact T.ge1_retract ⟨v, r, hr⟩ hB

/-! ### Part 3: Opposite-Category Self-Duality of Weight Structures -/

private def weightStructureOp {C : PreTriangCat} (W : WeightStructure C) :
    WeightStructure C.op where
  le0 := W.ge1
  ge1 := W.le0
  le0_retract := fun ⟨s, r, hsr⟩ hY => W.ge1_retract ⟨r, s, hsr⟩ hY
  ge1_retract := fun ⟨s, r, hsr⟩ hY => W.le0_retract ⟨r, s, hsr⟩ hY
  le0_unshift := W.ge1_shift
  ge1_shift := W.le0_unshift
  ortho := fun hX hY => W.ortho hY hX
  trunc := fun X => by
    rcases W.trunc X with ⟨A, B, u, v, hA, hB, htri⟩
    exact ⟨B, A, v, u, hB, hA, htri⟩

/-! ### Part 4: Highest Weight Categories & Tilting Positive-Ext Vanishing -/

private theorem homZero_of_ext_left {C : PreTriangCat} {A B Z Y : C.Obj}
    {u : C.Hom A B} {v : C.Hom B Z} (htri : C.DistTriangle u v)
    (hA : C.HomZero A Y) (hZ : C.HomZero Z Y) :
    C.HomZero B Y := by
  intro f
  have huf : C.comp u f = C.zero A Y := hA (C.comp u f)
  rcases C.tri_exact_right htri f huf with ⟨h, hh⟩
  have hh0 : h = C.zero Z Y := hZ h
  rw [← hh, hh0, C.comp_zero]

private theorem homZero_of_ext_right {C : PreTriangCat} {X A B Z : C.Obj}
    {u : C.Hom A B} {v : C.Hom B Z} (htri : C.DistTriangle u v)
    (hA : C.HomZero X A) (hZ : C.HomZero X Z) :
    C.HomZero X B := by
  intro f
  have hfv : C.comp f v = C.zero X Z := hZ (C.comp f v)
  rcases C.tri_exact_left htri f hfv with ⟨g, hg⟩
  have hg0 : g = C.zero X A := hA g
  rw [← hg, hg0, C.zero_comp]

private theorem shiftN_distTriangle (C : PreTriangCat) (n : Nat)
    {A B Z : C.Obj} {u : C.Hom A B} {v : C.Hom B Z} (htri : C.DistTriangle u v) :
    ∃ (u' : C.Hom (C.shiftN n A) (C.shiftN n B)) (v' : C.Hom (C.shiftN n B) (C.shiftN n Z)),
      C.DistTriangle u' v' := by
  induction n with
  | zero => exact ⟨u, v, htri⟩
  | succ k ih =>
    rcases ih with ⟨u', v', ht⟩
    exact ⟨C.shiftHom u', C.shiftHom v', C.tri_shift ht⟩

private theorem homZero_shift (C : PreTriangCat) {Y : C.Obj} (h : ∀ X, C.HomZero X Y) :
    ∀ X, C.HomZero X (C.shift Y) := by
  intro X f
  apply C.unshiftHom.injective
  rw [C.unshiftHom_zero]
  have h1 : ∀ (Z : C.Obj), Z = Y → ∀ g : C.Hom (C.unshift X) Z, g = C.zero (C.unshift X) Z := by
    rintro Z rfl g
    exact h (C.unshift X) g
  exact h1 _ (C.unshift_shift Y) (C.unshiftHom f)

private theorem homZero_shiftN_zeroObj (C : PreTriangCat) (n : Nat) :
    ∀ X, C.HomZero X (C.shiftN n C.zeroObj) := by
  induction n with
  | zero => exact C.zeroObj_to
  | succ k ih => exact homZero_shift C ih

private theorem filtration_pos_ext {C : PreTriangCat} {Std Costd : C.Obj → Prop}
    (hortho : HighestWeightOrthogonal C Std Costd)
    {M N : C.Obj} (hM : HasFiltration C Std M) (hN : HasFiltration C Costd N) :
    ∀ n : Nat, C.HomZero M (C.shiftN (n + 1) N) := by
  induction hM with
  | of_zero =>
    intro n
    exact C.zeroObj_from (C.shiftN (n + 1) N)
  | of_gen hStd =>
    induction hN with
    | of_zero =>
      intro n
      exact homZero_shiftN_zeroObj C (n + 1) _
    | of_gen hCostd =>
      exact hortho _ _ hStd hCostd
    | of_ext htri _ _ ihA ihZ =>
      intro n
      rcases shiftN_distTriangle C (n + 1) htri with ⟨u', v', htri'⟩
      exact homZero_of_ext_right htri' (ihA n) (ihZ n)
  | of_ext htri _ _ ihA ihZ =>
    intro n
    exact homZero_of_ext_left htri (ihA n) (ihZ n)

/-! ### Part 5: Concrete Positive & Negative Witnesses on `grBoolCat` -/

private theorem grBool_retract_imp {X Y : grBoolCat.Obj} (hret : grBoolCat.IsRetract X Y) :
    ∀ n : Int, X n = true → Y n = true := by
  rcases hret with ⟨s, r, hsr⟩
  intro n hx
  have h0 := congrFun (congrArg Subtype.val hsr) n
  dsimp only [grBoolCat] at h0
  rw [hx] at h0
  cases hs : s.1 n with
  | false => simp [hs] at h0
  | true => exact (s.2 n hs).2

private theorem grBool_split_triangle (X : Int → Bool) (P : Int → Bool) :
    let A : Int → Bool := fun n => if P n then X n else false
    let B : Int → Bool := fun n => if P n then false else X n
    let u : GrBoolHom A X := ⟨A, fun n h => by
      dsimp only [A] at h ⊢
      cases hP : P n <;> simp [hP] at h ⊢
      exact h⟩
    let v : GrBoolHom X B := ⟨B, fun n h => by
      dsimp only [B] at h ⊢
      cases hP : P n <;> simp [hP] at h ⊢
      exact h⟩
    grBoolCat.DistTriangle u v := by
  intro A B u v
  refine ⟨fun n => ?_, fun T f hfv => ?_, fun T g hug => ?_⟩
  · dsimp only [u, v, A, B]
    cases P n <;> simp
  · refine ⟨⟨fun n => f.1 n && P n, fun n hn => by
      cases hf : f.1 n with
      | false => simp [hf] at hn
      | true =>
        cases hP : P n with
        | false => simp [hf, hP] at hn
        | true =>
          dsimp only [A]
          simp [hP, (f.2 n hf).1, (f.2 n hf).2]⟩, fun n => ?_⟩
    dsimp only [u, A]
    cases hP : P n with
    | true =>
      cases hf : f.1 n with
      | false => simp
      | true => simp [(f.2 n hf).2]
    | false =>
      have h0 := hfv n
      dsimp only [v, B] at h0
      rw [if_neg (by rw [hP]; decide)] at h0
      cases hf : f.1 n with
      | false => simp
      | true =>
        rw [(f.2 n hf).2, hf] at h0
        cases h0
  · refine ⟨⟨fun n => g.1 n && !(P n), fun n hn => by
      cases hg : g.1 n with
      | false => simp [hg] at hn
      | true =>
        cases hP : P n with
        | true => simp [hg, hP] at hn
        | false =>
          dsimp only [B]
          simp [hP, (g.2 n hg).1, (g.2 n hg).2]⟩, fun n => ?_⟩
    dsimp only [v, B]
    cases hP : P n with
    | false =>
      cases hg : g.1 n with
      | false => simp
      | true => simp [(g.2 n hg).1]
    | true =>
      have h0 := hug n
      dsimp only [u, A] at h0
      rw [if_pos (by rw [hP])] at h0
      cases hg : g.1 n with
      | false => simp
      | true =>
        rw [(g.2 n hg).1, hg] at h0
        cases h0

private theorem int_sub_one_lt_zero {n : Int} (h : n < 0) : n - 1 < 0 := by
  have h1 : n - 1 < n := Int.sub_lt_self n (by decide : (0 : Int) < 1)
  exact Int.lt_trans h1 h

private theorem int_zero_le_add_one {n : Int} (h : 0 ≤ n) : 0 ≤ n + 1 := by
  exact Int.le_trans h (Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 1))

private theorem int_zero_lt_add_one {n : Int} (h : 0 < n) : 0 < n + 1 := by
  exact Int.lt_trans h (Int.lt_add_of_pos_right n (by decide : (0 : Int) < 1))

private theorem int_sub_one_le_zero {n : Int} (h : n ≤ 0) : n - 1 ≤ 0 := by
  have h1 : n - 1 ≤ n := Int.le_of_lt (Int.sub_lt_self n (by decide : (0 : Int) < 1))
  exact Int.le_trans h1 h

private def grWeightStruct : WeightStructure grBoolCat where
  le0 := fun V => ∀ n : Int, n < 0 → V n = false
  ge1 := fun V => ∀ n : Int, 0 ≤ n → V n = false
  le0_retract := fun {X _} hret hY n hn => by
    cases hx : X n with
    | false => rfl
    | true =>
      have hy := grBool_retract_imp hret n hx
      rw [hY n hn] at hy
      cases hy
  ge1_retract := fun {X _} hret hY n hn => by
    cases hx : X n with
    | false => rfl
    | true =>
      have hy := grBool_retract_imp hret n hx
      rw [hY n hn] at hy
      cases hy
  le0_unshift := fun hX n hn => hX (n - 1) (int_sub_one_lt_zero hn)
  ge1_shift := fun hY n hn => hY (n + 1) (int_zero_le_add_one hn)
  ortho := fun hX hY f => by
    apply Subtype.ext
    funext n
    cases hf : f.1 n with
    | false => rfl
    | true =>
      if hlt : n < 0 then
        have hx := (f.2 n hf).1
        rw [hX n hlt] at hx
        cases hx
      else
        have hy := (f.2 n hf).2
        rw [hY n (Int.not_lt.mp hlt)] at hy
        cases hy
  trunc := fun X => by
    let P : Int → Bool := fun n => decide (0 ≤ n)
    refine ⟨fun n => if P n then X n else false,
      fun n => if P n then false else X n,
      ⟨fun n => if P n then X n else false, fun n h => by
        cases hP : P n <;> simp [hP] at h ⊢
        exact h⟩,
      ⟨fun n => if P n then false else X n, fun n h => by
        cases hP : P n <;> simp [hP] at h ⊢
        exact h⟩,
      ?_, ?_, grBool_split_triangle X P⟩
    · intro n hn
      have hP : P n = false := decide_eq_false (Int.not_le.mpr hn)
      simp [hP]
    · intro n hn
      have hP : P n = true := decide_eq_true hn
      simp [hP]

private def grTStruct : TStructure grBoolCat where
  le0 := fun V => ∀ n : Int, 0 < n → V n = false
  ge1 := fun V => ∀ n : Int, n ≤ 0 → V n = false
  le0_retract := fun {X _} hret hY n hn => by
    cases hx : X n with
    | false => rfl
    | true =>
      have hy := grBool_retract_imp hret n hx
      rw [hY n hn] at hy
      cases hy
  ge1_retract := fun {X _} hret hY n hn => by
    cases hx : X n with
    | false => rfl
    | true =>
      have hy := grBool_retract_imp hret n hx
      rw [hY n hn] at hy
      cases hy
  le0_shift := fun hX n hn => hX (n + 1) (int_zero_lt_add_one hn)
  ge1_unshift := fun hY n hn => hY (n - 1) (int_sub_one_le_zero hn)
  ortho := fun hX hY f => by
    apply Subtype.ext
    funext n
    cases hf : f.1 n with
    | false => rfl
    | true =>
      if hgt : 0 < n then
        have hx := (f.2 n hf).1
        rw [hX n hgt] at hx
        cases hx
      else
        have hy := (f.2 n hf).2
        rw [hY n (Int.not_lt.mp hgt)] at hy
        cases hy
  trunc := fun X => by
    let P : Int → Bool := fun n => decide (n ≤ 0)
    refine ⟨fun n => if P n then X n else false,
      fun n => if P n then false else X n,
      ⟨fun n => if P n then X n else false, fun n h => by
        cases hP : P n <;> simp [hP] at h ⊢
        exact h⟩,
      ⟨fun n => if P n then false else X n, fun n h => by
        cases hP : P n <;> simp [hP] at h ⊢
        exact h⟩,
      ?_, ?_, grBool_split_triangle X P⟩
    · intro n hn
      have hP : P n = false := decide_eq_false (Int.not_le.mpr hn)
      simp [hP]
    · intro n hn
      have hP : P n = true := decide_eq_true hn
      simp [hP]

private theorem grS0_weight_heart : grWeightStruct.heart grS0 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · exact decide_eq_false (Int.ne_of_lt hn)
  · have hpos : (0 : Int) < n + 1 :=
      Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) (by
        have h := Int.add_le_add_right hn (1 : Int)
        rw [Int.zero_add] at h
        exact h)
    exact decide_eq_false (Int.ne_of_gt hpos)

private theorem grS0_tstruct_heart : grTStruct.heart grS0 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · exact decide_eq_false (Int.ne_of_gt hn)
  · have hneg : n - 1 < (0 : Int) :=
      Int.lt_of_le_of_lt (Int.sub_le_sub_right hn (1 : Int)) (by decide : (0 : Int) - 1 < 0)
    exact decide_eq_false (Int.ne_of_lt hneg)

private theorem grS0_id_ne_zero :
    grBoolCat.id grS0 ≠ grBoolCat.zero grS0 grS0 := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  exact absurd h0 (by decide)

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_310057.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C W X Y hX hY n
    exact weight_heart_pos_ext W hX hY n
  · intro C T X Y hX hY n
    exact tstruct_heart_neg_ext T hX hY n
  · intro C W X
    exact ⟨weight_le0_iff W X, weight_ge1_iff W X⟩
  · intro C T X
    exact ⟨tstruct_le0_iff T X, tstruct_ge1_iff T X⟩
  · intro C W
    exact ⟨weightStructureOp W, rfl, rfl⟩
  · intro C Std Costd hortho
    refine ⟨fun M N hM hN n => filtration_pos_ext hortho hM hN n,
      fun T₁ T₂ hT₁ hT₂ n => filtration_pos_ext hortho hT₁.1 hT₂.2 n⟩
  · refine ⟨grWeightStruct, grTStruct, grS0_weight_heart, grS0_tstruct_heart,
      grS0_id_ne_zero, ?_, ?_⟩
    · refine ⟨grS0, grS0_weight_heart.1, fun h => ?_⟩
      have hneg := h (-1) (by decide : (-1 : Int) < 0)
      exact absurd hneg (by decide)
    · refine ⟨grS0, grS0_tstruct_heart.1, fun h => ?_⟩
      have hpos := h 1 (by decide : (0 : Int) < 1)
      exact absurd hpos (by decide)
  · refine ⟨fun X => X = grS0, fun X => X = grS0, ?_,
      ⟨HasFiltration.of_gen rfl, HasFiltration.of_gen rfl⟩, grS0_id_ne_zero⟩
    intro X Y hX hY n
    subst hX
    subst hY
    exact weight_heart_pos_ext grWeightStruct grS0_weight_heart grS0_weight_heart n
