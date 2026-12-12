import OMAStatements.S_mo_108191

namespace OMA.P_mo_108191
open OMA.S_mo_108191

/-!
# Proof of mo-108191 (Derived duality for representations of a finite poset)

Constructive proof with zero `Classical.choice` (`[propext, Quot.sound]` only).
-/

section Helpers

private lemma intZMod_hom_eq_mul (φ : ZModHom intZMod intZMod) (a : Int) :
    (show Int from φ.toFun a) = a * (show Int from φ.toFun (1 : Int)) := by
  let f : Int → Int := φ.toFun
  have hf0 : f 0 = 0 := φ.map_zero
  have hfadd : ∀ x y : Int, f (x + y) = f x + f y := φ.map_add
  have hfneg : ∀ x : Int, f (-x) = -f x := φ.map_neg
  change f a = a * f 1
  have hnat : ∀ n : Nat, f (n : Int) = (n : Int) * f 1 := by
    intro n
    induction n with
    | zero =>
      change f 0 = (0 : Int) * f 1
      rw [hf0, Int.zero_mul]
    | succ k ih =>
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
      rw [hcast, hfadd, ih, Int.add_mul, Int.one_mul]
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [hns, hfneg, hnat (n + 1), Int.neg_mul]

private lemma zModHom_ext {A B : ZModObj} {f g : ZModHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private lemma repHom_ext {P : DecPoset} {F G : PosetRep P} {η₁ η₂ : RepHom F G}
    (h : ∀ w a, (η₁.app w).toFun a = (η₂.app w).toFun a) : η₁ = η₂ := by
  cases η₁; cases η₂
  have happ : _ = _ := funext (fun w => zModHom_ext (h w))
  cases happ
  rfl

private lemma strictChain_ext {P : DecPoset} {x y : P.carrier} {p : Nat}
    {c₁ c₂ : StrictChain P x y p} (h : ∀ j, c₁.vert j = c₂.vert j) : c₁ = c₂ := by
  cases c₁; cases c₂
  have hv : _ = _ := funext h
  cases hv
  rfl

private def mulIntHom (r : Int) : ZModHom intZMod intZMod where
  toFun := fun (a : Int) => a * r
  map_zero := Int.zero_mul r
  map_add := fun (a b : Int) => Int.add_mul a b r
  map_neg := fun (a : Int) => Int.neg_mul a r


private lemma not_succ1_lt_1 {n : Nat} (h : n + 1 < 1) : False :=
  Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h)

private lemma not_succ2_lt_2 {n : Nat} (h : n + 2 < 2) : False :=
  Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))

private lemma not_succ3_lt_3 {n : Nat} (h : n + 3 < 3) : False :=
  Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

end Helpers

section BoolModHelpers

private def evalBoolHom : ∀ {b₁ b₂ : Bool}, b₁ = true → b₂ = true →
    ZModHom (boolZMod b₁) (boolZMod b₂) → Int
  | true, true, _, _, φ => φ.toFun (1 : Int)
  | false, _, h, _, _ => Bool.noConfusion h
  | _, false, _, h, _ => Bool.noConfusion h

private def mkBoolMulHom (r : Int) : (b₁ b₂ : Bool) → ZModHom (boolZMod b₁) (boolZMod b₂)
  | true, true => mulIntHom r
  | true, false => boolZModHom true false
  | false, true => boolZModHom false true
  | false, false => boolZModHom false false

private lemma decToBool_eq_true {Q : Prop} (d : Decidable Q) (hq : Q) : decToBool d = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hq)

private lemma decToBool_eq_false {Q : Prop} (d : Decidable Q) (hnq : ¬ Q) : decToBool d = false := by
  cases d with
  | isTrue h => exact False.elim (hnq h)
  | isFalse _ => rfl

private lemma of_decToBool_eq_true {Q : Prop} {d : Decidable Q} (h : decToBool d = true) : Q := by
  cases d with
  | isTrue hq => exact hq
  | isFalse _ => exact Bool.noConfusion h

private lemma evalBoolHom_mkBoolMulHom {b₁ b₂ : Bool} (h₁ : b₁ = true) (h₂ : b₂ = true) (r : Int) :
    evalBoolHom h₁ h₂ (mkBoolMulHom r b₁ b₂) = r := by
  cases h₁; cases h₂
  change (1 : Int) * r = r
  exact Int.one_mul r

private lemma mkBoolMulHom_evalBoolHom {b₁ b₂ : Bool} (h₁ : b₁ = true) (h₂ : b₂ = true)
    (φ : ZModHom (boolZMod b₁) (boolZMod b₂)) :
    mkBoolMulHom (evalBoolHom h₁ h₂ φ) b₁ b₂ = φ := by
  cases h₁; cases h₂
  exact zModHom_ext (fun a => (intZMod_hom_eq_mul φ a).symm)

private lemma mkBoolMulHom_eq_of_nat {b1x b1y b2x b2y : Bool}
    (h1x : b1x = true) (h1y : b1y = true) (h2x : b2x = true) (h2y : b2y = true)
    (φ₁ : ZModHom (boolZMod b1x) (boolZMod b1y))
    (φ₂ : ZModHom (boolZMod b2x) (boolZMod b2y))
    (hnat : ∀ a, φ₂.toFun ((boolZModHom b1x b2x).toFun a) =
      (boolZModHom b1y b2y).toFun (φ₁.toFun a)) :
    mkBoolMulHom (evalBoolHom h2x h2y φ₂) b1x b1y = φ₁ := by
  cases h1x; cases h1y; cases h2x; cases h2y
  apply zModHom_ext
  intro a
  exact (intZMod_hom_eq_mul φ₂ a).symm.trans (hnat a)

private lemma mkBoolMulHom_from_false {b₁ b₂ : Bool} (h₁ : b₁ = false) (r : Int)
    (φ : ZModHom (boolZMod b₁) (boolZMod b₂)) :
    mkBoolMulHom r b₁ b₂ = φ := by
  cases h₁
  cases b₂ with
  | false => exact zModHom_ext (fun _ => rfl)
  | true => exact zModHom_ext (fun u => by cases u; exact φ.map_zero.symm)

private lemma mkBoolMulHom_to_false {b₁ b₂ : Bool} (h₂ : b₂ = false) (r : Int)
    (φ : ZModHom (boolZMod b₁) (boolZMod b₂)) :
    mkBoolMulHom r b₁ b₂ = φ := by
  cases h₂
  exact zModHom_ext (fun _ => rfl)

private lemma boolZMod_app_from_false {b₁ b₂ : Bool} (h₁ : b₁ = false)
    (φ : ZModHom (boolZMod b₁) (boolZMod b₂)) (a : (boolZMod b₁).carrier) :
    φ.toFun a = (boolZMod b₂).zero := by
  cases h₁; cases a; exact φ.map_zero

private lemma boolZMod_app_to_false {b₁ b₂ : Bool} (h₂ : b₂ = false)
    (φ : ZModHom (boolZMod b₁) (boolZMod b₂)) (a : (boolZMod b₁).carrier) :
    φ.toFun a = (boolZMod b₂).zero := by
  cases h₂; rfl

private lemma boolZMod_nat_zero_any {b₁ b₂ b₃ b₄ : Bool}
    (h₂ : b₂ = false) (h₃ : b₃ = true) (h₄ : b₄ = true)
    (φ₁ : ZModHom (boolZMod b₁) (boolZMod b₃))
    (φ₂ : ZModHom (boolZMod b₂) (boolZMod b₄))
    (a : (boolZMod b₁).carrier)
    (hnat : φ₂.toFun ((boolZModHom b₁ b₂).toFun a) =
      (boolZModHom b₃ b₄).toFun (φ₁.toFun a)) :
    φ₁.toFun a = (boolZMod b₃).zero := by
  cases h₂; cases h₃; cases h₄
  cases b₁ with
  | true => exact hnat.symm.trans φ₂.map_zero
  | false => exact hnat.symm.trans φ₂.map_zero

private lemma mkBoolMulHom_nat_inj (r : Int) {b1x b1y b2x b2y : Bool}
    (h1 : b2x = true → b1x = true)
    (h2 : b2y = true → b1y = true)
    (h3 : b2y = true → b2x = true)
    (a : (boolZMod b1x).carrier) :
    (mkBoolMulHom r b2x b2y).toFun ((boolZModHom b1x b2x).toFun a) =
    (boolZModHom b1y b2y).toFun ((mkBoolMulHom r b1x b1y).toFun a) := by
  cases b2y with
  | false => rfl
  | true =>
    have hb1y := h2 rfl
    have hb2x := h3 rfl
    have hb1x := h1 hb2x
    cases hb1x; cases hb1y; cases hb2x; rfl

private lemma mkBoolMulHom_nat_sky (r : Int) {b1e b1l b2e b2l : Bool}
    (h1 : b2l = true → b1l = true)
    (h2 : b1e = true → b2l = true → b2e = true)
    (a : (boolZMod b1e).carrier) :
    (mkBoolMulHom r b2e b2l).toFun ((boolZModHom b1e b2e).toFun a) =
    (boolZModHom b1l b2l).toFun ((mkBoolMulHom r b1e b1l).toFun a) := by
  cases b2l with
  | false => rfl
  | true =>
    have hb1l := h1 rfl
    cases hb1l
    cases b1e with
    | true =>
      have hb2e := h2 rfl rfl
      cases hb2e; rfl
    | false =>
      cases b2e with
      | false => rfl
      | true => exact Int.zero_mul r

end BoolModHelpers

section Part1_StdInjectiveHom

private def evalInjHom {P : DecPoset} {x y : P.carrier} (hyx : P.le y x)
    (η : RepHom (stdInjective P x) (stdInjective P y)) : Int :=
  evalBoolHom
    (decToBool_eq_true (P.decLe y x) hyx)
    (decToBool_eq_true (P.decLe y y) (P.le_refl y))
    (η.app y)

private def mkInjHom {P : DecPoset} {x y : P.carrier} (hyx : P.le y x) (r : Int) :
    RepHom (stdInjective P x) (stdInjective P y) where
  app := fun w => mkBoolMulHom r (decToBool (P.decLe w x)) (decToBool (P.decLe w y))
  naturality := fun {w₁ w₂} h a =>
    mkBoolMulHom_nat_inj r
      (fun h2x => decToBool_eq_true (P.decLe w₁ x) (P.le_trans h (of_decToBool_eq_true h2x)))
      (fun h2y => decToBool_eq_true (P.decLe w₁ y) (P.le_trans h (of_decToBool_eq_true h2y)))
      (fun h2y => decToBool_eq_true (P.decLe w₂ x) (P.le_trans (of_decToBool_eq_true h2y) hyx))
      a

theorem stdInjective_hom_pattern (P : DecPoset) (x y : P.carrier) :
    (P.le y x → Nonempty (RepHom (stdInjective P x) (stdInjective P y) ≃ Int)) ∧
    (¬ P.le y x → ∀ (η : RepHom (stdInjective P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · intro hyx
    refine ⟨⟨evalInjHom hyx, mkInjHom hyx, ?_, ?_⟩⟩
    · intro η
      apply repHom_ext
      intro w a
      have hApp : (mkInjHom hyx (evalInjHom hyx η)).app w = η.app w := by
        cases P.decLe w y with
        | isFalse hwy =>
          exact mkBoolMulHom_to_false
            (decToBool_eq_false (P.decLe w y) hwy)
            (evalInjHom hyx η)
            (η.app w)
        | isTrue hwy =>
          exact mkBoolMulHom_eq_of_nat
            (decToBool_eq_true (P.decLe w x) (P.le_trans hwy hyx))
            (decToBool_eq_true (P.decLe w y) hwy)
            (decToBool_eq_true (P.decLe y x) hyx)
            (decToBool_eq_true (P.decLe y y) (P.le_refl y))
            (η.app w) (η.app y) (η.naturality hwy)
      exact congrArg (fun φ => φ.toFun a) hApp
    · intro r
      exact evalBoolHom_mkBoolMulHom
        (decToBool_eq_true (P.decLe y x) hyx)
        (decToBool_eq_true (P.decLe y y) (P.le_refl y))
        r
  · intro hnyx η w a
    cases P.decLe w y with
    | isFalse hwy =>
      exact boolZMod_app_to_false (decToBool_eq_false (P.decLe w y) hwy) (η.app w) a
    | isTrue hwy =>
      exact boolZMod_nat_zero_any
        (decToBool_eq_false (P.decLe y x) hnyx)
        (decToBool_eq_true (P.decLe w y) hwy)
        (decToBool_eq_true (P.decLe y y) (P.le_refl y))
        (η.app w) (η.app y) a (η.naturality hwy a)

end Part1_StdInjectiveHom

section Part2_SkyscraperInjHom

private def evalSkyHom {P : DecPoset} {x : P.carrier}
    (η : RepHom (skyscraper P x) (stdInjective P x)) : Int :=
  evalBoolHom
    (decToBool_eq_true (P.decEq x x) rfl)
    (decToBool_eq_true (P.decLe x x) (P.le_refl x))
    (η.app x)

private def mkSkyHom {P : DecPoset} {x : P.carrier} (r : Int) :
    RepHom (skyscraper P x) (stdInjective P x) where
  app := fun w => mkBoolMulHom r (decToBool (P.decEq w x)) (decToBool (P.decLe w x))
  naturality := fun {w₁ w₂} h a =>
    mkBoolMulHom_nat_sky r
      (fun h2l => decToBool_eq_true (P.decLe w₁ x) (P.le_trans h (of_decToBool_eq_true h2l)))
      (fun h1e h2l =>
        decToBool_eq_true (P.decEq w₂ x)
          (P.le_antisymm (of_decToBool_eq_true h2l) ((of_decToBool_eq_true h1e : w₁ = x) ▸ h)))
      a

theorem skyscraper_inj_hom_pattern (P : DecPoset) (x y : P.carrier) :
    (x = y → Nonempty (RepHom (skyscraper P x) (stdInjective P y) ≃ Int)) ∧
    (x ≠ y → ∀ (η : RepHom (skyscraper P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · intro hxy
    subst hxy
    refine ⟨⟨evalSkyHom, mkSkyHom, ?_, ?_⟩⟩
    · intro η
      apply repHom_ext
      intro w a
      have hApp : (mkSkyHom (evalSkyHom η)).app w = η.app w := by
        cases P.decEq w x with
        | isTrue hwx =>
          subst hwx
          exact mkBoolMulHom_evalBoolHom
            (decToBool_eq_true (P.decEq w w) rfl)
            (decToBool_eq_true (P.decLe w w) (P.le_refl w))
            (η.app w)
        | isFalse hne =>
          exact mkBoolMulHom_from_false
            (decToBool_eq_false (P.decEq w x) hne)
            (evalSkyHom η)
            (η.app w)
      exact congrArg (fun φ => φ.toFun a) hApp
    · intro r
      exact evalBoolHom_mkBoolMulHom
        (decToBool_eq_true (P.decEq x x) rfl)
        (decToBool_eq_true (P.decLe x x) (P.le_refl x))
        r
  · intro hne η w a
    cases P.decEq w x with
    | isFalse hwx =>
      exact boolZMod_app_from_false (decToBool_eq_false (P.decEq w x) hwx) (η.app w) a
    | isTrue hwx =>
      subst hwx
      cases P.decLe w y with
      | isFalse hwy =>
        exact boolZMod_app_to_false (decToBool_eq_false (P.decLe w y) hwy) (η.app w) a
      | isTrue hwy =>
        exact boolZMod_nat_zero_any
          (decToBool_eq_false (P.decEq y w) (fun h => hne h.symm))
          (decToBool_eq_true (P.decLe w y) hwy)
          (decToBool_eq_true (P.decLe y y) (P.le_refl y))
          (η.app w) (η.app y) a (η.naturality hwy a)

end Part2_SkyscraperInjHom

section Part3_IntervalDiffSq

private lemma sumFin_zero (n : Nat) (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _), hf, Int.add_zero]

private lemma sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [ih]
    -- (a + b) + (c + d) = (a + c) + (b + d)
    let sg := sumFin m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change (sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + sg) + (f ⟨m, Nat.lt_succ_self m⟩ + g ⟨m, Nat.lt_succ_self m⟩) = (sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩) + (sg + g ⟨m, Nat.lt_succ_self m⟩)
    rw [Int.add_assoc, ← Int.add_assoc sg, Int.add_comm sg, Int.add_assoc _ sg, ← Int.add_assoc]

private lemma sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ m ih =>
    unfold sumFin
    rw [Int.mul_add, ih]

private lemma sumFin_double_skew : ∀ (p : Nat) (F : Fin (p + 1) → Fin p → Int),
    (∀ (i j : Fin p), j.val ≤ i.val →
      F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j +
      F ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = 0) →
    sumFin (p + 1) (fun i => sumFin p (fun j => F i j)) = 0
  | 0, _, _ => rfl
  | p + 1, F, hskew => by
    have houter : sumFin (p + 2) (fun i => sumFin (p + 1) (fun j => F i j)) =
        sumFin (p + 1) (fun i =>
          sumFin p (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
          F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨p, Nat.lt_succ_self p⟩) +
        sumFin (p + 1) (fun j => F ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ j) := rfl
    rw [houter, sumFin_add]
    have hih : sumFin (p + 1) (fun i =>
        sumFin p (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = 0 :=
      sumFin_double_skew p
        (fun i j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun i j hij => hskew ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
    rw [hih, Int.zero_add, ← sumFin_add]
    apply sumFin_zero
    intro j
    have hj : j.val ≤ p := Nat.le_of_lt_succ j.isLt
    have h0 := hskew ⟨p, Nat.lt_succ_self p⟩ j hj
    rw [Int.add_comm] at h0
    exact h0

private lemma altSign_succ (k : Nat) : altSign (k + 1) = -(altSign k) := by
  unfold altSign
  have hmod : (k + 1) % 2 = (k % 2 + 1) % 2 := Nat.add_mod k 1 2
  rw [hmod]
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  cases hm : k % 2 with
  | zero => rfl
  | succ r =>
    cases r with
    | zero => rfl
    | succ r' =>
      rw [hm] at hlt
      exact False.elim (not_succ2_lt_2 hlt)

private lemma dropInterior_comm {P : DecPoset} {x y : P.carrier} {p : Nat}
    (c : StrictChain P x y (p + 2)) (i j : Fin p) (hij : j.val ≤ i.val) :
    dropInterior (dropInterior c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j =
      dropInterior (dropInterior c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i := by
  apply strictChain_ext
  intro k
  unfold dropInterior
  dsimp only
  cases Nat.decLe k.val j.val with
  | isTrue hkj =>
    have hki : k.val ≤ i.val := Nat.le_trans hkj hij
    have hki1 : k.val ≤ i.val + 1 := Nat.le_trans hki (Nat.le_succ _)
    simp only [hkj, hki, hki1, ↓reduceIte]
  | isFalse hkj =>
    cases Nat.decLe k.val i.val with
    | isTrue hki =>
      have hk1i1 : k.val + 1 ≤ i.val + 1 := Nat.succ_le_succ hki
      simp only [hkj, hki, hk1i1, ↓reduceIte]
    | isFalse hki =>
      have hk1i1 : ¬ (k.val + 1 ≤ i.val + 1) := fun h => hki (Nat.le_of_succ_le_succ h)
      have hk1j : ¬ (k.val + 1 ≤ j.val) := fun h => hkj (Nat.le_trans (Nat.le_succ _) h)
      simp only [hkj, hki, hk1i1, hk1j, ↓reduceIte]

theorem intervalDiff_comp_diff (P : DecPoset) (x y : P.carrier) (p : Nat)
    (f : IntervalCochain P x y p) (c : StrictChain P x y (p + 2)) :
    intervalDiff (p + 1) (intervalDiff p f) c = 0 := by
  unfold intervalDiff
  have hpush : sumFin (p + 1) (fun i =>
      altSign i.val * sumFin p (fun j => altSign j.val * f (dropInterior (dropInterior c i) j))) =
      sumFin (p + 1) (fun i => sumFin p (fun j =>
        altSign i.val * (altSign j.val * f (dropInterior (dropInterior c i) j)))) := by
    congr 1
    funext i
    exact sumFin_mul_left p (altSign i.val) _
  rw [hpush]
  apply sumFin_double_skew p
  intro i j hij
  rw [dropInterior_comm c i j hij, altSign_succ, Int.neg_mul,
    ← Int.mul_assoc (altSign i.val), ← Int.mul_assoc (altSign j.val),
    Int.mul_comm (altSign i.val) (altSign j.val), Int.add_left_neg]

end Part3_IntervalDiffSq

section Part4_DiamondPositiveWitness

private lemma diamond_lt_rank {a b : DiamondElem} (h : diamondPoset.lt a b) :
    diamondRank a < diamondRank b := by
  cases a <;> cases b <;> first | exact absurd h.2 (fun he => he rfl) | exact False.elim h.1 | decide

private lemma diamond_chain_rank_le {x y : DiamondElem} :
    ∀ {p : Nat}, StrictChain diamondPoset x y p →
      diamondRank x + p ≤ diamondRank y
  | 0, c => by
    have h : x = y := c.end_eq.symm.trans c.start_eq
    rw [h, Nat.add_zero]
    exact Nat.le_refl _
  | p + 1, c => by
    let c' : StrictChain diamondPoset (c.vert ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩) y p :=
      { vert := fun j => c.vert ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        start_eq := c.start_eq
        end_eq := rfl
        strict_desc := fun i => c.strict_desc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ }
    have ih := diamond_chain_rank_le c'
    have hstep := diamond_lt_rank (c.strict_desc ⟨p, Nat.lt_succ_self p⟩)
    rw [c.end_eq] at hstep
    calc
      diamondRank x + (p + 1) = (diamondRank x + 1) + p := by
        rw [Nat.add_assoc, Nat.add_comm 1 p, ← Nat.add_assoc]
      _ ≤ diamondRank (c.vert ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩) + p :=
        Nat.add_le_add_right hstep p
      _ ≤ diamondRank y := ih

private lemma diamond_no_chain_of_gt {x y : DiamondElem} {p : Nat}
    (hgt : diamondRank y - diamondRank x < p) (c : StrictChain diamondPoset x y p) : False := by
  have hle := diamond_chain_rank_le c
  have hsub : p ≤ diamondRank y - diamondRank x := by
    have h1 : diamondRank x + p ≤ diamondRank x + (diamondRank y - diamondRank x) := by
      have hxy : diamondRank x ≤ diamondRank y := Nat.le_trans (Nat.le_add_right _ _) hle
      rw [Nat.add_comm (diamondRank x) (diamondRank y - diamondRank x), Nat.sub_add_cancel hxy]
      exact hle
    exact Nat.le_of_add_le_add_left h1
  exact Nat.not_le_of_gt hgt hsub

private lemma diamond_no_zero_chain {x y : DiamondElem} (hne : x ≠ y)
    (c : StrictChain diamondPoset x y 0) : False :=
  hne (c.end_eq.symm.trans c.start_eq)

private lemma intervalCoboundary_of_empty {P : DecPoset} {x y : P.carrier} (p : Nat)
    (hempty : StrictChain P x y p → False) (f : IntervalCochain P x y p) :
    IsIntervalCoboundary P x y p f := by
  cases p with
  | zero => intro c; exact False.elim (hempty c)
  | succ m => exact ⟨fun _ => 0, fun c => False.elim (hempty c)⟩

private def uniqueZeroChain (x : DiamondElem) : StrictChain diamondPoset x x 0 where
  vert := fun _ => x
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => Fin.elim0 i

private lemma uniqueZeroChain_eq (x : DiamondElem) (c : StrictChain diamondPoset x x 0) :
    c = uniqueZeroChain x := by
  apply strictChain_ext
  intro j
  cases j with
  | mk v hv =>
    cases v with
    | zero => exact c.start_eq
    | succ _ => exact False.elim (not_succ1_lt_1 hv)

private def uniqueOneChain {x y : DiamondElem} (hlt : diamondPoset.lt x y) :
    StrictChain diamondPoset x y 1 where
  vert := fun j => if j.val = 0 then y else x
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact hlt
      | succ _ => exact False.elim (not_succ1_lt_1 hv)

private lemma uniqueOneChain_eq {x y : DiamondElem} (hlt : diamondPoset.lt x y)
    (c : StrictChain diamondPoset x y 1) : c = uniqueOneChain hlt := by
  apply strictChain_ext
  intro j
  cases j with
  | mk v hv =>
    cases v with
    | zero => exact c.start_eq
    | succ v' =>
      cases v' with
      | zero => exact c.end_eq
      | succ _ => exact False.elim (not_succ2_lt_2 hv)

private lemma diamond_diag_cohom (x : DiamondElem) :
    Nonempty (IntervalCohomology diamondPoset x x 0 ≃ Int) := by
  let toF : IntervalCohomology diamondPoset x x 0 → Int :=
    Quot.lift (fun f => f.val (uniqueZeroChain x))
      (fun f₁ f₂ h => Int.sub_eq_zero.mp (h (uniqueZeroChain x)))
  let invF : Int → IntervalCohomology diamondPoset x x 0 :=
    fun n => Quot.mk _ ⟨fun _ => n, fun c => False.elim (diamond_no_chain_of_gt (by cases x <;> decide) c)⟩
  refine ⟨⟨toF, invF, ?_, fun _ => rfl⟩⟩
  intro q
  induction q using Quot.ind with
  | _ f =>
    apply Quot.sound
    intro c
    rw [uniqueZeroChain_eq x c]
    change f.val (uniqueZeroChain x) - f.val (uniqueZeroChain x) = 0
    exact Int.sub_self _

private lemma diamond_cover_cohom {x y : DiamondElem}
    (hlt : diamondPoset.lt x y) (hrank : diamondRank y - diamondRank x = 1) :
    Nonempty (IntervalCohomology diamondPoset x y 1 ≃ Int) := by
  let c₁ := uniqueOneChain hlt
  let toF : IntervalCohomology diamondPoset x y 1 → Int :=
    Quot.lift (fun f => f.val c₁)
      (fun f₁ f₂ h => by
        rcases h with ⟨g, hg⟩
        have h0 : (0 : Int) = f₁.val c₁ - f₂.val c₁ := hg c₁
        exact Int.sub_eq_zero.mp h0.symm)
  let invF : Int → IntervalCohomology diamondPoset x y 1 :=
    fun n => Quot.mk _ ⟨fun _ => n, fun c =>
      False.elim (diamond_no_chain_of_gt (by rw [hrank]; decide) c)⟩
  refine ⟨⟨toF, invF, ?_, fun _ => rfl⟩⟩
  intro q
  induction q using Quot.ind with
  | _ f =>
    apply Quot.sound
    refine ⟨fun _ => 0, fun c => ?_⟩
    rw [uniqueOneChain_eq hlt c]
    change (0 : Int) = f.val c₁ - f.val c₁
    exact (Int.sub_self _).symm

private def diaChainL : StrictChain diamondPoset .bot .top 2 where
  vert := fun j => match j.val with | 0 => .top | 1 => .left | _ => .bot
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact ⟨trivial, fun h => by cases h⟩
      | succ v' =>
        cases v' with
        | zero => exact ⟨trivial, fun h => by cases h⟩
        | succ _ => exact False.elim (not_succ2_lt_2 hv)

private def diaChainR : StrictChain diamondPoset .bot .top 2 where
  vert := fun j => match j.val with | 0 => .top | 1 => .right | _ => .bot
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact ⟨trivial, fun h => by cases h⟩
      | succ v' =>
        cases v' with
        | zero => exact ⟨trivial, fun h => by cases h⟩
        | succ _ => exact False.elim (not_succ2_lt_2 hv)

private lemma diaChain2_cases (c : StrictChain diamondPoset .bot .top 2) :
    c = diaChainL ∨ c = diaChainR := by
  have h1 := c.strict_desc ⟨0, by decide⟩
  have h2 := c.strict_desc ⟨1, by decide⟩
  rw [c.start_eq] at h1
  rw [c.end_eq] at h2
  cases hmid : c.vert ⟨1, by decide⟩ with
  | bot => rw [hmid] at h2; exact absurd rfl h2.2
  | top => rw [hmid] at h1; exact absurd rfl h1.2
  | left =>
    left
    apply strictChain_ext
    intro j
    cases j with
    | mk v hv =>
      cases v with
      | zero => exact c.start_eq
      | succ v' =>
        cases v' with
        | zero => exact hmid
        | succ v'' =>
          cases v'' with
          | zero => exact c.end_eq
          | succ _ => exact False.elim (not_succ3_lt_3 hv)
  | right =>
    right
    apply strictChain_ext
    intro j
    cases j with
    | mk v hv =>
      cases v with
      | zero => exact c.start_eq
      | succ v' =>
        cases v' with
        | zero => exact hmid
        | succ v'' =>
          cases v'' with
          | zero => exact c.end_eq
          | succ _ => exact False.elim (not_succ3_lt_3 hv)

private lemma diamond_full_cohom :
    Nonempty (IntervalCohomology diamondPoset .bot .top 2 ≃ Int) := by
  let toF : IntervalCohomology diamondPoset .bot .top 2 → Int :=
    Quot.lift (fun f => f.val diaChainL - f.val diaChainR)
      (fun f₁ f₂ h => by
        rcases h with ⟨g, hg⟩
        have hL := hg diaChainL
        have hR := hg diaChainR
        have hdrop : dropInterior diaChainL ⟨0, by decide⟩ =
            dropInterior diaChainR ⟨0, by decide⟩ := by
          apply strictChain_ext
          intro j
          cases j with
          | mk v hv =>
            cases v with
            | zero => rfl
            | succ v' =>
              cases v' with
              | zero => rfl
              | succ _ => exact False.elim (not_succ2_lt_2 hv)
        have hEq : f₁.val diaChainL - f₂.val diaChainL = f₁.val diaChainR - f₂.val diaChainR := by
          have hL' : (0 : Int) + 1 * g (dropInterior diaChainL ⟨0, by decide⟩) =
              f₁.val diaChainL - f₂.val diaChainL := hL
          have hR' : (0 : Int) + 1 * g (dropInterior diaChainR ⟨0, by decide⟩) =
              f₁.val diaChainR - f₂.val diaChainR := hR
          rw [hdrop] at hL'
          exact hL'.symm.trans hR'
        have hadd : (f₁.val diaChainL - f₁.val diaChainR) + f₂.val diaChainR =
            (f₂.val diaChainL - f₂.val diaChainR) + f₂.val diaChainR := by
          calc
            (f₁.val diaChainL - f₁.val diaChainR) + f₂.val diaChainR
                = f₁.val diaChainL - (f₁.val diaChainR - f₂.val diaChainR) := by
                  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
                    Int.neg_neg, Int.add_assoc]
            _ = f₁.val diaChainL - (f₁.val diaChainL - f₂.val diaChainL) := by rw [← hEq]
            _ = f₂.val diaChainL := by
                  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
                    ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
            _ = (f₂.val diaChainL - f₂.val diaChainR) + f₂.val diaChainR := by
                  rw [Int.sub_add_cancel]
        have hsub := congrArg (fun z => z - f₂.val diaChainR) hadd
        rw [Int.add_sub_cancel, Int.add_sub_cancel] at hsub
        exact hsub)
  let invF : Int → IntervalCohomology diamondPoset .bot .top 2 :=
    fun n => Quot.mk _
      ⟨fun c => match c.vert ⟨1, by decide⟩ with | .left => n | _ => 0,
       fun c => False.elim (diamond_no_chain_of_gt (by decide) c)⟩
  refine ⟨⟨toF, invF, ?_, fun n => by
    change n - (0 : Int) = n
    exact Int.sub_zero n⟩⟩
  intro q
  induction q using Quot.ind with
  | _ f =>
    apply Quot.sound
    refine ⟨fun _ => -(f.val diaChainR), fun c => ?_⟩
    have hdiff : intervalDiff 1 (fun _ => -(f.val diaChainR)) c = -(f.val diaChainR) := by
      change (0 : Int) + 1 * -(f.val diaChainR) = -(f.val diaChainR)
      rw [Int.zero_add, Int.one_mul]
    rw [hdiff]
    cases diaChain2_cases c with
    | inl hL =>
      rw [hL]
      change -(f.val diaChainR) = (f.val diaChainL - f.val diaChainR) - f.val diaChainL
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm (f.val diaChainL),
        Int.add_assoc, Int.add_right_neg, Int.add_zero]
    | inr hR =>
      rw [hR]
      change -(f.val diaChainR) = (0 : Int) - f.val diaChainR
      rw [Int.zero_sub]

theorem diamond_verdier_duality (x y : DiamondElem) (hxy : diamondPoset.le x y) :
    Nonempty (IntervalCohomology diamondPoset x y (diamondRank y - diamondRank x) ≃ Int) ∧
    ∀ (p : Nat), p ≠ diamondRank y - diamondRank x →
      ∀ (f : IntervalCocycle diamondPoset x y p),
        IsIntervalCoboundary diamondPoset x y p f.val := by
  cases x <;> cases y
  -- bot, bot
  · refine ⟨diamond_diag_cohom .bot, fun p hp f => ?_⟩
    cases p with
    | zero => exact False.elim (hp rfl)
    | succ m => exact intervalCoboundary_of_empty (m + 1) (fun c => diamond_no_chain_of_gt (Nat.zero_lt_succ m) c) f.val
  -- bot, left
  · refine ⟨diamond_cover_cohom ⟨trivial, fun h => by cases h⟩ rfl, fun p hp f => ?_⟩
    cases p with
    | zero => exact intervalCoboundary_of_empty 0 (diamond_no_zero_chain (fun h => by cases h)) f.val
    | succ m =>
      cases m with
      | zero => exact False.elim (hp rfl)
      | succ k => exact intervalCoboundary_of_empty (k + 2) (fun c => diamond_no_chain_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k)) c) f.val
  -- bot, right
  · refine ⟨diamond_cover_cohom ⟨trivial, fun h => by cases h⟩ rfl, fun p hp f => ?_⟩
    cases p with
    | zero => exact intervalCoboundary_of_empty 0 (diamond_no_zero_chain (fun h => by cases h)) f.val
    | succ m =>
      cases m with
      | zero => exact False.elim (hp rfl)
      | succ k => exact intervalCoboundary_of_empty (k + 2) (fun c => diamond_no_chain_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k)) c) f.val
  -- bot, top
  · refine ⟨diamond_full_cohom, fun p hp f => ?_⟩
    cases p with
    | zero => exact intervalCoboundary_of_empty 0 (diamond_no_zero_chain (fun h => by cases h)) f.val
    | succ m =>
      cases m with
      | zero =>
        refine ⟨fun _ => 0, fun c => ?_⟩
        have h0 := f.property diaChainL
        change (0 : Int) + 1 * f.val (dropInterior diaChainL ⟨0, by decide⟩) = 0 at h0
        rw [Int.zero_add, Int.one_mul] at h0
        have heq : c = dropInterior diaChainL ⟨0, by decide⟩ :=
          (uniqueOneChain_eq (x := .bot) (y := .top) ⟨trivial, fun h => by cases h⟩ c).trans
            (uniqueOneChain_eq (x := .bot) (y := .top) ⟨trivial, fun h => by cases h⟩ (dropInterior diaChainL ⟨0, by decide⟩)).symm
        rw [heq, h0]
        rfl
      | succ k =>
        cases k with
        | zero => exact False.elim (hp rfl)
        | succ r => exact intervalCoboundary_of_empty (r + 3) (fun c => diamond_no_chain_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ r))) c) f.val
  -- left, bot (impossible)
  · exact False.elim hxy
  -- left, left
  · refine ⟨diamond_diag_cohom .left, fun p hp f => ?_⟩
    cases p with
    | zero => exact False.elim (hp rfl)
    | succ m => exact intervalCoboundary_of_empty (m + 1) (fun c => diamond_no_chain_of_gt (Nat.zero_lt_succ m) c) f.val
  -- left, right (impossible)
  · exact False.elim hxy
  -- left, top
  · refine ⟨diamond_cover_cohom ⟨trivial, fun h => by cases h⟩ rfl, fun p hp f => ?_⟩
    cases p with
    | zero => exact intervalCoboundary_of_empty 0 (diamond_no_zero_chain (fun h => by cases h)) f.val
    | succ m =>
      cases m with
      | zero => exact False.elim (hp rfl)
      | succ k => exact intervalCoboundary_of_empty (k + 2) (fun c => diamond_no_chain_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k)) c) f.val
  -- right, bot (impossible)
  · exact False.elim hxy
  -- right, left (impossible)
  · exact False.elim hxy
  -- right, right
  · refine ⟨diamond_diag_cohom .right, fun p hp f => ?_⟩
    cases p with
    | zero => exact False.elim (hp rfl)
    | succ m => exact intervalCoboundary_of_empty (m + 1) (fun c => diamond_no_chain_of_gt (Nat.zero_lt_succ m) c) f.val
  -- right, top
  · refine ⟨diamond_cover_cohom ⟨trivial, fun h => by cases h⟩ rfl, fun p hp f => ?_⟩
    cases p with
    | zero => exact intervalCoboundary_of_empty 0 (diamond_no_zero_chain (fun h => by cases h)) f.val
    | succ m =>
      cases m with
      | zero => exact False.elim (hp rfl)
      | succ k => exact intervalCoboundary_of_empty (k + 2) (fun c => diamond_no_chain_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k)) c) f.val
  -- top, bot / left / right (impossible)
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  -- top, top
  · refine ⟨diamond_diag_cohom .top, fun p hp f => ?_⟩
    cases p with
    | zero => exact False.elim (hp rfl)
    | succ m => exact intervalCoboundary_of_empty (m + 1) (fun c => diamond_no_chain_of_gt (Nat.zero_lt_succ m) c) f.val

end Part4_DiamondPositiveWitness

section Part5_Chain3NegativeWitness

private def revFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

private def chain3OpIso : PosetIso chain3Poset chain3Poset.op where
  toEquiv :=
    { toFun := revFin3
      invFun := revFin3
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | zero => rfl
        | succ v' => cases v' with
          | zero => rfl
          | succ v'' => cases v'' with
            | zero => rfl
            | succ n => exact False.elim (not_succ3_lt_3 hv)
      right_inv := fun ⟨v, hv⟩ => by
        cases v with
        | zero => rfl
        | succ v' => cases v' with
          | zero => rfl
          | succ v'' => cases v'' with
            | zero => rfl
            | succ n => exact False.elim (not_succ3_lt_3 hv) }
  map_le_iff := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 2⟩
      | succ b' => cases b' with
        | zero => exact ⟨fun _ => Nat.zero_le 1, fun _ => Nat.le_succ 1⟩
        | succ b'' => cases b'' with
          | zero => exact ⟨fun _ => Nat.zero_le 2, fun _ => Nat.zero_le 2⟩
          | succ _ => exact False.elim (not_succ3_lt_3 hb)
    | succ a' => cases a' with
      | zero =>
        cases b with
        | zero => exact ⟨fun h => False.elim (Nat.not_le_of_gt (Nat.lt_succ_self 1) h),
                         fun h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ 0) h)⟩
        | succ b' => cases b' with
          | zero => exact ⟨fun _ => Nat.le_refl 1, fun _ => Nat.le_refl 1⟩
          | succ b'' => cases b'' with
            | zero => exact ⟨fun _ => Nat.le_succ 1, fun _ => Nat.zero_le 1⟩
            | succ _ => exact False.elim (not_succ3_lt_3 hb)
      | succ a'' => cases a'' with
        | zero =>
          cases b with
          | zero => exact ⟨fun h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ 1) h),
                           fun h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ 1) h)⟩
          | succ b' => cases b' with
            | zero => exact ⟨fun h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ 0) h),
                             fun h => False.elim (Nat.not_le_of_gt (Nat.lt_succ_self 1) h)⟩
            | succ b'' => cases b'' with
              | zero => exact ⟨fun _ => Nat.le_refl 2, fun _ => Nat.le_refl 0⟩
              | succ _ => exact False.elim (not_succ3_lt_3 hb)
        | succ _ => exact False.elim (not_succ3_lt_3 ha)

private lemma chain3_val_le {x y : Fin 3} :
    ∀ {p : Nat}, StrictChain chain3Poset x y p → x.val + p ≤ y.val
  | 0, c => by
    have h : x = y := c.end_eq.symm.trans c.start_eq
    rw [h, Nat.add_zero]
    exact Nat.le_refl _
  | p + 1, c => by
    let c' : StrictChain chain3Poset (c.vert ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩) y p :=
      { vert := fun j => c.vert ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        start_eq := c.start_eq
        end_eq := rfl
        strict_desc := fun i => c.strict_desc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ }
    have ih := chain3_val_le c'
    have hstep := c.strict_desc ⟨p, Nat.lt_succ_self p⟩
    have hlt : (c.vert ⟨p + 1, Nat.lt_succ_self (p + 1)⟩).val <
        (c.vert ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩).val :=
      Nat.lt_of_le_of_ne hstep.1 (fun h => hstep.2 (Fin.ext h))
    rw [c.end_eq] at hlt
    calc
      x.val + (p + 1) = (x.val + 1) + p := by
        rw [Nat.add_assoc, Nat.add_comm 1 p, ← Nat.add_assoc]
      _ ≤ (c.vert ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩).val + p :=
        Nat.add_le_add_right hlt p
      _ ≤ y.val := ih

private def chain3Full : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2 where
  vert := fun j => match j.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact ⟨Nat.le_succ 1, fun h => by have hv1 := congrArg Fin.val h; exact Nat.noConfusion (Nat.succ.inj hv1)⟩
      | succ v' =>
        cases v' with
        | zero => exact ⟨Nat.zero_le 1, fun h => by have hv0 := congrArg Fin.val h; exact Nat.noConfusion hv0⟩
        | succ _ => exact False.elim (not_succ2_lt_2 hv)

private lemma chain3_full_unique (c : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2) :
    c = chain3Full := by
  have h1 := c.strict_desc ⟨0, by decide⟩
  have h2 := c.strict_desc ⟨1, by decide⟩
  rw [c.start_eq] at h1
  rw [c.end_eq] at h2
  have hmid : c.vert ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
    cases hm : c.vert ⟨1, by decide⟩ with
    | mk v hv =>
      rw [hm] at h1 h2
      cases v with
      | zero => exact absurd rfl h2.2
      | succ v' =>
        cases v' with
        | zero => rfl
        | succ v'' =>
          cases v'' with
          | zero => exact absurd rfl h1.2
          | succ _ => exact False.elim (not_succ3_lt_3 hv)
  apply strictChain_ext
  intro j
  cases j with
  | mk v hv =>
    cases v with
    | zero => exact c.start_eq
    | succ v' =>
      cases v' with
      | zero => exact hmid
      | succ v'' =>
        cases v'' with
        | zero => exact c.end_eq
        | succ _ => exact False.elim (not_succ3_lt_3 hv)

private lemma chain3_edge_unique (c₁ c₂ : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 1) :
    c₁ = c₂ := by
  apply strictChain_ext
  intro j
  cases j with
  | mk v hv =>
    cases v with
    | zero => exact c₁.start_eq.trans c₂.start_eq.symm
    | succ v' =>
      cases v' with
      | zero => exact c₁.end_eq.trans c₂.end_eq.symm
      | succ _ => exact False.elim (not_succ2_lt_2 hv)

theorem chain3_no_verdier :
    Nonempty (PosetIso chain3Poset chain3Poset.op) ∧
    Nonempty (RepHom (stdInjective chain3Poset.op ⟨0, by decide⟩)
      (stdInjective chain3Poset.op ⟨2, by decide⟩) ≃ Int) ∧
    ∀ (p : Nat) (f : IntervalCocycle chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p),
      IsIntervalCoboundary chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p f.val := by
  refine ⟨⟨chain3OpIso⟩,
    (stdInjective_hom_pattern chain3Poset.op ⟨0, by decide⟩ ⟨2, by decide⟩).1 (Nat.zero_le 2),
    fun p f => ?_⟩
  cases p with
  | zero =>
    intro c
    exact absurd (congrArg Fin.val (c.end_eq.symm.trans c.start_eq)) (by decide)
  | succ m =>
    cases m with
    | zero =>
      refine ⟨fun _ => 0, fun c => ?_⟩
      have h0 := f.property chain3Full
      change (0 : Int) + 1 * f.val (dropInterior chain3Full ⟨0, by decide⟩) = 0 at h0
      rw [Int.zero_add, Int.one_mul] at h0
      rw [chain3_edge_unique c (dropInterior chain3Full ⟨0, by decide⟩), h0]
      rfl
    | succ k =>
      cases k with
      | zero =>
        refine ⟨fun _ => f.val chain3Full, fun c => ?_⟩
        rw [chain3_full_unique c]
        change (0 : Int) + 1 * f.val chain3Full = f.val chain3Full
        rw [Int.zero_add, Int.one_mul]
      | succ r =>
        refine ⟨fun _ => 0, fun c => ?_⟩
        have hle := chain3_val_le c
        have hgt : 2 < 0 + (r + 3) := by
          rw [Nat.zero_add]
          exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ r))
        exact False.elim (Nat.not_le_of_gt hgt hle)

end Part5_Chain3NegativeWitness

end OMA.P_mo_108191

theorem OMA.solution : type_of% @OMA.S_mo_108191.main :=
  ⟨OMA.P_mo_108191.stdInjective_hom_pattern,
   OMA.P_mo_108191.skyscraper_inj_hom_pattern,
   OMA.P_mo_108191.intervalDiff_comp_diff,
   OMA.P_mo_108191.diamond_verdier_duality,
   OMA.P_mo_108191.chain3_no_verdier⟩
