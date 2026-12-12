import OMAStatements.S_mo_279637

open OMA.S_mo_279637

namespace OMA.P_mo_279637

/-! ### Part 1: Free group `F_2 = Z * Z` on reduced words -/

private theorem mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private theorem mul_right_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun t => G.mul t (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at h1
  exact h1

private theorem inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.inv_mul_cancel G.one
  rw [G.mul_one] at h
  exact h

private theorem inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply mul_right_cancel G (c := G.inv a)
  rw [G.mul_inv_cancel, G.inv_mul_cancel]

private theorem inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply mul_right_cancel G (c := G.mul a b)
  rw [G.inv_mul_cancel, G.mul_assoc, ← G.mul_assoc (G.inv a),
    G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]

private theorem hom_map_inv {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    f.toFun (G.inv x) = H.inv (f.toFun x) := by
  apply mul_right_cancel H (c := f.toFun x)
  rw [← f.map_mul, G.inv_mul_cancel, f.map_one, H.inv_mul_cancel]

private theorem consRed_reduced (x : SignedGen) :
    ∀ w : List SignedGen, IsReduced w → IsReduced (consRed x w)
  | [], _ => trivial
  | y :: rest, hw => by
    change IsReduced (if isInversePair x y then rest else x :: y :: rest)
    cases h : isInversePair x y with
    | true =>
      change IsReduced rest
      cases rest with
      | nil => trivial
      | cons _ _ => exact hw.2
    | false =>
      change isInversePair x y = false ∧ IsReduced (y :: rest)
      exact ⟨h, hw⟩

private theorem mulRed_reduced :
    ∀ u w : List SignedGen, IsReduced w → IsReduced (mulRed u w)
  | [], _, hw => hw
  | x :: xs, w, hw => consRed_reduced x (mulRed xs w) (mulRed_reduced xs w hw)

private theorem isInversePair_iff_neg (x y : SignedGen) :
    isInversePair x y = true ↔ y = x.neg := by
  cases x with | mk gx sx =>
  cases y with | mk gy sy =>
  cases gx <;> cases gy <;> cases sx <;> cases sy <;> decide

private theorem isInversePair_neg_left (x : SignedGen) : isInversePair x.neg x = true := by
  cases x with | mk g s => cases g <;> cases s <;> rfl

private theorem isInversePair_neg_right (x : SignedGen) : isInversePair x x.neg = true := by
  cases x with | mk g s => cases g <;> cases s <;> rfl

private theorem consRed_cancel (x y : SignedGen) (hxy : isInversePair x y = true) :
    ∀ w : List SignedGen, IsReduced w → consRed x (consRed y w) = w
  | [], _ => by
    change (if isInversePair x y then [] else [x, y]) = []
    rw [hxy]
    rfl
  | z :: zs, hw => by
    change consRed x (if isInversePair y z then zs else y :: z :: zs) = z :: zs
    cases hyz : isInversePair y z with
    | true =>
      have hxz : x = z := by
        cases x with | mk gx sx =>
        cases y with | mk gy sy =>
        cases z with | mk gz sz =>
        cases gx <;> cases gy <;> cases gz <;> cases sx <;> cases sy <;> cases sz <;>
          first | rfl | exact absurd hxy (by decide) | exact absurd hyz (by decide)
      subst hxz
      cases zs with
      | nil => rfl
      | cons u us =>
        change (if isInversePair x u then us else x :: u :: us) = x :: u :: us
        rw [hw.1]
        rfl
    | false =>
      change (if isInversePair x y then z :: zs else x :: y :: z :: zs) = z :: zs
      rw [hxy]
      rfl

private theorem consRed_mulRed (x : SignedGen) :
    ∀ v w : List SignedGen, IsReduced v → IsReduced w →
      consRed x (mulRed v w) = mulRed (consRed x v) w
  | [], _, _, _ => rfl
  | y :: vs, w, _, hw => by
    change consRed x (consRed y (mulRed vs w)) =
      mulRed (if isInversePair x y then vs else x :: y :: vs) w
    cases hxy : isInversePair x y with
    | true =>
      exact consRed_cancel x y hxy (mulRed vs w) (mulRed_reduced vs w hw)
    | false =>
      rfl

private theorem mulRed_assoc :
    ∀ u v w : List SignedGen, IsReduced v → IsReduced w →
      mulRed (mulRed u v) w = mulRed u (mulRed v w)
  | [], _, _, _, _ => rfl
  | x :: xs, v, w, hv, hw => by
    change mulRed (consRed x (mulRed xs v)) w = consRed x (mulRed xs (mulRed v w))
    rw [← consRed_mulRed x (mulRed xs v) w (mulRed_reduced xs v hv) hw,
      mulRed_assoc xs v w hv hw]

private theorem mulRed_nil : ∀ u : List SignedGen, IsReduced u → mulRed u [] = u
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hu => by
    change consRed x (mulRed (y :: rest) []) = x :: y :: rest
    rw [mulRed_nil (y :: rest) hu.2]
    change (if isInversePair x y then rest else x :: y :: rest) = x :: y :: rest
    rw [hu.1]
    rfl

private theorem mulRed_append :
    ∀ u v w : List SignedGen, mulRed (u ++ v) w = mulRed u (mulRed v w)
  | [], _, _ => rfl
  | x :: xs, v, w => by
    change consRed x (mulRed (xs ++ v) w) = consRed x (mulRed xs (mulRed v w))
    rw [mulRed_append xs v w]

private def invRed : List SignedGen → List SignedGen
  | [] => []
  | x :: xs => mulRed (invRed xs) [x.neg]

private theorem invRed_reduced : ∀ u : List SignedGen, IsReduced (invRed u)
  | [] => trivial
  | x :: xs => mulRed_reduced (invRed xs) [x.neg] trivial

private theorem mulRed_invRed_left :
    ∀ u : List SignedGen, IsReduced u → mulRed (invRed u) u = []
  | [], _ => rfl
  | x :: xs, hu => by
    have hxs : IsReduced xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact hu.2
    have hmul : mulRed (invRed (x :: xs)) (x :: xs) =
        mulRed (invRed xs) (mulRed [x.neg] (x :: xs)) :=
      mulRed_assoc (invRed xs) [x.neg] (x :: xs) trivial hu
    rw [hmul]
    have hstep : mulRed [x.neg] (x :: xs) = xs := by
      change (if isInversePair x.neg x then xs else x.neg :: x :: xs) = xs
      rw [isInversePair_neg_left x]
      rfl
    rw [hstep]
    exact mulRed_invRed_left xs hxs

private theorem mulRed_invRed_right : ∀ u : List SignedGen, mulRed u (invRed u) = []
  | [] => rfl
  | x :: xs => by
    change consRed x (mulRed xs (mulRed (invRed xs) [x.neg])) = []
    rw [← mulRed_assoc xs (invRed xs) [x.neg] (invRed_reduced xs) trivial,
      mulRed_invRed_right xs]
    change (if isInversePair x x.neg then [] else [x, x.neg]) = []
    rw [isInversePair_neg_right x]
    rfl

private def freeGroup2 : Grp where
  Carrier := FreeWord
  mul u v := ⟨mulRed u.1 v.1, mulRed_reduced u.1 v.1 v.2⟩
  one := ⟨[], trivial⟩
  inv u := ⟨invRed u.1, invRed_reduced u.1⟩
  mul_assoc a b c := Subtype.ext (mulRed_assoc a.1 b.1 c.1 b.2 c.2)
  one_mul _ := Subtype.ext rfl
  mul_one a := Subtype.ext (mulRed_nil a.1 a.2)
  inv_mul_cancel a := Subtype.ext (mulRed_invRed_left a.1 a.2)
  mul_inv_cancel a := Subtype.ext (mulRed_invRed_right a.1)

private theorem freeWordGrp_proof : FreeWordGrp freeGroup2 where
  carrier_eq := rfl
  one_eq h := by cases h; rfl
  mul_eq h u v := by cases h; rfl

/-! ### Part 2: Integer powers and universal property of `Z * Z` -/

private def npow (G : Grp) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul (npow G x n) x

private def zpow (G : Grp) (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => npow G x n
  | Int.negSucc n => G.inv (npow G x (n + 1))

private theorem npow_comm_self (G : Grp) (x : G.Carrier) (n : Nat) :
    G.mul x (npow G x n) = G.mul (npow G x n) x := by
  induction n with
  | zero =>
    change G.mul x G.one = G.mul G.one x
    rw [G.mul_one, G.one_mul]
  | succ n ih =>
    change G.mul x (G.mul (npow G x n) x) = G.mul (G.mul (npow G x n) x) x
    rw [← G.mul_assoc, ih]

private theorem zpow_succ (G : Grp) (x : G.Carrier) (a : Int) :
    zpow G x (a + 1) = G.mul (zpow G x a) x := by
  cases a with
  | ofNat _ => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change G.one = G.mul (G.inv (G.mul G.one x)) x
      rw [G.one_mul, G.inv_mul_cancel]
    | succ n =>
      change G.inv (npow G x (n + 1)) = G.mul (G.inv (G.mul (npow G x (n + 1)) x)) x
      apply mul_left_cancel G (a := G.mul (npow G x (n + 1)) x)
      rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul,
        ← npow_comm_self G x (n + 1), G.mul_assoc, G.mul_inv_cancel, G.mul_one]

private theorem zpow_pred (G : Grp) (x : G.Carrier) (a : Int) :
    zpow G x (a - 1) = G.mul (zpow G x a) (G.inv x) := by
  have h := zpow_succ G x (a - 1)
  have h1 : a - 1 + 1 = a := by omega
  rw [h1] at h
  have h2 := congrArg (fun t => G.mul t (G.inv x)) h
  rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one] at h2
  exact h2.symm

private theorem zpow_add (G : Grp) (x : G.Carrier) (a b : Int) :
    zpow G x (a + b) = G.mul (zpow G x a) (zpow G x b) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : a + Int.ofNat 0 = a := Int.add_zero a
      rw [h0]
      change zpow G x a = G.mul (zpow G x a) G.one
      rw [G.mul_one]
    | succ n ih =>
      have h1 : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        change a + ((n : Int) + 1) = (a + (n : Int)) + 1
        omega
      rw [h1, zpow_succ, ih, G.mul_assoc]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := by omega
      rw [h1, zpow_pred]
      change G.mul (zpow G x a) (G.inv x) = G.mul (zpow G x a) (G.inv (G.mul G.one x))
      rw [G.one_mul]
    | succ n ih =>
      have h1 : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by omega
      rw [h1, zpow_pred, ih, G.mul_assoc]
      change G.mul (zpow G x a) (G.mul (G.inv (npow G x (n + 1))) (G.inv x)) =
        G.mul (zpow G x a) (G.inv (G.mul (npow G x (n + 1)) x))
      rw [← npow_comm_self G x (n + 1), inv_mul]

private def zpowHom (G : Grp) (x : G.Carrier) : GrpHom intAddGrp G where
  toFun n := zpow G x n
  map_one := rfl
  map_mul a b := zpow_add G x a b

private theorem grpHom_int_eq {H : Grp} (f g : GrpHom intAddGrp H)
    (h1 : f.toFun (1 : Int) = g.toFun (1 : Int)) (n : Int) :
    f.toFun n = g.toFun n := by
  have hm1 : f.toFun (-1 : Int) = g.toFun (-1 : Int) := by
    have hf := hom_map_inv f (1 : Int)
    have hg := hom_map_inv g (1 : Int)
    change f.toFun (-1 : Int) = H.inv (f.toFun (1 : Int)) at hf
    change g.toFun (-1 : Int) = H.inv (g.toFun (1 : Int)) at hg
    rw [hf, hg, h1]
  cases n with
  | ofNat k =>
    induction k with
    | zero => exact f.map_one.trans g.map_one.symm
    | succ k ih =>
      have hf := f.map_mul (Int.ofNat k) (1 : Int)
      have hg := g.map_mul (Int.ofNat k) (1 : Int)
      change f.toFun (Int.ofNat (k + 1)) = H.mul (f.toFun (Int.ofNat k)) (f.toFun (1 : Int)) at hf
      change g.toFun (Int.ofNat (k + 1)) = H.mul (g.toFun (Int.ofNat k)) (g.toFun (1 : Int)) at hg
      rw [hf, hg, ih, h1]
  | negSucc k =>
    induction k with
    | zero => exact hm1
    | succ k ih =>
      have hadd : Int.negSucc (k + 1) = Int.negSucc k + (-1 : Int) := by
        change (-(↑(k + 1) + 1) : Int) = (-(↑k + 1) : Int) + (-1 : Int)
        omega
      have hf := f.map_mul (Int.negSucc k) (-1 : Int)
      have hg := g.map_mul (Int.negSucc k) (-1 : Int)
      change f.toFun (Int.negSucc k + (-1 : Int)) = H.mul (f.toFun (Int.negSucc k)) (f.toFun (-1 : Int)) at hf
      change g.toFun (Int.negSucc k + (-1 : Int)) = H.mul (g.toFun (Int.negSucc k)) (g.toFun (-1 : Int)) at hg
      rw [hadd, hf, hg, ih, hm1]

private def iotaL : GrpHom intAddGrp freeGroup2 := zpowHom freeGroup2 freeGenA
private def iotaR : GrpHom intAddGrp freeGroup2 := zpowHom freeGroup2 freeGenB

private def evalSignedGen (H : Grp) (a b : H.Carrier) (s : SignedGen) : H.Carrier :=
  match s.gen, s.sign with
  | Gen2.a, true => a
  | Gen2.a, false => H.inv a
  | Gen2.b, true => b
  | Gen2.b, false => H.inv b

private def evalWord (H : Grp) (a b : H.Carrier) : List SignedGen → H.Carrier
  | [] => H.one
  | x :: xs => H.mul (evalSignedGen H a b x) (evalWord H a b xs)

private theorem evalSignedGen_inv (H : Grp) (a b : H.Carrier) (x y : SignedGen)
    (hxy : isInversePair x y = true) :
    H.mul (evalSignedGen H a b x) (evalSignedGen H a b y) = H.one := by
  have hy : y = x.neg := (isInversePair_iff_neg x y).mp hxy
  subst hy
  cases x with | mk gx sx =>
  cases gx <;> cases sx
  · exact H.inv_mul_cancel a
  · exact H.mul_inv_cancel a
  · exact H.inv_mul_cancel b
  · exact H.mul_inv_cancel b

private theorem evalWord_consRed (H : Grp) (a b : H.Carrier) (x : SignedGen) :
    ∀ w : List SignedGen,
      evalWord H a b (consRed x w) = H.mul (evalSignedGen H a b x) (evalWord H a b w)
  | [] => rfl
  | y :: rest => by
    change evalWord H a b (if isInversePair x y then rest else x :: y :: rest) =
      H.mul (evalSignedGen H a b x) (H.mul (evalSignedGen H a b y) (evalWord H a b rest))
    cases hxy : isInversePair x y with
    | true =>
      change evalWord H a b rest = _
      rw [← H.mul_assoc, evalSignedGen_inv H a b x y hxy, H.one_mul]
    | false =>
      rfl

private theorem evalWord_mulRed (H : Grp) (a b : H.Carrier) :
    ∀ u w : List SignedGen,
      evalWord H a b (mulRed u w) = H.mul (evalWord H a b u) (evalWord H a b w)
  | [], w => (H.one_mul _).symm
  | x :: xs, w => by
    change evalWord H a b (consRed x (mulRed xs w)) =
      H.mul (H.mul (evalSignedGen H a b x) (evalWord H a b xs)) (evalWord H a b w)
    rw [evalWord_consRed, evalWord_mulRed H a b xs w, H.mul_assoc]

private theorem freeGroup2_universal : IsFreeProductZZ freeGroup2 iotaL iotaR := by
  intro H fL fR
  let a := fL.toFun (1 : Int)
  let b := fR.toFun (1 : Int)
  let phi : GrpHom freeGroup2 H :=
    { toFun := fun w => evalWord H a b w.1
      map_one := rfl
      map_mul := fun u v => evalWord_mulRed H a b u.1 v.1 }
  have hL : ∀ n, phi.toFun (iotaL.toFun n) = fL.toFun n := by
    let compL : GrpHom intAddGrp H :=
      { toFun := fun n => phi.toFun (iotaL.toFun n)
        map_one := by rw [iotaL.map_one, phi.map_one]
        map_mul := fun x y => by rw [iotaL.map_mul, phi.map_mul] }
    intro n
    exact grpHom_int_eq compL fL (by
      change H.mul a H.one = a
      exact H.mul_one a) n
  have hR : ∀ n, phi.toFun (iotaR.toFun n) = fR.toFun n := by
    let compR : GrpHom intAddGrp H :=
      { toFun := fun n => phi.toFun (iotaR.toFun n)
        map_one := by rw [iotaR.map_one, phi.map_one]
        map_mul := fun x y => by rw [iotaR.map_mul, phi.map_mul] }
    intro n
    exact grpHom_int_eq compR fR (by
      change H.mul b H.one = b
      exact H.mul_one b) n
  refine ⟨phi, ⟨hL, hR⟩, ?_⟩
  intro psi hpsiL hpsiR x
  have hpsiGen : ∀ s : SignedGen, psi.toFun ⟨[s], trivial⟩ = evalSignedGen H a b s := by
    intro s
    cases s with | mk g sg =>
    cases g <;> cases sg
    · have h1 := hom_map_inv psi freeGenA
      have ha : psi.toFun freeGenA = a := hpsiL (1 : Int)
      change psi.toFun ⟨[⟨Gen2.a, false⟩], trivial⟩ = H.inv (psi.toFun freeGenA) at h1
      rw [h1, ha]
      rfl
    · exact hpsiL (1 : Int)
    · have h1 := hom_map_inv psi freeGenB
      have hb : psi.toFun freeGenB = b := hpsiR (1 : Int)
      change psi.toFun ⟨[⟨Gen2.b, false⟩], trivial⟩ = H.inv (psi.toFun freeGenB) at h1
      rw [h1, hb]
      rfl
    · exact hpsiR (1 : Int)
  rcases x with ⟨w, hw⟩
  induction w with
  | nil => exact psi.map_one
  | cons s ws ih =>
    have hws : IsReduced ws := by
      cases ws with
      | nil => trivial
      | cons _ _ => exact hw.2
    have hsplit : (⟨s :: ws, hw⟩ : FreeWord) =
        freeGroup2.mul ⟨[s], trivial⟩ ⟨ws, hws⟩ := by
      apply Subtype.ext
      cases ws with
      | nil => rfl
      | cons y ys =>
        change s :: y :: ys = (if isInversePair s y then ys else s :: y :: ys)
        rw [hw.1]
        rfl
    have hmul := psi.map_mul ⟨[s], trivial⟩ ⟨ws, hws⟩
    rw [← hsplit] at hmul
    rw [hmul, hpsiGen s, ih hws]
    rfl

/-! ### Part 3: Generic quotient loop group construction -/

private def invList {A : Type} (neg : A → A) : List A → List A
  | [] => []
  | x :: xs => invList neg xs ++ [neg x]

private def loopMul {A : Type} (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q)) :
    Quot R → Quot R → Quot R :=
  Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk R (u ++ v)) (fun v₁ v₂ h => by
      have h1 := hctx u [] v₁ v₂ h
      rw [List.append_nil, List.append_nil] at h1
      exact Quot.sound h1))
    (fun u₁ u₂ h => funext fun q => by
      induction q using Quot.ind with
      | _ v =>
        exact Quot.sound (hctx [] v u₁ u₂ h))

private theorem loopMul_assoc {A : Type} (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (x y z : Quot R) :
    loopMul R hctx (loopMul R hctx x y) z = loopMul R hctx x (loopMul R hctx y z) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      induction z using Quot.ind with
      | _ w =>
        change Quot.mk R ((u ++ v) ++ w) = Quot.mk R (u ++ (v ++ w))
        rw [List.append_assoc]

private theorem loopMul_one {A : Type} (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (x : Quot R) : loopMul R hctx x (Quot.mk R []) = x := by
  induction x using Quot.ind with
  | _ u =>
    change Quot.mk R (u ++ []) = Quot.mk R u
    rw [List.append_nil]

private theorem loopOne_mul {A : Type} (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (x : Quot R) : loopMul R hctx (Quot.mk R []) x = x := by
  induction x using Quot.ind with
  | _ u => rfl

private theorem loop_inv_cancel_r {A : Type} (neg : A → A)
    (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (hcancel : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) :
    ∀ u : List A, Quot.mk R (u ++ invList neg u) = Quot.mk R []
  | [] => rfl
  | x :: xs => by
    have ih := loop_inv_cancel_r neg R hctx hcancel xs
    have h1 : (x :: xs) ++ invList neg (x :: xs) =
        ([x] ++ (xs ++ invList neg xs)) ++ [neg x] := by
      simp [invList, List.append_assoc]
    have h2 : Quot.mk R (([x] ++ (xs ++ invList neg xs)) ++ [neg x]) =
        loopMul R hctx (loopMul R hctx (Quot.mk R [x]) (Quot.mk R (xs ++ invList neg xs)))
          (Quot.mk R [neg x]) := rfl
    rw [h1, h2, ih]
    change Quot.mk R (([x] ++ []) ++ [neg x]) = Quot.mk R []
    exact Quot.sound (hcancel [] [] x)

private theorem loop_inv_cancel_l {A : Type} (neg : A → A) (neg_neg : ∀ x, neg (neg x) = x)
    (R : List A → List A → Prop)
    (hcancel : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) :
    ∀ u : List A, Quot.mk R (invList neg u ++ u) = Quot.mk R []
  | [] => rfl
  | x :: xs => by
    have ih := loop_inv_cancel_l neg neg_neg R hcancel xs
    have h1 : invList neg (x :: xs) ++ (x :: xs) =
        (invList neg xs ++ [neg x, x]) ++ xs := by
      simp [invList, List.append_assoc]
    have h2 : R (invList neg xs ++ [neg x, neg (neg x)] ++ xs) (invList neg xs ++ xs) :=
      hcancel (invList neg xs) xs (neg x)
    rw [neg_neg x] at h2
    rw [h1]
    exact (Quot.sound h2).trans ih

private def loopInv {A : Type} (neg : A → A) (neg_neg : ∀ x, neg (neg x) = x)
    (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (hcancel : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) :
    Quot R → Quot R :=
  Quot.lift (fun u => Quot.mk R (invList neg u)) (fun u v h => by
    have huv : Quot.mk R u = Quot.mk R v := Quot.sound h
    have step1 : Quot.mk R (invList neg u) =
        loopMul R hctx (Quot.mk R (invList neg u)) (Quot.mk R (v ++ invList neg v)) := by
      rw [loop_inv_cancel_r neg R hctx hcancel v, loopMul_one]
    have step2 : loopMul R hctx (Quot.mk R (invList neg u)) (Quot.mk R (v ++ invList neg v)) =
        loopMul R hctx (loopMul R hctx (Quot.mk R (invList neg u)) (Quot.mk R v))
          (Quot.mk R (invList neg v)) :=
      (loopMul_assoc R hctx (Quot.mk R (invList neg u)) (Quot.mk R v)
        (Quot.mk R (invList neg v))).symm
    rw [step1, step2, ← huv]
    change loopMul R hctx (Quot.mk R (invList neg u ++ u)) (Quot.mk R (invList neg v)) = _
    rw [loop_inv_cancel_l neg neg_neg R hcancel u, loopOne_mul])

private abbrev mkLoopGrp (A : Type) (neg : A → A) (neg_neg : ∀ x, neg (neg x) = x)
    (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (hcancel : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) : Grp where
  Carrier := Quot R
  mul := loopMul R hctx
  one := Quot.mk R []
  inv := loopInv neg neg_neg R hctx hcancel
  mul_assoc := loopMul_assoc R hctx
  one_mul := loopOne_mul R hctx
  mul_one := loopMul_one R hctx
  inv_mul_cancel := fun x => by
    induction x using Quot.ind with
    | _ u => exact loop_inv_cancel_l neg neg_neg R hcancel u
  mul_inv_cancel := fun x => by
    induction x using Quot.ind with
    | _ u => exact loop_inv_cancel_r neg R hctx hcancel u

private theorem mkLoopGrp_spec (A : Type) (neg : A → A) (neg_neg : ∀ x, neg (neg x) = x)
    (R : List A → List A → Prop)
    (hctx : ∀ p q u v, R u v → R (p ++ u ++ q) (p ++ v ++ q))
    (hcancel : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) :
    LoopGrp A R (mkLoopGrp A neg neg_neg R hctx hcancel) :=
  ⟨rfl, fun h => by cases h; rfl, fun h _ _ => by cases h; rfl⟩

private theorem signedGen_neg_neg (x : SignedGen) : x.neg.neg = x := by
  cases x with | mk g s => cases s <;> rfl

private theorem signedPuncGen_neg_neg (x : SignedPuncGen) : x.neg.neg = x := by
  cases x with | mk g s => cases s <;> rfl

private theorem wedgeRel_ctx (p q u v : List SignedGen) (h : WedgeRel u v) :
    WedgeRel (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | cancel u' v' x =>
    have h1 : p ++ (u' ++ [x, x.neg] ++ v') ++ q = (p ++ u') ++ [x, x.neg] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ v') ++ q = (p ++ u') ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact WedgeRel.cancel (p ++ u') (v' ++ q) x

private theorem puncTorusRel_ctx (p q u v : List SignedPuncGen) (h : PuncTorusRel u v) :
    PuncTorusRel (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | cancel u' v' x =>
    have h1 : p ++ (u' ++ [x, x.neg] ++ v') ++ q = (p ++ u') ++ [x, x.neg] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ v') ++ q = (p ++ u') ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact PuncTorusRel.cancel (p ++ u') (v' ++ q) x
  | attach u' v' =>
    have h1 : p ++ (u' ++ [⟨PuncGen.c, true⟩] ++ v') ++ q =
        (p ++ u') ++ [⟨PuncGen.c, true⟩] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ puncCommWord ++ v') ++ q =
        (p ++ u') ++ puncCommWord ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact PuncTorusRel.attach (p ++ u') (v' ++ q)

private theorem torusRel_ctx (p q u v : List SignedPuncGen) (h : TorusRel u v) :
    TorusRel (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | cancel u' v' x =>
    have h1 : p ++ (u' ++ [x, x.neg] ++ v') ++ q = (p ++ u') ++ [x, x.neg] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ v') ++ q = (p ++ u') ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact TorusRel.cancel (p ++ u') (v' ++ q) x
  | attach u' v' =>
    have h1 : p ++ (u' ++ [⟨PuncGen.c, true⟩] ++ v') ++ q =
        (p ++ u') ++ [⟨PuncGen.c, true⟩] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ puncCommWord ++ v') ++ q =
        (p ++ u') ++ puncCommWord ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact TorusRel.attach (p ++ u') (v' ++ q)
  | fillPuncture u' v' =>
    have h1 : p ++ (u' ++ [⟨PuncGen.c, true⟩] ++ v') ++ q =
        (p ++ u') ++ [⟨PuncGen.c, true⟩] ++ (v' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (u' ++ v') ++ q = (p ++ u') ++ (v' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact TorusRel.fillPuncture (p ++ u') (v' ++ q)

private abbrev wedgePack :=
  mkLoopGrp SignedGen SignedGen.neg signedGen_neg_neg WedgeRel wedgeRel_ctx WedgeRel.cancel

private abbrev puncPack :=
  mkLoopGrp SignedPuncGen SignedPuncGen.neg signedPuncGen_neg_neg
    PuncTorusRel puncTorusRel_ctx PuncTorusRel.cancel

private abbrev torusPack :=
  mkLoopGrp SignedPuncGen SignedPuncGen.neg signedPuncGen_neg_neg
    TorusRel torusRel_ctx TorusRel.cancel

/-! ### Part 4: Encode-decode isomorphism `pi_1(S^1 v S^1) ~= F_2` -/

private theorem consRed_wedge_eq (x : SignedGen) :
    ∀ w : List SignedGen, Quot.mk WedgeRel (consRed x w) = Quot.mk WedgeRel (x :: w)
  | [] => rfl
  | y :: rest => by
    change Quot.mk WedgeRel (if isInversePair x y then rest else x :: y :: rest) =
      Quot.mk WedgeRel (x :: y :: rest)
    cases hxy : isInversePair x y with
    | true =>
      have hy : y = x.neg := (isInversePair_iff_neg x y).mp hxy
      subst hy
      exact (Quot.sound (WedgeRel.cancel [] rest x)).symm
    | false =>
      rfl

private theorem mulRed_wedge_eq :
    ∀ u : List SignedGen, Quot.mk WedgeRel (mulRed u []) = Quot.mk WedgeRel u
  | [] => rfl
  | x :: xs => by
    change Quot.mk WedgeRel (consRed x (mulRed xs [])) = Quot.mk WedgeRel (x :: xs)
    rw [consRed_wedge_eq x (mulRed xs [])]
    change wedgePack.mul (Quot.mk WedgeRel [x]) (Quot.mk WedgeRel (mulRed xs [])) =
      wedgePack.mul (Quot.mk WedgeRel [x]) (Quot.mk WedgeRel xs)
    rw [mulRed_wedge_eq xs]

private def isoWedgeFree : GrpIso wedgePack freeGroup2 := by
  have henc_resp : ∀ u v : List SignedGen, WedgeRel u v →
      (⟨mulRed u [], mulRed_reduced u [] trivial⟩ : FreeWord) =
      ⟨mulRed v [], mulRed_reduced v [] trivial⟩ := by
    intro u v h
    cases h with
    | cancel u' v' x =>
      apply Subtype.ext
      change mulRed (u' ++ [x, x.neg] ++ v') [] = mulRed (u' ++ v') []
      rw [mulRed_append, mulRed_append, mulRed_append]
      have hc : mulRed [x, x.neg] (mulRed v' []) = mulRed v' [] := by
        change consRed x (consRed x.neg (mulRed v' [])) = mulRed v' []
        exact consRed_cancel x x.neg (isInversePair_neg_right x)
          (mulRed v' []) (mulRed_reduced v' [] trivial)
      rw [hc]
  let enc : wedgePack.Carrier → FreeWord :=
    Quot.lift (fun u => ⟨mulRed u [], mulRed_reduced u [] trivial⟩) henc_resp
  let dec : FreeWord → wedgePack.Carrier :=
    fun w => Quot.mk WedgeRel w.1
  have henc_mul : ∀ x y : wedgePack.Carrier,
      enc (wedgePack.mul x y) = freeGroup2.mul (enc x) (enc y) := by
    intro x y
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    apply Subtype.ext
    change mulRed (u ++ v) [] = mulRed (mulRed u []) (mulRed v [])
    rw [mulRed_append, mulRed_assoc u [] (mulRed v []) trivial (mulRed_reduced v [] trivial)]
    rfl
  have hdec_mul : ∀ u v : FreeWord,
      dec (freeGroup2.mul u v) = wedgePack.mul (dec u) (dec v) := by
    intro u v
    change Quot.mk WedgeRel (mulRed u.1 v.1) = Quot.mk WedgeRel (u.1 ++ v.1)
    have h1 : mulRed u.1 v.1 = mulRed (u.1 ++ v.1) [] := by
      rw [mulRed_append, mulRed_nil v.1 v.2]
    rw [h1]
    exact mulRed_wedge_eq (u.1 ++ v.1)
  exact
    { toHom := { toFun := enc, map_one := rfl, map_mul := henc_mul }
      invHom := { toFun := dec, map_one := rfl, map_mul := hdec_mul }
      left_inv := fun x => by
        induction x using Quot.ind with | _ u => exact mulRed_wedge_eq u
      right_inv := fun w => Subtype.ext (mulRed_nil w.1 w.2) }

/-! ### Part 5: Deformation retraction `pi_1(S_{1,1}) ~= pi_1(S^1 v S^1)` -/

private def inclGen (s : SignedGen) : SignedPuncGen :=
  match s.gen with
  | Gen2.a => ⟨PuncGen.a, s.sign⟩
  | Gen2.b => ⟨PuncGen.b, s.sign⟩

private def inclWord : List SignedGen → List SignedPuncGen :=
  List.map inclGen

private def retrGen (s : SignedPuncGen) : List SignedGen :=
  match s.gen, s.sign with
  | PuncGen.a, sg => [⟨Gen2.a, sg⟩]
  | PuncGen.b, sg => [⟨Gen2.b, sg⟩]
  | PuncGen.c, true =>
      [⟨Gen2.a, true⟩, ⟨Gen2.b, true⟩, ⟨Gen2.a, false⟩, ⟨Gen2.b, false⟩]
  | PuncGen.c, false =>
      [⟨Gen2.b, true⟩, ⟨Gen2.a, true⟩, ⟨Gen2.b, false⟩, ⟨Gen2.a, false⟩]

private def retrWord : List SignedPuncGen → List SignedGen
  | [] => []
  | x :: xs => retrGen x ++ retrWord xs

private theorem retrWord_append :
    ∀ u v : List SignedPuncGen, retrWord (u ++ v) = retrWord u ++ retrWord v
  | [], _ => rfl
  | x :: xs, v => by
    change retrGen x ++ retrWord (xs ++ v) = (retrGen x ++ retrWord xs) ++ retrWord v
    rw [retrWord_append xs v, List.append_assoc]

private theorem retrWord_inclWord :
    ∀ u : List SignedGen, retrWord (inclWord u) = u
  | [] => rfl
  | x :: xs => by
    cases x with | mk gx sx =>
    cases gx <;>
    · change ⟨_, sx⟩ :: retrWord (inclWord xs) = ⟨_, sx⟩ :: xs
      rw [retrWord_inclWord xs]

private theorem retrGen_cancel_wedge (x : SignedPuncGen) :
    Quot.mk WedgeRel (retrGen x ++ retrGen x.neg) = Quot.mk WedgeRel [] := by
  have hred : mulRed (retrGen x ++ retrGen x.neg) [] = [] := by
    cases x with | mk gx sx =>
    cases gx <;> cases sx <;> rfl
  rw [← mulRed_wedge_eq (retrGen x ++ retrGen x.neg), hred]

private theorem incl_retr_punc_eq :
    ∀ w : List SignedPuncGen,
      Quot.mk PuncTorusRel (inclWord (retrWord w)) = Quot.mk PuncTorusRel w
  | [] => rfl
  | x :: xs => by
    have hstep : Quot.mk PuncTorusRel (inclWord (retrGen x)) = Quot.mk PuncTorusRel [x] := by
      cases x with | mk gx sx =>
      cases gx <;> cases sx
      · rfl
      · rfl
      · rfl
      · rfl
      · -- `c^{-1}` maps to `b a b^{-1} a^{-1}`, which is the inverse of `puncCommWord ~ c`.
        have hpos : Quot.mk PuncTorusRel [⟨PuncGen.c, true⟩] =
            Quot.mk PuncTorusRel puncCommWord :=
          Quot.sound (PuncTorusRel.attach [] [])
        have hinv := congrArg puncPack.inv hpos
        exact hinv.symm
      · exact (Quot.sound (PuncTorusRel.attach [] [])).symm
    change Quot.mk PuncTorusRel (List.map inclGen (retrGen x ++ retrWord xs)) =
      Quot.mk PuncTorusRel ([x] ++ xs)
    rw [List.map_append]
    change puncPack.mul (Quot.mk PuncTorusRel (inclWord (retrGen x)))
        (Quot.mk PuncTorusRel (inclWord (retrWord xs))) =
      puncPack.mul (Quot.mk PuncTorusRel [x]) (Quot.mk PuncTorusRel xs)
    rw [hstep, incl_retr_punc_eq xs]

private def isoPuncWedge : GrpIso puncPack wedgePack := by
  have hretr_resp : ∀ u v : List SignedPuncGen, PuncTorusRel u v →
      Quot.mk WedgeRel (retrWord u) = Quot.mk WedgeRel (retrWord v) := by
    intro u v h
    cases h with
    | cancel u' v' x =>
      rw [retrWord_append, retrWord_append, retrWord_append]
      change wedgePack.mul
          (wedgePack.mul (Quot.mk WedgeRel (retrWord u'))
            (Quot.mk WedgeRel (retrGen x ++ (retrGen x.neg ++ []))))
          (Quot.mk WedgeRel (retrWord v')) =
        wedgePack.mul (Quot.mk WedgeRel (retrWord u')) (Quot.mk WedgeRel (retrWord v'))
      rw [List.append_nil, retrGen_cancel_wedge x, wedgePack.mul_one]
    | attach u' v' =>
      rw [retrWord_append, retrWord_append, retrWord_append, retrWord_append]
      rfl
  have hincl_resp : ∀ u v : List SignedGen, WedgeRel u v →
      Quot.mk PuncTorusRel (inclWord u) = Quot.mk PuncTorusRel (inclWord v) := by
    intro u v h
    cases h with
    | cancel u' v' x =>
      have hneg : inclGen x.neg = (inclGen x).neg := by
        cases x with | mk gx sx => cases gx <;> cases sx <;> rfl
      have h1 : inclWord (u' ++ [x, x.neg] ++ v') =
          inclWord u' ++ [inclGen x, (inclGen x).neg] ++ inclWord v' := by
        simp [inclWord, List.map_append, hneg]
      have h2 : inclWord (u' ++ v') = inclWord u' ++ inclWord v' := by
        simp [inclWord, List.map_append]
      rw [h1, h2]
      exact Quot.sound (PuncTorusRel.cancel (inclWord u') (inclWord v') (inclGen x))
  let toW : puncPack.Carrier → wedgePack.Carrier :=
    Quot.lift (fun u => Quot.mk WedgeRel (retrWord u)) hretr_resp
  let toP : wedgePack.Carrier → puncPack.Carrier :=
    Quot.lift (fun u => Quot.mk PuncTorusRel (inclWord u)) hincl_resp
  exact
    { toHom :=
        { toFun := toW
          map_one := rfl
          map_mul := fun x y => by
            induction x using Quot.ind with | _ u =>
            induction y using Quot.ind with | _ v =>
            change Quot.mk WedgeRel (retrWord (u ++ v)) =
              Quot.mk WedgeRel (retrWord u ++ retrWord v)
            rw [retrWord_append] }
      invHom :=
        { toFun := toP
          map_one := rfl
          map_mul := fun x y => by
            induction x using Quot.ind with | _ u =>
            induction y using Quot.ind with | _ v =>
            change Quot.mk PuncTorusRel (inclWord (u ++ v)) =
              Quot.mk PuncTorusRel (inclWord u ++ inclWord v)
            simp [inclWord, List.map_append] }
      left_inv := fun x => by
        induction x using Quot.ind with | _ u => exact incl_retr_punc_eq u
      right_inv := fun y => by
        induction y using Quot.ind with | _ u =>
        change Quot.mk WedgeRel (retrWord (inclWord u)) = Quot.mk WedgeRel u
        rw [retrWord_inclWord] }

private def isoComp {A B C : Grp} (f : GrpIso A B) (g : GrpIso B C) : GrpIso A C where
  toHom :=
    { toFun := fun x => g.toHom.toFun (f.toHom.toFun x)
      map_one := by rw [f.toHom.map_one, g.toHom.map_one]
      map_mul := fun x y => by rw [f.toHom.map_mul, g.toHom.map_mul] }
  invHom :=
    { toFun := fun z => f.invHom.toFun (g.invHom.toFun z)
      map_one := by rw [g.invHom.map_one, f.invHom.map_one]
      map_mul := fun x y => by rw [g.invHom.map_mul, f.invHom.map_mul] }
  left_inv := fun x => by dsimp only; rw [g.left_inv, f.left_inv]
  right_inv := fun z => by dsimp only; rw [f.right_inv, g.right_inv]

private def isoPuncFree : GrpIso puncPack freeGroup2 :=
  isoComp isoPuncWedge isoWedgeFree

/-! ### Part 6: Closed torus `pi_1(T^2) ~= Z x Z` and non-isomorphism with `pi_1(S_{1,1})` -/

private def countGen (s : SignedPuncGen) : Int × Int :=
  match s.gen, s.sign with
  | PuncGen.a, true => (1, 0)
  | PuncGen.a, false => (-1, 0)
  | PuncGen.b, true => (0, 1)
  | PuncGen.b, false => (0, -1)
  | PuncGen.c, _ => (0, 0)

private def countWord : List SignedPuncGen → Int × Int
  | [] => (0, 0)
  | x :: xs =>
    let p := countGen x
    let q := countWord xs
    (p.1 + q.1, p.2 + q.2)

private theorem countWord_append :
    ∀ u v : List SignedPuncGen,
      countWord (u ++ v) = ((countWord u).1 + (countWord v).1, (countWord u).2 + (countWord v).2)
  | [], v => by
    change countWord v = (0 + (countWord v).1, 0 + (countWord v).2)
    apply Prod.ext <;> omega
  | x :: xs, v => by
    change ((countGen x).1 + (countWord (xs ++ v)).1,
      (countGen x).2 + (countWord (xs ++ v)).2) = _
    rw [countWord_append xs v]
    apply Prod.ext <;> dsimp only [countWord] <;> omega

private theorem countGen_cancel (x : SignedPuncGen) :
    (countGen x).1 + (countGen x.neg).1 = 0 ∧ (countGen x).2 + (countGen x.neg).2 = 0 := by
  cases x with | mk gx sx => cases gx <;> cases sx <;> exact ⟨rfl, rfl⟩

private theorem torus_comm_ab :
    torusPack.mul (Quot.mk TorusRel [⟨PuncGen.a, true⟩]) (Quot.mk TorusRel [⟨PuncGen.b, true⟩]) =
    torusPack.mul (Quot.mk TorusRel [⟨PuncGen.b, true⟩]) (Quot.mk TorusRel [⟨PuncGen.a, true⟩]) := by
  let aT : torusPack.Carrier := Quot.mk TorusRel [⟨PuncGen.a, true⟩]
  let bT : torusPack.Carrier := Quot.mk TorusRel [⟨PuncGen.b, true⟩]
  have hc1 : Quot.mk TorusRel [⟨PuncGen.c, true⟩] = torusPack.one :=
    Quot.sound (TorusRel.fillPuncture [] [])
  have hca : Quot.mk TorusRel [⟨PuncGen.c, true⟩] = Quot.mk TorusRel puncCommWord :=
    Quot.sound (TorusRel.attach [] [])
  have hcomm1 : torusPack.mul (torusPack.mul aT bT)
      (torusPack.mul (torusPack.inv aT) (torusPack.inv bT)) = torusPack.one := by
    have hword : torusPack.mul (torusPack.mul aT bT)
        (torusPack.mul (torusPack.inv aT) (torusPack.inv bT)) =
        Quot.mk TorusRel puncCommWord := rfl
    rw [hword, ← hca, hc1]
  have h1 := congrArg (fun t => torusPack.mul t (torusPack.mul bT aT)) hcomm1
  rw [torusPack.one_mul, torusPack.mul_assoc (torusPack.mul aT bT),
    torusPack.mul_assoc (torusPack.inv aT),
    ← torusPack.mul_assoc (torusPack.inv bT), torusPack.inv_mul_cancel,
    torusPack.one_mul, torusPack.inv_mul_cancel, torusPack.mul_one] at h1
  exact h1

private theorem torus_comm_zpow (x y : torusPack.Carrier)
    (hxy : torusPack.mul x y = torusPack.mul y x) :
    ∀ m n : Int,
      torusPack.mul (zpow torusPack x m) (zpow torusPack y n) =
      torusPack.mul (zpow torusPack y n) (zpow torusPack x m) := by
  have hnpow : ∀ (u v : torusPack.Carrier),
      torusPack.mul u v = torusPack.mul v u →
      ∀ k : Nat, torusPack.mul (npow torusPack u k) v =
        torusPack.mul v (npow torusPack u k) := by
    intro u v huv k
    induction k with
    | zero =>
      change torusPack.mul torusPack.one v = torusPack.mul v torusPack.one
      rw [torusPack.one_mul, torusPack.mul_one]
    | succ k ih =>
      change torusPack.mul (torusPack.mul (npow torusPack u k) u) v =
        torusPack.mul v (torusPack.mul (npow torusPack u k) u)
      rw [torusPack.mul_assoc, huv, ← torusPack.mul_assoc, ih, torusPack.mul_assoc]
  have hinv : ∀ (u v : torusPack.Carrier),
      torusPack.mul u v = torusPack.mul v u →
      torusPack.mul (torusPack.inv u) v = torusPack.mul v (torusPack.inv u) := by
    intro u v huv
    apply mul_left_cancel torusPack (a := u)
    rw [← torusPack.mul_assoc, torusPack.mul_inv_cancel, torusPack.one_mul,
      ← torusPack.mul_assoc, huv, torusPack.mul_assoc,
      torusPack.mul_inv_cancel, torusPack.mul_one]
  have hzpow : ∀ (u v : torusPack.Carrier),
      torusPack.mul u v = torusPack.mul v u →
      ∀ k : Int, torusPack.mul (zpow torusPack u k) v =
        torusPack.mul v (zpow torusPack u k) := by
    intro u v huv k
    cases k with
    | ofNat n => exact hnpow u v huv n
    | negSucc n => exact hinv _ v (hnpow u v huv (n + 1))
  intro m n
  exact hzpow x (zpow torusPack y n) (hzpow y x hxy.symm n).symm m

private def isoTorusZZ : GrpIso torusPack (prodGrp intAddGrp intAddGrp) := by
  have henc_resp : ∀ u v : List SignedPuncGen, TorusRel u v → countWord u = countWord v := by
    intro u v h
    cases h with
    | cancel u' v' x =>
      rw [countWord_append, countWord_append, countWord_append]
      have hc := countGen_cancel x
      apply Prod.ext <;> dsimp only [countWord] <;> omega
    | attach u' v' =>
      rw [countWord_append, countWord_append, countWord_append, countWord_append]
      apply Prod.ext <;> dsimp only [countWord, countGen, puncCommWord] <;> omega
    | fillPuncture u' v' =>
      rw [countWord_append, countWord_append, countWord_append]
      apply Prod.ext <;> dsimp only [countWord, countGen] <;> omega
  let enc : torusPack.Carrier → Int × Int := Quot.lift countWord henc_resp
  let aT : torusPack.Carrier := Quot.mk TorusRel [⟨PuncGen.a, true⟩]
  let bT : torusPack.Carrier := Quot.mk TorusRel [⟨PuncGen.b, true⟩]
  let dec : Int × Int → torusPack.Carrier :=
    fun p => torusPack.mul (zpow torusPack aT p.1) (zpow torusPack bT p.2)
  have henc_mul : ∀ x y : torusPack.Carrier,
      enc (torusPack.mul x y) = (prodGrp intAddGrp intAddGrp).mul (enc x) (enc y) := by
    intro x y
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    exact countWord_append u v
  have hdec_mul : ∀ p q : Int × Int,
      dec ((prodGrp intAddGrp intAddGrp).mul p q) = torusPack.mul (dec p) (dec q) := by
    intro p q
    change torusPack.mul (zpow torusPack aT (p.1 + q.1)) (zpow torusPack bT (p.2 + q.2)) =
      torusPack.mul
        (torusPack.mul (zpow torusPack aT p.1) (zpow torusPack bT p.2))
        (torusPack.mul (zpow torusPack aT q.1) (zpow torusPack bT q.2))
    rw [zpow_add, zpow_add, torusPack.mul_assoc,
      ← torusPack.mul_assoc (zpow torusPack aT q.1),
      torus_comm_zpow aT bT torus_comm_ab q.1 p.2,
      torusPack.mul_assoc (zpow torusPack bT p.2),
      ← torusPack.mul_assoc]
  have hdec_one : dec (0, 0) = torusPack.one := torusPack.one_mul _
  let encHom : GrpHom torusPack (prodGrp intAddGrp intAddGrp) :=
    { toFun := enc, map_one := rfl, map_mul := henc_mul }
  let decHom : GrpHom (prodGrp intAddGrp intAddGrp) torusPack :=
    { toFun := dec, map_one := hdec_one, map_mul := hdec_mul }
  have hright : ∀ p : Int × Int, enc (dec p) = p := by
    let hcomp : GrpHom intAddGrp (prodGrp intAddGrp intAddGrp) :=
      { toFun := fun m => enc (zpow torusPack aT m)
        map_one := rfl
        map_mul := fun (x y : Int) => by
          change enc (zpow torusPack aT (x + y)) = _
          rw [zpow_add, henc_mul] }
    let hidL : GrpHom intAddGrp (prodGrp intAddGrp intAddGrp) :=
      { toFun := fun (m : Int) => (m, (0 : Int))
        map_one := rfl
        map_mul := fun x y => by apply Prod.ext <;> dsimp only [prodGrp, intAddGrp] <;> omega }
    have ha : ∀ m : Int, enc (zpow torusPack aT m) = (m, 0) :=
      grpHom_int_eq hcomp hidL (by
        change enc (torusPack.mul torusPack.one aT) = (1, 0)
        rw [torusPack.one_mul]
        rfl)
    let hcompB : GrpHom intAddGrp (prodGrp intAddGrp intAddGrp) :=
      { toFun := fun n => enc (zpow torusPack bT n)
        map_one := rfl
        map_mul := fun (x y : Int) => by
          change enc (zpow torusPack bT (x + y)) = _
          rw [zpow_add, henc_mul] }
    let hidR : GrpHom intAddGrp (prodGrp intAddGrp intAddGrp) :=
      { toFun := fun (n : Int) => ((0 : Int), n)
        map_one := rfl
        map_mul := fun x y => by apply Prod.ext <;> dsimp only [prodGrp, intAddGrp] <;> omega }
    have hb : ∀ n : Int, enc (zpow torusPack bT n) = (0, n) :=
      grpHom_int_eq hcompB hidR (by
        change enc (torusPack.mul torusPack.one bT) = (0, 1)
        rw [torusPack.one_mul]
        rfl)
    intro p
    change enc (torusPack.mul (zpow torusPack aT p.1) (zpow torusPack bT p.2)) = p
    rw [henc_mul, ha p.1, hb p.2]
    apply Prod.ext <;> dsimp only [prodGrp, intAddGrp] <;> omega
  have hleft : ∀ x : torusPack.Carrier, dec (enc x) = x := by
    have hgen : ∀ s : SignedPuncGen, dec (countGen s) = Quot.mk TorusRel [s] := by
      intro s
      cases s with | mk gx sx =>
      cases gx <;> cases sx
      · change torusPack.mul (torusPack.inv (torusPack.mul torusPack.one aT))
          torusPack.one = _
        rw [torusPack.one_mul, torusPack.mul_one]
        rfl
      · change torusPack.mul (torusPack.mul torusPack.one aT) torusPack.one = aT
        rw [torusPack.one_mul, torusPack.mul_one]
      · change torusPack.mul torusPack.one
          (torusPack.inv (torusPack.mul torusPack.one bT)) = _
        rw [torusPack.one_mul, torusPack.one_mul]
        rfl
      · change torusPack.mul torusPack.one (torusPack.mul torusPack.one bT) = bT
        rw [torusPack.one_mul, torusPack.one_mul]
      · have hc1 : Quot.mk TorusRel [⟨PuncGen.c, true⟩] = torusPack.one :=
          Quot.sound (TorusRel.fillPuncture [] [])
        have hcinv := congrArg torusPack.inv hc1
        rw [inv_one] at hcinv
        exact hdec_one.trans hcinv.symm
      · exact hdec_one.trans (Quot.sound (TorusRel.fillPuncture [] [])).symm
    intro x
    induction x using Quot.ind with | _ w =>
    induction w with
    | nil => exact hdec_one
    | cons s ws ih =>
      change dec ((prodGrp intAddGrp intAddGrp).mul (countGen s) (countWord ws)) =
        torusPack.mul (Quot.mk TorusRel [s]) (Quot.mk TorusRel ws)
      rw [hdec_mul, hgen s, ih]
  exact { toHom := encHom, invHom := decHom, left_inv := hleft, right_inv := hright }

private theorem torus_abelian (x y : torusPack.Carrier) :
    torusPack.mul x y = torusPack.mul y x := by
  have h : isoTorusZZ.toHom.toFun (torusPack.mul x y) =
      isoTorusZZ.toHom.toFun (torusPack.mul y x) := by
    rw [isoTorusZZ.toHom.map_mul, isoTorusZZ.toHom.map_mul]
    apply Prod.ext <;> dsimp only [prodGrp, intAddGrp] <;> omega
  have h1 := congrArg isoTorusZZ.invHom.toFun h
  rw [isoTorusZZ.left_inv, isoTorusZZ.left_inv] at h1
  exact h1

private theorem punc_nonabelian :
    puncPack.mul puncLoopA puncLoopB ≠ puncPack.mul puncLoopB puncLoopA := by
  intro h
  have h1 := congrArg isoPuncFree.toHom.toFun h
  have hval := congrArg Subtype.val h1
  exact absurd hval (by decide)

private theorem punc_not_iso_torus : ¬ Nonempty (GrpIso puncPack torusPack) := by
  rintro ⟨e⟩
  apply punc_nonabelian
  let aP : puncPack.Carrier := puncLoopA
  let bP : puncPack.Carrier := puncLoopB
  have h : e.toHom.toFun (puncPack.mul aP bP) =
      e.toHom.toFun (puncPack.mul bP aP) := by
    rw [e.toHom.map_mul aP bP, e.toHom.map_mul bP aP, torus_abelian]
  have h1 := congrArg e.invHom.toFun h
  rw [e.left_inv, e.left_inv] at h1
  exact h1

end OMA.P_mo_279637

theorem OMA.solution : type_of% @OMA.S_mo_279637.main := by
  refine ⟨OMA.P_mo_279637.freeGroup2, OMA.P_mo_279637.wedgePack,
    OMA.P_mo_279637.puncPack, OMA.P_mo_279637.torusPack,
    OMA.P_mo_279637.freeWordGrp_proof, OMA.P_mo_279637.mkLoopGrp_spec SignedGen SignedGen.neg OMA.P_mo_279637.signedGen_neg_neg WedgeRel OMA.P_mo_279637.wedgeRel_ctx WedgeRel.cancel,
    OMA.P_mo_279637.mkLoopGrp_spec SignedPuncGen SignedPuncGen.neg OMA.P_mo_279637.signedPuncGen_neg_neg PuncTorusRel OMA.P_mo_279637.puncTorusRel_ctx PuncTorusRel.cancel, OMA.P_mo_279637.mkLoopGrp_spec SignedPuncGen SignedPuncGen.neg OMA.P_mo_279637.signedPuncGen_neg_neg TorusRel OMA.P_mo_279637.torusRel_ctx TorusRel.cancel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.P_mo_279637.iotaL, OMA.P_mo_279637.iotaR,
      rfl, rfl, OMA.P_mo_279637.freeGroup2_universal⟩
  · exact ⟨OMA.P_mo_279637.isoPuncWedge⟩
  · refine ⟨OMA.P_mo_279637.isoPuncFree, rfl, rfl, rfl, ?_⟩
    intro h
    have hval := congrArg Subtype.val h
    exact absurd hval (by decide)
  · exact OMA.P_mo_279637.punc_nonabelian
  · exact ⟨OMA.P_mo_279637.isoTorusZZ⟩
  · exact OMA.P_mo_279637.punc_not_iso_torus
