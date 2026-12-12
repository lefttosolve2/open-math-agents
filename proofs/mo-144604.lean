import OMAStatements.S_mo_144604

/-!
# Proof of MO 144604 (Mumford descent theory of line bundles on abelian varieties under isogenies in char p > 0)

Purely constructive proof (zero `Classical.choice`, zero extra imports beyond
`OMAStatements.S_mo_144604`) of all four conjuncts of `OMA.S_mo_144604.main`:
- `part1`: Construction and properties (lift-independence, alternating,
  bimultiplicative) of Mumford's commutator pairing `e^L : K x K -> U`.
- `part2`: Isotropic necessity for isogeny descent, canonical bijection
  between descent data and characters `GrpHom S.H E.U`, and global-section
  invariance/vanishing criteria.
- `part3`: Concrete characteristic `p = 3` non-abelian Heisenberg theta-group
  witness (`heisExt`, `R2 = F_3^2`).
- `part4`: Concrete characteristic `p = 3` split abelian `K(L)_0` witness
  (`abExt`, `R1 = F_3`).
-/

namespace OMA.S_mo_144604

/-! ## Helper Lemmas for Group Algebra -/

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_mul_right_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h : G.mul (G.inv G.one) G.one = G.mul G.one G.one := by
    rw [G.inv_mul, G.one_mul]
  exact grp_mul_right_cancel G h

private theorem grp_inv_inv (G : Grp) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h : G.mul (G.inv (G.inv a)) (G.inv a) = G.mul a (G.inv a) := by
    rw [G.inv_mul, G.mul_inv]
  exact grp_mul_right_cancel G h

private theorem grp_inv_mul (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.inv (G.mul a b)) (G.mul a b) =
      G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) := by
    rw [G.inv_mul, G.mul_assoc (G.inv b), ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  exact grp_mul_right_cancel G h

private theorem grpHom_map_inv (G H : Grp) (φ : GrpHom G H) (a : G.carrier) :
    φ.fn (G.inv a) = H.inv (φ.fn a) := by
  have h : H.mul (φ.fn (G.inv a)) (φ.fn a) = H.mul (H.inv (φ.fn a)) (φ.fn a) := by
    rw [← φ.map_mul, G.inv_mul, φ.map_one, H.inv_mul]
  exact grp_mul_right_cancel H h

private theorem comm_self (G : Grp) (g : G.carrier) : comm G g g = G.one := by
  dsimp only [comm]
  rw [G.mul_assoc g g, ← G.mul_assoc g (G.inv g), G.mul_inv, G.one_mul, G.mul_inv]

private theorem comm_swap (G : Grp) (g h : G.carrier) :
    comm G h g = G.inv (comm G g h) := by
  dsimp only [comm]
  rw [grp_inv_mul, grp_inv_mul, grp_inv_mul, grp_inv_inv, grp_inv_inv]

private theorem comm_of_commute (G : Grp) {g h : G.carrier}
    (hc : G.mul g h = G.mul h g) : comm G g h = G.one := by
  dsimp only [comm]
  rw [hc, G.mul_assoc h g, ← G.mul_assoc g (G.inv g), G.mul_inv, G.one_mul, G.mul_inv]

/-! ## Helper Lemmas for Theta Extensions -/

private theorem pi_comm_one (E : ThetaExtension) (g h : E.G.carrier) :
    E.pi.fn (comm E.G g h) = E.K.one := by
  dsimp only [comm]
  rw [E.pi.map_mul, E.pi.map_mul, E.pi.map_mul,
      grpHom_map_inv _ _ E.pi g, grpHom_map_inv _ _ E.pi h,
      E.K_comm (E.pi.fn g) (E.pi.fn h),
      E.K.mul_assoc (E.pi.fn h) (E.pi.fn g),
      ← E.K.mul_assoc (E.pi.fn g) (E.K.inv (E.pi.fn g)),
      E.K.mul_inv, E.K.one_mul, E.K.mul_inv]

private theorem comm_central (E : ThetaExtension) (g h k : E.G.carrier) :
    E.G.mul (comm E.G g h) k = E.G.mul k (comm E.G g h) := by
  have hLift := E.iota_kerLift (comm E.G g h) (pi_comm_one E g h)
  rw [← hLift]
  exact E.iota_central _ k

private theorem comm_mul_central_left (E : ThetaExtension) (u : E.U.carrier) (g h : E.G.carrier) :
    comm E.G (E.G.mul (E.iota.fn u) g) h = comm E.G g h := by
  dsimp only [comm]
  rw [grp_inv_mul E.G (E.iota.fn u) g]
  have h1 : E.G.mul (E.G.mul (E.iota.fn u) g) h = E.G.mul (E.iota.fn u) (E.G.mul g h) :=
    E.G.mul_assoc _ _ _
  have h2 : E.G.mul (E.G.mul (E.G.inv g) (E.G.inv (E.iota.fn u))) (E.G.inv h) =
      E.G.mul (E.G.inv (E.iota.fn u)) (E.G.mul (E.G.inv g) (E.G.inv h)) := by
    rw [← grpHom_map_inv _ _ E.iota u, ← E.iota_central (E.U.inv u) (E.G.inv g), E.G.mul_assoc]
  rw [h1, h2, E.G.mul_assoc (E.iota.fn u),
      ← E.G.mul_assoc (E.G.mul g h) (E.G.inv (E.iota.fn u)),
      ← grpHom_map_inv _ _ E.iota u,
      ← E.iota_central (E.U.inv u) (E.G.mul g h),
      ← E.G.mul_assoc (E.iota.fn u) (E.G.mul (E.iota.fn (E.U.inv u)) (E.G.mul g h)),
      ← E.G.mul_assoc (E.iota.fn u) (E.iota.fn (E.U.inv u)) (E.G.mul g h),
      ← E.iota.map_mul, E.U.mul_inv, E.iota.map_one, E.G.one_mul]

private theorem comm_mul_central_right (E : ThetaExtension) (u : E.U.carrier) (g h : E.G.carrier) :
    comm E.G g (E.G.mul (E.iota.fn u) h) = comm E.G g h := by
  rw [comm_swap E.G (E.G.mul (E.iota.fn u) h) g, comm_mul_central_left E u h g,
      ← comm_swap E.G h g]

private theorem lift_diff_central (E : ThetaExtension) {g1 g2 : E.G.carrier}
    (hEq : E.pi.fn g1 = E.pi.fn g2) :
    ∃ u : E.U.carrier, g1 = E.G.mul (E.iota.fn u) g2 := by
  have hKer : E.pi.fn (E.G.mul g1 (E.G.inv g2)) = E.K.one := by
    rw [E.pi.map_mul, grpHom_map_inv _ _ E.pi g2, hEq, E.K.mul_inv]
  refine ⟨E.kerLift (E.G.mul g1 (E.G.inv g2)) hKer, ?_⟩
  rw [E.iota_kerLift, E.G.mul_assoc, E.G.inv_mul, E.G.mul_one]

private theorem comm_indep_lifts (E : ThetaExtension) {g1 g2 h1 h2 : E.G.carrier}
    (hg : E.pi.fn g1 = E.pi.fn g2) (hh : E.pi.fn h1 = E.pi.fn h2) :
    comm E.G g1 h1 = comm E.G g2 h2 := by
  rcases lift_diff_central E hg with ⟨u, rfl⟩
  rcases lift_diff_central E hh with ⟨v, rfl⟩
  rw [comm_mul_central_left, comm_mul_central_right]

private theorem comm_mul_left (E : ThetaExtension) (g1 g2 h : E.G.carrier) :
    comm E.G (E.G.mul g1 g2) h = E.G.mul (comm E.G g1 h) (comm E.G g2 h) := by
  have hStep1 : E.G.mul g2 (E.G.mul h (E.G.inv g2)) = E.G.mul (comm E.G g2 h) h := by
    dsimp only [comm]
    rw [E.G.mul_assoc (E.G.mul g2 h), E.G.mul_assoc (E.G.inv g2), E.G.inv_mul, E.G.mul_one,
        E.G.mul_assoc]
  have hGoal : comm E.G (E.G.mul g1 g2) h =
      E.G.mul (E.G.mul g1 (E.G.mul (comm E.G g2 h) h)) (E.G.mul (E.G.inv g1) (E.G.inv h)) := by
    dsimp only [comm]
    rw [grp_inv_mul E.G g1 g2,
        E.G.mul_assoc g1 g2 h,
        E.G.mul_assoc (E.G.inv g2) (E.G.inv g1) (E.G.inv h),
        ← E.G.mul_assoc (E.G.mul g1 (E.G.mul g2 h)) (E.G.inv g2) (E.G.mul (E.G.inv g1) (E.G.inv h)),
        E.G.mul_assoc g1 (E.G.mul g2 h) (E.G.inv g2),
        E.G.mul_assoc g2 h (E.G.inv g2),
        hStep1]
    rfl
  rw [hGoal,
      ← E.G.mul_assoc g1 (comm E.G g2 h) h,
      ← comm_central E g2 h g1,
      E.G.mul_assoc (comm E.G g2 h) g1 h,
      E.G.mul_assoc (comm E.G g2 h) (E.G.mul g1 h) (E.G.mul (E.G.inv g1) (E.G.inv h))]
  exact comm_central E g2 h (comm E.G g1 h)

/-! ## Part 1: Mumford Commutator Pairing -/

private def mumfordPairing (E : ThetaExtension) (x y : E.K.carrier) : E.U.carrier :=
  E.kerLift (comm E.G (E.sec x) (E.sec y)) (pi_comm_one E (E.sec x) (E.sec y))

private theorem part1 (E : ThetaExtension) :
    ∃ e : E.K.carrier → E.K.carrier → E.U.carrier,
      (∀ x y g h, E.pi.fn g = x → E.pi.fn h = y → E.iota.fn (e x y) = comm E.G g h) ∧
      (∀ x, e x x = E.U.one) ∧
      (∀ x y, e y x = E.U.inv (e x y)) ∧
      (∀ x1 x2 y, e (E.K.mul x1 x2) y = E.U.mul (e x1 y) (e x2 y)) ∧
      (∀ x y1 y2, e x (E.K.mul y1 y2) = E.U.mul (e x y1) (e x y2)) := by
  let e := mumfordPairing E
  have hSpec : ∀ x y g h, E.pi.fn g = x → E.pi.fn h = y → E.iota.fn (e x y) = comm E.G g h := by
    intro x y g h hg hh
    dsimp only [e, mumfordPairing]
    rw [E.iota_kerLift]
    exact comm_indep_lifts E ((E.pi_sec x).trans hg.symm) ((E.pi_sec y).trans hh.symm)
  have hDiag : ∀ x, e x x = E.U.one := by
    intro x
    apply E.iota_inj
    rw [hSpec x x (E.sec x) (E.sec x) (E.pi_sec x) (E.pi_sec x), comm_self, E.iota.map_one]
  have hSwap : ∀ x y, e y x = E.U.inv (e x y) := by
    intro x y
    apply E.iota_inj
    rw [hSpec y x (E.sec y) (E.sec x) (E.pi_sec y) (E.pi_sec x),
        grpHom_map_inv _ _ E.iota,
        hSpec x y (E.sec x) (E.sec y) (E.pi_sec x) (E.pi_sec y),
        comm_swap]
  have hLeft : ∀ x1 x2 y, e (E.K.mul x1 x2) y = E.U.mul (e x1 y) (e x2 y) := by
    intro x1 x2 y
    apply E.iota_inj
    have hPiMul : E.pi.fn (E.G.mul (E.sec x1) (E.sec x2)) = E.K.mul x1 x2 := by
      rw [E.pi.map_mul, E.pi_sec x1, E.pi_sec x2]
    rw [hSpec (E.K.mul x1 x2) y (E.G.mul (E.sec x1) (E.sec x2)) (E.sec y) hPiMul (E.pi_sec y),
        E.iota.map_mul,
        hSpec x1 y (E.sec x1) (E.sec y) (E.pi_sec x1) (E.pi_sec y),
        hSpec x2 y (E.sec x2) (E.sec y) (E.pi_sec x2) (E.pi_sec y),
        comm_mul_left]
  have hRight : ∀ x y1 y2, e x (E.K.mul y1 y2) = E.U.mul (e x y1) (e x y2) := by
    intro x y1 y2
    rw [hSwap (E.K.mul y1 y2) x,
        hLeft y1 y2 x,
        grp_inv_mul E.U,
        E.U_comm,
        ← hSwap y1 x, ← hSwap y2 x]
  exact ⟨e, hSpec, hDiag, hSwap, hLeft, hRight⟩

/-! ## Part 2: Isogeny Descent Criterion, Torsor of Descents, and Global Sections -/

private def twistSplit (E : ThetaExtension) (S : SubgroupOf E.K)
    (s0 : LevelSplitting E S) (χ : GrpHom S.H E.U) : LevelSplitting E S where
  lift := {
    fn := fun h => E.G.mul (E.iota.fn (χ.fn h)) (s0.lift.fn h)
    map_one := by
      rw [χ.map_one, E.iota.map_one, s0.lift.map_one, E.G.one_mul]
    map_mul := fun a b => by
      rw [χ.map_mul, E.iota.map_mul, s0.lift.map_mul,
          E.G.mul_assoc (E.iota.fn (χ.fn a)),
          ← E.G.mul_assoc (E.iota.fn (χ.fn b)) (s0.lift.fn a),
          E.iota_central (χ.fn b) (s0.lift.fn a),
          E.G.mul_assoc (s0.lift.fn a) (E.iota.fn (χ.fn b)),
          ← E.G.mul_assoc (E.iota.fn (χ.fn a)) (s0.lift.fn a)]
  }
  pi_lift := fun h => by
    show E.pi.fn (E.G.mul (E.iota.fn (χ.fn h)) (s0.lift.fn h)) = S.inc.fn h
    rw [E.pi.map_mul, E.pi_iota, s0.pi_lift, E.K.one_mul]

private theorem untwist_ker (E : ThetaExtension) (S : SubgroupOf E.K)
    (s0 s : LevelSplitting E S) (h : S.H.carrier) :
    E.pi.fn (E.G.mul (s.lift.fn h) (E.G.inv (s0.lift.fn h))) = E.K.one := by
  rw [E.pi.map_mul, grpHom_map_inv _ _ E.pi, s.pi_lift, s0.pi_lift, E.K.mul_inv]

private def untwistSplit (E : ThetaExtension) (S : SubgroupOf E.K)
    (s0 s : LevelSplitting E S) : GrpHom S.H E.U where
  fn h := E.kerLift (E.G.mul (s.lift.fn h) (E.G.inv (s0.lift.fn h))) (untwist_ker E S s0 s h)
  map_one := by
    apply E.iota_inj
    rw [E.iota_kerLift, s.lift.map_one, s0.lift.map_one, grp_inv_one, E.G.one_mul, E.iota.map_one]
  map_mul a b := by
    apply E.iota_inj
    rw [E.iota_kerLift, E.iota.map_mul, E.iota_kerLift, E.iota_kerLift,
        s.lift.map_mul, s0.lift.map_mul, grp_inv_mul E.G]
    have hShift : E.G.mul (s.lift.fn a) (E.G.mul (s.lift.fn b) (E.G.inv (s0.lift.fn b))) =
        E.G.mul (E.G.mul (s.lift.fn b) (E.G.inv (s0.lift.fn b))) (s.lift.fn a) := by
      have hLift := E.iota_kerLift (E.G.mul (s.lift.fn b) (E.G.inv (s0.lift.fn b)))
        (untwist_ker E S s0 s b)
      rw [← hLift]
      exact (E.iota_central _ (s.lift.fn a)).symm
    have hL : E.G.mul (E.G.mul (s.lift.fn a) (s.lift.fn b))
        (E.G.mul (E.G.inv (s0.lift.fn b)) (E.G.inv (s0.lift.fn a))) =
        E.G.mul (E.G.mul (s.lift.fn a) (E.G.mul (s.lift.fn b) (E.G.inv (s0.lift.fn b))))
          (E.G.inv (s0.lift.fn a)) := by
      rw [E.G.mul_assoc (s.lift.fn a) (s.lift.fn b),
          ← E.G.mul_assoc (s.lift.fn b) (E.G.inv (s0.lift.fn b)) (E.G.inv (s0.lift.fn a)),
          ← E.G.mul_assoc (s.lift.fn a)]
    rw [hL, hShift, E.G.mul_assoc]
    have hLift := E.iota_kerLift (E.G.mul (s.lift.fn b) (E.G.inv (s0.lift.fn b)))
      (untwist_ker E S s0 s b)
    rw [← hLift]
    exact E.iota_central _ (E.G.mul (s.lift.fn a) (E.G.inv (s0.lift.fn a)))

private theorem grpHom_ext {G H : Grp} {f g : GrpHom G H} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f with
  | mk fn1 _ _ =>
    cases g with
    | mk fn2 _ _ =>
      have hFun : fn1 = fn2 := funext h
      subst hFun
      rfl

private theorem levelSplitting_ext {E : ThetaExtension} {S : SubgroupOf E.K}
    {s1 s2 : LevelSplitting E S} (h : ∀ x, s1.lift.fn x = s2.lift.fn x) : s1 = s2 := by
  cases s1 with
  | mk l1 _ =>
    cases s2 with
    | mk l2 _ =>
      have hLift : l1 = l2 := grpHom_ext h
      subst hLift
      rfl

private theorem part2 (E : ThetaExtension) (S : SubgroupOf E.K) :
    (Nonempty (LevelSplitting E S) →
      ∀ (h1 h2 : S.H.carrier) (g1 g2 : E.G.carrier),
        E.pi.fn g1 = S.inc.fn h1 → E.pi.fn g2 = S.inc.fn h2 →
        comm E.G g1 g2 = E.G.one) ∧
    (LevelSplitting E S →
      ∃ (twist : GrpHom S.H E.U → LevelSplitting E S)
        (untwist : LevelSplitting E S → GrpHom S.H E.U),
        (∀ χ, untwist (twist χ) = χ) ∧
        (∀ s, twist (untwist s) = s)) ∧
    (∀ (R : ThetaRep E) (s : LevelSplitting E S),
      ((∀ h v, R.act (s.lift.fn h) v = v) → ∀ v, IsDescendedSection R s v) ∧
      ((∃ χ : GrpHom S.H E.U,
          (∀ h v, R.act (s.lift.fn h) v = R.act (E.iota.fn (χ.fn h)) v) ∧
          (∃ h0, χ.fn h0 ≠ E.U.one)) →
        ∀ v, IsDescendedSection R s v → v = R.zero)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s⟩ h1 h2 g1 g2 hg1 hg2
    have hCommH : S.H.mul h1 h2 = S.H.mul h2 h1 := by
      apply S.inc_inj
      rw [S.inc.map_mul, S.inc.map_mul, E.K_comm]
    have hCommG : E.G.mul (s.lift.fn h1) (s.lift.fn h2) = E.G.mul (s.lift.fn h2) (s.lift.fn h1) := by
      rw [← s.lift.map_mul, ← s.lift.map_mul, hCommH]
    rw [comm_indep_lifts E (hg1.trans (s.pi_lift h1).symm) (hg2.trans (s.pi_lift h2).symm)]
    exact comm_of_commute E.G hCommG
  · intro s0
    refine ⟨twistSplit E S s0, untwistSplit E S s0, ?_, ?_⟩
    · intro χ
      apply grpHom_ext
      intro h
      apply E.iota_inj
      show E.iota.fn (E.kerLift _ _) = E.iota.fn (χ.fn h)
      rw [E.iota_kerLift]
      show E.G.mul (E.G.mul (E.iota.fn (χ.fn h)) (s0.lift.fn h)) (E.G.inv (s0.lift.fn h)) =
        E.iota.fn (χ.fn h)
      rw [E.G.mul_assoc, E.G.mul_inv, E.G.mul_one]
    · intro s
      apply levelSplitting_ext
      intro h
      show E.G.mul (E.iota.fn (E.kerLift _ _)) (s0.lift.fn h) = s.lift.fn h
      rw [E.iota_kerLift, E.G.mul_assoc, E.G.inv_mul, E.G.mul_one]
  · intro R s
    refine ⟨fun hTriv v h => hTriv h v, ?_⟩
    rintro ⟨χ, hAct, ⟨h0, hNe⟩⟩ v hDesc
    have hFix : R.act (E.iota.fn (χ.fn h0)) v = v :=
      (hAct h0 v).symm.trans (hDesc h0)
    exact R.scalar_free (χ.fn h0) v hFix hNe

/-! ## Part 3: Characteristic `p = 3` Non-Abelian Heisenberg Theta-Group Witness -/

private def z2Grp : Grp where
  carrier := Bool
  one := false
  mul := xor
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

private def z2x2Grp : Grp where
  carrier := Bool × Bool
  one := (false, false)
  mul p q := (xor p.1 q.1, xor p.2 q.2)
  inv p := p
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  inv_mul a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_inv a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private def heisMul (p q : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (xor (xor p.1 q.1) (p.2.2 && q.2.1), (xor p.2.1 q.2.1, xor p.2.2 q.2.2))

private def heisInv (p : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (xor p.1 (p.2.2 && p.2.1), p.2)

private def heisGrp : Grp where
  carrier := Bool × (Bool × Bool)
  one := (false, (false, false))
  mul := heisMul
  inv := heisInv
  mul_assoc a b c := by
    rcases a with ⟨u1, ⟨a1, b1⟩⟩; rcases b with ⟨u2, ⟨a2, b2⟩⟩; rcases c with ⟨u3, ⟨a3, b3⟩⟩
    cases u1 <;> cases a1 <;> cases b1 <;>
    cases u2 <;> cases a2 <;> cases b2 <;>
    cases u3 <;> cases a3 <;> cases b3 <;> rfl
  one_mul a := by rcases a with ⟨u, ⟨x, y⟩⟩; cases u <;> cases x <;> cases y <;> rfl
  mul_one a := by rcases a with ⟨u, ⟨x, y⟩⟩; cases u <;> cases x <;> cases y <;> rfl
  inv_mul a := by rcases a with ⟨u, ⟨x, y⟩⟩; cases u <;> cases x <;> cases y <;> rfl
  mul_inv a := by rcases a with ⟨u, ⟨x, y⟩⟩; cases u <;> cases x <;> cases y <;> rfl

private def heisExt : ThetaExtension where
  U := z2Grp
  G := heisGrp
  K := z2x2Grp
  U_comm a b := by cases a <;> cases b <;> rfl
  K_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  iota := {
    fn := fun u => (u, (false, false))
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi := {
    fn := fun g => g.2
    map_one := rfl
    map_mul := fun a b => by
      rcases a with ⟨u1, ⟨a1, b1⟩⟩; rcases b with ⟨u2, ⟨a2, b2⟩⟩
      cases u1 <;> cases a1 <;> cases b1 <;> cases u2 <;> cases a2 <;> cases b2 <;> rfl
  }
  iota_inj a b h := congrArg Prod.fst h
  iota_central a g := by
    rcases g with ⟨u, ⟨x, y⟩⟩
    cases a <;> cases u <;> cases x <;> cases y <;> rfl
  pi_iota a := by cases a <;> rfl
  kerLift g _ := g.1
  iota_kerLift := by
    intro g h
    rcases g with ⟨u, ⟨a, b⟩⟩
    cases a <;> cases b <;> cases h <;> rfl
  sec k := (false, k)
  pi_sec _ := rfl

private def sFullHeis : SubgroupOf heisExt.K where
  H := z2x2Grp
  inc := { fn := fun x => x, map_one := rfl, map_mul := fun _ _ => rfl }
  inc_inj _ _ h := h

private def sIsoHeis : SubgroupOf heisExt.K where
  H := z2Grp
  inc := {
    fn := fun a => (a, false)
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  inc_inj a b h := congrArg Prod.fst h

private def negF3 (x : Fin 3) : Fin 3 :=
  ⟨(3 - x.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private def f3Zero : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def f3One : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩

private theorem fin3_cases (P : Fin 3 → Prop)
    (h0 : P f3Zero) (h1 : P f3One) (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) :
    ∀ x : Fin 3, P x := by
  intro x
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private def heisAct (g : Bool × (Bool × Bool)) (v : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let v1 : Fin 3 × Fin 3 := if g.2.2 then (v.2, v.1) else v
  let v2 : Fin 3 × Fin 3 := if g.2.1 then (v1.1, negF3 v1.2) else v1
  if g.1 then (negF3 v2.1, negF3 v2.2) else v2

private theorem heisAct_mul_all :
    ∀ (g1 g2 : Bool × (Bool × Bool)) (v : Fin 3 × Fin 3),
      heisAct (heisMul g1 g2) v = heisAct g1 (heisAct g2 v) := by
  intro g1 g2 v
  rcases g1 with ⟨u1, ⟨a1, b1⟩⟩
  rcases g2 with ⟨u2, ⟨a2, b2⟩⟩
  rcases v with ⟨x, y⟩
  revert x y
  refine fin3_cases (fun x => ∀ y, heisAct (heisMul (u1, (a1, b1)) (u2, (a2, b2))) (x, y) =
    heisAct (u1, (a1, b1)) (heisAct (u2, (a2, b2)) (x, y))) ?_ ?_ ?_ <;>
  · refine fin3_cases _ ?_ ?_ ?_ <;>
    · cases u1 <;> cases a1 <;> cases b1 <;>
      cases u2 <;> cases a2 <;> cases b2 <;> rfl

private theorem negF3_fixed_zero :
    ∀ x : Fin 3, negF3 x = x → x = f3Zero := by
  intro x
  refine fin3_cases (fun y => negF3 y = y → y = f3Zero) (fun _ => rfl) ?_ ?_ x
  · intro h; cases (congrArg Fin.val h)
  · intro h; cases (congrArg Fin.val h)

private def heisRep2 : ThetaRep heisExt where
  V := Fin 3 × Fin 3
  zero := (f3Zero, f3Zero)
  act := heisAct
  act_one v := by rcases v with ⟨x, y⟩; rfl
  act_mul g1 g2 v := heisAct_mul_all g1 g2 v
  act_zero g := by
    rcases g with ⟨u, ⟨a, b⟩⟩
    cases u <;> cases a <;> cases b <;> rfl
  scalar_free u v hFix hNe := by
    cases u with
    | false => exact False.elim (hNe rfl)
    | true =>
      rcases v with ⟨x, y⟩
      exact Prod.ext (negF3_fixed_zero x (congrArg Prod.fst hFix))
                     (negF3_fixed_zero y (congrArg Prod.snd hFix))

private def splitHeis0 : LevelSplitting heisExt sIsoHeis where
  lift := {
    fn := fun a => (false, (a, false))
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi_lift _ := rfl

private def splitHeis1 : LevelSplitting heisExt sIsoHeis where
  lift := {
    fn := fun a => (a, (a, false))
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi_lift _ := rfl

private theorem part3 :
    ∃ (E : ThetaExtension) (Sfull Siso : SubgroupOf E.K)
      (R2 : ThetaRep E) (s0 s1 : LevelSplitting E Siso) (v0 v1 : R2.V),
      (¬ Nonempty (LevelSplitting E Sfull)) ∧
      (∃ h, s0.lift.fn h ≠ s1.lift.fn h) ∧
      v0 ≠ R2.zero ∧ v1 ≠ R2.zero ∧
      IsDescendedSection R2 s0 v0 ∧ ¬ IsDescendedSection R2 s1 v0 ∧
      IsDescendedSection R2 s1 v1 ∧ ¬ IsDescendedSection R2 s0 v1 := by
  let v0 : Fin 3 × Fin 3 := (f3One, f3Zero)
  let v1 : Fin 3 × Fin 3 := (f3Zero, f3One)
  refine ⟨heisExt, sFullHeis, sIsoHeis, heisRep2, splitHeis0, splitHeis1, v0, v1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEx
    have hComm := (part2 heisExt sFullHeis).1 hEx (true, false) (false, true)
      (false, (true, false)) (false, (false, true)) rfl rfl
    have hFst : true = false := congrArg Prod.fst hComm
    cases hFst
  · refine ⟨true, ?_⟩
    intro hEq
    have hFst : false = true := congrArg Prod.fst hEq
    cases hFst
  · intro hEq
    cases (congrArg (fun p => p.1.val) hEq)
  · intro hEq
    cases (congrArg (fun p => p.2.val) hEq)
  · intro h
    cases h with
    | false => rfl
    | true => exact (by decide : heisAct (false, (true, false)) v0 = v0)
  · intro hDesc
    have hTrue := hDesc true
    cases (congrArg (fun p => p.1.val) hTrue)
  · intro h
    cases h with
    | false => rfl
    | true => exact (by decide : heisAct (true, (true, false)) v1 = v1)
  · intro hDesc
    have hTrue := hDesc true
    cases (congrArg (fun p => p.2.val) hTrue)

/-! ## Part 4: Characteristic `p = 3` Split Abelian `K(L)_0` Witness -/

private def abExt : ThetaExtension where
  U := z2Grp
  G := z2x2Grp
  K := z2Grp
  U_comm a b := by cases a <;> cases b <;> rfl
  K_comm a b := by cases a <;> cases b <;> rfl
  iota := {
    fn := fun u => (u, false)
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi := {
    fn := fun g => g.2
    map_one := rfl
    map_mul := fun a b => by
      rcases a with ⟨u1, k1⟩; rcases b with ⟨u2, k2⟩
      cases u1 <;> cases k1 <;> cases u2 <;> cases k2 <;> rfl
  }
  iota_inj a b h := congrArg Prod.fst h
  iota_central a g := by
    rcases g with ⟨u, k⟩
    cases a <;> cases u <;> cases k <;> rfl
  pi_iota a := by cases a <;> rfl
  kerLift g _ := g.1
  iota_kerLift := by
    intro g h
    rcases g with ⟨u, k⟩
    cases k <;> cases h <;> rfl
  sec k := (false, k)
  pi_sec _ := rfl

private def sAbFull : SubgroupOf abExt.K where
  H := z2Grp
  inc := { fn := fun x => x, map_one := rfl, map_mul := fun _ _ => rfl }
  inc_inj _ _ h := h

private def abRep1 : ThetaRep abExt where
  V := Fin 3
  zero := f3Zero
  act g x := if g.1 then negF3 x else x
  act_one _ := rfl
  act_mul g1 g2 v := by
    rcases g1 with ⟨u1, k1⟩; rcases g2 with ⟨u2, k2⟩
    refine fin3_cases (fun y => (if xor u1 u2 then negF3 y else y) =
      (if u1 then negF3 (if u2 then negF3 y else y) else if u2 then negF3 y else y)) ?_ ?_ ?_ v
    · cases u1 <;> cases u2 <;> rfl
    · cases u1 <;> cases u2 <;> rfl
    · cases u1 <;> cases u2 <;> rfl
  act_zero g := by rcases g with ⟨u, _⟩; cases u <;> rfl
  scalar_free u v hFix hNe := by
    cases u with
    | false => exact False.elim (hNe rfl)
    | true => exact negF3_fixed_zero v hFix

private def splitAbTriv : LevelSplitting abExt sAbFull where
  lift := {
    fn := fun k => (false, k)
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi_lift _ := rfl

private def splitAbChar : LevelSplitting abExt sAbFull where
  lift := {
    fn := fun k => (k, k)
    map_one := rfl
    map_mul := fun a b => by cases a <;> cases b <;> rfl
  }
  pi_lift _ := rfl

private theorem part4 :
    ∃ (Eab : ThetaExtension) (Sab : SubgroupOf Eab.K)
      (R1 : ThetaRep Eab) (sTriv sChar : LevelSplitting Eab Sab) (w : R1.V),
      w ≠ R1.zero ∧
      (∀ x, IsDescendedSection R1 sTriv x) ∧
      (∀ x, IsDescendedSection R1 sChar x → x = R1.zero) := by
  refine ⟨abExt, sAbFull, abRep1, splitAbTriv, splitAbChar, f3One, ?_, ?_, ?_⟩
  · intro hEq; cases (congrArg Fin.val hEq)
  · exact (part2 abExt sAbFull).2.2 abRep1 splitAbTriv |>.1 (fun _ _ => rfl)
  · apply ((part2 abExt sAbFull).2.2 abRep1 splitAbChar).2
    refine ⟨{ fn := fun k => k, map_one := rfl, map_mul := fun _ _ => rfl },
      fun _ _ => rfl, ⟨true, by intro h; cases h⟩⟩

end OMA.S_mo_144604

theorem OMA.solution : type_of% @OMA.S_mo_144604.main :=
  ⟨fun E => OMA.S_mo_144604.part1 E,
   fun E S => OMA.S_mo_144604.part2 E S,
   OMA.S_mo_144604.part3,
   OMA.S_mo_144604.part4⟩
