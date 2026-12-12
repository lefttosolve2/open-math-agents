import OMAStatements.S_mo_354166

open OMA.S_mo_354166

namespace OMA.P_mo_354166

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

private theorem npow_comm_self (G : Grp) (x : G.Carrier) (n : Nat) :
    G.mul x (npow G x n) = G.mul (npow G x n) x := by
  induction n with
  | zero =>
    change G.mul x G.one = G.mul G.one x
    rw [G.mul_one, G.one_mul]
  | succ n ih =>
    change G.mul x (G.mul (npow G x n) x) = G.mul (G.mul (npow G x n) x) x
    rw [← G.mul_assoc, ih]

private theorem npow_comm (G : Grp) (x y : G.Carrier)
    (hxy : G.mul x y = G.mul y x) (n : Nat) :
    G.mul (npow G x n) y = G.mul y (npow G x n) := by
  induction n with
  | zero =>
    change G.mul G.one y = G.mul y G.one
    rw [G.one_mul, G.mul_one]
  | succ n ih =>
    change G.mul (G.mul (npow G x n) x) y = G.mul y (G.mul (npow G x n) x)
    rw [G.mul_assoc, hxy, ← G.mul_assoc, ih, G.mul_assoc]

private theorem inv_comm (G : Grp) (x y : G.Carrier)
    (hxy : G.mul x y = G.mul y x) :
    G.mul (G.inv x) y = G.mul y (G.inv x) := by
  apply mul_left_cancel G (a := x)
  rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
  rw [← G.mul_assoc, hxy, G.mul_assoc, G.mul_inv_cancel, G.mul_one]

private theorem zpow_comm (G : Grp) (x y : G.Carrier)
    (hxy : G.mul x y = G.mul y x) (m : Int) :
    G.mul (zpow G x m) y = G.mul y (zpow G x m) := by
  cases m with
  | ofNat n => exact npow_comm G x y hxy n
  | negSucc n => exact inv_comm G (npow G x (n + 1)) y (npow_comm G x y hxy (n + 1))

private theorem zpow_neg (G : Grp) (x : G.Carrier) (m : Int) :
    zpow G x (-m) = G.inv (zpow G x m) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change G.one = G.inv G.one
      exact (inv_one G).symm
    | succ n =>
      rfl
  | negSucc n =>
    change npow G x (n + 1) = G.inv (G.inv (npow G x (n + 1)))
    exact (inv_inv G (npow G x (n + 1))).symm

private theorem zpow_succ (G : Grp) (x : G.Carrier) (a : Int) :
    zpow G x (a + 1) = G.mul (zpow G x a) x := by
  cases a with
  | ofNat n =>
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change G.one = G.mul (G.inv (G.mul G.one x)) x
      rw [G.one_mul, G.inv_mul_cancel]
    | succ n =>
      change G.inv (npow G x (n + 1)) = G.mul (G.inv (G.mul (npow G x (n + 1)) x)) x
      apply mul_left_cancel G (a := G.mul (npow G x (n + 1)) x)
      rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
      rw [← npow_comm_self G x (n + 1), G.mul_assoc, G.mul_inv_cancel, G.mul_one]

private theorem zpow_pred (G : Grp) (x : G.Carrier) (a : Int) :
    zpow G x (a - 1) = G.mul (zpow G x a) (G.inv x) := by
  have h := zpow_succ G x (a - 1)
  have h1 : a - 1 + 1 = a := by omega
  rw [h1] at h
  have h2 := congrArg (fun t => G.mul t (G.inv x)) h
  rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one] at h2
  exact h2.symm

private theorem inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply mul_right_cancel G (c := G.mul a b)
  rw [G.inv_mul_cancel, G.mul_assoc, ← G.mul_assoc (G.inv a),
    G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]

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

private theorem zpow_sub (G : Grp) (x : G.Carrier) (a b : Int) :
    zpow G x (a - b) = G.mul (zpow G x a) (G.inv (zpow G x b)) := by
  have h : a - b = a + -b := by omega
  rw [h, zpow_add, zpow_neg]

private theorem npow_centGen (G : Grp) (g : G.Carrier) (n : Nat) :
    (npow (centralizerGrp G g) (centGen G g) n).1 = npow G g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.mul (npow (centralizerGrp G g) (centGen G g) n).1 g = G.mul (npow G g n) g
    rw [ih]

private theorem zpow_centGen (G : Grp) (g : G.Carrier) (m : Int) :
    (zpow (centralizerGrp G g) (centGen G g) m).1 = zpow G g m := by
  cases m with
  | ofNat n => exact npow_centGen G g n
  | negSucc n =>
    change G.inv (npow (centralizerGrp G g) (centGen G g) (n + 1)).1 =
      G.inv (npow G g (n + 1))
    rw [npow_centGen]

private theorem hasExactOrder_centGen (G : Grp) (g : G.Carrier) (k : Nat)
    (hord : HasExactOrder G g k) :
    HasExactOrder (centralizerGrp G g) (centGen G g) k := by
  refine ⟨hord.1, fun m => ?_⟩
  constructor
  · intro h
    have hv : zpow G g m = G.one := by
      rw [← zpow_centGen]
      exact congrArg Subtype.val h
    exact (hord.2 m).mp hv
  · intro h
    apply Subtype.ext
    rw [zpow_centGen]
    exact (hord.2 m).mpr h

private theorem centGen_central (G : Grp) (g : G.Carrier)
    (x : (centralizerGrp G g).Carrier) :
    (centralizerGrp G g).mul (centGen G g) x = (centralizerGrp G g).mul x (centGen G g) :=
  Subtype.ext x.2

private theorem zpow_eq_iff_emod (C : Grp) (g : C.Carrier) (k : Nat)
    (hord : HasExactOrder C g k) (a b : Int) :
    zpow C g a = zpow C g b ↔ a % (k : Int) = b % (k : Int) := by
  have hsub : zpow C g a = zpow C g b ↔ zpow C g (a - b) = C.one := by
    constructor
    · intro h
      rw [zpow_sub, h, C.mul_inv_cancel]
    · intro h
      rw [zpow_sub] at h
      have h1 := congrArg (fun t => C.mul t (zpow C g b)) h
      rw [C.mul_assoc, C.inv_mul_cancel, C.mul_one, C.one_mul] at h1
      exact h1
  rw [hsub, hord.2 (a - b), Int.dvd_iff_emod_eq_zero]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

private theorem proj_inv (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (x : C.Carrier) :
    ext.proj (C.inv x) = Q.inv (ext.proj x) := by
  apply mul_right_cancel Q (c := ext.proj x)
  rw [← ext.proj_mul, C.inv_mul_cancel, ext.proj_one, Q.inv_mul_cancel]

private theorem proj_npow (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (n : Nat) :
    ext.proj (npow C g n) = Q.one := by
  induction n with
  | zero => exact ext.proj_one
  | succ n ih =>
    change ext.proj (C.mul (npow C g n) g) = Q.one
    rw [ext.proj_mul, ih, ext.proj_gen, Q.one_mul]

private theorem proj_zpow (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (m : Int) :
    ext.proj (zpow C g m) = Q.one := by
  cases m with
  | ofNat n => exact proj_npow C g k Q ext n
  | negSucc n =>
    change ext.proj (C.inv (npow C g (n + 1))) = Q.one
    rw [proj_inv, proj_npow, inv_one]

private theorem coord_zpow_mul_sect (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q)
    (r : Fin k) (q : Q.Carrier) :
    ext.coord (C.mul (zpow C g (r.val : Int)) (ext.sect q)) = r := by
  let x := C.mul (zpow C g (r.val : Int)) (ext.sect q)
  change ext.coord x = r
  have hpx : ext.proj x = q := by
    rw [ext.proj_mul, proj_zpow, ext.proj_sect, Q.one_mul]
  have hdec := ext.decomp x
  rw [hpx] at hdec
  have hz : zpow C g (r.val : Int) = zpow C g ((ext.coord x).val : Int) :=
    mul_right_cancel C hdec
  have hmod := (zpow_eq_iff_emod C g k hord _ _).mp hz
  have hr : ((r.val : Int) % (k : Int)) = (r.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hc : (((ext.coord x).val : Int) % (k : Int)) = ((ext.coord x).val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hr, hc] at hmod
  apply Fin.ext
  omega

private theorem coord_sect (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q)
    (q : Q.Carrier) :
    (ext.coord (ext.sect q)).val = 0 := by
  have h := coord_zpow_mul_sect C g k Q hord ext ⟨0, hord.1⟩ q
  have h1 : C.mul (zpow C g ((⟨0, hord.1⟩ : Fin k).val : Int)) (ext.sect q) = ext.sect q := by
    change C.mul C.one (ext.sect q) = ext.sect q
    exact C.one_mul _
  rw [h1] at h
  exact congrArg Fin.val h

private theorem extCocycle_one_left (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q) (q : Q.Carrier) :
    (extCocycle C g k Q ext Q.one q).val = 0 := by
  unfold extCocycle
  rw [ext.sect_one, C.one_mul]
  exact coord_sect C g k Q hord ext q

private theorem extCocycle_one_right (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q) (q : Q.Carrier) :
    (extCocycle C g k Q ext q Q.one).val = 0 := by
  unfold extCocycle
  rw [ext.sect_one, C.mul_one]
  exact coord_sect C g k Q hord ext q

private theorem sect_mul_eq (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (q1 q2 : Q.Carrier) :
    C.mul (ext.sect q1) (ext.sect q2) =
    C.mul (zpow C g ((extCocycle C g k Q ext q1 q2).val : Int))
      (ext.sect (Q.mul q1 q2)) := by
  have h := ext.decomp (C.mul (ext.sect q1) (ext.sect q2))
  rw [ext.proj_mul, ext.proj_sect, ext.proj_sect] at h
  exact h

private theorem extCocycle_cocycle (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k)
    (hcent : ∀ x : C.Carrier, C.mul g x = C.mul x g)
    (ext : CentralExtData C g k Q) (q1 q2 q3 : Q.Carrier) :
    ((extCocycle C g k Q ext q2 q3).val +
      (extCocycle C g k Q ext q1 (Q.mul q2 q3)).val) % k =
    ((extCocycle C g k Q ext (Q.mul q1 q2) q3).val +
      (extCocycle C g k Q ext q1 q2).val) % k := by
  have hassoc := C.mul_assoc (ext.sect q1) (ext.sect q2) (ext.sect q3)
  have hlhs : C.mul (C.mul (ext.sect q1) (ext.sect q2)) (ext.sect q3) =
      C.mul (zpow C g (((extCocycle C g k Q ext q1 q2).val : Int) +
        ((extCocycle C g k Q ext (Q.mul q1 q2) q3).val : Int)))
        (ext.sect (Q.mul (Q.mul q1 q2) q3)) := by
    rw [sect_mul_eq C g k Q ext q1 q2, C.mul_assoc,
      sect_mul_eq C g k Q ext (Q.mul q1 q2) q3, ← C.mul_assoc, ← zpow_add]
  have hrhs : C.mul (ext.sect q1) (C.mul (ext.sect q2) (ext.sect q3)) =
      C.mul (zpow C g (((extCocycle C g k Q ext q2 q3).val : Int) +
        ((extCocycle C g k Q ext q1 (Q.mul q2 q3)).val : Int)))
        (ext.sect (Q.mul q1 (Q.mul q2 q3))) := by
    rw [sect_mul_eq C g k Q ext q2 q3, ← C.mul_assoc,
      ← zpow_comm C g (ext.sect q1) (hcent (ext.sect q1)),
      C.mul_assoc, sect_mul_eq C g k Q ext q1 (Q.mul q2 q3),
      ← C.mul_assoc, ← zpow_add]
  rw [hlhs, hrhs, Q.mul_assoc] at hassoc
  have hz := mul_right_cancel C hassoc
  have hmod := (zpow_eq_iff_emod C g k hord _ _).mp hz
  have hnat1 : (((extCocycle C g k Q ext q2 q3).val +
      (extCocycle C g k Q ext q1 (Q.mul q2 q3)).val : Nat) : Int) =
      ((extCocycle C g k Q ext q2 q3).val : Int) +
      ((extCocycle C g k Q ext q1 (Q.mul q2 q3)).val : Int) := by omega
  have hnat2 : (((extCocycle C g k Q ext (Q.mul q1 q2) q3).val +
      (extCocycle C g k Q ext q1 q2).val : Nat) : Int) =
      ((extCocycle C g k Q ext q1 q2).val : Int) +
      ((extCocycle C g k Q ext (Q.mul q1 q2) q3).val : Int) := by omega
  have hcast : ((((extCocycle C g k Q ext q2 q3).val +
      (extCocycle C g k Q ext q1 (Q.mul q2 q3)).val) % k : Nat) : Int) =
      ((((extCocycle C g k Q ext (Q.mul q1 q2) q3).val +
      (extCocycle C g k Q ext q1 q2).val) % k : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod, hnat1, hnat2, hmod]
  exact Int.ofNat.inj hcast

private def mkCocycleMap (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k)
    (hcent : ∀ x : C.Carrier, C.mul g x = C.mul x g)
    (ext : CentralExtData C g k Q) :
    SSetMap (classifyingSSet Q) (b2ZModSSet k) where
  app _ q :=
    { val := fun i j l hij hjl =>
        extCocycle C g k Q ext (q.val i j hij) (q.val j l hjl)
      norm_left := fun i j hij => by
        rw [q.diag i]
        exact extCocycle_one_left C g k Q hord ext (q.val i j hij)
      norm_right := fun i j hij => by
        rw [q.diag j]
        exact extCocycle_one_right C g k Q hord ext (q.val i j hij)
      cocycle := fun i j l r hij hjl hlr => by
        have h1 := q.comp i j l hij hjl
        have h2 := q.comp j l r hjl hlr
        rw [← h1, ← h2]
        exact extCocycle_cocycle C g k Q hord hcent ext
          (q.val i j hij) (q.val j l hjl) (q.val l r hlr) }
  nat _ _ := rfl

private theorem classifyingSimplex_ext {H : Grp} {n : Nat}
    {a b : ClassifyingSimplex H n}
    (h : ∀ i j hij, a.val i j hij = b.val i j hij) : a = b := by
  cases a; cases b
  simp only [ClassifyingSimplex.mk.injEq]
  funext i j hij
  exact h i j hij

private theorem b2IntSimplex_ext {n : Nat}
    {a b : B2IntSimplex n}
    (h : ∀ i j l hij hjl, a.val i j l hij hjl = b.val i j l hij hjl) : a = b := by
  cases a; cases b
  simp only [B2IntSimplex.mk.injEq]
  funext i j l hij hjl
  exact h i j l hij hjl

private theorem borelQuotSimplex_ext {C : Grp} {g : C.Carrier} {n : Nat}
    {a b : BorelQuotSimplex C g n}
    (he : ∀ i j hij, a.edge i j hij = b.edge i j hij)
    (hf : a.face = b.face) : a = b := by
  cases a; cases b
  simp only [BorelQuotSimplex.mk.injEq]
  refine ⟨?_, hf⟩
  funext i j hij
  exact he i j hij

private theorem fiorenzaSimplex_ext {C : Grp} {g : C.Carrier} {k : Nat} {Q : Grp}
    {ext : CentralExtData C g k Q} {n : Nat}
    {a b : FiorenzaPullbackSimplex C g k Q ext n}
    (hb : a.base = b.base)
    (hf : a.face = b.face)
    (he : ∀ i j hij, a.eta i j hij = b.eta i j hij) : a = b := by
  cases a; cases b
  simp only [FiorenzaPullbackSimplex.mk.injEq]
  refine ⟨hb, hf, ?_⟩
  funext i j hij
  exact he i j hij

private def mkFiorenzaBorelIso (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k)
    (hcent : ∀ x : C.Carrier, C.mul g x = C.mul x g)
    (ext : CentralExtData C g k Q) :
    SSetIso (fiorenzaPullbackSSet C g k Q ext) (borelQuotSSet C g) where
  toMap :=
    { app := fun _ x =>
        { edge := fun i j hij =>
            C.mul (zpow C g ((x.eta i j hij).val : Int)) (ext.sect (x.base.val i j hij))
          edge_diag := fun i => by
            rw [x.eta_diag i, x.base.diag i, ext.sect_one]
            change C.mul C.one C.one = C.one
            exact C.one_mul C.one
          face := x.face
          compat := fun i j l hij hjl => by
            let e1 := x.eta i j hij
            let e2 := x.eta j l hjl
            let e3 := x.eta i l (Nat.le_trans hij hjl)
            let q1 := x.base.val i j hij
            let q2 := x.base.val j l hjl
            let q3 := x.base.val i l (Nat.le_trans hij hjl)
            change C.mul (C.mul (zpow C g (e1.val : Int)) (ext.sect q1))
              (C.mul (zpow C g (e2.val : Int)) (ext.sect q2)) =
              C.mul (zpow C g (x.face.val i j l hij hjl))
                (C.mul (zpow C g (e3.val : Int)) (ext.sect q3))
            have hq : Q.mul q1 q2 = q3 := x.base.comp i j l hij hjl
            have hmul : C.mul (C.mul (zpow C g (e1.val : Int)) (ext.sect q1))
                (C.mul (zpow C g (e2.val : Int)) (ext.sect q2)) =
                C.mul (zpow C g (((extCocycle C g k Q ext q1 q2).val + e1.val + e2.val : Nat) : Int))
                  (ext.sect q3) := by
              rw [C.mul_assoc, ← C.mul_assoc (ext.sect q1),
                ← zpow_comm C g (ext.sect q1) (hcent (ext.sect q1)),
                C.mul_assoc (zpow C g (e2.val : Int)),
                sect_mul_eq C g k Q ext q1 q2, hq,
                ← C.mul_assoc, ← C.mul_assoc, ← zpow_add, ← zpow_add]
              have hexp : ((e1.val : Int) + (e2.val : Int) +
                  ((extCocycle C g k Q ext q1 q2).val : Int)) =
                  (((extCocycle C g k Q ext q1 q2).val + e1.val + e2.val : Nat) : Int) := by
                omega
              rw [hexp]
            rw [hmul]
            have hhom := x.homotopy i j l hij hjl
            have hz : zpow C g (x.face.val i j l hij hjl + (e3.val : Int)) =
                zpow C g (((extCocycle C g k Q ext q1 q2).val + e1.val + e2.val : Nat) : Int) :=
              (zpow_eq_iff_emod C g k hord _ _).mpr hhom
            rw [← hz, zpow_add, C.mul_assoc] }
      nat := fun _ _ => rfl }
  invMap :=
    { app := fun _ y =>
        { base :=
            { val := fun i j hij => ext.proj (y.edge i j hij)
              diag := fun i => by rw [y.edge_diag i, ext.proj_one]
              comp := fun i j l hij hjl => by
                rw [← ext.proj_mul, y.compat i j l hij hjl,
                  ext.proj_mul, proj_zpow, Q.one_mul] }
          face := y.face
          eta := fun i j hij => ext.coord (y.edge i j hij)
          eta_diag := fun i => by
            rw [y.edge_diag i, ← ext.sect_one]
            exact coord_sect C g k Q hord ext Q.one
          homotopy := fun i j l hij hjl => by
            let x1 := y.edge i j hij
            let x2 := y.edge j l hjl
            let x3 := y.edge i l (Nat.le_trans hij hjl)
            have hc : C.mul x1 x2 = C.mul (zpow C g (y.face.val i j l hij hjl)) x3 :=
              y.compat i j l hij hjl
            have hq : Q.mul (ext.proj x1) (ext.proj x2) = ext.proj x3 := by
              rw [← ext.proj_mul, hc, ext.proj_mul, proj_zpow, Q.one_mul]
            have hlhs : C.mul x1 x2 =
                C.mul (zpow C g (((extCocycle C g k Q ext (ext.proj x1) (ext.proj x2)).val +
                  (ext.coord x1).val + (ext.coord x2).val : Nat) : Int))
                  (ext.sect (ext.proj x3)) := by
              have hdec12 : C.mul x1 x2 =
                  C.mul (C.mul (zpow C g ((ext.coord x1).val : Int)) (ext.sect (ext.proj x1)))
                    (C.mul (zpow C g ((ext.coord x2).val : Int)) (ext.sect (ext.proj x2))) := by
                rw [← ext.decomp x1, ← ext.decomp x2]
              rw [hdec12, C.mul_assoc, ← C.mul_assoc (ext.sect (ext.proj x1)),
                ← zpow_comm C g (ext.sect (ext.proj x1)) (hcent (ext.sect (ext.proj x1))),
                C.mul_assoc (zpow C g ((ext.coord x2).val : Int)),
                sect_mul_eq C g k Q ext (ext.proj x1) (ext.proj x2), hq,
                ← C.mul_assoc, ← C.mul_assoc, ← zpow_add, ← zpow_add]
              have hexp : (((ext.coord x1).val : Int) + ((ext.coord x2).val : Int) +
                  ((extCocycle C g k Q ext (ext.proj x1) (ext.proj x2)).val : Int)) =
                  (((extCocycle C g k Q ext (ext.proj x1) (ext.proj x2)).val +
                    (ext.coord x1).val + (ext.coord x2).val : Nat) : Int) := by
                omega
              rw [hexp]
            have hrhs : C.mul (zpow C g (y.face.val i j l hij hjl)) x3 =
                C.mul (zpow C g (y.face.val i j l hij hjl + ((ext.coord x3).val : Int)))
                  (ext.sect (ext.proj x3)) := by
              have hdec3 : C.mul (zpow C g (y.face.val i j l hij hjl)) x3 =
                  C.mul (zpow C g (y.face.val i j l hij hjl))
                    (C.mul (zpow C g ((ext.coord x3).val : Int)) (ext.sect (ext.proj x3))) :=
                congrArg (C.mul (zpow C g (y.face.val i j l hij hjl))) (ext.decomp x3)
              rw [hdec3, ← C.mul_assoc, ← zpow_add]
            rw [hlhs, hrhs] at hc
            have hz := mul_right_cancel C hc
            exact ((zpow_eq_iff_emod C g k hord _ _).mp hz.symm) }
      nat := fun _ _ => rfl }
  left_inv := fun _ x => by
    apply fiorenzaSimplex_ext
    · apply classifyingSimplex_ext
      intro i j hij
      dsimp only
      rw [ext.proj_mul, proj_zpow, ext.proj_sect, Q.one_mul]
    · rfl
    · intro i j hij
      exact coord_zpow_mul_sect C g k Q hord ext (x.eta i j hij) (x.base.val i j hij)
  right_inv := fun _ y => by
    apply borelQuotSimplex_ext
    · intro i j hij
      exact (ext.decomp (y.edge i j hij)).symm
    · rfl

private def mkFiberIso (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k)
    (hcent : ∀ x : C.Carrier, C.mul g x = C.mul x g)
    (ext : CentralExtData C g k Q) :
    SSetIso
      (fiberOverZeroSSet (fiorenzaPullbackSSet C g k Q ext) (fiorenzaProjB2Z C g k Q ext))
      (classifyingSSet C) :=
  let iso := mkFiorenzaBorelIso C g k Q hord hcent ext
  { toMap :=
      { app := fun n x =>
          let y := iso.toMap.app n x.1
          { val := y.edge
            diag := y.edge_diag
            comp := fun i j l hij hjl => by
              have hc := y.compat i j l hij hjl
              have hz : y.face.val i j l hij hjl = 0 := x.2 i j l hij hjl
              rw [hz] at hc
              change C.mul (y.edge i j hij) (y.edge j l hjl) =
                C.mul C.one (y.edge i l (Nat.le_trans hij hjl)) at hc
              rw [C.one_mul] at hc
              exact hc }
        nat := fun _ _ => rfl }
    invMap :=
      { app := fun n c =>
          let y : BorelQuotSimplex C g n :=
            { edge := c.val
              edge_diag := c.diag
              face :=
                { val := fun _ _ _ _ _ => 0
                  norm_left := fun _ _ _ => rfl
                  norm_right := fun _ _ _ => rfl
                  cocycle := fun _ _ _ _ _ _ _ => rfl }
              compat := fun i j l hij hjl => by
                change C.mul (c.val i j hij) (c.val j l hjl) =
                  C.mul C.one (c.val i l (Nat.le_trans hij hjl))
                rw [C.one_mul]
                exact c.comp i j l hij hjl }
          ⟨iso.invMap.app n y, fun _ _ _ _ _ => rfl⟩
        nat := fun _ _ => rfl }
    left_inv := fun n x => by
      apply Subtype.ext
      let y0 : BorelQuotSimplex C g n :=
        { edge := (iso.toMap.app n x.1).edge
          edge_diag := (iso.toMap.app n x.1).edge_diag
          face :=
            { val := fun _ _ _ _ _ => 0
              norm_left := fun _ _ _ => rfl
              norm_right := fun _ _ _ => rfl
              cocycle := fun _ _ _ _ _ _ _ => rfl }
          compat := fun i j l hij hjl => by
            have hc := (iso.toMap.app n x.1).compat i j l hij hjl
            have hz : (iso.toMap.app n x.1).face.val i j l hij hjl = 0 := x.2 i j l hij hjl
            rw [hz] at hc
            exact hc }
      have h1 : y0 = iso.toMap.app n x.1 := by
        apply borelQuotSimplex_ext
        · intro _ _ _; rfl
        · apply b2IntSimplex_ext
          intro i j l hij hjl
          exact (x.2 i j l hij hjl).symm
      change iso.invMap.app n y0 = x.1
      rw [h1]
      exact iso.left_inv n x.1
    right_inv := fun n c => by
      apply classifyingSimplex_ext
      intro i j hij
      let y0 : BorelQuotSimplex C g n :=
        { edge := c.val
          edge_diag := c.diag
          face :=
            { val := fun _ _ _ _ _ => 0
              norm_left := fun _ _ _ => rfl
              norm_right := fun _ _ _ => rfl
              cocycle := fun _ _ _ _ _ _ _ => rfl }
          compat := fun i' j' l' hij' hjl' => by
            change C.mul (c.val i' j' hij') (c.val j' l' hjl') =
              C.mul C.one (c.val i' l' (Nat.le_trans hij' hjl'))
            rw [C.one_mul]
            exact c.comp i' j' l' hij' hjl' }
      exact congrArg (fun z => z.edge i j hij) (iso.right_inv n y0) }

private def mkIdentitySplitIso (G : Grp) (g : G.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder G g k) (hg : g = G.one)
    (ext : CentralExtData (centralizerGrp G g) (centGen G g) k Q) :
    SSetIso
      (fiorenzaPullbackSSet (centralizerGrp G g) (centGen G g) k Q ext)
      (prodSSet (classifyingSSet G) b2IntSSet) := by
  have hk1 : k = 1 := by
    have hdvd : (k : Int) ∣ (1 : Int) := by
      apply (hord.2 1).mp
      change G.mul G.one g = G.one
      rw [hg, G.one_mul]
    have hge := hord.1
    rcases hdvd with ⟨t, ht⟩
    have : (k : Int) ≥ 1 := by omega
    have ht1 : t ≥ 1 := by
      by_cases hle : t ≤ 0
      · have : (k : Int) * t ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · omega
    have hk_le : (k : Int) ≤ 1 := by
      have : (k : Int) * 1 ≤ (k : Int) * t := Int.mul_le_mul_of_nonneg_left ht1 (by omega)
      omega
    omega
  have hfin0 : ∀ r : Fin k, r.val = 0 := fun r => by have := r.isLt; omega
  let centLift : G.Carrier → (centralizerGrp G g).Carrier :=
    fun a => ⟨a, by rw [hg, G.one_mul, G.mul_one]⟩
  have hsect_proj : ∀ a : G.Carrier, (ext.sect (ext.proj (centLift a))).1 = a := by
    intro a
    have hdec := ext.decomp (centLift a)
    have hr0 : (ext.coord (centLift a)).val = 0 := hfin0 _
    rw [hr0] at hdec
    have hval := congrArg Subtype.val hdec
    change a = G.mul G.one (ext.sect (ext.proj (centLift a))).1 at hval
    rw [G.one_mul] at hval
    exact hval.symm
  have hsect_mul : ∀ q1 q2 : Q.Carrier,
      G.mul (ext.sect q1).1 (ext.sect q2).1 = (ext.sect (Q.mul q1 q2)).1 := by
    intro q1 q2
    have hm := sect_mul_eq (centralizerGrp G g) (centGen G g) k Q ext q1 q2
    have hr0 : (extCocycle (centralizerGrp G g) (centGen G g) k Q ext q1 q2).val = 0 := hfin0 _
    rw [hr0] at hm
    have hval := congrArg Subtype.val hm
    change G.mul (ext.sect q1).1 (ext.sect q2).1 =
      G.mul G.one (ext.sect (Q.mul q1 q2)).1 at hval
    rw [G.one_mul] at hval
    exact hval
  exact
    { toMap :=
        { app := fun _ x =>
            ({ val := fun i j hij => (ext.sect (x.base.val i j hij)).1
               diag := fun i => by
                 rw [x.base.diag i, ext.sect_one]
                 rfl
               comp := fun i j l hij hjl => by
                 rw [hsect_mul, x.base.comp i j l hij hjl] },
             x.face)
          nat := fun _ _ => rfl }
      invMap :=
        { app := fun _ p =>
            { base :=
                { val := fun i j hij => ext.proj (centLift (p.1.val i j hij))
                  diag := fun i => by
                    rw [p.1.diag i]
                    exact ext.proj_one
                  comp := fun i j l hij hjl => by
                    rw [← ext.proj_mul]
                    have hc : (centralizerGrp G g).mul (centLift (p.1.val i j hij))
                        (centLift (p.1.val j l hjl)) =
                        centLift (p.1.val i l (Nat.le_trans hij hjl)) :=
                      Subtype.ext (p.1.comp i j l hij hjl)
                    rw [hc] }
              face := p.2
              eta := fun _ _ _ => ⟨0, hord.1⟩
              eta_diag := fun _ => rfl
              homotopy := fun _ _ _ _ _ => by
                have hmod1 : ∀ a : Int, a % (k : Int) = 0 := fun a => by
                  rw [hk1]
                  exact Int.emod_one a
                rw [hmod1, hmod1] }
          nat := fun _ _ => rfl }
      left_inv := fun _ x => by
        apply fiorenzaSimplex_ext
        · apply classifyingSimplex_ext
          intro i j hij
          have heq : centLift (ext.sect (x.base.val i j hij)).1 =
              ext.sect (x.base.val i j hij) := Subtype.ext rfl
          change ext.proj (centLift (ext.sect (x.base.val i j hij)).1) = x.base.val i j hij
          rw [heq, ext.proj_sect]
        · rfl
        · intro i j hij
          apply Fin.ext
          exact (hfin0 (x.eta i j hij)).symm
      right_inv := fun _ p => by
        apply Prod.ext
        · apply classifyingSimplex_ext
          intro i j hij
          exact hsect_proj (p.1.val i j hij)
        · rfl }

private theorem pi1_surj (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q)
    (q : Q.Carrier) :
    ∃ x : FiorenzaPullbackSimplex C g k Q ext 1,
      x.base.val 0 1 (Nat.zero_le _) = q := by
  refine ⟨{
    base :=
      { val := fun i j _ => if i.val = j.val then Q.one else q
        diag := fun i => by simp
        comp := fun i j l hij hjl => by
          have hi : i.val < 2 := i.isLt
          have hj : j.val < 2 := j.isLt
          have hl : l.val < 2 := l.isLt
          by_cases h1 : i.val = j.val
          · simp only [h1, ↓reduceIte, Q.one_mul]
          · have h2 : j.val = l.val := by omega
            have h3 : i.val ≠ l.val := by omega
            simp only [h2, h3, ↓reduceIte, Q.mul_one] }
    face :=
      { val := fun _ _ _ _ _ => 0
        norm_left := fun _ _ _ => rfl
        norm_right := fun _ _ _ => rfl
        cocycle := fun _ _ _ _ _ _ _ => rfl }
    eta := fun _ _ _ => ⟨0, hord.1⟩
    eta_diag := fun _ => rfl
    homotopy := fun i j l hij hjl => by
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 2 := j.isLt
      have hl : l.val < 2 := l.isLt
      by_cases h1 : i.val = j.val
      · simp only [h1, ↓reduceIte]
        rw [extCocycle_one_left C g k Q hord ext]
        rfl
      · have h2 : j.val = l.val := by omega
        simp only [h2, ↓reduceIte]
        rw [extCocycle_one_right C g k Q hord ext]
        rfl }, ?_⟩
  simp

private theorem pi1_homotopic_iff (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q)
    (x y : FiorenzaPullbackSimplex C g k Q ext 1) :
    RelHomotopic1 C g k Q ext x y ↔
    x.base.val 0 1 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _) := by
  constructor
  · rintro ⟨sigma, hb01, _, hb02, _, hb12, _⟩
    have hc := sigma.base.comp 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rw [hb01, hb12, hb02, Q.mul_one] at hc
    exact hc
  · intro hq
    let q := x.base.val 0 1 (Nat.zero_le _)
    let ex := x.eta 0 1 (Nat.zero_le _)
    let ey := y.eta 0 1 (Nat.zero_le _)
    let sigma : FiorenzaPullbackSimplex C g k Q ext 2 :=
      { base :=
          { val := fun i j _ => if i.val = 0 ∧ 0 < j.val then q else Q.one
            diag := fun i => by
              have h : ¬ (i.val = 0 ∧ 0 < i.val) := by omega
              exact if_neg h
            comp := fun i j l hij hjl => by
              have hle1 : i.val ≤ j.val := hij
              have hle2 : j.val ≤ l.val := hjl
              by_cases hi : i.val = 0
              · by_cases hj : 0 < j.val
                · have h1 : i.val = 0 ∧ 0 < j.val := ⟨hi, hj⟩
                  have h2 : ¬ (j.val = 0 ∧ 0 < l.val) := by omega
                  have h3 : i.val = 0 ∧ 0 < l.val := ⟨hi, by omega⟩
                  rw [if_pos h1, if_neg h2, if_pos h3, Q.mul_one]
                · have h1 : ¬ (i.val = 0 ∧ 0 < j.val) := by omega
                  have hj0 : j.val = 0 := by omega
                  rw [if_neg h1, Q.one_mul]
                  by_cases hl : 0 < l.val
                  · rw [if_pos ⟨hj0, hl⟩, if_pos ⟨hi, hl⟩]
                  · rw [if_neg (by omega), if_neg (by omega)]
              · have h1 : ¬ (i.val = 0 ∧ 0 < j.val) := by omega
                have h2 : ¬ (j.val = 0 ∧ 0 < l.val) := by omega
                have h3 : ¬ (i.val = 0 ∧ 0 < l.val) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3, Q.one_mul] }
        face :=
          { val := fun i j l _ _ =>
              if i.val = 0 ∧ j.val = 1 ∧ l.val = 2 then (ex.val : Int) - (ey.val : Int) else 0
            norm_left := fun i j _ => by
              have h : ¬ (i.val = 0 ∧ i.val = 1 ∧ j.val = 2) := by omega
              exact if_neg h
            norm_right := fun i j _ => by
              have h : ¬ (i.val = 0 ∧ j.val = 1 ∧ j.val = 2) := by omega
              exact if_neg h
            cocycle := fun i j l r hij hjl hlr => by
              have hi : i.val < 3 := i.isLt
              have hj : j.val < 3 := j.isLt
              have hl : l.val < 3 := l.isLt
              have hr : r.val < 3 := r.isLt
              have hle1 : i.val ≤ j.val := hij
              have hle2 : j.val ≤ l.val := hjl
              have hle3 : l.val ≤ r.val := hlr
              split <;> split <;> split <;> split <;> omega }
        eta := fun i j _ =>
          if i.val = 0 ∧ j.val = 1 then ex
          else if i.val = 0 ∧ j.val = 2 then ey
          else ⟨0, hord.1⟩
        eta_diag := fun i => by
          have h1 : ¬ (i.val = 0 ∧ i.val = 1) := by omega
          have h2 : ¬ (i.val = 0 ∧ i.val = 2) := by omega
          rw [if_neg h1, if_neg h2]
        homotopy := fun i j l hij hjl => by
          have hi : i.val < 3 := i.isLt
          have hj : j.val < 3 := j.isLt
          have hl : l.val < 3 := l.isLt
          have hle1 : i.val ≤ j.val := hij
          have hle2 : j.val ≤ l.val := hjl
          by_cases h012 : i.val = 0 ∧ j.val = 1 ∧ l.val = 2
          · rcases h012 with ⟨hi0, hj1, hl2⟩
            have hf : i.val = 0 ∧ j.val = 1 ∧ l.val = 2 := ⟨hi0, hj1, hl2⟩
            have hq1 : i.val = 0 ∧ 0 < j.val := ⟨hi0, by omega⟩
            have hq2 : ¬ (j.val = 0 ∧ 0 < l.val) := by omega
            have he01 : i.val = 0 ∧ j.val = 1 := ⟨hi0, hj1⟩
            have he12a : ¬ (j.val = 0 ∧ l.val = 1) := by omega
            have he12b : ¬ (j.val = 0 ∧ l.val = 2) := by omega
            have he02a : ¬ (i.val = 0 ∧ l.val = 1) := by omega
            have he02b : i.val = 0 ∧ l.val = 2 := ⟨hi0, hl2⟩
            dsimp only
            rw [if_pos hf, if_pos hq1, if_neg hq2, if_pos he01,
              if_neg he12a, if_neg he12b, if_neg he02a, if_pos he02b,
              extCocycle_one_right C g k Q hord ext q]
            have hsum : ((ex.val : Int) - (ey.val : Int) + (ey.val : Int)) =
                ((0 + ex.val + 0 : Nat) : Int) := by omega
            rw [hsum]
          · have hdeg : i.val = j.val ∨ j.val = l.val := by omega
            rcases hdeg with hij_eq | hjl_eq
            · have hq1 : ¬ (i.val = 0 ∧ 0 < j.val) := by omega
              have he1 : ¬ (i.val = 0 ∧ j.val = 1) := by omega
              have he2 : ¬ (i.val = 0 ∧ j.val = 2) := by omega
              dsimp only
              rw [if_neg h012, if_neg hq1, if_neg he1, if_neg he2,
                extCocycle_one_left C g k Q hord ext]
              have hsame : (if i.val = 0 ∧ l.val = 1 then ex else if i.val = 0 ∧ l.val = 2 then ey else ⟨0, hord.1⟩) =
                  (if j.val = 0 ∧ l.val = 1 then ex else if j.val = 0 ∧ l.val = 2 then ey else ⟨0, hord.1⟩) := by
                rw [hij_eq]
              rw [hsame]
              have hzero : ∀ a : Nat, (0 + (a : Int)) = ((0 + 0 + a : Nat) : Int) := by
                intro a; omega
              rw [hzero]
            · have hq2 : ¬ (j.val = 0 ∧ 0 < l.val) := by omega
              have he1 : ¬ (j.val = 0 ∧ l.val = 1) := by omega
              have he2 : ¬ (j.val = 0 ∧ l.val = 2) := by omega
              dsimp only
              rw [if_neg h012, if_neg hq2, if_neg he1, if_neg he2,
                extCocycle_one_right C g k Q hord ext]
              have hsame : (if i.val = 0 ∧ l.val = 1 then ex else if i.val = 0 ∧ l.val = 2 then ey else ⟨0, hord.1⟩) =
                  (if i.val = 0 ∧ j.val = 1 then ex else if i.val = 0 ∧ j.val = 2 then ey else ⟨0, hord.1⟩) := by
                rw [hjl_eq]
              rw [hsame]
              have hzero : ∀ a : Nat, (0 + (a : Int)) = ((0 + a + 0 : Nat) : Int) := by
                intro a; omega
              rw [hzero] }
    refine ⟨sigma, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sigma]
      exact if_pos ⟨rfl, Nat.zero_lt_one⟩
    · dsimp only [sigma]
      exact if_pos ⟨rfl, rfl⟩
    · dsimp only [sigma]
      rw [← hq]
      exact if_pos ⟨rfl, by decide⟩
    · dsimp only [sigma]
      rw [if_neg (by decide), if_pos ⟨rfl, rfl⟩]
    · dsimp only [sigma]
      exact if_neg (by decide)
    · dsimp only [sigma]
      rw [if_neg (by decide), if_neg (by decide)]

private theorem pi2_equiv (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (hord : HasExactOrder C g k) (ext : CentralExtData C g k Q) :
    ∃ (toInt : Spherical2Simplex C g k Q ext → Int)
      (ofInt : Int → Spherical2Simplex C g k Q ext),
      (∀ s, ofInt (toInt s) = s) ∧
      (∀ n, toInt (ofInt n) = n) ∧
      (∀ s, s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) = (k : Int) * toInt s) := by
  let toInt : Spherical2Simplex C g k Q ext → Int :=
    fun s => s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) / (k : Int)
  let ofInt : Int → Spherical2Simplex C g k Q ext := fun n =>
    ⟨{ base :=
         { val := fun _ _ _ => Q.one
           diag := fun _ => rfl
           comp := fun _ _ _ _ _ => Q.one_mul Q.one }
       face :=
         { val := fun i j l _ _ =>
             if i.val = 0 ∧ j.val = 1 ∧ l.val = 2 then (k : Int) * n else 0
           norm_left := fun i j _ => by
             have h : ¬ (i.val = 0 ∧ i.val = 1 ∧ j.val = 2) := by omega
             exact if_neg h
           norm_right := fun i j _ => by
             have h : ¬ (i.val = 0 ∧ j.val = 1 ∧ j.val = 2) := by omega
             exact if_neg h
           cocycle := fun i j l r hij hjl hlr => by
             have hi : i.val < 3 := i.isLt
             have hj : j.val < 3 := j.isLt
             have hl : l.val < 3 := l.isLt
             have hr : r.val < 3 := r.isLt
             have hle1 : i.val ≤ j.val := hij
             have hle2 : j.val ≤ l.val := hjl
             have hle3 : l.val ≤ r.val := hlr
             split <;> split <;> split <;> split <;> omega }
       eta := fun _ _ _ => ⟨0, hord.1⟩
       eta_diag := fun _ => rfl
       homotopy := fun i j l _ _ => by
         dsimp only
         rw [extCocycle_one_left C g k Q hord ext Q.one]
         by_cases h : i.val = 0 ∧ j.val = 1 ∧ l.val = 2
         · rw [if_pos h]
           change ((k : Int) * n + (0 : Int)) % (k : Int) = (0 : Int) % (k : Int)
           rw [Int.add_zero, Int.mul_emod_right, Int.zero_emod]
         · rw [if_neg h]
           rfl },
     ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  have hmul : ∀ s : Spherical2Simplex C g k Q ext,
      s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) = (k : Int) * toInt s := by
    intro s
    have hhom := s.1.homotopy 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rw [s.2.1 0 1 _, s.2.1 1 2 _, extCocycle_one_left C g k Q hord ext Q.one,
      s.2.2 0 1 _, s.2.2 1 2 _, s.2.2 0 2 _] at hhom
    have hmod0 : s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) % (k : Int) = 0 := by
      change (s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) + (0 : Int)) % (k : Int) =
        (0 : Int) % (k : Int) at hhom
      rw [Int.add_zero, Int.zero_emod] at hhom
      exact hhom
    exact (Int.mul_ediv_cancel_of_emod_eq_zero hmod0).symm
  refine ⟨toInt, ofInt, ?_, ?_, hmul⟩
  · intro s
    apply Subtype.ext
    apply fiorenzaSimplex_ext
    · apply classifyingSimplex_ext
      intro i j hij
      exact (s.2.1 i j hij).symm
    · apply b2IntSimplex_ext
      intro i j l hij hjl
      have hi : i.val < 3 := i.isLt
      have hj : j.val < 3 := j.isLt
      have hl : l.val < 3 := l.isLt
      have hle1 : i.val ≤ j.val := hij
      have hle2 : j.val ≤ l.val := hjl
      by_cases h012 : i.val = 0 ∧ j.val = 1 ∧ l.val = 2
      · rcases h012 with ⟨hi0, hj1, hl2⟩
        have hfi : i = 0 := Fin.ext hi0
        have hfj : j = 1 := Fin.ext hj1
        have hfl : l = 2 := Fin.ext hl2
        subst hfi; subst hfj; subst hfl
        change (if (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2
          then (k : Int) * toInt s else 0) =
          s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        exact (hmul s).symm
      · change (if i.val = 0 ∧ j.val = 1 ∧ l.val = 2 then (k : Int) * toInt s else 0) =
          s.1.face.val i j l hij hjl
        rw [if_neg h012]
        have hdeg : i = j ∨ j = l := by
          rcases (by omega : i.val = j.val ∨ j.val = l.val) with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        rcases hdeg with rfl | rfl
        · exact (s.1.face.norm_left i l hjl).symm
        · exact (s.1.face.norm_right i j hij).symm
    · intro i j hij
      apply Fin.ext
      exact (s.2.2 i j hij).symm
  · intro n
    dsimp only [toInt, ofInt]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, and_self, ↓reduceIte]
    have hkpos : (k : Int) ≠ 0 := by
      have := hord.1
      omega
    exact Int.mul_ediv_cancel_left n hkpos

end OMA.P_mo_354166

theorem OMA.solution : type_of% @OMA.S_mo_354166.main := by
  intro G g k Q hord ext
  have hordC := OMA.P_mo_354166.hasExactOrder_centGen G g k hord
  have hcent := OMA.P_mo_354166.centGen_central G g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.P_mo_354166.mkCocycleMap (centralizerGrp G g) (centGen G g) k Q hordC hcent ext,
      fun _ _ _ _ _ _ _ => rfl⟩
  · exact ⟨OMA.P_mo_354166.mkFiorenzaBorelIso (centralizerGrp G g) (centGen G g) k Q
      hordC hcent ext, fun _ _ => rfl⟩
  · exact ⟨OMA.P_mo_354166.mkFiberIso (centralizerGrp G g) (centGen G g) k Q hordC hcent ext⟩
  · intro hg
    exact ⟨OMA.P_mo_354166.mkIdentitySplitIso G g k Q hord hg ext⟩
  · exact ⟨OMA.P_mo_354166.pi1_surj (centralizerGrp G g) (centGen G g) k Q hordC ext,
      OMA.P_mo_354166.pi1_homotopic_iff (centralizerGrp G g) (centGen G g) k Q hordC ext⟩
  · exact OMA.P_mo_354166.pi2_equiv (centralizerGrp G g) (centGen G g) k Q hordC ext
