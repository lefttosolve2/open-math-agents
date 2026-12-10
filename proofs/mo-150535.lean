import OMAStatements.S_mo_150535

namespace OMA.P_mo_150535

open OMA.S_mo_150535

/-!
## Section 1: General Structural Theory in Any Preadditive Category
-/

private theorem cat_neg_add {C : PreadditiveCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.addMor (C.negMor f) f = C.zeroMor X Y := by
  rw [C.add_comm, C.add_neg]

private theorem cat_cancel_left {C : PreadditiveCat} {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.addMor f g = f) : g = C.zeroMor X Y := by
  have h1 := congrArg (fun z => C.addMor (C.negMor f) z) h
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h1
  exact h1

private theorem completedSplitting_orderTwo {C : PreadditiveCat} (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) (p : C.Hom B A) (s : C.Hom D B)
    (hs : IsCompletedSplitting C A B D iota kappa p s) :
    IsOrderTwo C A B D iota kappa := by
  rcases hs with ⟨hp_iota, hkappa_s, hidem⟩
  have h1 := congrArg (fun z => C.comp z iota) hidem
  rw [C.add_comp, C.id_comp, C.comp_assoc, hp_iota, C.comp_id, C.comp_assoc] at h1
  have h2 : C.comp s (C.comp kappa iota) = C.zeroMor A B := cat_cancel_left h1
  have h3 := congrArg (fun z => C.comp kappa z) h2
  rw [← C.comp_assoc, hkappa_s, C.id_comp, C.comp_zero] at h3
  exact h3

private theorem completedSplitting_p_s_zero {C : PreadditiveCat} (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) (p : C.Hom B A) (s : C.Hom D B)
    (hs : IsCompletedSplitting C A B D iota kappa p s) :
    C.comp p s = C.zeroMor D A := by
  rcases hs with ⟨hp_iota, hkappa_s, hidem⟩
  have h1 := congrArg (fun z => C.comp z s) hidem
  rw [C.add_comp, C.id_comp, C.comp_assoc, C.comp_assoc, hkappa_s, C.comp_id] at h1
  rw [C.add_comm] at h1
  have h2 : C.comp iota (C.comp p s) = C.zeroMor D B := cat_cancel_left h1
  have h3 := congrArg (fun z => C.comp p z) h2
  rw [← C.comp_assoc, hp_iota, C.id_comp, C.comp_zero] at h3
  exact h3

private theorem completedSplitting_shortExact {C : PreadditiveCat} (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) (p : C.Hom B A) (s : C.Hom D B)
    (hs : IsCompletedSplitting C A B D iota kappa p s) :
    IsShortExact C A B D iota kappa := by
  have hord : IsOrderTwo C A B D iota kappa := completedSplitting_orderTwo A B D iota kappa p s hs
  rcases hs with ⟨hp_iota, hkappa_s, hidem⟩
  have hmono : IsMono C iota := by
    intro W g1 g2 heq
    have h1 := congrArg (fun z => C.comp p z) heq
    rw [← C.comp_assoc, ← C.comp_assoc, hp_iota, C.id_comp, C.id_comp] at h1
    exact h1
  have hepi : IsEpi C kappa := by
    intro Q h1 h2 heq
    have h3 := congrArg (fun z => C.comp z s) heq
    rw [C.comp_assoc, C.comp_assoc, hkappa_s, C.comp_id, C.comp_id] at h3
    exact h3
  have hker : IsKernel C kappa iota := by
    refine ⟨hord, ?_⟩
    intro W h hh
    refine ⟨C.comp p h, ?_, ?_⟩
    · calc C.comp iota (C.comp p h)
          = C.addMor (C.comp iota (C.comp p h)) (C.comp s (C.comp kappa h)) := by
              rw [hh, C.comp_zero, C.add_zero]
        _ = C.addMor (C.comp (C.comp iota p) h) (C.comp (C.comp s kappa) h) := by
              rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp (C.addMor (C.comp iota p) (C.comp s kappa)) h := by rw [← C.add_comp]
        _ = C.comp (C.id B) h := by rw [hidem]
        _ = h := C.id_comp h
    · intro v hv
      apply hmono v (C.comp p h)
      rw [hv]
      calc h
          = C.comp (C.id B) h := (C.id_comp h).symm
        _ = C.comp (C.addMor (C.comp iota p) (C.comp s kappa)) h := by rw [hidem]
        _ = C.addMor (C.comp (C.comp iota p) h) (C.comp (C.comp s kappa) h) := C.add_comp _ _ _
        _ = C.addMor (C.comp iota (C.comp p h)) (C.comp s (C.comp kappa h)) := by
              rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp iota (C.comp p h) := by rw [hh, C.comp_zero, C.add_zero]
  have hcoker : IsCokernel C iota kappa := by
    refine ⟨hord, ?_⟩
    intro Q h hh
    refine ⟨C.comp h s, ?_, ?_⟩
    · calc C.comp (C.comp h s) kappa
          = C.addMor (C.comp (C.comp h iota) p) (C.comp (C.comp h s) kappa) := by
              rw [hh, C.zero_comp, C.zero_add]
        _ = C.addMor (C.comp h (C.comp iota p)) (C.comp h (C.comp s kappa)) := by
              rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp h (C.addMor (C.comp iota p) (C.comp s kappa)) := by rw [← C.comp_add]
        _ = C.comp h (C.id B) := by rw [hidem]
        _ = h := C.comp_id h
    · intro v hv
      apply hepi v (C.comp h s)
      rw [hv]
      calc h
          = C.comp h (C.id B) := (C.comp_id h).symm
        _ = C.comp h (C.addMor (C.comp iota p) (C.comp s kappa)) := by rw [hidem]
        _ = C.addMor (C.comp h (C.comp iota p)) (C.comp h (C.comp s kappa)) := C.comp_add _ _ _
        _ = C.addMor (C.comp (C.comp h iota) p) (C.comp (C.comp h s) kappa) := by
              rw [← C.comp_assoc, ← C.comp_assoc]
        _ = C.comp (C.comp h s) kappa := by rw [hh, C.zero_comp, C.zero_add]
  exact ⟨hmono, hepi, hker, hcoker⟩

private theorem shortExact_implies_exactAt {C : PreadditiveCat} (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) (hse : IsShortExact C A B D iota kappa) :
    IsExactAt C A B D iota kappa := by
  rcases hse with ⟨_, _, hker, _⟩
  have hepi_id : IsEpi C (C.id A) := by
    intro Q h1 h2 heq
    rw [C.comp_id, C.comp_id] at heq
    exact heq
  exact ⟨hker.1, A, iota, C.id A, hker, hepi_id, C.comp_id iota⟩

/-!
## Section 2: Concrete Category of Finitely Generated Abelian Groups (Z, Z/2Z, Z + Z)
-/

private inductive FinAbObj : Type where
  | Z : FinAbObj
  | Z2 : FinAbObj
  | ZZ : FinAbObj

private abbrev abCarrier : FinAbObj → Type
  | .Z => Int
  | .Z2 => Bool
  | .ZZ => Int × Int

private abbrev abZero : ∀ X : FinAbObj, abCarrier X
  | .Z => 0
  | .Z2 => false
  | .ZZ => (0, 0)

private abbrev abAdd : ∀ X : FinAbObj, abCarrier X → abCarrier X → abCarrier X
  | .Z, x, y => x + y
  | .Z2, x, y => xor x y
  | .ZZ, x, y => (x.1 + y.1, x.2 + y.2)

private abbrev abNeg : ∀ X : FinAbObj, abCarrier X → abCarrier X
  | .Z, x => -x
  | .Z2, x => x
  | .ZZ, x => (-x.1, -x.2)

private theorem ab_add_assoc (X : FinAbObj) (x y z : abCarrier X) :
    abAdd X (abAdd X x y) z = abAdd X x (abAdd X y z) := by
  cases X
  · exact Int.add_assoc x y z
  · cases x <;> cases y <;> cases z <;> rfl
  · cases x; cases y; cases z; exact Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)

private theorem ab_zero_add (X : FinAbObj) (x : abCarrier X) :
    abAdd X (abZero X) x = x := by
  cases X
  · exact Int.zero_add x
  · cases x <;> rfl
  · cases x; exact Prod.ext (Int.zero_add _) (Int.zero_add _)

private theorem ab_add_zero (X : FinAbObj) (x : abCarrier X) :
    abAdd X x (abZero X) = x := by
  cases X
  · exact Int.add_zero x
  · cases x <;> rfl
  · cases x; exact Prod.ext (Int.add_zero _) (Int.add_zero _)

private theorem ab_add_neg (X : FinAbObj) (x : abCarrier X) :
    abAdd X x (abNeg X x) = abZero X := by
  cases X
  · exact Int.add_right_neg x
  · cases x <;> rfl
  · cases x; exact Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)

private theorem ab_add_comm (X : FinAbObj) (x y : abCarrier X) :
    abAdd X x y = abAdd X y x := by
  cases X
  · exact Int.add_comm x y
  · cases x <;> cases y <;> rfl
  · cases x; cases y; exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)

private structure FinAbHom (X Y : FinAbObj) where
  toFun : abCarrier X → abCarrier Y
  map_add : ∀ a b : abCarrier X, toFun (abAdd X a b) = abAdd Y (toFun a) (toFun b)

private theorem finAbHom_ext {X Y : FinAbObj} {f g : FinAbHom X Y}
    (h : ∀ x : abCarrier X, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfun : f = g := funext h
      subst hfun
      rfl

private theorem finAbHom_map_zero {X Y : FinAbObj} (f : FinAbHom X Y) :
    f.toFun (abZero X) = abZero Y := by
  have h1 : f.toFun (abZero X) = abAdd Y (f.toFun (abZero X)) (f.toFun (abZero X)) := by
    rw [← f.map_add, ab_zero_add]
  have h2 := congrArg (fun z => abAdd Y (abNeg Y (f.toFun (abZero X))) z) h1
  rw [← ab_add_assoc, ab_add_comm Y (abNeg Y _), ab_add_neg, ab_zero_add] at h2
  exact h2.symm

private abbrev finAbCat : PreadditiveCat where
  Obj := FinAbObj
  Hom := FinAbHom
  id := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun a b => by rw [f.map_add, g.map_add]⟩
  id_comp := fun _ => finAbHom_ext (fun _ => rfl)
  comp_id := fun _ => finAbHom_ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => finAbHom_ext (fun _ => rfl)
  zeroMor := fun X Y => ⟨fun _ => abZero Y, fun _ _ => (ab_zero_add Y _).symm⟩
  addMor := fun f g => ⟨fun x => abAdd _ (f.toFun x) (g.toFun x), fun a b => by
    rw [f.map_add, g.map_add, ab_add_assoc, ← ab_add_assoc _ (f.toFun b),
        ab_add_comm _ (f.toFun b), ab_add_assoc, ← ab_add_assoc]⟩
  negMor := fun f => ⟨fun x => abNeg _ (f.toFun x), fun a b => by
    have h1 : abAdd _ (abAdd _ (f.toFun a) (f.toFun b))
                      (abAdd _ (abNeg _ (f.toFun a)) (abNeg _ (f.toFun b))) = abZero _ := by
      rw [ab_add_assoc, ← ab_add_assoc _ (f.toFun b), ab_add_comm _ (f.toFun b),
          ab_add_assoc, ab_add_neg, ab_add_zero, ab_add_neg]
    have h2 : abAdd _ (abNeg _ (abAdd _ (f.toFun a) (f.toFun b)))
                      (abAdd _ (abAdd _ (f.toFun a) (f.toFun b))
                             (abAdd _ (abNeg _ (f.toFun a)) (abNeg _ (f.toFun b)))) =
              abNeg _ (abAdd _ (f.toFun a) (f.toFun b)) := by
      rw [h1, ab_add_zero]
    rw [← ab_add_assoc, ab_add_comm _ (abNeg _ _), ab_add_neg, ab_zero_add] at h2
    rw [f.map_add]
    exact h2.symm⟩
  add_assoc := fun f g h => finAbHom_ext (fun x => ab_add_assoc _ (f.toFun x) (g.toFun x) (h.toFun x))
  zero_add := fun f => finAbHom_ext (fun x => ab_zero_add _ (f.toFun x))
  add_zero := fun f => finAbHom_ext (fun x => ab_add_zero _ (f.toFun x))
  add_neg := fun f => finAbHom_ext (fun x => ab_add_neg _ (f.toFun x))
  add_comm := fun f g => finAbHom_ext (fun x => ab_add_comm _ (f.toFun x) (g.toFun x))
  comp_add := fun g f1 f2 => finAbHom_ext (fun x => g.map_add (f1.toFun x) (f2.toFun x))
  add_comp := fun _ _ _ => finAbHom_ext (fun _ => rfl)
  comp_zero := fun g => finAbHom_ext (fun _ => finAbHom_map_zero g)
  zero_comp := fun _ => finAbHom_ext (fun _ => rfl)

/-!
## Section 3: Concrete Four-Level Separation Witnesses in finAbCat
-/


private theorem int_mod2_cases (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by omega
private theorem int_mul2_mod2 (x : Int) : (2 * x) % 2 = 0 := by omega
private theorem int_add_mod2_00 {a b : Int} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a + b) % 2 = 0 := by omega
private theorem int_add_mod2_01 {a b : Int} (ha : a % 2 = 0) (hb : b % 2 = 1) : (a + b) % 2 = 1 := by omega
private theorem int_add_mod2_10 {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 0) : (a + b) % 2 = 1 := by omega
private theorem int_add_mod2_11 {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a + b) % 2 = 0 := by omega
private theorem int_div2_mul2 {z : Int} (hz : z % 2 = 0) : 2 * (z / 2) = z := by omega
private theorem int_add_div2 {a b : Int} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a + b) / 2 = a / 2 + b / 2 := by omega
private theorem int_eq_of_mul2_eq {x y : Int} (h : 2 * x = 2 * y) : x = y := by omega
private theorem int_eq_div2_of_mul2 {x y : Int} (h : 2 * x = y) (hy : y % 2 = 0) : x = y / 2 := by omega
private theorem int_zero_of_add_self {x : Int} (h : x + x = 0) : x = 0 := by omega
private theorem int_mod2_eq_zero_of_decide {x : Int} (h : decide (x % 2 = 1) = false) : x % 2 = 0 := by
  have hx := int_mod2_cases x
  rcases hx with h0 | h1
  · exact h0
  · rw [h1] at h; cases h

private def mul2Hom : FinAbHom .Z .Z where
  toFun := fun x => 2 * x
  map_add := fun a b => Int.mul_add 2 a b

private def mod2Hom : FinAbHom .Z .Z2 where
  toFun := fun x => decide (x % 2 = 1)
  map_add := fun a b => by
    rcases int_mod2_cases a with ha0 | ha1 <;> rcases int_mod2_cases b with hb0 | hb1
    · simp [ha0, hb0, int_add_mod2_00 ha0 hb0]
    · simp [ha0, hb1, int_add_mod2_01 ha0 hb1]
    · simp [ha1, hb0, int_add_mod2_10 ha1 hb0]
    · simp [ha1, hb1, int_add_mod2_11 ha1 hb1]

private def inlHom : FinAbHom .Z .ZZ where
  toFun := fun a => (a, 0)
  map_add := fun _ _ => rfl

private def sndHom : FinAbHom .ZZ .Z where
  toFun := fun x => x.2
  map_add := fun _ _ => rfl

private def fstHom : FinAbHom .ZZ .Z where
  toFun := fun x => x.1
  map_add := fun _ _ => rfl

private def inrHom : FinAbHom .Z .ZZ where
  toFun := fun b => (0, b)
  map_add := fun _ _ => rfl

private theorem witness1_not_orderTwo :
    ¬ IsOrderTwo finAbCat .Z .Z .Z (finAbCat.id .Z) (finAbCat.id .Z) := by
  intro h
  have h1 := congrArg (fun f => f.toFun 1) h
  change (1 : Int) = 0 at h1
  omega

private theorem witness2_orderTwo_not_exact :
    IsOrderTwo finAbCat .Z .Z .Z mul2Hom (finAbCat.zeroMor .Z .Z) ∧
    ¬ IsExactAt finAbCat .Z .Z .Z mul2Hom (finAbCat.zeroMor .Z .Z) := by
  refine ⟨finAbHom_ext (fun _ => rfl), ?_⟩
  intro hex
  rcases hex with ⟨_, K, k, e, hker, hepi, hke⟩
  have hzero : finAbCat.comp (finAbCat.zeroMor .Z .Z) (finAbCat.id .Z) = finAbCat.zeroMor .Z .Z :=
    finAbCat.zero_comp (finAbCat.id .Z)
  obtain ⟨u, hu, _⟩ := hker.2 (finAbCat.id .Z) hzero
  have heq : finAbCat.comp (finAbCat.comp mod2Hom k) e = finAbCat.comp (finAbCat.zeroMor K .Z2) e := by
    apply finAbHom_ext
    intro x
    dsimp only [finAbCat]
    have hx : k.toFun (e.toFun x) = 2 * x := congrArg (fun f => f.toFun x) hke
    rw [hx]
    simp [mod2Hom, int_mul2_mod2 x]
  have hKe : finAbCat.comp mod2Hom k = finAbCat.zeroMor K .Z2 :=
    hepi (finAbCat.comp mod2Hom k) (finAbCat.zeroMor K .Z2) heq
  have h1u : (finAbCat.comp (finAbCat.comp mod2Hom k) u).toFun 1 =
      (finAbCat.comp (finAbCat.zeroMor K .Z2) u).toFun 1 := by
    rw [hKe]
  have hku : k.toFun (u.toFun 1) = 1 := congrArg (fun f => f.toFun 1) hu
  dsimp only [finAbCat] at h1u
  rw [hku] at h1u
  have htrue : mod2Hom.toFun 1 = true := by decide
  rw [htrue] at h1u
  cases h1u

private theorem witness3_shortExact_not_split :
    IsShortExact finAbCat .Z .Z .Z2 mul2Hom mod2Hom ∧
    ¬ ∃ (p : FinAbHom .Z .Z) (s : FinAbHom .Z2 .Z),
      IsCompletedSplitting finAbCat .Z .Z .Z2 mul2Hom mod2Hom p s := by
  have hmono : IsMono finAbCat mul2Hom := by
    intro W g1 g2 heq
    apply finAbHom_ext
    intro w
    exact int_eq_of_mul2_eq (congrArg (fun f => f.toFun w) heq)
  have hepi : IsEpi finAbCat mod2Hom := by
    intro Q h1 h2 heq
    apply finAbHom_ext
    intro b
    cases b
    · exact congrArg (fun f => f.toFun 0) heq
    · exact congrArg (fun f => f.toFun 1) heq
  have hker_eq : finAbCat.comp mod2Hom mul2Hom = finAbCat.zeroMor .Z .Z2 := by
    apply finAbHom_ext
    intro x
    change decide ((2 * x) % 2 = 1) = false
    simp [int_mul2_mod2 x]
  have hker : IsKernel finAbCat mod2Hom mul2Hom := by
    refine ⟨hker_eq, ?_⟩
    intro W h hh
    have heven : ∀ w : abCarrier W, h.toFun w % 2 = 0 := by
      intro w
      exact int_mod2_eq_zero_of_decide (congrArg (fun f => f.toFun w) hh)
    refine ⟨⟨fun w => h.toFun w / 2, fun a b => ?_⟩, ?_, ?_⟩
    · rw [h.map_add a b]
      exact int_add_div2 (heven a) (heven b)
    · apply finAbHom_ext
      intro w
      exact int_div2_mul2 (heven w)
    · intro v hv
      apply finAbHom_ext
      intro w
      exact int_eq_div2_of_mul2 (congrArg (fun f => f.toFun w) hv) (heven w)

  have hcoker : IsCokernel finAbCat mul2Hom mod2Hom := by
    refine ⟨hker_eq, ?_⟩
    intro Q h hh
    have h2 : abAdd Q (h.toFun 1) (h.toFun 1) = abZero Q := by
      have h12 : (1 : Int) + 1 = 2 * 1 := by omega
      have hmul : h.toFun (2 * 1) = abZero Q := congrArg (fun f => f.toFun 1) hh
      rw [← h12, h.map_add] at hmul
      exact hmul
    have hpar : ∀ x : Int, h.toFun x = if decide (x % 2 = 1) then h.toFun 1 else abZero Q := by
      intro x
      have hx_decomp : x = 2 * (x / 2) + x % 2 := by omega
      have hmul : h.toFun (2 * (x / 2)) = abZero Q := congrArg (fun f => f.toFun (x / 2)) hh
      have hsum : h.toFun x = abAdd Q (h.toFun (2 * (x / 2))) (h.toFun (x % 2)) := by
        calc h.toFun x = h.toFun (2 * (x / 2) + x % 2) := by rw [← hx_decomp]
          _ = abAdd Q (h.toFun (2 * (x / 2))) (h.toFun (x % 2)) := h.map_add _ _
      rw [hmul, ab_zero_add] at hsum
      have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hm with h0 | h1
      · rw [h0, finAbHom_map_zero h] at hsum
        simp [h0, hsum]
      · rw [h1] at hsum
        simp [h1, hsum]
    let uFun : Bool → abCarrier Q := fun b => if b then h.toFun 1 else abZero Q
    have huAdd : ∀ a b : Bool, uFun (xor a b) = abAdd Q (uFun a) (uFun b) := by
      intro a b
      cases a <;> cases b
      · exact (ab_zero_add Q _).symm
      · exact (ab_zero_add Q _).symm
      · exact (ab_add_zero Q _).symm
      · exact h2.symm
    refine ⟨⟨uFun, huAdd⟩, ?_, ?_⟩
    · apply finAbHom_ext
      intro x
      exact (hpar x).symm
    · intro v hv
      apply hepi
      apply finAbHom_ext
      intro x
      have hvx : v.toFun (mod2Hom.toFun x) = h.toFun x := congrArg (fun f => f.toFun x) hv
      dsimp only [finAbCat]
      rw [hvx, hpar x]
      rfl
  refine ⟨⟨hmono, hepi, hker, hcoker⟩, ?_⟩
  rintro ⟨p, s, _, hks, _⟩
  have h2s : s.toFun true + s.toFun true = 0 := by
    have hmap : s.toFun (xor true true) = s.toFun true + s.toFun true := s.map_add true true
    have hxor : xor true true = false := rfl
    rw [hxor, finAbHom_map_zero s] at hmap
    exact hmap.symm
  have hs0 : s.toFun true = 0 := int_zero_of_add_self h2s
  have hmod : mod2Hom.toFun (s.toFun true) = true := congrArg (fun f => f.toFun true) hks
  rw [hs0] at hmod
  have hf : mod2Hom.toFun 0 = false := by decide
  rw [hf] at hmod
  cases hmod

private theorem witness4_completedSplitting :
    IsCompletedSplitting finAbCat .Z .ZZ .Z inlHom sndHom fstHom inrHom := by
  refine ⟨finAbHom_ext (fun _ => rfl), finAbHom_ext (fun _ => rfl), ?_⟩
  apply finAbHom_ext
  intro x
  cases x with
  | mk a b =>
    change (a + 0, 0 + b) = (a, b)
    rw [Int.add_zero, Int.zero_add]

/-!
## Section 4: Assembly of Main Theorem
-/

theorem main_proof : type_of% @OMA.S_mo_150535.main := by
  refine ⟨?_, ⟨finAbCat, ?_, ?_, ?_, ?_⟩⟩
  · intro C A B D iota kappa
    refine ⟨?_, ?_, ?_⟩
    · intro p s hs
      exact ⟨completedSplitting_orderTwo A B D iota kappa p s hs,
             completedSplitting_p_s_zero A B D iota kappa p s hs,
             completedSplitting_shortExact A B D iota kappa p s hs⟩
    · intro hse
      exact ⟨shortExact_implies_exactAt A B D iota kappa hse, hse.2.2.1.1⟩
    · intro hex
      exact hex.1
  · exact ⟨.Z, .Z, .Z, finAbCat.id .Z, finAbCat.id .Z, witness1_not_orderTwo⟩
  · exact ⟨.Z, .Z, .Z, mul2Hom, finAbCat.zeroMor .Z .Z, witness2_orderTwo_not_exact⟩
  · exact ⟨.Z, .Z, .Z2, mul2Hom, mod2Hom, witness3_shortExact_not_split⟩
  · exact ⟨.Z, .ZZ, .Z, inlHom, sndHom, fstHom, inrHom, witness4_completedSplitting⟩

end OMA.P_mo_150535

theorem OMA.solution : type_of% @OMA.S_mo_150535.main :=
  OMA.P_mo_150535.main_proof
