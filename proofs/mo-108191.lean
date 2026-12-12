import OMAStatements.S_mo_108191
import Mathlib

-- Problem: When is the derived category of representations of a finite poset equivalent to its opposite?
-- Upstream: formal-conjectures statements/mo-108191.lean:0 (declaration OMA.S_mo_108191.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

namespace OMA.S_mo_108191

theorem pA_ZModHom_ext {A B : ZModObj} (f g : ZModHom A B) (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem pA_RepHom_ext {P : DecPoset} {F G : PosetRep P} (η θ : RepHom F G)
    (h : ∀ w a, (η.app w).toFun a = (θ.app w).toFun a) : η = θ := by
  cases η with
  | mk app1 nat1 =>
    cases θ with
    | mk app2 nat2 =>
      have e : app1 = app2 := funext fun w => pA_ZModHom_ext _ _ (funext (h w))
      cases e; rfl

theorem pA_subsingleton {p : Prop} (d : Decidable p) (hp : ¬ p) :
    Subsingleton (boolZMod (decToBool d)).carrier := by
  cases d with
  | isTrue h => exact absurd h hp
  | isFalse _ => exact ⟨fun a b => rfl⟩

theorem pA_inj {p q : Prop} (d1 : Decidable p) (d2 : Decidable q) (hp : p) (hq : q) :
    Function.Injective (boolZModHom (decToBool d1) (decToBool d2)).toFun := by
  cases d1 with
  | isFalse h => exact absurd hp h
  | isTrue _ =>
    cases d2 with
    | isFalse h => exact absurd hq h
    | isTrue _ => intro a b h; exact h

def pA_mulHom (n : Int) : (b1 b2 : Bool) → ZModHom (boolZMod b1) (boolZMod b2)
  | true, true =>
    { toFun := fun (a : Int) => n * a, map_zero := Int.mul_zero n,
      map_add := fun a b => Int.mul_add n a b, map_neg := fun a => Int.mul_neg n a }
  | false, true =>
    { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  | true, false =>
    { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  | false, false =>
    { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }

def pA_toInt {p : Prop} : (d : Decidable p) → (boolZMod (decToBool d)).carrier → Int
  | isTrue _, a => a
  | isFalse _, _ => 0

def pA_ofInt {p : Prop} : (d : Decidable p) → Int → (boolZMod (decToBool d)).carrier
  | isTrue _, n => n
  | isFalse _, _ => ()

theorem pA_int_fun (F : Int → Int) (h0 : F 0 = 0) (hadd : ∀ x y, F (x + y) = F x + F y)
    (hneg : ∀ x, F (-x) = - F x) (a : Int) : F a = F 1 * a := by
  induction a using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => rw [hadd, ih]; ring
  | pred i ih => rw [sub_eq_add_neg, hadd, ih, hneg]; ring

theorem pA_int_hom (g : ZModHom intZMod intZMod) (a : Int) :
    @Eq Int (g.toFun a) (@HMul.hMul Int Int Int _ (g.toFun (1 : Int)) a) :=
  pA_int_fun g.toFun g.map_zero g.map_add g.map_neg a

theorem pA_key2 {p q : Prop} (d : Decidable p) (e : Decidable q) (hp : p) (hq : q)
    (f : ZModHom (boolZMod (decToBool d)) (boolZMod (decToBool e))) (a) :
    f.toFun a = (pA_mulHom (pA_toInt e (f.toFun (pA_ofInt d 1))) (decToBool d) (decToBool e)).toFun a := by
  cases d with
  | isFalse h => exact absurd hp h
  | isTrue _ =>
    cases e with
    | isFalse h => exact absurd hq h
    | isTrue _ => exact pA_int_hom f a

theorem pA_key1 {p1 q1 p2 q2 : Prop} (d1 : Decidable p1) (e1 : Decidable q1)
    (d2 : Decidable p2) (e2 : Decidable q2) (hp1 : p1) (hq1 : q1) (hp2 : p2) (hq2 : q2)
    (f : ZModHom (boolZMod (decToBool d1)) (boolZMod (decToBool e1)))
    (g : ZModHom (boolZMod (decToBool d2)) (boolZMod (decToBool e2)))
    (hnat : ∀ a, g.toFun ((boolZModHom (decToBool d1) (decToBool d2)).toFun a) =
      (boolZModHom (decToBool e1) (decToBool e2)).toFun (f.toFun a)) (a) :
    f.toFun a = (pA_mulHom (pA_toInt e2 (g.toFun (pA_ofInt d2 1))) (decToBool d1) (decToBool e1)).toFun a := by
  cases d1 with
  | isFalse h => exact absurd hp1 h
  | isTrue _ =>
  cases e1 with
  | isFalse h => exact absurd hq1 h
  | isTrue _ =>
  cases d2 with
  | isFalse h => exact absurd hp2 h
  | isTrue _ =>
  cases e2 with
  | isFalse h => exact absurd hq2 h
  | isTrue _ =>
    have h1 : ∀ b : Int, g.toFun b = f.toFun b := hnat
    have h2 := pA_int_hom g a
    exact Eq.trans (h1 a).symm h2

theorem pA_right {p q : Prop} (d : Decidable p) (e : Decidable q) (hp : p) (hq : q) (n : Int) :
    pA_toInt e ((pA_mulHom n (decToBool d) (decToBool e)).toFun (pA_ofInt d 1)) = n := by
  cases d with
  | isFalse h => exact absurd hp h
  | isTrue _ =>
    cases e with
    | isFalse h => exact absurd hq h
    | isTrue _ => exact Int.mul_one n

theorem pA_nat1 (n : Int) {p1 p2 q1 q2 : Prop} (d1 : Decidable p1) (d2 : Decidable p2)
    (e1 : Decidable q1) (e2 : Decidable q2) (h12 : p2 → p1) (hq : q2 → q1)
    (hqp1 : q1 → p1) (hqp2 : q2 → p2) :
    ∀ a, (pA_mulHom n (decToBool d2) (decToBool e2)).toFun
        ((boolZModHom (decToBool d1) (decToBool d2)).toFun a) =
      (boolZModHom (decToBool e1) (decToBool e2)).toFun
        ((pA_mulHom n (decToBool d1) (decToBool e1)).toFun a) := by
  cases d1 <;> cases d2 <;> cases e1 <;> cases e2 <;> intro a <;>
    first | rfl | exact Int.mul_zero _ | (exfalso; tauto)

theorem pA_nat2 (n : Int) {p1 p2 q1 q2 : Prop} (d1 : Decidable p1) (d2 : Decidable p2)
    (e1 : Decidable q1) (e2 : Decidable q2) (hq : q2 → q1)
    (hqp1 : p1 → q1) (hqp2 : p2 → q2) (hpp : p1 → q2 → p2) :
    ∀ a, (pA_mulHom n (decToBool d2) (decToBool e2)).toFun
        ((boolZModHom (decToBool d1) (decToBool d2)).toFun a) =
      (boolZModHom (decToBool e1) (decToBool e2)).toFun
        ((pA_mulHom n (decToBool d1) (decToBool e1)).toFun a) := by
  cases d1 <;> cases d2 <;> cases e1 <;> cases e2 <;> intro a <;>
    first | rfl | exact Int.mul_zero _ | (exfalso; tauto)

def pA_inv1 (P : DecPoset) (x y : P.carrier) (hyx : P.le y x) (n : Int) :
    RepHom (stdInjective P x) (stdInjective P y) where
  app w := pA_mulHom n (decToBool (P.decLe w x)) (decToBool (P.decLe w y))
  naturality {w1 w2} h a := pA_nat1 n (P.decLe w1 x) (P.decLe w2 x) (P.decLe w1 y) (P.decLe w2 y)
    (fun h2 => P.le_trans h h2) (fun h2 => P.le_trans h h2)
    (fun h1 => P.le_trans h1 hyx) (fun h2 => P.le_trans h2 hyx) a

def pA_inv2 (P : DecPoset) (x : P.carrier) (n : Int) :
    RepHom (skyscraper P x) (stdInjective P x) where
  app w := pA_mulHom n (decToBool (P.decEq w x)) (decToBool (P.decLe w x))
  naturality {w1 w2} h a := pA_nat2 n (P.decEq w1 x) (P.decEq w2 x) (P.decLe w1 x) (P.decLe w2 x)
    (fun h2 => P.le_trans h h2) (fun h1 => h1 ▸ P.le_refl _) (fun h2 => h2 ▸ P.le_refl _)
    (fun h1 h2 => P.le_antisymm h2 (h1 ▸ h)) a

theorem partA1 : ∀ (P : DecPoset) (x y : P.carrier),
        (P.le y x → Nonempty (RepHom (stdInjective P x) (stdInjective P y) ≃ Int)) ∧
        (¬ P.le y x → ∀ (η : RepHom (stdInjective P x) (stdInjective P y)) (w : P.carrier) (a),
          (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  intro P x y
  refine ⟨fun hyx => ⟨?_⟩, fun hyx η w a => ?_⟩
  · exact
    { toFun := fun η => pA_toInt (P.decLe y y) ((η.app y).toFun (pA_ofInt (P.decLe y x) 1))
      invFun := pA_inv1 P x y hyx
      left_inv := fun η => by
        apply pA_RepHom_ext
        intro w a
        symm
        by_cases hwy : P.le w y
        · exact pA_key1 (P.decLe w x) (P.decLe w y) (P.decLe y x) (P.decLe y y)
            (P.le_trans hwy hyx) hwy hyx (P.le_refl y) (η.app w) (η.app y) (η.naturality hwy) a
        · have: Subsingleton ((stdInjective P y).obj w).carrier := pA_subsingleton (P.decLe w y) hwy
          exact Subsingleton.elim _ _
      right_inv := fun n => pA_right (P.decLe y x) (P.decLe y y) hyx (P.le_refl y) n }
  · by_cases hwy : P.le w y
    · by_cases hwx : P.le w x
      · have inj : Function.Injective ((stdInjective P y).map hwy).toFun :=
          pA_inj (P.decLe w y) (P.decLe y y) hwy (P.le_refl y)
        apply inj
        rw [← η.naturality hwy a, ((stdInjective P y).map hwy).map_zero]
        have: Subsingleton ((stdInjective P x).obj y).carrier := pA_subsingleton (P.decLe y x) hyx
        rw [Subsingleton.elim (((stdInjective P x).map hwy).toFun a) ((stdInjective P x).obj y).zero]
        exact (η.app y).map_zero
      · have: Subsingleton ((stdInjective P x).obj w).carrier := pA_subsingleton (P.decLe w x) hwx
        rw [Subsingleton.elim a ((stdInjective P x).obj w).zero]
        exact (η.app w).map_zero
    · have: Subsingleton ((stdInjective P y).obj w).carrier := pA_subsingleton (P.decLe w y) hwy
      exact Subsingleton.elim _ _

theorem partA2 : ∀ (P : DecPoset) (x y : P.carrier),
        (x = y → Nonempty (RepHom (skyscraper P x) (stdInjective P y) ≃ Int)) ∧
        (x ≠ y → ∀ (η : RepHom (skyscraper P x) (stdInjective P y)) (w : P.carrier) (a),
          (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  intro P x y
  refine ⟨fun hxy => ⟨?_⟩, fun hxy η w a => ?_⟩
  · subst hxy
    exact
    { toFun := fun η => pA_toInt (P.decLe x x) ((η.app x).toFun (pA_ofInt (P.decEq x x) 1))
      invFun := pA_inv2 P x
      left_inv := fun η => by
        apply pA_RepHom_ext
        intro w a
        symm
        by_cases hwx : w = x
        · subst hwx
          exact pA_key2 (P.decEq w w) (P.decLe w w) rfl (P.le_refl w) (η.app w) a
        · have: Subsingleton ((skyscraper P x).obj w).carrier := pA_subsingleton (P.decEq w x) hwx
          rw [Subsingleton.elim a ((skyscraper P x).obj w).zero, (η.app w).map_zero]
          exact (((pA_inv2 P x _).app w).map_zero).symm
      right_inv := fun n => pA_right (P.decEq x x) (P.decLe x x) rfl (P.le_refl x) n }
  · by_cases hwy : P.le w y
    · by_cases hwx : w = x
      · subst hwx
        have inj : Function.Injective ((stdInjective P y).map hwy).toFun :=
          pA_inj (P.decLe w y) (P.decLe y y) hwy (P.le_refl y)
        apply inj
        rw [← η.naturality hwy a, ((stdInjective P y).map hwy).map_zero]
        have: Subsingleton ((skyscraper P w).obj y).carrier :=
          pA_subsingleton (P.decEq y w) (fun h => hxy h.symm)
        rw [Subsingleton.elim (((skyscraper P w).map hwy).toFun a) ((skyscraper P w).obj y).zero]
        exact (η.app y).map_zero
      · have: Subsingleton ((skyscraper P x).obj w).carrier := pA_subsingleton (P.decEq w x) hwx
        rw [Subsingleton.elim a ((skyscraper P x).obj w).zero]
        exact (η.app w).map_zero
    · have: Subsingleton ((stdInjective P y).obj w).carrier := pA_subsingleton (P.decLe w y) hwy
      exact Subsingleton.elim _ _
theorem partB_sumFin_eq (n : Nat) (g : Fin n → Int) : sumFin n g = ∑ i : Fin n, g i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

theorem partB_altSign_eq (k : Nat) : altSign k = (-1 : Int) ^ k := by
  unfold altSign
  split_ifs with h
  · exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

theorem partB_chain_ext {P : DecPoset} {x y : P.carrier} {p : Nat} (a b : StrictChain P x y p)
    (h : a.vert = b.vert) : a = b := by
  cases a; cases b; cases h; rfl

theorem partB_drop_drop {P : DecPoset} {x y : P.carrier} {p : Nat} (c : StrictChain P x y (p + 2))
    (i : Fin (p + 1)) (j : Fin p) (i' : Fin (p + 1)) (j' : Fin p)
    (hji : j.val < i.val) (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    dropInterior (dropInterior c i) j = dropInterior (dropInterior c i') j' := by
  apply partB_chain_ext
  funext k
  simp only [dropInterior]
  split_ifs <;> first | (exfalso; omega) | congr 1

theorem partB : ∀ (P : DecPoset) (x y : P.carrier) (p : Nat) (f : IntervalCochain P x y p)
        (c : StrictChain P x y (p + 2)),
        intervalDiff (p + 1) (intervalDiff p f) c = 0 := by
  intro P x y p f c
  simp only [intervalDiff, partB_sumFin_eq, Finset.mul_sum, partB_altSign_eq]
  rw [← Fintype.sum_prod_type']
  let σ : Fin (p + 1) × Fin p → Fin (p + 1) × Fin p := fun a =>
    if h : a.2.val < a.1.val then (⟨a.2.val, by omega⟩, ⟨a.1.val - 1, by omega⟩)
    else (⟨a.2.val + 1, by omega⟩, ⟨a.1.val, by omega⟩)
  refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ _
    simp only [σ]
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      rw [partB_drop_drop c i j ⟨j.val, by omega⟩ ⟨i.val - 1, by omega⟩ h rfl
        (by dsimp only; omega)]
      simp only [hk, Nat.add_sub_cancel, pow_succ]
      ring
    · rw [partB_drop_drop c ⟨j.val + 1, by omega⟩ ⟨i.val, by omega⟩ i j (by simp only []; omega)
        rfl rfl]
      simp only [pow_succ]
      ring
  · rintro ⟨i, j⟩ _ _
    simp only [σ]
    split_ifs with h
    · intro heq
      have := congrArg (fun a => a.1.val) heq
      simp only [] at this
      omega
    · intro heq
      have := congrArg (fun a => a.1.val) heq
      simp only [] at this
      omega
  · rintro ⟨i, j⟩ _
    simp only [σ]
    split_ifs with h h2 h2 <;> (try simp only [] at h2) <;>
      first | (exfalso; omega) | (ext <;> first | omega | (simp only []; omega) | simp only [])

theorem chain_ext {P : DecPoset} {x y : P.carrier} {p : Nat} (c d : StrictChain P x y p)
    (h : c.vert = d.vert) : c = d := by
  cases c; cases d; cases h; rfl

theorem chain0_eq {P : DecPoset} {x y : P.carrier} (c : StrictChain P x y 0) : x = y := by
  have h1 := c.start_eq
  have h2 := c.end_eq
  exact h2.symm.trans h1

instance chain0_sub {P : DecPoset} {x y : P.carrier} : Subsingleton (StrictChain P x y 0) :=
  ⟨fun c d => chain_ext c d (by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    rw [c.start_eq, d.start_eq])⟩

instance chain1_sub {P : DecPoset} {x y : P.carrier} : Subsingleton (StrictChain P x y 1) :=
  ⟨fun c d => chain_ext c d (by
    funext i
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · exact c.start_eq.trans d.start_eq.symm
    · have : i = 0 := by omega
      subst this
      exact c.end_eq.trans d.end_eq.symm)⟩

theorem chain_lt_irrefl {P : DecPoset} {x : P.carrier} (h : P.lt x x) : False := h.2 rfl

theorem chain_le_of {P : DecPoset} {x y : P.carrier} {p : Nat} (c : StrictChain P x y p) :
    ∀ i : Nat, (hi : i < p + 1) → P.le (c.vert ⟨i, hi⟩) y := by
  intro i
  induction i with
  | zero => intro hi; rw [c.start_eq]; exact P.le_refl y
  | succ i ih =>
    intro hi
    have h := c.strict_desc ⟨i, by omega⟩
    exact P.le_trans h.1 (ih (by omega))

theorem chain1_of_nonempty {P : DecPoset} {x : P.carrier} (c : StrictChain P x x 1) : False := by
  have h := c.strict_desc ⟨0, by omega⟩
  have h0 := c.start_eq
  have h1 := c.end_eq
  simp only at h
  rw [h0] at h
  rw [show (⟨0 + 1, _⟩ : Fin 2) = ⟨1, Nat.lt_succ_self 1⟩ from rfl, h1] at h
  exact h.2 rfl

theorem cob_of_isEmpty {P : DecPoset} {x y : P.carrier} {p : Nat}
    (h : IsEmpty (StrictChain P x y p)) (f : IntervalCochain P x y p) :
    IsIntervalCoboundary P x y p f := by
  cases p with
  | zero => intro c; exact (h.false c).elim
  | succ p => exact ⟨fun _ => 0, fun c => (h.false c).elim⟩

theorem diff0_eq {P : DecPoset} {x y : P.carrier} (g : IntervalCochain P x y 0)
    (c : StrictChain P x y 1) : intervalDiff 0 g c = 0 := rfl

theorem diff1_eq {P : DecPoset} {x y : P.carrier} (g : IntervalCochain P x y 1)
    (c : StrictChain P x y 2) : intervalDiff 1 g c = g (dropInterior c ⟨0, by omega⟩) := by
  simp [intervalDiff, sumFin, altSign]

/-- `H^0(x,x) ≃ ℤ` for any poset. -/
noncomputable def chainZero (P : DecPoset) (x : P.carrier) : StrictChain P x x 0 where
  vert := fun _ => x
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => i.elim0

noncomputable def H0equiv (P : DecPoset) (x : P.carrier) :
    IntervalCohomology P x x 0 ≃ Int where
  toFun := Quot.lift (fun f => f.val (chainZero P x)) (by
    intro f1 f2 h
    have := h (chainZero P x)
    simp only at this
    omega)
  invFun := fun n => Quot.mk _ ⟨fun _ => n, fun c => (chain1_of_nonempty c).elim⟩
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      intro c
      have : c = chainZero P x := Subsingleton.elim _ _
      subst this
      show f.val (chainZero P x) - f.val (chainZero P x) = 0
      omega
  right_inv := by intro n; rfl

/-- `H^1(x,y) ≃ ℤ` when `x < y` is a cover (no 2-chains). -/
noncomputable def chainOne (P : DecPoset) (x y : P.carrier) (h : P.lt x y) :
    StrictChain P x y 1 where
  vert := fun i => if i.val = 0 then y else x
  start_eq := by simp
  end_eq := by simp
  strict_desc := fun i => by
    have : i.val = 0 := by omega
    simp [this]
    exact h

noncomputable def H1equiv (P : DecPoset) (x y : P.carrier) (h : P.lt x y)
    (h2 : IsEmpty (StrictChain P x y 2)) :
    IntervalCohomology P x y 1 ≃ Int where
  toFun := Quot.lift (fun f => f.val (chainOne P x y h)) (by
    intro f1 f2 hr
    obtain ⟨g, hg⟩ := hr
    have := hg (chainOne P x y h)
    change (0:Int) = f1.val (chainOne P x y h) - f2.val (chainOne P x y h) at this
    omega)
  invFun := fun n => Quot.mk _ ⟨fun _ => n, fun c => (h2.false c).elim⟩
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨fun _ => 0, ?_⟩
      intro c
      have : c = chainOne P x y h := Subsingleton.elim (α := StrictChain P x y 1) _ _
      subst this
      show (0:Int) = f.val (chainOne P x y h) - f.val (chainOne P x y h)
      omega
  right_inv := by intro n; rfl

/-- Degree-1 cocycles are coboundaries when `x ≠ y` and a 2-chain exists. -/
theorem cob1_of_chain2 {P : DecPoset} {x y : P.carrier} (c2 : StrictChain P x y 2)
    (f : IntervalCocycle P x y 1) : IsIntervalCoboundary P x y 1 f.val := by
  refine ⟨fun _ => 0, ?_⟩
  intro c
  show (0:Int) = f.val c
  have hc : c = dropInterior c2 ⟨0, by omega⟩ := Subsingleton.elim (α := StrictChain P x y 1) _ _
  have := f.property c2
  rw [diff1_eq] at this
  rw [hc, this]

/-! ### Diamond -/

theorem diamond_rank_lt {a b : DiamondElem} (h : diamondPoset.lt a b) :
    diamondRank a < diamondRank b := by
  obtain ⟨h1, h2⟩ := h
  cases a <;> cases b <;> simp_all [diamondPoset, diamondLe, diamondRank]

theorem diamond_len {x y : DiamondElem} {p : Nat} (c : StrictChain diamondPoset x y p) :
    p + diamondRank x ≤ diamondRank y := by
  have key : ∀ i : Nat, (hi : i < p + 1) → diamondRank (c.vert ⟨i, hi⟩) + i ≤ diamondRank y := by
    intro i
    induction i with
    | zero => intro hi; rw [c.start_eq]; simp
    | succ i ih =>
      intro hi
      have h := diamond_rank_lt (c.strict_desc ⟨i, by omega⟩)
      have := ih (by omega)
      simp only at h
      omega
  have := key p (Nat.lt_succ_self p)
  rw [c.end_eq] at this
  omega

theorem diamond_empty {x y : DiamondElem} {p : Nat} (hp : diamondRank y < p + diamondRank x) :
    IsEmpty (StrictChain diamondPoset x y p) :=
  ⟨fun c => by have := diamond_len c; omega⟩

def diamondChain2 (m : DiamondElem) (h1 : diamondPoset.lt .bot m) (h2 : diamondPoset.lt m .top) :
    StrictChain diamondPoset .bot .top 2 where
  vert := fun i => if i.val = 0 then .top else if i.val = 1 then m else .bot
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · exact h2
    · have : i = 0 := by omega
      subst this
      exact h1

theorem diamond_mid (c : StrictChain diamondPoset .bot .top 2) :
    c.vert ⟨1, by omega⟩ = .left ∨ c.vert ⟨1, by omega⟩ = .right := by
  have h0 : diamondPoset.lt (c.vert ⟨1, by omega⟩) (c.vert ⟨0, by omega⟩) := c.strict_desc ⟨0, by omega⟩
  have h1 : diamondPoset.lt (c.vert ⟨2, by omega⟩) (c.vert ⟨1, by omega⟩) := c.strict_desc ⟨1, by omega⟩
  have e0 : c.vert ⟨0, by omega⟩ = .top := c.start_eq
  have e2 : c.vert ⟨2, by omega⟩ = .bot := c.end_eq
  rw [e0] at h0
  rw [e2] at h1
  rcases hv : c.vert ⟨1, by omega⟩ with _ | _ | _ | _
  · rw [hv] at h1; exact (h1.2 rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rw [hv] at h0; exact (h0.2 rfl).elim

theorem diamond_chain2_eq (c : StrictChain diamondPoset .bot .top 2) (m : DiamondElem)
    (h1 : diamondPoset.lt .bot m) (h2 : diamondPoset.lt m .top) (hm : c.vert ⟨1, by omega⟩ = m) :
    c = diamondChain2 m h1 h2 := by
  apply chain_ext
  funext i
  rcases i with ⟨i, hi⟩
  rcases i with _ | i
  · exact c.start_eq
  · rcases i with _ | i
    · exact hm
    · have : i = 0 := by omega
      subst this
      exact c.end_eq

theorem dl1 : diamondPoset.lt .bot .left := ⟨trivial, fun h => by cases h⟩
theorem dl2 : diamondPoset.lt .left .top := ⟨trivial, fun h => by cases h⟩
theorem dr1 : diamondPoset.lt .bot .right := ⟨trivial, fun h => by cases h⟩
theorem dr2 : diamondPoset.lt .right .top := ⟨trivial, fun h => by cases h⟩

def isLeft : DiamondElem → Bool
  | .left => true
  | _ => false

noncomputable def H2equiv :
    IntervalCohomology diamondPoset .bot .top 2 ≃ Int where
  toFun := Quot.lift (fun f => f.val (diamondChain2 .left dl1 dl2) - f.val (diamondChain2 .right dr1 dr2)) (by
    intro f1 f2 hr
    obtain ⟨g, hg⟩ := hr
    have a : g (dropInterior (diamondChain2 .left dl1 dl2) (⟨0, Nat.zero_lt_one⟩ : Fin 1)) =
        f1.val (diamondChain2 .left dl1 dl2) - f2.val (diamondChain2 .left dl1 dl2) :=
      (diff1_eq g _).symm.trans (hg _)
    have b : g (dropInterior (diamondChain2 .right dr1 dr2) (⟨0, Nat.zero_lt_one⟩ : Fin 1)) =
        f1.val (diamondChain2 .right dr1 dr2) - f2.val (diamondChain2 .right dr1 dr2) :=
      (diff1_eq g _).symm.trans (hg _)
    have e : dropInterior (diamondChain2 .left dl1 dl2) (⟨0, Nat.zero_lt_one⟩ : Fin 1) =
        dropInterior (diamondChain2 .right dr1 dr2) (⟨0, Nat.zero_lt_one⟩ : Fin 1) :=
      @Subsingleton.elim _ (chain1_sub (P := diamondPoset)) _ _
    rw [e] at a
    show f1.val _ - f1.val _ = f2.val _ - f2.val _
    omega)
  invFun := fun n => Quot.mk _ ⟨fun c => if isLeft (c.vert ⟨1, by omega⟩) then n else 0,
    fun c => ((diamond_empty (p := 3) (by simp [diamondRank])).false c).elim⟩
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨fun _ => - f.val (diamondChain2 .right dr1 dr2), ?_⟩
      intro c
      refine (diff1_eq _ _).trans ?_
      rcases diamond_mid c with h | h
      · have := diamond_chain2_eq c .left dl1 dl2 h
        subst this
        show - f.val (diamondChain2 .right dr1 dr2) =
          (f.val (diamondChain2 .left dl1 dl2) - f.val (diamondChain2 .right dr1 dr2)) -
            f.val (diamondChain2 .left dl1 dl2)
        omega
      · have := diamond_chain2_eq c .right dr1 dr2 h
        subst this
        show - f.val (diamondChain2 .right dr1 dr2) = 0 - f.val (diamondChain2 .right dr1 dr2)
        omega
  right_inv := by
    intro n
    show n - 0 = n
    omega


theorem diamond_cover_empty {x y : DiamondElem} (h : diamondRank y = diamondRank x + 1) :
    IsEmpty (StrictChain diamondPoset x y 2) := diamond_empty (by omega)

theorem partC4 : ∀ (x y : DiamondElem), diamondPoset.le x y →
        Nonempty (IntervalCohomology diamondPoset x y (diamondRank y - diamondRank x) ≃ Int) ∧
        ∀ (p : Nat), p ≠ diamondRank y - diamondRank x →
          ∀ (f : IntervalCocycle diamondPoset x y p),
            IsIntervalCoboundary diamondPoset x y p f.val := by
  intro x y hxy
  constructor
  · cases x <;> cases y <;> simp [diamondPoset, diamondLe] at hxy <;> simp only [diamondRank]
    · exact ⟨H0equiv diamondPoset .bot⟩
    · exact ⟨H1equiv diamondPoset .bot .left dl1 (diamond_cover_empty rfl)⟩
    · exact ⟨H1equiv diamondPoset .bot .right dr1 (diamond_cover_empty rfl)⟩
    · exact ⟨H2equiv⟩
    · exact ⟨H0equiv diamondPoset .left⟩
    · exact ⟨H1equiv diamondPoset .left .top dl2 (diamond_cover_empty rfl)⟩
    · exact ⟨H0equiv diamondPoset .right⟩
    · exact ⟨H1equiv diamondPoset .right .top dr2 (diamond_cover_empty rfl)⟩
    · exact ⟨H0equiv diamondPoset .top⟩
  · intro p hp f
    have hle : diamondRank x ≤ diamondRank y := by
      cases x <;> cases y <;> simp [diamondPoset, diamondLe] at hxy <;> simp [diamondRank]
    rcases Nat.lt_or_ge (diamondRank y - diamondRank x) p with h | h
    · exact cob_of_isEmpty (diamond_empty (by omega)) _
    · have hlt : p < diamondRank y - diamondRank x := by omega
      rcases p with _ | p
      · refine cob_of_isEmpty ⟨fun c => ?_⟩ _
        have := chain0_eq c
        subst this
        omega
      · rcases p with _ | p
        · -- p = 1 < rank difference, so x = bot, y = top
          cases x <;> cases y <;> simp [diamondPoset, diamondLe] at hxy <;>
            simp [diamondRank] at hlt
          exact cob1_of_chain2 (diamondChain2 .left dl1 dl2) f
        · exfalso
          cases x <;> cases y <;> simp [diamondRank] at hlt

/-! ### Chain of three -/

theorem chain3_len {x y : Fin 3} {p : Nat} (c : StrictChain chain3Poset x y p) :
    p + x.val ≤ y.val := by
  have key : ∀ i : Nat, (hi : i < p + 1) → (c.vert ⟨i, hi⟩).val + i ≤ y.val := by
    intro i
    induction i with
    | zero => intro hi; rw [c.start_eq]; simp
    | succ i ih =>
      intro hi
      have h := c.strict_desc ⟨i, by omega⟩
      have := ih (by omega)
      obtain ⟨h1, h2⟩ := h
      simp only [chain3Poset] at h1 h2
      have h3 : (c.vert ⟨i + 1, by omega⟩).val ≠ (c.vert ⟨i, by omega⟩).val :=
        fun e => h2 (Fin.ext e)
      omega
  have := key p (Nat.lt_succ_self p)
  rw [c.end_eq] at this
  omega

def chain3c2 : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2 where
  vert := fun i => ⟨2 - i.val, by omega⟩
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    refine ⟨?_, ?_⟩
    · show 2 - (i.val + 1) ≤ 2 - i.val
      omega
    · intro e
      have := congrArg Fin.val e
      simp at this
      omega

instance chain3_c2_sub : Subsingleton (StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2) :=
  ⟨fun c d => chain_ext c d (by
    have mid : ∀ e : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2,
        e.vert ⟨1, by omega⟩ = ⟨1, by decide⟩ := by
      intro e
      have h0 : chain3Poset.lt (e.vert ⟨1, by omega⟩) (e.vert ⟨0, by omega⟩) :=
        e.strict_desc ⟨0, by omega⟩
      have h1 : chain3Poset.lt (e.vert ⟨2, by omega⟩) (e.vert ⟨1, by omega⟩) :=
        e.strict_desc ⟨1, by omega⟩
      have e0 : (e.vert ⟨0, by omega⟩).val = 2 := congrArg Fin.val e.start_eq
      have e2 : (e.vert ⟨2, by omega⟩).val = 0 := congrArg Fin.val e.end_eq
      obtain ⟨a1, a2⟩ := h0
      obtain ⟨b1, b2⟩ := h1
      have a1' : (e.vert ⟨1, by omega⟩).val ≤ (e.vert ⟨0, by omega⟩).val := a1
      have b1' : (e.vert ⟨2, by omega⟩).val ≤ (e.vert ⟨1, by omega⟩).val := b1
      have u : (e.vert ⟨1, by omega⟩).val ≠ (e.vert ⟨0, by omega⟩).val := fun q => a2 (Fin.ext q)
      have v : (e.vert ⟨2, by omega⟩).val ≠ (e.vert ⟨1, by omega⟩).val := fun q => b2 (Fin.ext q)
      apply Fin.ext
      show (e.vert ⟨1, by omega⟩).val = 1
      omega
    funext i
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · exact c.start_eq.trans d.start_eq.symm
    · rcases i with _ | i
      · exact (mid c).trans (mid d).symm
      · have : i = 0 := by omega
        subst this
        exact c.end_eq.trans d.end_eq.symm)⟩

theorem partC5c : ∀ (p : Nat) (f : IntervalCocycle chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p),
        IsIntervalCoboundary chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p f.val := by
  intro p f
  rcases p with _ | p
  · refine cob_of_isEmpty ⟨fun c => ?_⟩ _
    have := congrArg Fin.val (chain0_eq c)
    simp at this
  · rcases p with _ | p
    · exact cob1_of_chain2 chain3c2 f
    · rcases p with _ | p
      · refine ⟨fun _ => f.val chain3c2, ?_⟩
        intro c
        refine (diff1_eq _ _).trans ?_
        have : c = chain3c2 := @Subsingleton.elim _ chain3_c2_sub _ _
        rw [this]
      · refine cob_of_isEmpty ⟨fun c => ?_⟩ _
        have := chain3_len c
        simp at this

def chain3iso : PosetIso chain3Poset chain3Poset.op where
  toEquiv := {
    toFun := fun i => ⟨2 - i.val, by omega⟩
    invFun := fun i => ⟨2 - i.val, by omega⟩
    left_inv := fun i => by apply Fin.ext; simp; omega
    right_inv := fun i => by apply Fin.ext; simp; omega }
  map_le_iff := fun a b => by
    show 2 - b.val ≤ 2 - a.val ↔ a.val ≤ b.val
    have := a.isLt
    have := b.isLt
    omega


end OMA.S_mo_108191

theorem OMA.solution : type_of% @OMA.S_mo_108191.main := by
  refine ⟨OMA.S_mo_108191.partA1, OMA.S_mo_108191.partA2, OMA.S_mo_108191.partB,
    OMA.S_mo_108191.partC4, ⟨OMA.S_mo_108191.chain3iso⟩, ?_, OMA.S_mo_108191.partC5c⟩
  exact (OMA.S_mo_108191.partA1 OMA.S_mo_108191.chain3Poset.op ⟨0, by decide⟩ ⟨2, by decide⟩).1
    (show (0 : Nat) ≤ 2 by omega)
