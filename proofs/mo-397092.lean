import OMAStatements.S_mo_397092
import Mathlib

-- Problem: mo-397092
-- Upstream: https://mathoverflow.net/questions/397092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_397092
open OMA.S_mo_397092
variable {L : Signature} {A B : Alg L} {n k : ℕ}

lemma transport (f : AlgHom A B) (v : Fin n → A.carrier) (t : Term L n) :
    f.toFun (evalTerm A v t) = evalTerm B (fun i => f.toFun (v i)) t := by
  induction t with
  | var => rfl
  | app op args ih =>
    rw [evalTerm, f.map_op, evalTerm]
    exact congrArg (B.eval op) (funext ih)

def proj {I : Type} (F : I → Alg L) (i : I) : AlgHom (AlgProd I F) (F i) :=
  ⟨fun x => x i, fun _ _ => rfl⟩

lemma closure (L : Signature) (E : Type) (eqs : E → Equation L) :
    IsHSPClosed (Variety L E eqs) := by
  constructor
  · rintro A B h ⟨f, hf⟩ e v
    choose w hw using fun i => hf (v i)
    rw [← funext hw, ← transport, ← transport, h e w]
  constructor
  · rintro A B h ⟨f, hf⟩ e v
    apply hf
    rw [transport, transport, h e]
  · intro I F h e v
    funext i
    exact (transport (proj F i) v _).trans ((h i e _).trans (transport (proj F i) v _).symm)

variable {S : ImplicitOpSpec L k}

lemma specMap (f : AlgHom A B) {v : Fin k → A.carrier} {y : A.carrier}
    (h : SatisfiesSpec S A v y) :
    SatisfiesSpec S B (fun i => f.toFun (v i)) (f.toFun y) := by
  have he : extendEnv (fun i => f.toFun (v i)) (f.toFun y) =
      fun i => f.toFun (extendEnv v y i) := by
    funext i
    unfold extendEnv
    split <;> rfl
  intro i
  rw [he, ← transport, ← transport, h i]

lemma near {V : Alg L → Prop} (hv : IsHSPClosed V) (S : ImplicitOpSpec L k) :
    ClosedH (NearSubvariety V S) ∧ ClosedP (NearSubvariety V S) := by
  constructor
  · rintro A B h ⟨f,hf⟩
    refine ⟨hv.1 A B h.1 ⟨f,hf⟩, fun v => ?_⟩
    choose w hw using fun i => hf (v i)
    obtain ⟨y,hy⟩ := h.2 w
    rw [← funext hw]
    exact ⟨_, specMap f hy⟩
  · intro I F h
    refine ⟨hv.2.2 I F (fun i => (h i).1), fun v => ?_⟩
    choose y hy using fun i => (h i).2 (fun j => v j i)
    refine ⟨y, fun j => ?_⟩
    funext i
    have he : (fun a => (proj F i).toFun (extendEnv v y a)) =
        extendEnv (fun j => v j i) (y i) := by
      funext a
      unfold extendEnv
      split
      · rename_i ha
        erw [dif_pos ha]
        rfl
      · rename_i ha
        erw [dif_neg ha]
        rfl
    apply (transport (proj F i) (extendEnv v y) (S.lhs j)).trans
    apply Eq.trans _ (transport (proj F i) (extendEnv v y) (S.rhs j)).symm
    rw [he]
    exact hy i j

lemma unique {V : Alg L → Prop} (u : IsFunctionalOn V S)
    (X Y : Alg (ExpandSig L k)) (hx : ExpandedVariety V S X)
    (hy : ExpandedVariety V S Y) (e : reduct X = reduct Y) : X = Y := by
  cases X with | mk a f =>
    cases Y with | mk b g =>
      unfold reduct at e
      injection e with ab ops
      change a = b at ab
      subst b
      have ho : (fun op v => f (some op) v) = (fun op v => g (some op) v) :=
        eq_of_heq ops
      have hg := hy.2
      change ∀ v : Fin k → a, ∀ i : S.Idx,
        evalTerm (Alg.mk (L := L) a (fun op v => g (some op) v))
          (extendEnv v (g none v)) (S.lhs i) =
        evalTerm (Alg.mk (L := L) a (fun op v => g (some op) v))
          (extendEnv v (g none v)) (S.rhs i) at hg
      erw [← ho] at hg
      congr 1
      funext op
      cases op with
      | some o => exact congrFun ho o
      | none =>
        funext v
        exact u _ hx.1 v _ _ (hx.2 v) (hg v)

def binary (A : Alg L) (o : L.Op) (x y : A.carrier) :=
  A.eval o (fun i => if i.val = 0 then x else y)

def constant (A : Alg L) (o : L.Op) (h : L.arity o = 0) :=
  A.eval o (fun i => Fin.elim0 (h ▸ i))

lemma groupUnique : IsFunctionalOn monoidVariety groupSpec := by
  intro A h v y z hy hz
  let x := v 0
  let mul := binary A .mul
  let one := constant A .one rfl
  have fixone (w : Fin (monoidSig.arity .one) → A.carrier) : A.eval .one w = one := by
    apply congrArg (A.eval .one)
    funext j
    exact Fin.elim0 j
  have e0 (a b c : A.carrier) := h ⟨0, by decide⟩ ![a, b, c]
  simp only [monoidEqs, binTerm, evalTerm, apply_ite] at e0
  have e1 (a : A.carrier) := h ⟨1, by decide⟩ ![a]
  simp only [monoidEqs, binTerm, nullTerm, fixone, evalTerm, apply_ite] at e1
  have e2 (a : A.carrier) := h ⟨2, by decide⟩ ![a]
  simp only [monoidEqs, binTerm, nullTerm, fixone, evalTerm, apply_ite] at e2
  have y1 := hy ⟨1, by decide⟩
  simp only [groupSpec, binTerm, nullTerm, fixone, evalTerm, apply_ite] at y1
  have z0 := hz ⟨0, by decide⟩
  simp only [groupSpec, binTerm, nullTerm, fixone, evalTerm, apply_ite] at z0
  exact (e2 y).symm.trans ((congrArg (mul y) z0.symm).trans
    ((e0 y x z).symm.trans ((congrArg (fun t => mul t z) y1).trans (e1 z))))

lemma vnrUnique : IsFunctionalOn commRingVariety vnrSpec := by
  intro A h v y z hy hz
  let x := v 0
  let mul := binary A .mul
  have e4 (a b c : A.carrier) := h ⟨4, by decide⟩ ![a, b, c]
  simp only [commRingEqs, binTerm, evalTerm, apply_ite] at e4
  have e5 (a b : A.carrier) := h ⟨5, by decide⟩ ![a, b]
  simp only [commRingEqs, binTerm, evalTerm, apply_ite] at e5
  have y0 := hy ⟨0, by decide⟩
  simp only [vnrSpec, binTerm, evalTerm, apply_ite] at y0
  have y1 := hy ⟨1, by decide⟩
  simp only [vnrSpec, binTerm, evalTerm, apply_ite] at y1
  have z0 := hz ⟨0, by decide⟩
  simp only [vnrSpec, binTerm, evalTerm, apply_ite] at z0
  have z1 := hz ⟨1, by decide⟩
  simp only [vnrSpec, binTerm, evalTerm, apply_ite] at z1
  have assoc (a b c : A.carrier) : mul (mul a b) c = mul a (mul b c) := e4 a b c
  have comm (a b : A.carrier) : mul a b = mul b a := e5 a b
  have : Std.Associative mul := ⟨assoc⟩
  have : Std.Commutative mul := ⟨comm⟩
  have step (a b : A.carrier) (ha : mul (mul a a) x = a)
      (hb : mul (mul x x) b = x) : a = mul (mul a x) b := by
    calc
      a = mul (mul a a) x := ha.symm
      _ = mul (mul a a) (mul (mul x x) b) := congrArg (mul (mul a a)) hb.symm
      _ = mul (mul (mul (mul a a) x) x) b := by ac_rfl
      _ = mul (mul a x) b := by rw [ha]
  exact (step y z y1 z0).trans ((show mul (mul y x) z = mul (mul z x) y by
    ac_rfl).trans (step z y z1 y0).symm)

lemma boolUnique : IsFunctionalOn bdlVariety boolSpec := by
  intro A h v y z hy hz
  let x := v 0
  let meet := binary A .meet
  let join := binary A .join
  let bot := constant A .bot rfl
  have fixbot (w : Fin (bdlSig.arity .bot) → A.carrier) : A.eval .bot w = bot := by
    apply congrArg (A.eval .bot)
    funext j
    exact Fin.elim0 j
  let top := constant A .top rfl
  have fixtop (w : Fin (bdlSig.arity .top) → A.carrier) : A.eval .top w = top := by
    apply congrArg (A.eval .top)
    funext j
    exact Fin.elim0 j
  have e1 (a b : A.carrier) := h ⟨1, by decide⟩ ![a, b]
  simp only [bdlEqs, binTerm, evalTerm, apply_ite] at e1
  have e4 (a b : A.carrier) := h ⟨4, by decide⟩ ![a, b]
  simp only [bdlEqs, binTerm, evalTerm, apply_ite] at e4
  have e8 (a b c : A.carrier) := h ⟨8, by decide⟩ ![a, b, c]
  simp only [bdlEqs, binTerm, evalTerm, apply_ite] at e8
  have e9 (a : A.carrier) := h ⟨9, by decide⟩ ![a]
  simp only [bdlEqs, binTerm, nullTerm, fixtop, evalTerm, apply_ite] at e9
  have e10 (a : A.carrier) := h ⟨10, by decide⟩ ![a]
  simp only [bdlEqs, binTerm, nullTerm, fixbot, evalTerm, apply_ite] at e10
  have y0 := hy ⟨0, by decide⟩
  simp only [boolSpec, binTerm, nullTerm, fixbot, evalTerm, apply_ite] at y0
  have y1 := hy ⟨1, by decide⟩
  simp only [boolSpec, binTerm, nullTerm, fixtop, evalTerm, apply_ite] at y1
  have z0 := hz ⟨0, by decide⟩
  simp only [boolSpec, binTerm, nullTerm, fixbot, evalTerm, apply_ite] at z0
  have z1 := hz ⟨1, by decide⟩
  simp only [boolSpec, binTerm, nullTerm, fixtop, evalTerm, apply_ite] at z1
  have step (a b : A.carrier) (ha : meet x a = bot) (hb : join x b = top) :
      a = meet a b := by
    calc
      a = meet a top := (e9 a).symm
      _ = meet a (join x b) := congrArg (meet a) hb.symm
      _ = join (meet a x) (meet a b) := e8 a x b
      _ = join (meet a b) (meet a x) := e4 _ _
      _ = join (meet a b) bot := congrArg (join (meet a b)) ((e1 a x).trans ha)
      _ = meet a b := e10 _
  exact (step y z y0 z1).trans ((e1 y z).trans (step z y z0 y1).symm)

abbrev addAlg (R : Type) [Add R] [Zero R] : Alg monoidSig where
  carrier := R
  eval
    | .mul, v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .one, _ => 0

lemma groupFail : ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  intro h
  have good : NearSubvariety monoidVariety groupSpec (addAlg ℤ) := by
    constructor
    · intro i
      fin_cases i <;> intro v
      · exact add_assoc (v ⟨0, by decide⟩ : ℤ) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
      · exact zero_add (v ⟨0, by decide⟩ : ℤ)
      · exact add_zero (v ⟨0, by decide⟩ : ℤ)
    · intro v
      refine ⟨-(v ⟨0, by decide⟩ : ℤ), ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · exact add_neg_cancel (v ⟨0, by decide⟩ : ℤ)
      · exact neg_add_cancel (v ⟨0, by decide⟩ : ℤ)
  have sub : IsSubAlg (addAlg ℕ) (addAlg ℤ) := by
    refine ⟨⟨fun x => (Nat.cast x : ℤ), ?_⟩, Nat.cast_injective⟩
    intro o v
    cases o
    · exact Nat.cast_add (v ⟨0, by decide⟩ : ℕ) (v ⟨1, by decide⟩)
    · exact Nat.cast_zero
  obtain ⟨y,hy⟩ := (h _ _ good sub).2 (fun _ => (1 : ℕ))
  change ℕ at y
  have bad : 1 + (y : ℕ) = 0 := hy ⟨0, by decide⟩
  omega

abbrev ringAlg (R : Type) [CommRing R] : Alg commRingSig where
  carrier := R
  eval
    | .add, v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .zero, _ => 0
    | .neg, v => -v ⟨0, by decide⟩
    | .mul, v => v ⟨0, by decide⟩ * v ⟨1, by decide⟩
    | .one, _ => 1

lemma vnrFail : ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  intro h
  have good : NearSubvariety commRingVariety vnrSpec (ringAlg ℚ) := by
    constructor
    · intro i
      fin_cases i <;> intro v
      · exact add_assoc (v ⟨0, by decide⟩ : ℚ) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
      · exact add_comm (v ⟨0, by decide⟩ : ℚ) (v ⟨1, by decide⟩)
      · exact zero_add (v ⟨0, by decide⟩ : ℚ)
      · exact neg_add_cancel (v ⟨0, by decide⟩ : ℚ)
      · exact mul_assoc (v ⟨0, by decide⟩ : ℚ) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
      · exact mul_comm (v ⟨0, by decide⟩ : ℚ) (v ⟨1, by decide⟩)
      · exact one_mul (v ⟨0, by decide⟩ : ℚ)
      · exact mul_add (v ⟨0, by decide⟩ : ℚ) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
    · intro v
      let x : ℚ := v ⟨0, by decide⟩
      refine ⟨x⁻¹, ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · change x * x * x⁻¹ = x
        by_cases hx : x = 0 <;> simp [hx]
      · change x⁻¹ * x⁻¹ * x = x⁻¹
        by_cases hx : x = 0 <;> simp [hx]
  have sub : IsSubAlg (ringAlg ℤ) (ringAlg ℚ) := by
    refine ⟨⟨fun x => (Int.cast x : ℚ), ?_⟩, Int.cast_injective⟩
    intro o v
    cases o
    · exact Int.cast_add (v ⟨0, by decide⟩ : ℤ) (v ⟨1, by decide⟩)
    · exact Int.cast_zero
    · exact Int.cast_neg (v ⟨0, by decide⟩ : ℤ)
    · exact Int.cast_mul (v ⟨0, by decide⟩ : ℤ) (v ⟨1, by decide⟩)
    · exact Int.cast_one
  obtain ⟨y,hy⟩ := (h _ _ good sub).2 (fun _ => (2 : ℤ))
  change ℤ at y
  have bad : 2 * 2 * (y : ℤ) = 2 := hy ⟨0, by decide⟩
  omega

abbrev latAlg (R : Type) [Lattice R] [BoundedOrder R] : Alg bdlSig where
  carrier := R
  eval
    | .meet, v => v ⟨0, by decide⟩ ⊓ v ⟨1, by decide⟩
    | .join, v => v ⟨0, by decide⟩ ⊔ v ⟨1, by decide⟩
    | .bot, _ => ⊥
    | .top, _ => ⊤

def emb (x : Fin 3) : Bool × Bool := (decide (1 ≤ x), decide (2 ≤ x))

lemma boolFail : ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  intro h
  have good : NearSubvariety bdlVariety boolSpec (latAlg (Bool × Bool)) := by
    constructor
    · intro i
      fin_cases i <;> intro v
      · change Fin 3 → Bool × Bool at v
        exact inf_assoc (v 0) (v 1) (v 2)
      · change Fin 2 → Bool × Bool at v
        exact inf_comm (v 0) (v 1)
      · change Fin 1 → Bool × Bool at v
        exact inf_idem (v 0)
      · change Fin 3 → Bool × Bool at v
        exact sup_assoc (v 0) (v 1) (v 2)
      · change Fin 2 → Bool × Bool at v
        exact sup_comm (v 0) (v 1)
      · change Fin 1 → Bool × Bool at v
        exact sup_idem (v 0)
      · change Fin 2 → Bool × Bool at v
        exact inf_sup_self
      · change Fin 2 → Bool × Bool at v
        exact sup_inf_self
      · change Fin 3 → Bool × Bool at v
        exact inf_sup_left (v 0) (v 1) (v 2)
      · change Fin 1 → Bool × Bool at v
        exact inf_top_eq (v 0)
      · change Fin 1 → Bool × Bool at v
        exact sup_bot_eq (v 0)
    · intro v
      change Fin 1 → Bool × Bool at v
      refine ⟨(v 0)ᶜ, ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · exact inf_compl_eq_bot
      · exact sup_compl_eq_top
  have sub : IsSubAlg (latAlg (Fin 3)) (latAlg (Bool × Bool)) := by
    refine ⟨⟨emb, ?_⟩, ?_⟩
    · intro o v
      cases o
      · change Fin 2 → Fin 3 at v
        exact (show ∀ x y, emb (x ⊓ y) = emb x ⊓ emb y by decide) (v 0) (v 1)
      · change Fin 2 → Fin 3 at v
        exact (show ∀ x y, emb (x ⊔ y) = emb x ⊔ emb y by decide) (v 0) (v 1)
      · rfl
      · rfl
    · intro x y
      exact (show ∀ x y, emb x = emb y → x = y by decide) x y
  obtain ⟨y,hy⟩ := (h _ _ good sub).2 (fun _ => (1 : Fin 3))
  change Fin 3 at y
  have lo : (1 : Fin 3) ⊓ y = ⊥ := hy ⟨0, by decide⟩
  have hi : (1 : Fin 3) ⊔ y = ⊤ := hy ⟨1, by decide⟩
  exact (show ∀ z : Fin 3, 1 ⊓ z = ⊥ → 1 ⊔ z = ⊤ → False by decide) y lo hi

end OMA.Aux_mo_397092

open OMA.Aux_mo_397092 in
theorem OMA.solution : type_of% @OMA.S_mo_397092.main := by
  refine ⟨closure, ?_, ⟨groupUnique, groupFail⟩, ⟨vnrUnique, vnrFail⟩, boolUnique, boolFail⟩
  intro L E eqs k S u
  obtain ⟨hh,hp⟩ := near (closure L E eqs) S
  refine ⟨?_, unique u, hh, hp, fun h => h.2.1, fun hs => ⟨hh,hs,hp⟩⟩
  intro X Y hx hy f v
  exact u _ hy.1 _ _ _ (specMap f (hx.2 v)) (hy.2 _)
