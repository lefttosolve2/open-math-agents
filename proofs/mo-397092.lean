import OMAStatements.S_mo_397092
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

open OMA.S_mo_397092

namespace OMA.P_mo_397092

theorem mapTerm {L n} {A B : Alg L} (f : AlgHom A B) (v : Fin n → A.carrier)
    (t : Term L n) : f.toFun (evalTerm A v t) = evalTerm B (fun i => f.toFun (v i)) t := by
  induction t with
  | var i => rfl
  | app op ts ih => simp only [evalTerm, f.map_op, ih]

theorem mapSpec {L k S} {A B : Alg L} (f : AlgHom A B) {xs : Fin k → A.carrier} {y}
    (h : SatisfiesSpec S A xs y) : SatisfiesSpec S B (fun i => f.toFun (xs i)) (f.toFun y) := by
  intro i
  have hv : (fun j => f.toFun (extendEnv xs y j)) = extendEnv (fun j => f.toFun (xs j)) (f.toFun y) := by
    funext j
    by_cases hj : j.val < k <;> simp [extendEnv, hj]
  simpa only [mapTerm, hv] using congrArg f.toFun (h i)

def proj {L I} (F : I → Alg L) (i : I) : AlgHom (AlgProd I F) (F i) :=
  ⟨fun v => v i, fun _ _ => rfl⟩

theorem hsp (L E eqs) : IsHSPClosed (Variety L E eqs) := by
  refine ⟨?_, ?_, ?_⟩
  · classical
    rintro A B hA ⟨f, hf⟩ e v
    choose w hw using fun i => hf (v i)
    have he : (fun i => f.toFun (w i)) = v := funext hw
    simpa only [mapTerm, he] using congrArg f.toFun (hA e w)
  · rintro A B hB ⟨f, hf⟩ e v
    exact hf (by simpa only [mapTerm] using hB e (fun i => f.toFun (v i)))
  · intro I F h e v
    funext i
    change (proj F i).toFun (evalTerm _ v _) = (proj F i).toFun (evalTerm _ v _)
    rw [mapTerm, mapTerm]
    exact h i e (fun j => v j i)

theorem expansion (L E eqs k S) (hf : IsFunctionalOn (Variety L E eqs) S) :
    (∀ (A B : Alg (ExpandSig L k)), ExpandedVariety (Variety L E eqs) S A →
        ExpandedVariety (Variety L E eqs) S B →
        ∀ (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier),
          f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i))) ∧
    (∀ (A B : Alg (ExpandSig L k)), ExpandedVariety (Variety L E eqs) S A →
        ExpandedVariety (Variety L E eqs) S B → reduct A = reduct B → A = B) ∧
    ClosedH (NearSubvariety (Variety L E eqs) S) ∧ ClosedP (NearSubvariety (Variety L E eqs) S) ∧
    (IsHSPClosed (NearSubvariety (Variety L E eqs) S) ↔ ClosedS (NearSubvariety (Variety L E eqs) S)) := by
  have hh : ClosedH (NearSubvariety (Variety L E eqs) S) := by
    classical
    rintro A B hA ⟨f, hsur⟩
    have hB := (hsp L E eqs).1 A B hA.1 ⟨f, hsur⟩
    refine ⟨hB, fun xs => ?_⟩
    choose ws hw using fun i => hsur (xs i)
    obtain ⟨y, hy⟩ := hA.2 ws
    exact ⟨f.toFun y, funext hw ▸ mapSpec f hy⟩
  have hp : ClosedP (NearSubvariety (Variety L E eqs) S) := by
    classical
    intro I F h
    refine ⟨(hsp L E eqs).2.2 I F (fun i => (h i).1), fun xs => ?_⟩
    choose y hy using fun i => (h i).2 (fun j => xs j i)
    refine ⟨y, fun e => ?_⟩
    funext i
    have he : (fun j => extendEnv xs y j i) = extendEnv (fun j => xs j i) (y i) := by
      funext j
      by_cases hj : j.val < k <;> simp [extendEnv, hj]
    change (proj F i).toFun (evalTerm _ (extendEnv xs y) _) =
      (proj F i).toFun (evalTerm _ (extendEnv xs y) _)
    rw [mapTerm, mapTerm]
    simpa only [proj, he] using hy i e
  have full (A B : Alg (ExpandSig L k)) (ha : ExpandedVariety (Variety L E eqs) S A)
      (hb : ExpandedVariety (Variety L E eqs) S B) (f : AlgHom (reduct A) (reduct B)) (xs) :
      f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i)) :=
    hf _ hb.1 _ _ _ (mapSpec f (ha.2 xs)) (hb.2 _)
  refine ⟨full, ?_, hh, hp, ⟨fun h => h.2.1, fun h => ⟨hh, h, hp⟩⟩⟩
  rintro ⟨a, ea⟩ ⟨b, eb⟩ ha hb h
  have hc := congrArg Alg.carrier h
  change a = b at hc
  subst b
  have he := eq_of_heq (Alg.mk.inj h).2
  congr
  funext op v
  cases op with
  | some op => exact congrFun (congrFun he op) v
  | none => exact full _ _ ha hb ⟨id, fun op v => congrFun (congrFun he op) v⟩ v

def binary {L} (A : Alg L) (op : L.Op) (a b : A.carrier) :=
  A.eval op (fun i => if i.val = 0 then a else b)

theorem evalBin {L n} {A : Alg L} (v : Fin n → A.carrier)
    (op : L.Op) (h : L.arity op = 2) (a b : Term L n) :
    evalTerm A v (binTerm op h a b) = binary A op (evalTerm A v a) (evalTerm A v b) := by
  unfold binTerm binary
  rw [evalTerm]
  congr 1
  funext i
  split <;> rfl

theorem evalNull {L n} {A : Alg L} (v : Fin n → A.carrier)
    (op : L.Op) (h : L.arity op = 0) :
    evalTerm A v (nullTerm op h) = A.eval op (fun i => Fin.elim0 (h ▸ i)) := by
  unfold nullTerm
  rw [evalTerm]
  congr 1
  funext i
  exact Fin.elim0 (h ▸ i)

def monAlg (α : Type) [AddMonoid α] : Alg monoidSig where
  carrier := α
  eval
    | .mul, v => v (0 : Fin 2) + v (1 : Fin 2)
    | .one, _ => 0

theorem monMem (α : Type) [AddMonoid α] : monoidVariety (monAlg α) := by
  intro e
  fin_cases e <;> intro v
  · change Fin 3 → α at v
    exact add_assoc (v 0) (v 1) (v 2)
  · change Fin 1 → α at v
    exact zero_add (v 0)
  · change Fin 1 → α at v
    exact add_zero (v 0)

theorem groups : IsFunctionalOn monoidVariety groupSpec ∧ ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  constructor
  · intro A h xs y z hy hz
    let m (a b : A.carrier) := binary A .mul a b
    let u := A.eval .one Fin.elim0
    have ha (a b c) : m (m a b) c = m a (m b c) := by
      have hh := h (⟨0, by decide⟩ : Fin 3) ![a, b, c]
      simp only [monoidEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m] using hh
    have hl (a) : m u a = a := by
      have hh := h (⟨1, by decide⟩ : Fin 3) ![a]
      simp only [monoidEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, u] using hh
    have hr (a) : m a u = a := by
      have hh := h (⟨2, by decide⟩ : Fin 3) ![a]
      simp only [monoidEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, u] using hh
    have hy' : m y (xs 0) = u := by
      have hh := hy (1 : Fin 2)
      simp only [groupSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, m, u] using hh
    have hz' : m (xs 0) z = u := by
      have hh := hz (0 : Fin 2)
      simp only [groupSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, m, u] using hh
    rw [← hr y, ← hz', ← ha, hy', hl]
  · intro h
    have hz : NearSubvariety monoidVariety groupSpec (monAlg ℤ) := by
      refine ⟨monMem ℤ, fun xs => ?_⟩
      change Fin 1 → ℤ at xs
      refine ⟨(-(xs 0) : ℤ), fun e => ?_⟩
      change Fin 2 at e
      fin_cases e
      · exact add_neg_cancel (xs 0)
      · exact neg_add_cancel (xs 0)
    have hn := h (monAlg ℕ) (monAlg ℤ) hz ⟨⟨Int.ofNat, fun op v => by cases op <;> rfl⟩, fun _ _ h => Int.ofNat.inj h⟩
    obtain ⟨y, hy⟩ := hn.2 (fun _ => (1 : ℕ))
    change ℕ at y
    have hy' : 1 + y = 0 := hy (0 : Fin 2)
    omega

def ringAlg (α : Type) [CommRing α] : Alg commRingSig where
  carrier := α
  eval
    | .add, v => v (0 : Fin 2) + v (1 : Fin 2)
    | .zero, _ => 0
    | .neg, v => -v (0 : Fin 1)
    | .mul, v => v (0 : Fin 2) * v (1 : Fin 2)
    | .one, _ => 1

theorem ringMem (α : Type) [CommRing α] : commRingVariety (ringAlg α) := by
  intro e
  fin_cases e <;> intro v
  · change Fin 3 → α at v
    exact add_assoc (v 0) (v 1) (v 2)
  · change Fin 2 → α at v
    exact add_comm (v 0) (v 1)
  · change Fin 1 → α at v
    exact zero_add (v 0)
  · change Fin 1 → α at v
    exact neg_add_cancel (v 0)
  · change Fin 3 → α at v
    exact mul_assoc (v 0) (v 1) (v 2)
  · change Fin 2 → α at v
    exact mul_comm (v 0) (v 1)
  · change Fin 1 → α at v
    exact one_mul (v 0)
  · change Fin 3 → α at v
    exact mul_add (v 0) (v 1) (v 2)

theorem rings : IsFunctionalOn commRingVariety vnrSpec ∧ ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  constructor
  · intro A h xs y z hy hz
    let m (a b : A.carrier) := binary A .mul a b
    letI : CommSemigroup A.carrier :=
      { mul := m
        mul_assoc := fun a b c => by
          change m (m a b) c = m a (m b c)
          have hh := h (⟨4, by decide⟩ : Fin 8) ![a, b, c]
          simp only [commRingEqs] at hh
          repeat erw [evalBin] at hh
          simpa [evalTerm, m] using hh
        mul_comm := fun a b => by
          change m a b = m b a
          have hh := h (⟨5, by decide⟩ : Fin 8) ![a, b]
          simp only [commRingEqs] at hh
          repeat erw [evalBin] at hh
          simpa [evalTerm, m] using hh }
    let x := xs 0
    have hy₁ : x * x * y = x := by
      change m (m x x) y = x
      have hh := hy (0 : Fin 2)
      simp only [vnrSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m] using hh
    have hy₂ : y * y * x = y := by
      change m (m y y) x = y
      have hh := hy (1 : Fin 2)
      simp only [vnrSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m] using hh
    have hz₁ : x * x * z = x := by
      change m (m x x) z = x
      have hh := hz (0 : Fin 2)
      simp only [vnrSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m] using hh
    have hz₂ : z * z * x = z := by
      change m (m z z) x = z
      have hh := hz (1 : Fin 2)
      simp only [vnrSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m] using hh
    calc
      y = y * y * x := hy₂.symm
      _ = y * y * (x * x * z) := congrArg (fun t => y * y * t) hz₁.symm
      _ = (y * y * x) * x * z := by ac_rfl
      _ = (z * z * x) * x * y := by rw [hy₂, hz₂]; ac_rfl
      _ = z * z * (x * x * y) := by ac_rfl
      _ = z := by rw [hy₁, hz₂]
  · intro h
    have hq : NearSubvariety commRingVariety vnrSpec (ringAlg ℚ) := by
      refine ⟨ringMem ℚ, fun xs => ?_⟩
      change Fin 1 → ℚ at xs
      refine ⟨((xs 0)⁻¹ : ℚ), fun e => ?_⟩
      change Fin 2 at e
      by_cases hx : xs 0 = 0
      · fin_cases e
        · change xs 0 * xs 0 * (xs 0)⁻¹ = xs 0
          simp [hx]
        · change (xs 0)⁻¹ * (xs 0)⁻¹ * xs 0 = (xs 0)⁻¹
          simp [hx]
      · fin_cases e
        · change xs 0 * xs 0 * (xs 0)⁻¹ = xs 0
          rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
        · change (xs 0)⁻¹ * (xs 0)⁻¹ * xs 0 = (xs 0)⁻¹
          rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    have hi : IsSubAlg (ringAlg ℤ) (ringAlg ℚ) :=
      ⟨⟨f, fun op v => by cases op; exacts [f.map_add .., f.map_zero, f.map_neg .., f.map_mul .., f.map_one]⟩,
        by
          change Function.Injective (Int.cast : ℤ → ℚ)
          exact Int.cast_injective⟩
    obtain ⟨y, hy⟩ := (h _ _ hq hi).2 (fun _ => (2 : ℤ))
    change ℤ at y
    have hy' : (2 : ℤ) * 2 * y = 2 := hy (0 : Fin 2)
    omega

def latAlg (α : Type) [Lattice α] [BoundedOrder α] : Alg bdlSig where
  carrier := α
  eval
    | .meet, v => v (0 : Fin 2) ⊓ v (1 : Fin 2)
    | .join, v => v (0 : Fin 2) ⊔ v (1 : Fin 2)
    | .bot, _ => ⊥
    | .top, _ => ⊤

theorem latMem (α : Type) [DistribLattice α] [BoundedOrder α] : bdlVariety (latAlg α) := by
  intro e
  fin_cases e <;> intro v
  · change Fin 3 → α at v
    exact inf_assoc (v 0) (v 1) (v 2)
  · change Fin 2 → α at v
    exact inf_comm (v 0) (v 1)
  · change Fin 1 → α at v
    exact inf_idem (v 0)
  · change Fin 3 → α at v
    exact sup_assoc (v 0) (v 1) (v 2)
  · change Fin 2 → α at v
    exact sup_comm (v 0) (v 1)
  · change Fin 1 → α at v
    exact sup_idem (v 0)
  · change Fin 2 → α at v
    exact inf_sup_self (a := v 0) (b := v 1)
  · change Fin 2 → α at v
    exact sup_inf_self (a := v 0) (b := v 1)
  · change Fin 3 → α at v
    exact inf_sup_left (v 0) (v 1) (v 2)
  · change Fin 1 → α at v
    exact inf_top_eq (v 0)
  · change Fin 1 → α at v
    exact sup_bot_eq (v 0)

def chainMap (i : Fin 3) : Bool × Bool := (decide (0 < i), decide (1 < i))

theorem booleans : IsFunctionalOn bdlVariety boolSpec ∧ ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  constructor
  · intro A h xs y z hy hz
    let m (a b : A.carrier) := binary A .meet a b
    let j (a b : A.carrier) := binary A .join a b
    let b := A.eval .bot Fin.elim0
    let t := A.eval .top Fin.elim0
    let x := xs 0
    have mc (a c) : m a c = m c a := by
      have hh := h (⟨1, by decide⟩ : Fin 11) ![a, c]
      simp only [bdlEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, j, b, t] using hh
    have md (a c d) : m a (j c d) = j (m a c) (m a d) := by
      have hh := h (⟨8, by decide⟩ : Fin 11) ![a, c, d]
      simp only [bdlEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, j, b, t] using hh
    have mt (a) : m a t = a := by
      have hh := h (⟨9, by decide⟩ : Fin 11) ![a]
      simp only [bdlEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, j, b, t] using hh
    have jb (a) : j a b = a := by
      have hh := h (⟨10, by decide⟩ : Fin 11) ![a]
      simp only [bdlEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, m, j, b, t] using hh
    have hy₁ : m x y = b := by
      have hh := hy (0 : Fin 2)
      simp only [boolSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m, j, b, t] using hh
    have hy₂ : j x y = t := by
      have hh := hy (1 : Fin 2)
      simp only [boolSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m, j, b, t] using hh
    have hz₁ : m x z = b := by
      have hh := hz (0 : Fin 2)
      simp only [boolSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m, j, b, t] using hh
    have hz₂ : j x z = t := by
      have hh := hz (1 : Fin 2)
      simp only [boolSpec] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, extendEnv, x, m, j, b, t] using hh
    have jc (a c) : j a c = j c a := by
      have hh := h (⟨4, by decide⟩ : Fin 11) ![a, c]
      simp only [bdlEqs] at hh
      repeat first | erw [evalBin] at hh | erw [evalNull] at hh
      simpa [evalTerm, j] using hh
    have step (a c) (hm : m x a = b) (hj : j x c = t) : a = m a c := by
      calc
        a = m a t := (mt a).symm
        _ = m a c := by rw [← hj, md, mc a x, hm, jc b, jb]
    calc
      y = m y z := step y z hy₁ hz₂
      _ = m z y := mc _ _
      _ = z := (step z y hz₁ hy₂).symm
  · intro h
    have hb : NearSubvariety bdlVariety boolSpec (latAlg (Bool × Bool)) := by
      refine ⟨latMem _, fun xs => ?_⟩
      change Fin 1 → Bool × Bool at xs
      refine ⟨((xs 0)ᶜ : Bool × Bool), fun e => ?_⟩
      change Fin 2 at e
      fin_cases e
      · exact (isCompl_compl (x := xs 0)).inf_eq_bot
      · exact (isCompl_compl (x := xs 0)).sup_eq_top
    have hi : IsSubAlg (latAlg (Fin 3)) (latAlg (Bool × Bool)) := by
      refine ⟨⟨chainMap, ?_⟩, ?_⟩
      · intro op v
        cases op
        · change Fin 2 → Fin 3 at v
          change chainMap (v 0 ⊓ v 1) = chainMap (v 0) ⊓ chainMap (v 1)
          generalize v 0 = a, v 1 = b
          fin_cases a <;> fin_cases b <;> decide
        · change Fin 2 → Fin 3 at v
          change chainMap (v 0 ⊔ v 1) = chainMap (v 0) ⊔ chainMap (v 1)
          generalize v 0 = a, v 1 = b
          fin_cases a <;> fin_cases b <;> decide
        · rfl
        · rfl
      · intro a b
        change Fin 3 at a b
        change chainMap a = chainMap b → a = b
        fin_cases a <;> fin_cases b <;> decide
    obtain ⟨y, hy⟩ := (h _ _ hb hi).2 (fun _ => (1 : Fin 3))
    have hm : (1 : Fin 3) ⊓ y = ⊥ := hy (0 : Fin 2)
    have hj : (1 : Fin 3) ⊔ y = ⊤ := hy (1 : Fin 2)
    have hbad : ∀ y : Fin 3, ¬ ((1 : Fin 3) ⊓ y = ⊥ ∧ (1 : Fin 3) ⊔ y = ⊤) := by decide
    exact hbad y ⟨hm, hj⟩

end OMA.P_mo_397092

open OMA.P_mo_397092

theorem OMA.solution : type_of% @OMA.S_mo_397092.main := by
  exact ⟨hsp, expansion, groups, rings, booleans⟩
