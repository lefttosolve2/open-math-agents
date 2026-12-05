import OMAStatements.S_mo_432486
import Mathlib

namespace OMASol432486

open OMA.S_mo_432486

/-- The leftmost variable of a term built from variables and powers. -/
def base : Term → ℕ
  | .var i => i
  | .pow a _ => base a
  | _ => 0

/-- The equation `x = (x + s) + (-t)` with `x` the variable of index zero. -/
def enc (s t : Term) : Term × Term :=
  (Term.var 0, Term.add (Term.add (Term.var 0) s) (Term.neg t))

def q0 : Term × Term := enc (.var 1) (.var 1)
def q1 : Term × Term := (.var 0, .add .zero (.var 0))
def q2 : Term × Term :=
  enc (.add (.add (.var 1) (.var 2)) (.var 3)) (.add (.var 1) (.add (.var 2) (.var 3)))
def q3 : Term × Term := enc (.add (.neg (.var 1)) (.var 1)) .zero
def q4 : Term × Term :=
  enc (.mul (.mul (.var 1) (.var 2)) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3)))
def q5 : Term × Term := enc (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))
def q6 : Term × Term := enc (.mul .one (.var 1)) (.var 1)
def q7 : Term × Term :=
  enc (.mul (.var 1) (.add (.var 2) (.var 3))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3)))

def E : Set (Term × Term) :=
  {e | e = q0 ∨ e = q1 ∨ e = q2 ∨ e = q3 ∨ e = q4 ∨ e = q5 ∨ e = q6 ∨ e = q7}

def val4 {α : Type} (x a b c : α) : ℕ → α
  | 0 => x
  | 1 => a
  | 2 => b
  | _ => c

def w (i : ℕ) : ℕ → ℕ := fun j => if j = i then 1 else 2

theorem eval_ring_exp {α : Type} [CommRing α] (v : ℕ → α) {s : Term} (hs : ExpOnly s) :
    evaluate (ringOperations α) v s = v (base s) := by
  induction hs with
  | var j => rfl
  | @pow a b ha hb iha ihb => exact iha

theorem nat_eval (i : ℕ) {s : Term} (hs : ExpOnly s) :
    1 ≤ evaluate naturalOperations (w i) s ∧
    (base s = i → evaluate naturalOperations (w i) s = 1) ∧
    (base s ≠ i → 2 ≤ evaluate naturalOperations (w i) s) := by
  induction hs with
  | var j =>
    show 1 ≤ w i j ∧ (j = i → w i j = 1) ∧ (j ≠ i → 2 ≤ w i j)
    unfold w
    by_cases hj : j = i <;> simp [hj]
  | @pow a b ha hb iha ihb =>
    have e : evaluate naturalOperations (w i) (Term.pow a b) =
        evaluate naturalOperations (w i) a ^ evaluate naturalOperations (w i) b := rfl
    rw [e]
    have hb1 := ihb.1
    refine ⟨Nat.one_le_pow _ _ iha.1, ?_, ?_⟩
    · intro hbase
      have h1 : evaluate naturalOperations (w i) a = 1 := iha.2.1 hbase
      rw [h1, Nat.one_pow]
    · intro hbase
      have h2 : 2 ≤ evaluate naturalOperations (w i) a := iha.2.2 hbase
      exact le_trans h2 (Nat.le_self_pow (by omega) _)

theorem expModel_ring (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro s t hs ht hst v
  rw [eval_ring_exp v hs, eval_ring_exp v ht]
  have h1 := nat_eval (base s) hs
  have h2 := nat_eval (base s) ht
  have heq := hst (w (base s))
  by_cases hb : base t = base s
  · rw [hb]
  · exfalso
    have h3 := h2.2.2 hb
    have h4 := h1.2.1 rfl
    omega

theorem ring_sat (α : Type) [CommRing α] : ∀ e ∈ E, Satisfies (ringOperations α) e.1 e.2 := by
  intro e he
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = q0 ∨ e = q1 ∨ e = q2 ∨ e = q3 ∨ e = q4 ∨ e = q5 ∨ e = q6 ∨ e = q7 := he
  · intro v
    show v 0 = v 0 + v 1 + -v 1
    ring
  · intro v
    show v 0 = 0 + v 0
    ring
  · intro v
    show v 0 = v 0 + (v 1 + v 2 + v 3) + -(v 1 + (v 2 + v 3))
    ring
  · intro v
    show v 0 = v 0 + (-v 1 + v 1) + -0
    ring
  · intro v
    show v 0 = v 0 + (v 1 * v 2 * v 3) + -(v 1 * (v 2 * v 3))
    ring
  · intro v
    show v 0 = v 0 + (v 1 * v 2) + -(v 2 * v 1)
    ring
  · intro v
    show v 0 = v 0 + (1 * v 1) + -(v 1)
    ring
  · intro v
    show v 0 = v 0 + (v 1 * (v 2 + v 3)) + -(v 1 * v 2 + v 1 * v 3)
    ring

theorem ring_of_model {α : Type} (op : Operations α)
    (h : ∀ e ∈ E, Satisfies op e.1 e.2) {s t : Term} (hs : RingOnly s) (ht : RingOnly t)
    (hst : RingLaw s t) : Satisfies op s t := by
  have h0 : ∀ x y : α, x = op.add (op.add x y) (op.neg y) := fun x y =>
    h q0 (Or.inl rfl) (val4 x y y y)
  have h1 : ∀ x : α, x = op.add op.zero x := fun x =>
    h q1 (Or.inr (Or.inl rfl)) (val4 x x x x)
  have cancel : ∀ a b c : α, op.add a c = op.add b c → a = b := by
    intro a b c habc
    calc a = op.add (op.add a c) (op.neg c) := h0 a c
      _ = op.add (op.add b c) (op.neg c) := by rw [habc]
      _ = b := (h0 b c).symm
  have key : ∀ S T : α, op.zero = op.add (op.add op.zero S) (op.neg T) → S = T := by
    intro S T hST
    have e : op.add op.zero S = op.add op.zero T :=
      cancel _ _ (op.neg T) (hST.symm.trans (h0 op.zero T))
    calc S = op.add op.zero S := h1 S
      _ = op.add op.zero T := e
      _ = T := (h1 T).symm
  have a_assoc : ∀ a b c : α, op.add (op.add a b) c = op.add a (op.add b c) := fun a b c =>
    key (op.add (op.add a b) c) (op.add a (op.add b c))
      (h q2 (Or.inr (Or.inr (Or.inl rfl))) (val4 op.zero a b c))
  have n_cancel : ∀ a : α, op.add (op.neg a) a = op.zero := fun a =>
    key (op.add (op.neg a) a) op.zero
      (h q3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (val4 op.zero a a a))
  have m_assoc : ∀ a b c : α, op.mul (op.mul a b) c = op.mul a (op.mul b c) := fun a b c =>
    key (op.mul (op.mul a b) c) (op.mul a (op.mul b c))
      (h q4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (val4 op.zero a b c))
  have m_comm : ∀ a b : α, op.mul a b = op.mul b a := fun a b =>
    key (op.mul a b) (op.mul b a)
      (h q5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (val4 op.zero a b b))
  have one_m : ∀ a : α, op.mul op.one a = a := fun a =>
    key (op.mul op.one a) a
      (h q6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (val4 op.zero a a a))
  have l_distrib : ∀ a b c : α, op.mul a (op.add b c) = op.add (op.mul a b) (op.mul a c) :=
    fun a b c =>
    key (op.mul a (op.add b c)) (op.add (op.mul a b) (op.mul a c))
      (h q7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (val4 op.zero a b c))
  letI iA : Add α := ⟨op.add⟩
  letI iM : Mul α := ⟨op.mul⟩
  letI iN : Neg α := ⟨op.neg⟩
  letI iZ : Zero α := ⟨op.zero⟩
  letI iO : One α := ⟨op.one⟩
  letI inst : CommRing α :=
    CommRing.ofMinimalAxioms a_assoc (fun a => (h1 a).symm) n_cancel m_assoc m_comm one_m
      l_distrib
  have hev : ∀ (v : ℕ → α) (u : Term), RingOnly u →
      evaluate op v u = evaluate (@ringOperations α inst) v u := by
    intro v u hu
    induction hu with
    | var i => rfl
    | @add a b _ _ iha ihb =>
      show op.add (evaluate op v a) (evaluate op v b) =
        op.add (evaluate (@ringOperations α inst) v a) (evaluate (@ringOperations α inst) v b)
      rw [iha, ihb]
    | @mul a b _ _ iha ihb =>
      show op.mul (evaluate op v a) (evaluate op v b) =
        op.mul (evaluate (@ringOperations α inst) v a) (evaluate (@ringOperations α inst) v b)
      rw [iha, ihb]
    | @neg a _ iha =>
      show op.neg (evaluate op v a) = op.neg (evaluate (@ringOperations α inst) v a)
      rw [iha]
    | zero => rfl
    | one => rfl
  intro v
  rw [hev v s hs, hev v t ht]
  exact @hst α inst v

end OMASol432486

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨OMASol432486.E, ?_, ?_⟩
  · intro e he
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      e = OMASol432486.q0 ∨ e = OMASol432486.q1 ∨ e = OMASol432486.q2 ∨ e = OMASol432486.q3 ∨
        e = OMASol432486.q4 ∨ e = OMASol432486.q5 ∨ e = OMASol432486.q6 ∨
        e = OMASol432486.q7 := he
    all_goals exact OMA.S_mo_432486.ExpOnly.var 0
  · intro s t hs ht
    constructor
    · intro hst α op _ hE
      exact OMASol432486.ring_of_model op hE hs ht hst
    · intro H α _
      exact H α (OMA.S_mo_432486.ringOperations α) (OMASol432486.expModel_ring α)
        (OMASol432486.ring_sat α)
