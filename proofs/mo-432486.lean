import OMAStatements.S_mo_432486
import Mathlib

namespace OMA.X_mo_432486
open OMA.S_mo_432486

def dd (a b : Term) : Term := .add a (.neg b)

def shift : Term → Term
  | .var i => .var (i + 1)
  | .pow a b => .pow (shift a) (shift b)
  | .add a b => .add (shift a) (shift b)
  | .mul a b => .mul (shift a) (shift b)
  | .neg a => .neg (shift a)
  | .zero => .zero
  | .one => .one

theorem eval_shift {α : Type} (op : Operations α) (v : ℕ → α) (s : Term) :
    evaluate op v (shift s) = evaluate op (fun i => v (i + 1)) s := by
  induction s with
  | var i => rfl
  | pow a b iha ihb => simp only [shift, evaluate, iha, ihb]
  | add a b iha ihb => simp only [shift, evaluate, iha, ihb]
  | mul a b iha ihb => simp only [shift, evaluate, iha, ihb]
  | neg a iha => simp only [shift, evaluate, iha]
  | zero => rfl
  | one => rfl

def head : Term → ℕ
  | .var i => i
  | .pow a _ => head a
  | _ => 0

theorem eval_ring_exp {α : Type} [CommRing α] (v : ℕ → α) {s : Term} (hs : ExpOnly s) :
    evaluate (ringOperations α) v s = v (head s) := by
  induction hs with
  | var i => rfl
  | pow _ _ iha _ => simpa [evaluate, head, ringOperations] using iha

theorem nat_pos (u : ℕ → ℕ) (hu : ∀ i, 1 ≤ u i) {s : Term} (hs : ExpOnly s) :
    1 ≤ evaluate naturalOperations u s := by
  induction hs with
  | var i => exact hu i
  | pow _ _ iha _ =>
    simp only [evaluate, naturalOperations]
    exact Nat.one_le_pow _ _ iha

theorem nat_two (u : ℕ → ℕ) (hu : ∀ i, 1 ≤ u i) {s : Term} (hs : ExpOnly s)
    (h2 : 2 ≤ u (head s)) : 2 ≤ evaluate naturalOperations u s := by
  induction hs with
  | var i => exact h2
  | pow ha hb iha _ =>
    change 2 ≤ evaluate naturalOperations u _ ^ evaluate naturalOperations u _
    have h1 := iha h2
    have hb1 := nat_pos u hu hb
    calc 2 ≤ _ := h1
      _ ≤ _ := Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hb1) _

theorem nat_one (u : ℕ → ℕ) {s : Term} (hs : ExpOnly s)
    (h1 : u (head s) = 1) : evaluate naturalOperations u s = 1 := by
  induction hs with
  | var i => exact h1
  | pow _ _ iha _ =>
    change evaluate naturalOperations u _ ^ evaluate naturalOperations u _ = 1
    rw [iha h1, one_pow]

theorem head_eq {s t : Term} (hs : ExpOnly s) (ht : ExpOnly t)
    (h : Satisfies naturalOperations s t) : head s = head t := by
  by_contra hne
  let u : ℕ → ℕ := fun i => if i = head t then 1 else 2
  have hu : ∀ i, 1 ≤ u i := by intro i; simp only [u]; split_ifs <;> omega
  have h1 := nat_one u ht (by simp [u])
  have h2 := nat_two u hu hs (by simp [u, hne])
  have := h u
  omega

theorem ring_model (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro s t hs ht h v
  rw [eval_ring_exp v hs, eval_ring_exp v ht, head_eq hs ht h]

def E : Set (Term × Term) := fun e =>
  e = (.pow (.var 0) (.var 1), .var 0) ∨
  e = (.pow (.var 0) (.var 0), dd (.var 0) (dd (.var 1) (.var 1))) ∨
  ∃ s t, RingLaw s t ∧ e = (.pow (.var 0) (.var 0), dd (shift s) (dd (shift t) (.var 0)))

end OMA.X_mo_432486

open OMA.X_mo_432486 OMA.S_mo_432486 in
theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨E, ?_, ?_⟩
  · rintro e (rfl | rfl | ⟨s, t, _, rfl⟩) <;> exact .pow (.var 0) (.var _)
  · intro s t _ _
    constructor
    · intro hlaw α op _ hE v
      have hA := hE _ (Or.inl rfl)
      have hB := hE _ (Or.inr (Or.inl rfl))
      have hC := hE _ (Or.inr (Or.inr ⟨s, t, hlaw, rfl⟩))
      have pp : ∀ x : α, op.pow x x = x := fun x => by
        simpa [Satisfies, evaluate] using hA (fun _ => x)
      set a := evaluate op v s
      set b := evaluate op v t
      let w : ℕ → α := fun i => Nat.casesOn i b v
      have c1 := hC w
      simp only [dd, evaluate, eval_shift] at c1
      have hw : (fun i => w (i + 1)) = v := rfl
      rw [hw] at c1
      have c2 := hB (fun i => Nat.casesOn i a (fun _ => b))
      simp only [dd, evaluate] at c2
      change op.pow b b = op.add a (op.neg (op.add b (op.neg b))) at c1
      change op.pow a a = op.add a (op.neg (op.add b (op.neg b))) at c2
      rw [pp] at c1 c2
      exact c2.trans c1.symm
    · intro H α _ v
      apply H α (ringOperations α) (ring_model α)
      · rintro e (rfl | rfl | ⟨s', t', hl, rfl⟩) u
        · rfl
        · show u 0 = u 0 + -(u 1 + -u 1)
          ring
        · show u 0 = evaluate (ringOperations α) u (shift s') +
            -(evaluate (ringOperations α) u (shift t') + -u 0)
          rw [eval_shift, eval_shift, hl α (fun i => u (i + 1))]
          ring
