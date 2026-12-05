import OMAStatements.S_mo_432486
import Mathlib

namespace G4aux432486
open OMA.S_mo_432486

def sh : Term → Term
  | .var i => .var (i + 1)
  | .pow a b => .pow (sh a) (sh b)
  | .add a b => .add (sh a) (sh b)
  | .mul a b => .mul (sh a) (sh b)
  | .neg a => .neg (sh a)
  | .zero => .zero
  | .one => .one

lemma eval_sh {α : Type} (op : Operations α) (v : ℕ → α) (s : Term) :
    evaluate op v (sh s) = evaluate op (fun n => v (n + 1)) s := by
  induction s with
  | var i => rfl
  | pow a b iha ihb => simp only [sh, evaluate, iha, ihb]
  | add a b iha ihb => simp only [sh, evaluate, iha, ihb]
  | mul a b iha ihb => simp only [sh, evaluate, iha, ihb]
  | neg a iha => simp only [sh, evaluate, iha]
  | zero => rfl
  | one => rfl

def head : Term → ℕ
  | .var i => i
  | .pow a _ => head a
  | _ => 0

lemma eval_ring_head {α : Type} [CommRing α] (v : ℕ → α) {s : Term} (hs : ExpOnly s) :
    evaluate (ringOperations α) v s = v (head s) := by
  induction hs with
  | var i => rfl
  | pow ha hb iha ihb => exact iha

lemma nat_pos {v : ℕ → ℕ} (hv : ∀ n, 1 ≤ v n) {s : Term} (hs : ExpOnly s) :
    1 ≤ evaluate naturalOperations v s := by
  induction hs with
  | var i => exact hv i
  | pow ha hb iha ihb => exact Nat.one_le_pow _ _ iha

lemma nat_head {v : ℕ → ℕ} (hv : ∀ n, 1 ≤ v n) {s : Term} (hs : ExpOnly s) :
    ∃ k, 1 ≤ k ∧ evaluate naturalOperations v s = v (head s) ^ k := by
  induction hs with
  | var i => exact ⟨1, le_refl 1, (pow_one _).symm⟩
  | @pow a b ha hb iha ihb =>
    obtain ⟨k, hk, he⟩ := iha
    refine ⟨k * evaluate naturalOperations v b, ?_, ?_⟩
    · exact Nat.succ_le_of_lt (Nat.mul_pos hk (nat_pos hv hb))
    · show (evaluate naturalOperations v a) ^ (evaluate naturalOperations v b) =
        v (head a) ^ (k * evaluate naturalOperations v b)
      rw [he, pow_mul]

lemma head_eq {s t : Term} (hs : ExpOnly s) (ht : ExpOnly t)
    (h : Satisfies naturalOperations s t) : head s = head t := by
  by_contra hne
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ, v = fun n => if n = head s then 2 else 1 := ⟨_, rfl⟩
  have hvs : v (head s) = 2 := by rw [hvdef]; simp
  have hvt : v (head t) = 1 := by
    rw [hvdef]
    have : ¬ head t = head s := fun h' => hne h'.symm
    simp [this]
  have hv : ∀ n, 1 ≤ v n := by
    intro n
    rw [hvdef]
    dsimp only
    split_ifs <;> omega
  obtain ⟨k, hk, he⟩ := nat_head hv hs
  obtain ⟨k', hk', he'⟩ := nat_head hv ht
  have h0 := h v
  rw [he, he', hvs, hvt, one_pow] at h0
  have h2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  exact absurd h0 (Nat.ne_of_gt h2)

lemma expModel_ring (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro s t hs ht h v
  rw [eval_ring_head v hs, eval_ring_head v ht, head_eq hs ht h]

end G4aux432486

open OMA.S_mo_432486 G4aux432486 in
theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨{e | ExpOnly e.1 ∧ RingLaw e.1 e.2}, fun e he => he.1, ?_⟩
  intro s t _ _
  constructor
  · intro hst α op _ hE v
    have m1 : ((Term.var 0, Term.add (Term.add (Term.var 0) (Term.neg (sh s))) (sh t)) :
        Term × Term) ∈ {e : Term × Term | ExpOnly e.1 ∧ RingLaw e.1 e.2} := by
      refine ⟨ExpOnly.var 0, ?_⟩
      intro β _ w
      show w 0 = (w 0 + -(evaluate (ringOperations β) w (sh s))) +
        evaluate (ringOperations β) w (sh t)
      have e : evaluate (ringOperations β) w (sh s) = evaluate (ringOperations β) w (sh t) := by
        rw [eval_sh, eval_sh]
        exact hst β _
      rw [e]
      ring
    have m2 : ((Term.var 0, Term.add (Term.add (Term.var 1) (Term.neg (Term.var 1))) (Term.var 0)) :
        Term × Term) ∈ {e : Term × Term | ExpOnly e.1 ∧ RingLaw e.1 e.2} := by
      refine ⟨ExpOnly.var 0, ?_⟩
      intro β _ w
      show w 0 = (w 1 + -(w 1)) + w 0
      ring
    have h1 := hE _ m1 (fun n : ℕ => Nat.rec (motive := fun _ => α) (evaluate op v s) (fun m _ => v m) n)
    have h2 := hE _ m2 (fun n : ℕ => Nat.rec (motive := fun _ => α) (evaluate op v t)
      (fun _ _ => evaluate op v s) n)
    have es : evaluate op (fun n : ℕ => Nat.rec (motive := fun _ => α) (evaluate op v s) (fun m _ => v m) n) (sh s) = evaluate op v s := by
      rw [eval_sh]
    have et : evaluate op (fun n : ℕ => Nat.rec (motive := fun _ => α) (evaluate op v s) (fun m _ => v m) n) (sh t) = evaluate op v t := by
      rw [eval_sh]
    change evaluate op v s = op.add (op.add (evaluate op v s) (op.neg (evaluate op _ (sh s)))) (evaluate op _ (sh t)) at h1
    rw [es, et] at h1
    change evaluate op v t = op.add (op.add (evaluate op v s) (op.neg (evaluate op v s))) (evaluate op v t) at h2
    exact h1.trans h2.symm
  · intro H α _
    exact H α (ringOperations α) (expModel_ring α) (fun e he => he.2 α)
