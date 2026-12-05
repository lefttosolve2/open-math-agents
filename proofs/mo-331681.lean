import OMAStatements.S_mo_331681
import Mathlib
open OMA.S_mo_331681
private theorem step {k F : Type*} [Field k] (a : F) (n : ℕ) (x : Chains k F (n+1)) : boundary (n+1) (prepend a x) = x - prepend a (boundary n x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single t r =>
    have h : Finsupp.single t r = r • (Finsupp.single t 1 : Chains k F (n+1)) := by simp
    rw [h, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp [prepend, boundary]
private theorem compzero {k F : Type*} [Field k] (n : ℕ) (x : Chains k F (n+2)) : boundary n (boundary (n+1) x) = 0 := by
  classical
  induction n with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t r =>
      obtain ⟨a,t⟩ := t
      obtain ⟨b,u⟩ := t
      have h : Finsupp.single (a,(b,u)) r = prepend (n := 1) a (Finsupp.single (b,u) r) := by simp [prepend]
      rw [h, step, map_sub]
      simp [boundary, prepend]
  | succ n ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t r =>
      obtain ⟨a,t⟩ := t
      have h : Finsupp.single (a,t) r = prepend a (Finsupp.single t r) := by simp [prepend]
      rw [h, step, map_sub, step, ih, map_zero, sub_zero, sub_self]
theorem OMA.solution : type_of% @OMA.S_mo_331681.main := by
  intro k B C _ _ _ π hp c
  obtain ⟨b,hb⟩ := hp c
  let a : {b : B // π b = c} := ⟨b,hb⟩
  constructor
  · intro x
    refine ⟨prepend a x, ?_⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t r => cases t; simp [boundary, prepend]
  · intro n
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact compzero n y
    · intro hx
      change boundary n x = 0 at hx
      exact ⟨prepend a x, by rw [step, hx, map_zero, sub_zero]⟩
