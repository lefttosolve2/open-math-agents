import OMAStatements.S_mo_513051
import Mathlib

/-!
The recursive sum is identified with a Finset sum over Fin k. Pairing with the
section class reads off the fiber coefficient and pairing with each exceptional
class reads off the corresponding coefficient, so numerical equivalence is equality.
A combination of multiples of the fiber class has zero exceptional coordinates,
which excludes nonzero multiples of E_i and F'_i. The conic facts are direct.
-/

open OMA.S_mo_513051 in
theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  have hS : ∀ (k : Nat) (f : Fin k → Int), sumInt k f = ∑ i, f i := by
    intro k
    induction k with
    | zero =>
      intro f
      show (0 : Int) = _
      simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_succ]
      show f 0 + sumInt n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = _
      rw [ih]
      rfl
  have hL : ∀ (k : Nat) (i : Fin k) (c : Fin k → Int) (a : Int),
      sumInt k (fun j => (if j = i then a else 0) * c j) = a * c i := by
    intro k i c a
    rw [hS]
    simp
  have hZ : ∀ (k : Nat) (c : Fin k → Int), sumInt k (fun j => 0 * c j) = 0 := by
    intro k c
    rw [hS]
    simp
  have hpair1 : ∀ (k : Nat) (γ : RelCycle k),
      interPair k γ ⟨1, 0, fun _ => 0⟩ = γ.f := by
    intro k γ
    simp [interPair, hS]
  have hpair2 : ∀ (k : Nat) (γ : RelCycle k) (i : Fin k),
      interPair k γ ⟨0, 0, fun j => if j = i then 1 else 0⟩ = - γ.e i := by
    intro k γ i
    simp [interPair, hS]
  have hpart1 : ∀ (k : Nat) (γ1 γ2 : RelCycle k), numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
    intro k γ1 γ2
    constructor
    · intro h
      have h1 := h ⟨1, 0, fun _ => 0⟩
      rw [hpair1, hpair1] at h1
      have h2 : ∀ i, γ1.e i = γ2.e i := by
        intro i
        have h3 := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
        rw [hpair2, hpair2] at h3
        exact neg_inj.mp h3
      obtain ⟨f1, e1⟩ := γ1
      obtain ⟨f2, e2⟩ := γ2
      rw [RelCycle.mk.injEq]
      exact ⟨h1, funext h2⟩
    · rintro rfl D
      rfl
  refine ⟨hpart1, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro k i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e : (fun j : Fin k => (if j = i then (1 : Int) else 0) + (if j = i then -1 else 0)) =
          fun _ => 0 := by
        funext j
        split_ifs <;> rfl
      exact congrArg (RelCycle.mk 1) e
    · show (0 : Int) * 0 - sumInt k
        (fun j => (if j = i then 1 else 0) * (if j = i then 1 else 0)) = -1
      rw [hL]
      simp
    · show (1 : Int) * 0 - sumInt k
        (fun j => (if j = i then -1 else 0) * (if j = i then -1 else 0)) = -1
      rw [hL]
      simp
    · show (0 : Int) * 0 - sumInt k
        (fun j => (if j = i then 1 else 0) * (if j = i then -1 else 0)) = 1
      rw [hL]
      simp
    · show (1 : Int) * 0 - sumInt k (fun _ => 0 * 0) = 0
      rw [hZ k (fun _ => 0)]
      simp
    · show (1 : Int) * 0 - sumInt k (fun j => 0 * (if j = i then 1 else 0)) = 0
      rw [hZ]
      simp
    · show (1 : Int) * 0 - sumInt k (fun j => 0 * (if j = i then -1 else 0)) = 0
      rw [hZ]
      simp
    · show (1 : Int) * 1 - sumInt k (fun _ => 0 * 0) = 1
      rw [hZ k (fun _ => 0)]
      simp
  · intro k i m a C hC d hd
    have hlin : ∀ (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k),
        (∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) →
        ∀ j, (RelCycle.linComb k m a C).e j = 0 := by
      intro m
      induction m with
      | zero =>
        intro a C _ j
        rfl
      | succ m ih =>
        intro a C hC j
        obtain ⟨n, hn⟩ := hC 0
        have ih' := ih (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j' => hC _) j
        show a 0 * (C 0).e j + (RelCycle.linComb k m
          (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).e j = 0
        rw [ih', hn]
        show a 0 * (n * 0) + 0 = 0
        ring
    constructor
    · intro h
      have h' := congrArg (fun γ => γ.e i) ((hpart1 k _ _).mp h)
      have h'' : d * (if i = i then 1 else 0) = (RelCycle.linComb k m a C).e i := h'
      rw [hlin m a C hC i, if_pos rfl, mul_one] at h''
      exact hd h''
    · intro h
      have h' := congrArg (fun γ => γ.e i) ((hpart1 k _ _).mp h)
      have h'' : d * (if i = i then -1 else 0) = (RelCycle.linComb k m a C).e i := h'
      rw [hlin m a C hC i, if_pos rfl] at h''
      exact hd (by linarith)
  · intro u v w t ht _ hv hu hw
    refine ⟨hu, hv, ?_⟩
    rcases mul_eq_zero.mp hw with h | h
    · rcases mul_eq_zero.mp h with h2 | h2
      · omega
      · exact absurd h2 ht
    · exact h
  · intro u v w
    show u * v - 0 * (w * w) = 0 ↔ u = 0 ∨ v = 0
    rw [zero_mul, sub_zero]
    exact mul_eq_zero
