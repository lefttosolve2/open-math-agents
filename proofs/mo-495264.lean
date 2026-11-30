import OMAStatements.S_mo_495264
import Mathlib

-- Part 1: `Cyc a 0` always holds, so `φ y a := mem y a` gives `a = b`.
-- Part 2 (Jeřábek): use `φ y a := mem y a ∨ ¬ Cyc a (p * q)`; cycles can be repeated.

namespace OMA.P495264

open OMA.S_mo_495264

theorem cyc_zero {A : Type} (mem : A → A → Prop) (a : A) : Cyc mem a 0 :=
  ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem cyc_add {A : Type} {mem : A → A → Prop} {a : A} {m p : ℕ}
    (hm : Cyc mem a m) (hp : Cyc mem a p) : Cyc mem a (m + p) := by
  obtain ⟨y, hy0, hym, hys⟩ := hm
  obtain ⟨x, hx0, hxp, hxs⟩ := hp
  refine ⟨fun i => if i ≤ m then y i else x (i - m), ?_, ?_, ?_⟩
  · simp [hy0]
  · by_cases h : p = 0
    · subst h; simp [hym]
    · simp only [show ¬ (m + p ≤ m) by omega, if_false, Nat.add_sub_cancel_left, hxp]
  · intro i hi
    have key : ∀ j, m ≤ j → (if j ≤ m then y j else x (j - m)) = x (j - m) := by
      intro j hj
      by_cases h : j ≤ m
      · have : j = m := le_antisymm h hj
        subst this; simp [hym, hx0]
      · simp [h]
    by_cases h : i < m
    · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, if_true]
      exact hys i h
    · show mem (if i ≤ m then y i else x (i - m)) (if i + 1 ≤ m then y (i + 1) else x (i + 1 - m))
      rw [key i (by omega), key (i + 1) (by omega)]
      have := hxs (i - m) (by omega)
      rwa [show i - m + 1 = i + 1 - m by omega] at this

theorem cyc_mul {A : Type} {mem : A → A → Prop} {a : A} {p : ℕ}
    (hp : Cyc mem a p) (k : ℕ) : Cyc mem a (k * p) := by
  induction k with
  | zero => simpa using cyc_zero mem a
  | succ k ih => rw [Nat.succ_mul]; exact cyc_add ih hp

end OMA.P495264

open OMA.P495264 OMA.S_mo_495264 in
theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  refine ⟨fun h a b => ?_, fun hU hS a b ⟨p, hp1, hpa⟩ ⟨q, hq1, hqb⟩ => ?_⟩
  · exact h (fun y a => mem y a) (fun a _ => cyc_zero mem a) a b (fun _ => Iff.rfl)
      (fun _ => Iff.rfl)
  · classical
    have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.2 (by positivity)
    refine hS (p * q) hn (fun y a => mem y a ∨ ¬ Cyc mem a (p * q)) ?_ a b ?_ ?_
    · intro c hc
      by_contra hnc
      obtain ⟨y, hy⟩ := hU c
      exact hy ((hc y).2 (Or.inr hnc))
    · have : Cyc mem a (p * q) := by rw [Nat.mul_comm]; exact cyc_mul hpa q
      intro y; simp [this]
    · have : Cyc mem b (p * q) := cyc_mul hqb p
      intro y; simp [this]
