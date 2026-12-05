import OMAStatements.S_mo_50572
import Mathlib

namespace OMA.S_mo_50572

def nxt (v : Fin 3) (b : Bool) : Fin 3 :=
  if v = 0 then (if b then 1 else 0) else if v = 1 then (if b then 2 else 0) else 2

noncomputable def G0 : SwitchGraph (Fin 3) where
  edges := fun v => {nxt v false, nxt v true}
  weights := fun x y => if y = nxt x true then 1 else 0
  switches := {0, 1}
  next := nxt
  target := 2
  weights_nonneg := by
    intro x y
    split_ifs
    · exact zero_le_one
    · exact le_refl _
  weights_zero := by
    intro x y h
    have hy : y ≠ nxt x true := by
      rintro rfl
      exact h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact if_neg hy
  weights_sum := by
    intro x
    simp
  target_edges := by decide
  target_not_switch := by decide
  switch_edges := by decide

noncomputable def pZero : Policy (Fin 3) :=
  fun _ => ⟨0, Set.mem_Icc.mpr ⟨le_refl _, zero_le_one⟩⟩

noncomputable def pOne : Policy (Fin 3) :=
  fun _ => ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_refl _⟩⟩

theorem zero0 (p : Policy (Fin 3)) : hitWithin G0 p 0 0 = 0 := by
  rw [hitWithin, if_neg (show ¬ (0 : Fin 3) = G0.target by decide)]

theorem zero1 (p : Policy (Fin 3)) : hitWithin G0 p 0 1 = 0 := by
  rw [hitWithin, if_neg (show ¬ (1 : Fin 3) = G0.target by decide)]

theorem two (p : Policy (Fin 3)) (n : ℕ) : hitWithin G0 p n 2 = 1 := by
  cases n with
  | zero => rw [hitWithin, if_pos (show (2 : Fin 3) = G0.target from rfl)]
  | succ n => rw [hitWithin, if_pos (show (2 : Fin 3) = G0.target from rfl)]

theorem step0 (p : Policy (Fin 3)) (n : ℕ) :
    hitWithin G0 p (n + 1) 0 =
      (1 - (p 0 : ℝ)) * hitWithin G0 p n 0 + (p 0 : ℝ) * hitWithin G0 p n 1 := by
  have hf : G0.next 0 false = 0 := rfl
  have ht : G0.next 0 true = 1 := rfl
  rw [hitWithin, if_neg (show ¬ (0 : Fin 3) = G0.target by decide),
    if_pos (show (0 : Fin 3) ∈ G0.switches by decide), hf, ht]

theorem step1 (p : Policy (Fin 3)) (n : ℕ) :
    hitWithin G0 p (n + 1) 1 =
      (1 - (p 1 : ℝ)) * hitWithin G0 p n 0 + (p 1 : ℝ) * hitWithin G0 p n 2 := by
  have hf : G0.next 1 false = 0 := rfl
  have ht : G0.next 1 true = 2 := rfl
  rw [hitWithin, if_neg (show ¬ (1 : Fin 3) = G0.target by decide),
    if_pos (show (1 : Fin 3) ∈ G0.switches by decide), hf, ht]

theorem reach_zero_a (p : Policy (Fin 3)) (h : (p 0 : ℝ) = 0) : reach G0 p 0 = 0 := by
  have key : ∀ n, hitWithin G0 p n 0 = 0 := by
    intro n
    induction n with
    | zero => exact zero0 p
    | succ n ih =>
      rw [step0, ih, h]
      ring
  show (⨆ n : ℕ, hitWithin G0 p n 0) = 0
  rw [show (fun n => hitWithin G0 p n 0) = fun _ => (0 : ℝ) from funext key]
  exact ciSup_const

theorem reach_zero_b (p : Policy (Fin 3)) (h : (p 1 : ℝ) = 0) : reach G0 p 0 = 0 := by
  have key : ∀ n, hitWithin G0 p n 0 = 0 ∧ hitWithin G0 p n 1 = 0 := by
    intro n
    induction n with
    | zero => exact ⟨zero0 p, zero1 p⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [step0, ih.1, ih.2]
        ring
      · rw [step1, ih.1, h]
        ring
  show (⨆ n : ℕ, hitWithin G0 p n 0) = 0
  rw [show (fun n => hitWithin G0 p n 0) = fun _ => (0 : ℝ) from funext fun n => (key n).1]
  exact ciSup_const

theorem reach_one : 0 < reach G0 pOne 0 := by
  have b1 : ∀ n, hitWithin G0 pOne n 1 ≤ 1 := by
    intro n
    cases n with
    | zero =>
      rw [zero1]
      exact zero_le_one
    | succ n =>
      rw [step1, two]
      show (1 - (1 : ℝ)) * _ + (1 : ℝ) * 1 ≤ 1
      norm_num
  have b0 : ∀ n, hitWithin G0 pOne n 0 ≤ 1 := by
    intro n
    cases n with
    | zero =>
      rw [zero0]
      exact zero_le_one
    | succ n =>
      rw [step0]
      show (1 - (1 : ℝ)) * hitWithin G0 pOne n 0 + (1 : ℝ) * hitWithin G0 pOne n 1 ≤ 1
      have e : (1 - (1 : ℝ)) * hitWithin G0 pOne n 0 + (1 : ℝ) * hitWithin G0 pOne n 1 =
          hitWithin G0 pOne n 1 := by ring
      rw [e]
      exact b1 n
  have h2 : hitWithin G0 pOne 2 0 = 1 := by
    have e1 : hitWithin G0 pOne 2 0 =
        (1 - (1 : ℝ)) * hitWithin G0 pOne 1 0 + (1 : ℝ) * hitWithin G0 pOne 1 1 :=
      step0 pOne 1
    have e2 : hitWithin G0 pOne 1 1 =
        (1 - (1 : ℝ)) * hitWithin G0 pOne 0 0 + (1 : ℝ) * hitWithin G0 pOne 0 2 :=
      step1 pOne 0
    rw [e1, e2, two]
    ring
  have hb : BddAbove (Set.range fun n => hitWithin G0 pOne n 0) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact b0 n⟩
  have h3 : hitWithin G0 pOne 2 0 ≤ ⨆ n : ℕ, hitWithin G0 pOne n 0 := le_ciSup hb 2
  show 0 < ⨆ n : ℕ, hitWithin G0 pOne n 0
  linarith

theorem hsw : ∀ x : Fin 3, x ∈ G0.switches → x = 0 ∨ x = 1 := by decide

end OMA.S_mo_50572

open OMA.S_mo_50572 in
theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  refine ⟨Fin 3, _, _, G0, 0, ?_, pZero, pOne, ?_, ?_⟩
  · intro x
    have e01 : (1 : Fin 3) ∈ G0.edges 0 := by decide
    have e12 : (2 : Fin 3) ∈ G0.edges 1 := by decide
    have key : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases key x with rfl | rfl | rfl
    · exact ⟨Relation.ReflTransGen.refl,
        Relation.ReflTransGen.tail (Relation.ReflTransGen.single e01) e12⟩
    · exact ⟨Relation.ReflTransGen.single e01, Relation.ReflTransGen.single e12⟩
    · exact ⟨Relation.ReflTransGen.tail (Relation.ReflTransGen.single e01) e12,
        Relation.ReflTransGen.refl⟩
  · intro x hx p' hp'
    have h1 := reach_zero_a pZero rfl
    have h0 : reach G0 p' 0 = 0 := by
      rcases hsw x hx with rfl | rfl
      · apply reach_zero_b
        exact congrArg Subtype.val (hp' 1 (by decide) (by decide))
      · apply reach_zero_a
        exact congrArg Subtype.val (hp' 0 (by decide) (by decide))
    exact le_of_eq (h0.trans h1.symm)
  · have h1 := reach_zero_a pZero rfl
    rw [h1]
    exact reach_one
