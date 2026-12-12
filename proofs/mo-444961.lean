import OMAStatements.S_mo_444961
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.FinRange

open OMA.S_mo_444961

namespace OMA.P_mo_444961

def mask : List Nat → Nat
  | [] => 0
  | a :: A => 2 ^ a ||| mask A

theorem mask_bit (A : List Nat) (i : Nat) :
    (mask A).testBit i = true ↔ i ∈ A := by
  induction A with
  | nil => simp [mask]
  | cons a A ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true_iff,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem bound (L : List Nat) : ∃ k : Nat, ∀ i ∈ L, i < k := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max a k + 1, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · subst i
      exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact (hk i h).trans (Nat.lt_succ_of_le (le_max_right _ _))

theorem edge_bit {x i : Nat} (h : i < x) :
    radoEdge x i ↔ x.testBit i = true := by
  simp [radoEdge, Nat.not_lt_of_ge (Nat.le_of_lt h), h]

theorem fresh (A : List Nat) (k : Nat) :
    ∃ x : Nat, ∀ i < k, i < x ∧ (radoEdge x i ↔ i ∈ A) := by
  refine ⟨2 ^ k ||| mask A, ?_⟩
  intro i hi
  have hx : i < 2 ^ k ||| mask A :=
    (hi.trans Nat.lt_two_pow_self).trans_le Nat.left_le_or
  refine ⟨hx, (edge_bit hx).trans ?_⟩
  rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne (Nat.ne_of_gt hi), Bool.false_or]
  exact mask_bit A i

theorem extend (A B : List Nat) (h : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  obtain ⟨k, hk⟩ := bound (A ++ B)
  obtain ⟨x, hx⟩ := fresh A k
  refine ⟨x, ?_, ?_⟩
  · intro a ha
    exact (hx a (hk a (List.mem_append.mpr (Or.inl ha)))).2.mpr ha
  · intro b hb he
    have ha := (hx b (hk b (List.mem_append.mpr (Or.inr hb)))).2.mp he
    exact h b ha hb

theorem cross (seq : Nat → Nat × Nat) (h : IsPairIndiscernible seq)
    (hd : (seq 0).1 ≠ (seq 0).2) (i j : Nat) : (seq i).1 ≠ (seq j).2 := by
  intro hij
  have diag (k : Nat) : (seq k).1 ≠ (seq k).2 := fun e => hd ((h.2 k 0).mp e)
  rcases lt_trichotomy i j with lt | eq | gt
  · have all (a b : Nat) (hab : a < b) : (seq a).1 = (seq b).2 :=
      (h.1 i j a b lt hab).2.2.1.mp hij
    exact diag 1 ((all 1 2 (by decide)).trans
      ((all 0 2 (by decide)).symm.trans (all 0 1 (by decide))))
  · subst j
    exact diag i hij
  · have all (a b : Nat) (hab : a < b) : (seq a).2 = (seq b).1 :=
      (h.1 j i a b gt hab).2.2.2.mp hij.symm
    exact diag 1 ((all 0 1 (by decide)).symm.trans
      ((all 0 2 (by decide)).trans (all 1 2 (by decide)).symm))

theorem symm_edge (u v : Nat) : radoEdge u v ↔ radoEdge v u := by
  exact or_comm

theorem swap_eval (M : List Nat) (a b : Nat) (ha : ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m)
    (hb : ∀ m ∈ M, b ≠ m ∧ ¬ radoEdge b m) (θ : GraphFormula2) (h : paramsIn M θ) :
    evalFormula2 θ (a, b) ↔ evalFormula2 θ (b, a) := by
  induction θ with
  | varEq => exact eq_comm
  | varEdge => exact symm_edge a b
  | eqParam1 m => simpa [evalFormula2, (ha m h).1, (hb m h).1]
  | eqParam2 m => simpa [evalFormula2, (ha m h).1, (hb m h).1]
  | edgeParam1 m => simpa [evalFormula2, (ha m h).2, (hb m h).2]
  | edgeParam2 m => simpa [evalFormula2, (ha m h).2, (hb m h).2]
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ h.1) (ihψ h.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ h.1) (ihψ h.2)

end OMA.P_mo_444961

open OMA.P_mo_444961

theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨symm_edge, fun u => by simp [radoEdge], extend, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Fin.val, ?_⟩
    intro S
    let A := ((List.finRange n).filter S).map Fin.val
    obtain ⟨b, hb⟩ := fresh A n
    refine ⟨b, fun i => (symm_edge i.val b).trans ((hb i.val i.isLt).2.trans ?_)⟩
    simp only [A, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨fun ⟨j, hj, he⟩ => Fin.ext he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  · intro seq h hd I
    let A := I.map (fun i => (seq i).1)
    let B := I.map (fun i => (seq i).2)
    have disj : ∀ a ∈ A, a ∉ B := by
      intro a ha hb
      obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hb
      exact cross seq h hd i j (hi.trans hj.symm)
    obtain ⟨x, hxA, hxB⟩ := extend A B disj
    exact ⟨x, fun i hi => ⟨hxA _ (List.mem_map_of_mem hi), hxB _ (List.mem_map_of_mem hi)⟩⟩
  · intro M
    obtain ⟨k, hk⟩ := bound M
    obtain ⟨a, ha⟩ := fresh [] k
    obtain ⟨b, hb⟩ := fresh [] (max a k + 1)
    have hab : a < b := (hb a (Nat.lt_succ_of_le (le_max_left _ _))).1
    have ham (m : Nat) (hm : m ∈ M) : a ≠ m ∧ ¬ radoEdge a m :=
      ⟨(ha m (hk m hm)).1.ne.symm, fun e => List.not_mem_nil ((ha m (hk m hm)).2.mp e)⟩
    have hbm (m : Nat) (hm : m ∈ M) : b ≠ m ∧ ¬ radoEdge b m := by
      have h := hb m ((hk m hm).trans (Nat.lt_succ_of_le (le_max_right _ _)))
      exact ⟨h.1.ne.symm, fun e => List.not_mem_nil (h.2.mp e)⟩
    refine ⟨(a, b), hab.ne, ?_⟩
    intro θ hθ hd
    exact ⟨(a, b), (b, a), hd, (swap_eval M a b ham hbm θ hθ).mp hd,
      fun x hx => hx.2.2 hx.1.1⟩
