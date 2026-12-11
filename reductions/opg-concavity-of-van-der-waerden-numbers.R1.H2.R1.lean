import OMAReductions.R_opg_concavity_of_van_der_waerden_numbers_R1
import Mathlib

/-!
The initial fourth-column comparisons are certified by finite Boolean
arithmetic-progression searches. The upper certificates use checked LRAT
refutations, and the lower certificates are explicit avoiding colorings.
Hales–Jewett supplies the uniform finite witness needed to use the infimum
in the definition of the right-hand threshold. The comparison range is
from the mixed tables of Landman, Robertson and Culver (arXiv:math/0507019)
and the original REGS problem table.
-/

namespace OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R1

open OMA.S_opg_concavity_of_van_der_waerden_numbers
open OMA.R_opg_concavity_of_van_der_waerden_numbers_R1

private lemma progression_finitely_forced (k l : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ color : ℕ → Bool,
      hasProgression color n k true ∨ hasProgression color n l false := by
  classical
  let m := max k l
  obtain ⟨I, _, hI⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin m) Bool
  refine ⟨1 + ∑ _ : I, m, by omega, fun color => ?_⟩
  obtain ⟨L, c, hL⟩ := hI (fun x => color (1 + ∑ i, (x i).val))
  let A : Finset I := Finset.univ.filter fun i => L.idxFun i = none
  let start := 1 + ∑ i ∈ Aᶜ, ((L.idxFun i).map Fin.val).getD 0
  have hA : 0 < A.card := by
    obtain ⟨i, hi⟩ := L.proper
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hterm (i : ℕ) (hi : i < m) :
      start + i * A.card ≤ 1 + ∑ _ : I, m ∧ color (start + i * A.card) = c := by
    let u : Fin m := ⟨i, hi⟩
    have heq : start + i * A.card = 1 + ∑ j, (L u j).val := by
      rw [← Finset.sum_add_sum_compl A]
      have hS : ∑ j ∈ A, (L u j).val = i * A.card := by
        calc
          _ = ∑ _j ∈ A, i := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [L.apply_none u j (Finset.mem_filter.mp hj).2]
          _ = _ := by simp [Nat.mul_comm]
      have hT : ∑ j ∈ Aᶜ, (L u j).val = ∑ j ∈ Aᶜ, ((L.idxFun j).map Fin.val).getD 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        cases he : L.idxFun j with
        | none => exact False.elim (Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
        | some a => simp [he]
      rw [hS, hT]
      unfold start
      omega
    rw [heq]
    exact ⟨Nat.add_le_add_left (Finset.sum_le_sum fun j _ => (L u j).isLt.le) 1, hL u⟩
  cases c
  · right
    exact ⟨start, A.card, by dsimp [start]; omega, hA,
      fun i hi => hterm i (hi.trans_le (Nat.le_max_right _ _))⟩
  · left
    exact ⟨start, A.card, by dsimp [start]; omega, hA,
      fun i hi => hterm i (hi.trans_le (Nat.le_max_left _ _))⟩

private lemma progression_reflect (color : ℕ → Bool) (n len : ℕ) (h : 2 ≤ len) (c : Bool) :
    ((List.range' 1 n).any fun s => ((List.range' 1 ((n - s) / (len - 1))).any fun d =>
      (List.range' 0 len).all fun i => color (s + i * d) == c)) = true ↔
    hasProgression color n len c := by
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range'_1, beq_iff_eq, Nat.zero_add]
  constructor
  · rintro ⟨s, hs, d, hd, happ⟩
    have hden : 0 < len - 1 := by omega
    have hd' : d ≤ (n - s) / (len - 1) := by omega
    have hmul := (Nat.le_div_iff_mul_le hden).mp hd'
    refine ⟨s, d, by omega, by omega, fun i hi => ⟨?_, happ i ⟨Nat.zero_le _, hi⟩⟩⟩
    have hsmall := Nat.mul_le_mul_right d (show i ≤ len - 1 by omega)
    rw [Nat.mul_comm d] at hmul
    omega
  · rintro ⟨s, d, hs, hd, happ⟩
    have hlast := (happ (len - 1) (by omega)).1
    have hds : d ≤ (n - s) / (len - 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm d]
      omega
    exact ⟨s, by omega, d, by omega, fun i hi => (happ i hi.2).2⟩

private def progressionClauses (n len : ℕ) (c : Bool) :
    List (Std.Sat.CNF.Clause ℕ) :=
  (List.range' 1 n).flatMap fun s =>
    (List.range' 1 ((n - s) / (len - 1))).map fun d =>
      (List.range' 0 len).map fun i => (s + i * d - 1, !c)

private def progressionCNF (n k l : ℕ) : Std.Sat.CNF ℕ :=
  ⟨(progressionClauses n k true ++ progressionClauses n l false).toArray⟩

private lemma clause_satisfied {color : ℕ → Bool} {n len : ℕ} {c : Bool}
    (hlen : 2 ≤ len) (h : ¬ hasProgression color n len c)
    {clause : Std.Sat.CNF.Clause ℕ} (hm : clause ∈ progressionClauses n len c) :
    clause.eval (fun i => color (i + 1)) = true := by
  simp only [progressionClauses, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨s, hs, d, hd, rfl⟩ := hm
  have hspos : 1 ≤ s := (List.mem_range'_1.mp hs).1
  have hsome : ∃ i ∈ List.range' 0 len, color (s + i * d) ≠ c := by
    by_contra hnone
    apply h
    apply (progression_reflect color n len hlen c).mp
    simp only [List.any_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨s, hs, d, hd, fun i hi => not_not.mp (fun hn => hnone ⟨i, hi, hn⟩)⟩
  obtain ⟨i, hi, hc⟩ := hsome
  apply List.any_eq_true.mpr
  refine ⟨(s + i * d - 1, !c), List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
  change (color (s + i * d - 1 + 1) == !c) = true
  rw [show s + i * d - 1 + 1 = s + i * d by omega, beq_iff_eq]
  cases c <;> cases hci : color (s + i * d) <;> simp_all

private lemma certificate_upper {n k l : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hu : (progressionCNF n k l).Unsat) : w k l ≤ n := by
  apply w_le hn
  intro color
  by_contra h
  push Not at h
  have hs : (progressionCNF n k l).eval (fun i => color (i + 1)) = true := by
    simp only [Std.Sat.CNF.eval, progressionCNF, List.all_toArray, List.all_eq_true,
      List.mem_append]
    intro clause hm
    exact hm.elim (clause_satisfied hk h.1) (clause_satisfied hl h.2)
  exact Bool.noConfusion (hs.symm.trans (hu (fun i => color (i + 1))))

private lemma bit_certificate_lower {m k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (bits : BitVec (m + 1))
    (hK : ((List.range' 1 m).any fun s => ((List.range' 1 ((m - s) / (k - 1))).any fun d =>
        (List.range' 0 k).all fun i => bits.getLsbD (s + i * d) == true)) = false)
    (hL : ((List.range' 1 m).any fun s => ((List.range' 1 ((m - s) / (l - 1))).any fun d =>
        (List.range' 0 l).all fun i => bits.getLsbD (s + i * d) == false)) = false) :
    m + 1 ≤ w k l := by
  obtain ⟨n, hn, hforce⟩ := progression_finitely_forced k l
  by_contra hle
  have hw : w k l ≤ m := by omega
  have grow (len : ℕ) (c : Bool) (hP : hasProgression bits.getLsbD (w k l) len c) :
      hasProgression bits.getLsbD m len c := by
    obtain ⟨s, d, hs, hd, happ⟩ := hP
    exact ⟨s, d, hs, hd, fun i hi => ⟨(happ i hi).1.trans hw, (happ i hi).2⟩⟩
  rcases (w_mem hn hforce).2 bits.getLsbD with hP | hP
  · have := (progression_reflect _ m k hk true).mpr (grow k true hP)
    rw [hK] at this
    contradiction
  · have := (progression_reflect _ m l hl false).mpr (grow l false hP)
    rw [hL] at this
    contradiction

private abbrev Clause := Std.Sat.CNF.Clause ℕ

private inductive Satisfied (color : ℕ → Bool) : List Clause → Prop
  | nil : Satisfied color []
  | cons {clause : Clause} {rest : List Clause} :
      clause.eval color = true → Satisfied color rest → Satisfied color (clause :: rest)

private def rupConflict (falses : Clause) : List Clause → Bool
  | [] => false
  | clause :: rest =>
    match clause.filter (fun l => !falses.contains l) with
    | [] => true
    | [l] => rupConflict ((l.1, !l.2) :: falses) rest
    | _ => false

private lemma rupConflict_sound {color : ℕ → Bool} {hints : List Clause}
    (ht : Satisfied color hints) {falses : Clause}
    (hf : ∀ l ∈ falses, color l.1 ≠ l.2)
    (hr : rupConflict falses hints = true) : False := by
  induction ht generalizing falses with
  | nil => simp [rupConflict] at hr
  | @cons clause rest hc _ ih =>
    simp only [rupConflict] at hr
    obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp hc
    have heq : color l.1 = l.2 := beq_iff_eq.mp hval
    have hm : l ∈ clause.filter (fun l => !falses.contains l) :=
      List.mem_filter.mpr ⟨hl, by simpa using fun hmem : l ∈ falses => hf l hmem heq⟩
    split at hr
    next he =>
      rw [he] at hm
      exact List.not_mem_nil hm
    next unit he =>
      rw [he, List.mem_singleton] at hm
      subst unit
      apply ih (falses := (l.1, !l.2) :: falses) _ hr
      intro x hx
      rcases List.mem_cons.mp hx with hxe | hx
      · subst x
        change color l.1 ≠ !l.2
        rw [heq]
        cases l.2 <;> decide
      · exact hf x hx
    · contradiction

private lemma rupStep {color : ℕ → Bool} {clause : Clause} {hints : List Clause}
    (hs : Satisfied color hints) (hr : rupConflict clause hints = true) :
    clause.eval color = true := by
  by_contra hn
  apply rupConflict_sound hs (falses := clause) _ hr
  intro l hl he
  exact hn (List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr he⟩)

private lemma originalClause {n k l : ℕ} {color : ℕ → Bool}
    (hs : (progressionCNF n k l).eval color = true) (index : ℕ) {clause : Clause}
    (hi : (progressionCNF n k l).clauses[index]? = some clause) :
    clause.eval color = true :=
  Array.all_eq_true'.mp hs clause (Array.mem_of_getElem? hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private lemma forces_22 : (progressionCNF 22 5 3).Unsat := by
  intro color
  by_contra hn
  have hsat : (progressionCNF 22 5 3).eval color = true := by
    cases he : (progressionCNF 22 5 3).eval color <;> simp_all
  have c1 : Std.Sat.CNF.Clause.eval color [(0, false), (1, false), (2, false), (3, false), (4, false)] = true :=
    originalClause hsat 0 rfl
  have c2 : Std.Sat.CNF.Clause.eval color [(0, false), (2, false), (4, false), (6, false), (8, false)] = true :=
    originalClause hsat 1 rfl
  have c3 : Std.Sat.CNF.Clause.eval color [(0, false), (3, false), (6, false), (9, false), (12, false)] = true :=
    originalClause hsat 2 rfl
  have c4 : Std.Sat.CNF.Clause.eval color [(0, false), (4, false), (8, false), (12, false), (16, false)] = true :=
    originalClause hsat 3 rfl
  have c5 : Std.Sat.CNF.Clause.eval color [(0, false), (5, false), (10, false), (15, false), (20, false)] = true :=
    originalClause hsat 4 rfl
  have c6 : Std.Sat.CNF.Clause.eval color [(1, false), (2, false), (3, false), (4, false), (5, false)] = true :=
    originalClause hsat 5 rfl
  have c7 : Std.Sat.CNF.Clause.eval color [(1, false), (3, false), (5, false), (7, false), (9, false)] = true :=
    originalClause hsat 6 rfl
  have c8 : Std.Sat.CNF.Clause.eval color [(1, false), (4, false), (7, false), (10, false), (13, false)] = true :=
    originalClause hsat 7 rfl
  have c9 : Std.Sat.CNF.Clause.eval color [(1, false), (5, false), (9, false), (13, false), (17, false)] = true :=
    originalClause hsat 8 rfl
  have c10 : Std.Sat.CNF.Clause.eval color [(1, false), (6, false), (11, false), (16, false), (21, false)] = true :=
    originalClause hsat 9 rfl
  have c12 : Std.Sat.CNF.Clause.eval color [(2, false), (4, false), (6, false), (8, false), (10, false)] = true :=
    originalClause hsat 11 rfl
  have c13 : Std.Sat.CNF.Clause.eval color [(2, false), (5, false), (8, false), (11, false), (14, false)] = true :=
    originalClause hsat 12 rfl
  have c14 : Std.Sat.CNF.Clause.eval color [(2, false), (6, false), (10, false), (14, false), (18, false)] = true :=
    originalClause hsat 13 rfl
  have c16 : Std.Sat.CNF.Clause.eval color [(3, false), (5, false), (7, false), (9, false), (11, false)] = true :=
    originalClause hsat 15 rfl
  have c17 : Std.Sat.CNF.Clause.eval color [(3, false), (6, false), (9, false), (12, false), (15, false)] = true :=
    originalClause hsat 16 rfl
  have c18 : Std.Sat.CNF.Clause.eval color [(3, false), (7, false), (11, false), (15, false), (19, false)] = true :=
    originalClause hsat 17 rfl
  have c19 : Std.Sat.CNF.Clause.eval color [(4, false), (5, false), (6, false), (7, false), (8, false)] = true :=
    originalClause hsat 18 rfl
  have c20 : Std.Sat.CNF.Clause.eval color [(4, false), (6, false), (8, false), (10, false), (12, false)] = true :=
    originalClause hsat 19 rfl
  have c21 : Std.Sat.CNF.Clause.eval color [(4, false), (7, false), (10, false), (13, false), (16, false)] = true :=
    originalClause hsat 20 rfl
  have c22 : Std.Sat.CNF.Clause.eval color [(4, false), (8, false), (12, false), (16, false), (20, false)] = true :=
    originalClause hsat 21 rfl
  have c23 : Std.Sat.CNF.Clause.eval color [(5, false), (6, false), (7, false), (8, false), (9, false)] = true :=
    originalClause hsat 22 rfl
  have c24 : Std.Sat.CNF.Clause.eval color [(5, false), (7, false), (9, false), (11, false), (13, false)] = true :=
    originalClause hsat 23 rfl
  have c25 : Std.Sat.CNF.Clause.eval color [(5, false), (8, false), (11, false), (14, false), (17, false)] = true :=
    originalClause hsat 24 rfl
  have c26 : Std.Sat.CNF.Clause.eval color [(5, false), (9, false), (13, false), (17, false), (21, false)] = true :=
    originalClause hsat 25 rfl
  have c27 : Std.Sat.CNF.Clause.eval color [(6, false), (7, false), (8, false), (9, false), (10, false)] = true :=
    originalClause hsat 26 rfl
  have c28 : Std.Sat.CNF.Clause.eval color [(6, false), (8, false), (10, false), (12, false), (14, false)] = true :=
    originalClause hsat 27 rfl
  have c29 : Std.Sat.CNF.Clause.eval color [(6, false), (9, false), (12, false), (15, false), (18, false)] = true :=
    originalClause hsat 28 rfl
  have c30 : Std.Sat.CNF.Clause.eval color [(7, false), (8, false), (9, false), (10, false), (11, false)] = true :=
    originalClause hsat 29 rfl
  have c31 : Std.Sat.CNF.Clause.eval color [(7, false), (9, false), (11, false), (13, false), (15, false)] = true :=
    originalClause hsat 30 rfl
  have c32 : Std.Sat.CNF.Clause.eval color [(7, false), (10, false), (13, false), (16, false), (19, false)] = true :=
    originalClause hsat 31 rfl
  have c33 : Std.Sat.CNF.Clause.eval color [(8, false), (9, false), (10, false), (11, false), (12, false)] = true :=
    originalClause hsat 32 rfl
  have c34 : Std.Sat.CNF.Clause.eval color [(8, false), (10, false), (12, false), (14, false), (16, false)] = true :=
    originalClause hsat 33 rfl
  have c35 : Std.Sat.CNF.Clause.eval color [(8, false), (11, false), (14, false), (17, false), (20, false)] = true :=
    originalClause hsat 34 rfl
  have c36 : Std.Sat.CNF.Clause.eval color [(9, false), (10, false), (11, false), (12, false), (13, false)] = true :=
    originalClause hsat 35 rfl
  have c37 : Std.Sat.CNF.Clause.eval color [(9, false), (11, false), (13, false), (15, false), (17, false)] = true :=
    originalClause hsat 36 rfl
  have c38 : Std.Sat.CNF.Clause.eval color [(9, false), (12, false), (15, false), (18, false), (21, false)] = true :=
    originalClause hsat 37 rfl
  have c39 : Std.Sat.CNF.Clause.eval color [(10, false), (11, false), (12, false), (13, false), (14, false)] = true :=
    originalClause hsat 38 rfl
  have c40 : Std.Sat.CNF.Clause.eval color [(10, false), (12, false), (14, false), (16, false), (18, false)] = true :=
    originalClause hsat 39 rfl
  have c41 : Std.Sat.CNF.Clause.eval color [(11, false), (12, false), (13, false), (14, false), (15, false)] = true :=
    originalClause hsat 40 rfl
  have c42 : Std.Sat.CNF.Clause.eval color [(11, false), (13, false), (15, false), (17, false), (19, false)] = true :=
    originalClause hsat 41 rfl
  have c43 : Std.Sat.CNF.Clause.eval color [(12, false), (13, false), (14, false), (15, false), (16, false)] = true :=
    originalClause hsat 42 rfl
  have c44 : Std.Sat.CNF.Clause.eval color [(12, false), (14, false), (16, false), (18, false), (20, false)] = true :=
    originalClause hsat 43 rfl
  have c45 : Std.Sat.CNF.Clause.eval color [(13, false), (14, false), (15, false), (16, false), (17, false)] = true :=
    originalClause hsat 44 rfl
  have c46 : Std.Sat.CNF.Clause.eval color [(13, false), (15, false), (17, false), (19, false), (21, false)] = true :=
    originalClause hsat 45 rfl
  have c47 : Std.Sat.CNF.Clause.eval color [(14, false), (15, false), (16, false), (17, false), (18, false)] = true :=
    originalClause hsat 46 rfl
  have c48 : Std.Sat.CNF.Clause.eval color [(15, false), (16, false), (17, false), (18, false), (19, false)] = true :=
    originalClause hsat 47 rfl
  have c50 : Std.Sat.CNF.Clause.eval color [(17, false), (18, false), (19, false), (20, false), (21, false)] = true :=
    originalClause hsat 49 rfl
  have c51 : Std.Sat.CNF.Clause.eval color [(0, true), (1, true), (2, true)] = true :=
    originalClause hsat 50 rfl
  have c52 : Std.Sat.CNF.Clause.eval color [(0, true), (2, true), (4, true)] = true :=
    originalClause hsat 51 rfl
  have c53 : Std.Sat.CNF.Clause.eval color [(0, true), (3, true), (6, true)] = true :=
    originalClause hsat 52 rfl
  have c56 : Std.Sat.CNF.Clause.eval color [(0, true), (6, true), (12, true)] = true :=
    originalClause hsat 55 rfl
  have c57 : Std.Sat.CNF.Clause.eval color [(0, true), (7, true), (14, true)] = true :=
    originalClause hsat 56 rfl
  have c58 : Std.Sat.CNF.Clause.eval color [(0, true), (8, true), (16, true)] = true :=
    originalClause hsat 57 rfl
  have c59 : Std.Sat.CNF.Clause.eval color [(0, true), (9, true), (18, true)] = true :=
    originalClause hsat 58 rfl
  have c60 : Std.Sat.CNF.Clause.eval color [(0, true), (10, true), (20, true)] = true :=
    originalClause hsat 59 rfl
  have c61 : Std.Sat.CNF.Clause.eval color [(1, true), (2, true), (3, true)] = true :=
    originalClause hsat 60 rfl
  have c62 : Std.Sat.CNF.Clause.eval color [(1, true), (3, true), (5, true)] = true :=
    originalClause hsat 61 rfl
  have c64 : Std.Sat.CNF.Clause.eval color [(1, true), (5, true), (9, true)] = true :=
    originalClause hsat 63 rfl
  have c65 : Std.Sat.CNF.Clause.eval color [(1, true), (6, true), (11, true)] = true :=
    originalClause hsat 64 rfl
  have c66 : Std.Sat.CNF.Clause.eval color [(1, true), (7, true), (13, true)] = true :=
    originalClause hsat 65 rfl
  have c67 : Std.Sat.CNF.Clause.eval color [(1, true), (8, true), (15, true)] = true :=
    originalClause hsat 66 rfl
  have c68 : Std.Sat.CNF.Clause.eval color [(1, true), (9, true), (17, true)] = true :=
    originalClause hsat 67 rfl
  have c69 : Std.Sat.CNF.Clause.eval color [(1, true), (10, true), (19, true)] = true :=
    originalClause hsat 68 rfl
  have c70 : Std.Sat.CNF.Clause.eval color [(1, true), (11, true), (21, true)] = true :=
    originalClause hsat 69 rfl
  have c75 : Std.Sat.CNF.Clause.eval color [(2, true), (7, true), (12, true)] = true :=
    originalClause hsat 74 rfl
  have c77 : Std.Sat.CNF.Clause.eval color [(2, true), (9, true), (16, true)] = true :=
    originalClause hsat 76 rfl
  have c78 : Std.Sat.CNF.Clause.eval color [(2, true), (10, true), (18, true)] = true :=
    originalClause hsat 77 rfl
  have c79 : Std.Sat.CNF.Clause.eval color [(2, true), (11, true), (20, true)] = true :=
    originalClause hsat 78 rfl
  have c82 : Std.Sat.CNF.Clause.eval color [(3, true), (6, true), (9, true)] = true :=
    originalClause hsat 81 rfl
  have c83 : Std.Sat.CNF.Clause.eval color [(3, true), (7, true), (11, true)] = true :=
    originalClause hsat 82 rfl
  have c84 : Std.Sat.CNF.Clause.eval color [(3, true), (8, true), (13, true)] = true :=
    originalClause hsat 83 rfl
  have c86 : Std.Sat.CNF.Clause.eval color [(3, true), (10, true), (17, true)] = true :=
    originalClause hsat 85 rfl
  have c87 : Std.Sat.CNF.Clause.eval color [(3, true), (11, true), (19, true)] = true :=
    originalClause hsat 86 rfl
  have c88 : Std.Sat.CNF.Clause.eval color [(3, true), (12, true), (21, true)] = true :=
    originalClause hsat 87 rfl
  have c89 : Std.Sat.CNF.Clause.eval color [(4, true), (5, true), (6, true)] = true :=
    originalClause hsat 88 rfl
  have c91 : Std.Sat.CNF.Clause.eval color [(4, true), (7, true), (10, true)] = true :=
    originalClause hsat 90 rfl
  have c92 : Std.Sat.CNF.Clause.eval color [(4, true), (8, true), (12, true)] = true :=
    originalClause hsat 91 rfl
  have c93 : Std.Sat.CNF.Clause.eval color [(4, true), (9, true), (14, true)] = true :=
    originalClause hsat 92 rfl
  have c95 : Std.Sat.CNF.Clause.eval color [(4, true), (11, true), (18, true)] = true :=
    originalClause hsat 94 rfl
  have c96 : Std.Sat.CNF.Clause.eval color [(4, true), (12, true), (20, true)] = true :=
    originalClause hsat 95 rfl
  have c97 : Std.Sat.CNF.Clause.eval color [(5, true), (6, true), (7, true)] = true :=
    originalClause hsat 96 rfl
  have c98 : Std.Sat.CNF.Clause.eval color [(5, true), (7, true), (9, true)] = true :=
    originalClause hsat 97 rfl
  have c99 : Std.Sat.CNF.Clause.eval color [(5, true), (8, true), (11, true)] = true :=
    originalClause hsat 98 rfl
  have c100 : Std.Sat.CNF.Clause.eval color [(5, true), (9, true), (13, true)] = true :=
    originalClause hsat 99 rfl
  have c101 : Std.Sat.CNF.Clause.eval color [(5, true), (10, true), (15, true)] = true :=
    originalClause hsat 100 rfl
  have c102 : Std.Sat.CNF.Clause.eval color [(5, true), (11, true), (17, true)] = true :=
    originalClause hsat 101 rfl
  have c103 : Std.Sat.CNF.Clause.eval color [(5, true), (12, true), (19, true)] = true :=
    originalClause hsat 102 rfl
  have c104 : Std.Sat.CNF.Clause.eval color [(5, true), (13, true), (21, true)] = true :=
    originalClause hsat 103 rfl
  have c105 : Std.Sat.CNF.Clause.eval color [(6, true), (7, true), (8, true)] = true :=
    originalClause hsat 104 rfl
  have c107 : Std.Sat.CNF.Clause.eval color [(6, true), (9, true), (12, true)] = true :=
    originalClause hsat 106 rfl
  have c108 : Std.Sat.CNF.Clause.eval color [(6, true), (10, true), (14, true)] = true :=
    originalClause hsat 107 rfl
  have c109 : Std.Sat.CNF.Clause.eval color [(6, true), (11, true), (16, true)] = true :=
    originalClause hsat 108 rfl
  have c110 : Std.Sat.CNF.Clause.eval color [(6, true), (12, true), (18, true)] = true :=
    originalClause hsat 109 rfl
  have c111 : Std.Sat.CNF.Clause.eval color [(6, true), (13, true), (20, true)] = true :=
    originalClause hsat 110 rfl
  have c112 : Std.Sat.CNF.Clause.eval color [(7, true), (8, true), (9, true)] = true :=
    originalClause hsat 111 rfl
  have c113 : Std.Sat.CNF.Clause.eval color [(7, true), (9, true), (11, true)] = true :=
    originalClause hsat 112 rfl
  have c114 : Std.Sat.CNF.Clause.eval color [(7, true), (10, true), (13, true)] = true :=
    originalClause hsat 113 rfl
  have c115 : Std.Sat.CNF.Clause.eval color [(7, true), (11, true), (15, true)] = true :=
    originalClause hsat 114 rfl
  have c116 : Std.Sat.CNF.Clause.eval color [(7, true), (12, true), (17, true)] = true :=
    originalClause hsat 115 rfl
  have c117 : Std.Sat.CNF.Clause.eval color [(7, true), (13, true), (19, true)] = true :=
    originalClause hsat 116 rfl
  have c118 : Std.Sat.CNF.Clause.eval color [(7, true), (14, true), (21, true)] = true :=
    originalClause hsat 117 rfl
  have c119 : Std.Sat.CNF.Clause.eval color [(8, true), (9, true), (10, true)] = true :=
    originalClause hsat 118 rfl
  have c120 : Std.Sat.CNF.Clause.eval color [(8, true), (10, true), (12, true)] = true :=
    originalClause hsat 119 rfl
  have c121 : Std.Sat.CNF.Clause.eval color [(8, true), (11, true), (14, true)] = true :=
    originalClause hsat 120 rfl
  have c122 : Std.Sat.CNF.Clause.eval color [(8, true), (12, true), (16, true)] = true :=
    originalClause hsat 121 rfl
  have c123 : Std.Sat.CNF.Clause.eval color [(8, true), (13, true), (18, true)] = true :=
    originalClause hsat 122 rfl
  have c124 : Std.Sat.CNF.Clause.eval color [(8, true), (14, true), (20, true)] = true :=
    originalClause hsat 123 rfl
  have c125 : Std.Sat.CNF.Clause.eval color [(9, true), (10, true), (11, true)] = true :=
    originalClause hsat 124 rfl
  have c126 : Std.Sat.CNF.Clause.eval color [(9, true), (11, true), (13, true)] = true :=
    originalClause hsat 125 rfl
  have c127 : Std.Sat.CNF.Clause.eval color [(9, true), (12, true), (15, true)] = true :=
    originalClause hsat 126 rfl
  have c128 : Std.Sat.CNF.Clause.eval color [(9, true), (13, true), (17, true)] = true :=
    originalClause hsat 127 rfl
  have c129 : Std.Sat.CNF.Clause.eval color [(9, true), (14, true), (19, true)] = true :=
    originalClause hsat 128 rfl
  have c130 : Std.Sat.CNF.Clause.eval color [(9, true), (15, true), (21, true)] = true :=
    originalClause hsat 129 rfl
  have c131 : Std.Sat.CNF.Clause.eval color [(10, true), (11, true), (12, true)] = true :=
    originalClause hsat 130 rfl
  have c132 : Std.Sat.CNF.Clause.eval color [(10, true), (12, true), (14, true)] = true :=
    originalClause hsat 131 rfl
  have c133 : Std.Sat.CNF.Clause.eval color [(10, true), (13, true), (16, true)] = true :=
    originalClause hsat 132 rfl
  have c134 : Std.Sat.CNF.Clause.eval color [(10, true), (14, true), (18, true)] = true :=
    originalClause hsat 133 rfl
  have c135 : Std.Sat.CNF.Clause.eval color [(10, true), (15, true), (20, true)] = true :=
    originalClause hsat 134 rfl
  have c136 : Std.Sat.CNF.Clause.eval color [(11, true), (12, true), (13, true)] = true :=
    originalClause hsat 135 rfl
  have c137 : Std.Sat.CNF.Clause.eval color [(11, true), (13, true), (15, true)] = true :=
    originalClause hsat 136 rfl
  have c138 : Std.Sat.CNF.Clause.eval color [(11, true), (14, true), (17, true)] = true :=
    originalClause hsat 137 rfl
  have c139 : Std.Sat.CNF.Clause.eval color [(11, true), (15, true), (19, true)] = true :=
    originalClause hsat 138 rfl
  have c140 : Std.Sat.CNF.Clause.eval color [(11, true), (16, true), (21, true)] = true :=
    originalClause hsat 139 rfl
  have c141 : Std.Sat.CNF.Clause.eval color [(12, true), (13, true), (14, true)] = true :=
    originalClause hsat 140 rfl
  have c142 : Std.Sat.CNF.Clause.eval color [(12, true), (14, true), (16, true)] = true :=
    originalClause hsat 141 rfl
  have c143 : Std.Sat.CNF.Clause.eval color [(12, true), (15, true), (18, true)] = true :=
    originalClause hsat 142 rfl
  have c144 : Std.Sat.CNF.Clause.eval color [(12, true), (16, true), (20, true)] = true :=
    originalClause hsat 143 rfl
  have c145 : Std.Sat.CNF.Clause.eval color [(13, true), (14, true), (15, true)] = true :=
    originalClause hsat 144 rfl
  have c146 : Std.Sat.CNF.Clause.eval color [(13, true), (15, true), (17, true)] = true :=
    originalClause hsat 145 rfl
  have c147 : Std.Sat.CNF.Clause.eval color [(13, true), (16, true), (19, true)] = true :=
    originalClause hsat 146 rfl
  have c148 : Std.Sat.CNF.Clause.eval color [(13, true), (17, true), (21, true)] = true :=
    originalClause hsat 147 rfl
  have c149 : Std.Sat.CNF.Clause.eval color [(14, true), (15, true), (16, true)] = true :=
    originalClause hsat 148 rfl
  have c150 : Std.Sat.CNF.Clause.eval color [(14, true), (16, true), (18, true)] = true :=
    originalClause hsat 149 rfl
  have c151 : Std.Sat.CNF.Clause.eval color [(14, true), (17, true), (20, true)] = true :=
    originalClause hsat 150 rfl
  have c152 : Std.Sat.CNF.Clause.eval color [(15, true), (16, true), (17, true)] = true :=
    originalClause hsat 151 rfl
  have c153 : Std.Sat.CNF.Clause.eval color [(15, true), (17, true), (19, true)] = true :=
    originalClause hsat 152 rfl
  have c154 : Std.Sat.CNF.Clause.eval color [(15, true), (18, true), (21, true)] = true :=
    originalClause hsat 153 rfl
  have c155 : Std.Sat.CNF.Clause.eval color [(16, true), (17, true), (18, true)] = true :=
    originalClause hsat 154 rfl
  have c156 : Std.Sat.CNF.Clause.eval color [(16, true), (18, true), (20, true)] = true :=
    originalClause hsat 155 rfl
  have c157 : Std.Sat.CNF.Clause.eval color [(17, true), (18, true), (19, true)] = true :=
    originalClause hsat 156 rfl
  have c158 : Std.Sat.CNF.Clause.eval color [(17, true), (19, true), (21, true)] = true :=
    originalClause hsat 157 rfl
  have c159 : Std.Sat.CNF.Clause.eval color [(18, true), (19, true), (20, true)] = true :=
    originalClause hsat 158 rfl
  have c160 : Std.Sat.CNF.Clause.eval color [(19, true), (20, true), (21, true)] = true :=
    originalClause hsat 159 rfl
  have c161 : Std.Sat.CNF.Clause.eval color [(10, true), (12, true), (15, false), (17, true), (19, false)] = true :=
    rupStep (.cons c116 (.cons c86 (.cons c131 (.cons c18 .nil)))) rfl
  have c162 : Std.Sat.CNF.Clause.eval color [(12, true), (15, false), (16, false), (17, true), (19, false)] = true :=
    rupStep (.cons c116 (.cons c161 (.cons c32 (.cons c128 (.cons c136 (.cons c30 (.cons c18 (.cons c84 .nil)))))))) rfl
  have c163 : Std.Sat.CNF.Clause.eval color [(15, false), (16, false), (18, false), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c50 (.cons c162 (.cons c38 (.cons c44 (.cons c68 (.cons c138 (.cons c93 (.cons c10 (.cons c22 (.cons c82 (.cons c105 (.cons c18 .nil)))))))))))) rfl
  have c164 : Std.Sat.CNF.Clause.eval color [(7, false), (14, true), (15, true), (16, false), (17, true), (19, false), (21, false)] = true :=
    rupStep (.cons c138 (.cons c146 (.cons c32 (.cons c86 (.cons c101 (.cons c108 (.cons c16 (.cons c10 (.cons c68 .nil))))))))) rfl
  have c165 : Std.Sat.CNF.Clause.eval color [(9, true), (12, false), (7, true), (14, true), (16, false), (20, false)] = true :=
    rupStep (.cons c93 (.cons c112 (.cons c22 .nil))) rfl
  have c166 : Std.Sat.CNF.Clause.eval color [(12, false), (7, true), (14, true), (13, false), (16, false), (17, true), (20, false)] = true :=
    rupStep (.cons c57 (.cons c138 (.cons c165 (.cons c36 (.cons c108 (.cons c86 (.cons c3 .nil))))))) rfl
  have c167 : Std.Sat.CNF.Clause.eval color [(7, true), (14, true), (20, false), (13, false), (16, false), (17, true)] = true :=
    rupStep (.cons c166 (.cons c116 .nil)) rfl
  have c168 : Std.Sat.CNF.Clause.eval color [(14, true), (15, true), (16, false), (17, true), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c146 (.cons c164 (.cons c167 .nil))) rfl
  have c169 : Std.Sat.CNF.Clause.eval color [(16, false), (18, false), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c50 (.cons c163 (.cons c146 (.cons c168 (.cons c44 (.cons c116 (.cons c127 (.cons c32 (.cons c101 (.cons c131 (.cons c24 .nil))))))))))) rfl
  have c170 : Std.Sat.CNF.Clause.eval color [(9, false), (10, false), (8, false), (13, false), (7, false), (15, false), (16, true)] = true :=
    rupStep (.cons c31 (.cons c27 (.cons c109 .nil))) rfl
  have c171 : Std.Sat.CNF.Clause.eval color [(12, true), (13, false), (7, false), (14, false), (16, true), (17, true), (18, false), (19, false)] = true :=
    rupStep (.cons c152 (.cons c122 (.cons c161 (.cons c170 (.cons c77 (.cons c107 (.cons c14 .nil))))))) rfl
  have c172 : Std.Sat.CNF.Clause.eval color [(13, false), (7, false), (14, false), (16, true), (17, true), (18, false), (19, false), (21, false)] = true :=
    rupStep (.cons c152 (.cons c171 (.cons c38 (.cons c41 (.cons c77 (.cons c109 (.cons c125 (.cons c14 .nil)))))))) rfl
  have c173 : Std.Sat.CNF.Clause.eval color [(7, false), (14, false), (16, true), (17, true), (18, false), (19, false), (21, false)] = true :=
    rupStep (.cons c152 (.cons c172 (.cons c128 (.cons c133 (.cons c38 (.cons c122 (.cons c136 (.cons c30 .nil)))))))) rfl
  have c174 : Std.Sat.CNF.Clause.eval color [(14, false), (16, true), (17, true), (18, false), (19, false), (21, false)] = true :=
    rupStep (.cons c152 (.cons c173 (.cons c116 (.cons c38 (.cons c77 (.cons c98 (.cons c112 (.cons c113 (.cons c13 .nil))))))))) rfl
  have c175 : Std.Sat.CNF.Clause.eval color [(7, true), (1, false), (2, false), (9, true), (14, true)] = true :=
    rupStep (.cons c93 (.cons c57 (.cons c112 (.cons c1 (.cons c2 (.cons c82 .nil)))))) rfl
  have c176 : Std.Sat.CNF.Clause.eval color [(18, false), (19, false), (21, false), (20, false)] = true :=
    rupStep (.cons c50 (.cons c169 (.cons c152 (.cons c174 (.cons c138 (.cons c142 (.cons c38 (.cons c77 (.cons c68 (.cons c128 (.cons c93 (.cons c175 (.cons c18 (.cons c8 (.cons c86 .nil))))))))))))))) rfl
  have c177 : Std.Sat.CNF.Clause.eval color [(13, false), (7, false), (12, false), (15, false), (16, false), (18, true), (19, false)] = true :=
    rupStep (.cons c43 (.cons c32 (.cons c134 .nil))) rfl
  have c178 : Std.Sat.CNF.Clause.eval color [(7, false), (15, false), (17, true), (18, true), (19, false), (20, false)] = true :=
    rupStep (.cons c155 (.cons c162 (.cons c177 (.cons c123 (.cons c128 (.cons c22 (.cons c95 (.cons c18 (.cons c30 (.cons c86 .nil)))))))))) rfl
  have c179 : Std.Sat.CNF.Clause.eval color [(13, true), (9, false), (7, true), (12, false), (16, false), (18, true), (20, false)] = true :=
    rupStep (.cons c123 (.cons c114 (.cons c22 (.cons c33 (.cons c95 .nil))))) rfl
  have c180 : Std.Sat.CNF.Clause.eval color [(13, false), (7, true), (12, false), (15, false), (16, false), (17, true), (20, false)] = true :=
    rupStep (.cons c43 (.cons c167 .nil)) rfl
  have c181 : Std.Sat.CNF.Clause.eval color [(15, false), (17, true), (18, true), (19, false), (20, false)] = true :=
    rupStep (.cons c155 (.cons c162 (.cons c178 (.cons c180 (.cons c128 (.cons c179 .nil)))))) rfl
  have c182 : Std.Sat.CNF.Clause.eval color [(7, true), (14, false), (15, true), (17, true), (18, true)] = true :=
    rupStep (.cons c143 (.cons c146 (.cons c115 (.cons c39 (.cons c78 (.cons c86 (.cons c101 (.cons c91 (.cons c6 (.cons c13 (.cons c67 .nil))))))))))) rfl
  have c183 : Std.Sat.CNF.Clause.eval color [(4, false), (5, false), (3, false), (2, false), (12, false), (15, true), (16, false), (20, false)] = true :=
    rupStep (.cons c22 (.cons c6 (.cons c67 .nil))) rfl
  have c184 : Std.Sat.CNF.Clause.eval color [(17, true), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c176 (.cons c155 (.cons c181 (.cons c146 (.cons c168 (.cons c143 (.cons c182 (.cons c32 (.cons c78 (.cons c86 (.cons c101 (.cons c183 (.cons c95 (.cons c24 (.cons c13 (.cons c119 .nil)))))))))))))))) rfl
  have c185 : Std.Sat.CNF.Clause.eval color [(8, true), (5, false), (10, true), (17, false), (18, true), (21, false)] = true :=
    rupStep (.cons c119 (.cons c123 (.cons c26 .nil))) rfl
  have c186 : Std.Sat.CNF.Clause.eval color [(10, true), (15, true), (16, false), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c176 (.cons c143 (.cons c184 (.cons c78 (.cons c101 (.cons c134 (.cons c185 (.cons c22 (.cons c13 (.cons c95 .nil)))))))))) rfl
  have c187 : Std.Sat.CNF.Clause.eval color [(8, false), (10, false), (12, false), (16, false), (18, true), (20, false)] = true :=
    rupStep (.cons c22 (.cons c34 (.cons c95 (.cons c93 (.cons c33 .nil))))) rfl
  have c188 : Std.Sat.CNF.Clause.eval color [(15, true), (16, false), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c176 (.cons c143 (.cons c186 (.cons c187 (.cons c123 (.cons c32 (.cons c115 (.cons c112 (.cons c36 .nil))))))))) rfl
  have c189 : Std.Sat.CNF.Clause.eval color [(12, true), (8, false), (13, true), (17, false), (20, false)] = true :=
    rupStep (.cons c141 (.cons c136 (.cons c35 .nil))) rfl
  have c190 : Std.Sat.CNF.Clause.eval color [(16, false), (19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c184 (.cons c176 (.cons c188 (.cons c46 (.cons c123 (.cons c189 (.cons c22 (.cons c187 (.cons c95 (.cons c134 (.cons c35 .nil))))))))))) rfl
  have c191 : Std.Sat.CNF.Clause.eval color [(13, true), (16, true), (17, false), (18, true), (20, false)] = true :=
    rupStep (.cons c150 (.cons c123 (.cons c133 (.cons c189 (.cons c35 (.cons c28 (.cons c109 .nil))))))) rfl
  have c192 : Std.Sat.CNF.Clause.eval color [(10, false), (15, true), (13, false), (16, true), (18, true)] = true :=
    rupStep (.cons c143 (.cons c150 (.cons c39 (.cons c95 (.cons c109 (.cons c115 (.cons c20 (.cons c8 (.cons c67 .nil))))))))) rfl
  have c193 : Std.Sat.CNF.Clause.eval color [(19, false), (20, false), (21, false)] = true :=
    rupStep (.cons c176 (.cons c184 (.cons c190 (.cons c150 (.cons c191 (.cons c46 (.cons c192 (.cons c78 (.cons c101 (.cons c185 (.cons c13 (.cons c26 (.cons c125 .nil))))))))))))) rfl
  have c194 : Std.Sat.CNF.Clause.eval color [(10, true), (18, true), (17, false), (11, false), (15, true), (21, false)] = true :=
    rupStep (.cons c78 (.cons c101 (.cons c134 (.cons c185 (.cons c13 .nil))))) rfl
  have c195 : Std.Sat.CNF.Clause.eval color [(8, false), (10, false), (12, false), (15, true), (19, true), (20, false)] = true :=
    rupStep (.cons c153 (.cons c139 (.cons c35 (.cons c33 (.cons c129 .nil))))) rfl
  have c196 : Std.Sat.CNF.Clause.eval color [(18, true), (15, true), (20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c153 (.cons c139 (.cons c143 (.cons c194 (.cons c195 (.cons c123 (.cons c36 (.cons c39 (.cons c129 .nil)))))))))) rfl
  have c197 : Std.Sat.CNF.Clause.eval color [(14, true), (10, false), (15, true), (19, true), (21, false)] = true :=
    rupStep (.cons c153 (.cons c139 (.cons c129 (.cons c145 (.cons c26 (.cons c36 (.cons c103 .nil))))))) rfl
  have c198 : Std.Sat.CNF.Clause.eval color [(5, false), (9, false), (1, false), (8, true), (17, false), (19, true), (21, false)] = true :=
    rupStep (.cons c26 (.cons c117 (.cons c84 (.cons c7 .nil)))) rfl
  have c199 : Std.Sat.CNF.Clause.eval color [(9, false), (8, true), (10, false), (15, true), (20, false), (21, false)] = true :=
    rupStep (.cons c67 (.cons c193 (.cons c197 (.cons c196 (.cons c153 (.cons c139 (.cons c198 (.cons c103 (.cons c44 (.cons c36 (.cons c147 .nil))))))))))) rfl
  have c200 : Std.Sat.CNF.Clause.eval color [(12, false), (14, false), (10, false), (18, false), (11, false), (19, true), (20, false)] = true :=
    rupStep (.cons c44 (.cons c39 (.cons c147 .nil))) rfl
  have c201 : Std.Sat.CNF.Clause.eval color [(10, false), (15, true), (20, false), (21, false)] = true :=
    rupStep (.cons c196 (.cons c193 (.cons c153 (.cons c139 (.cons c197 (.cons c200 (.cons c35 (.cons c127 (.cons c199 .nil))))))))) rfl
  have c202 : Std.Sat.CNF.Clause.eval color [(9, false), (15, true), (20, false), (21, false)] = true :=
    rupStep (.cons c201 (.cons c101 (.cons c193 (.cons c69 (.cons c153 (.cons c139 (.cons c198 (.cons c26 (.cons c35 (.cons c145 .nil)))))))))) rfl
  have c203 : Std.Sat.CNF.Clause.eval color [(15, true), (20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c139 (.cons c153 (.cons c201 (.cons c202 (.cons c129 (.cons c119 (.cons c35 .nil)))))))) rfl
  have c204 : Std.Sat.CNF.Clause.eval color [(13, true), (8, true), (17, false), (14, false), (15, false), (19, true)] = true :=
    rupStep (.cons c123 (.cons c147 (.cons c47 .nil))) rfl
  have c205 : Std.Sat.CNF.Clause.eval color [(17, false), (11, false), (14, false), (15, false), (19, true), (20, false)] = true :=
    rupStep (.cons c35 (.cons c204 (.cons c45 (.cons c41 (.cons c122 .nil))))) rfl
  have c206 : Std.Sat.CNF.Clause.eval color [(11, false), (9, true), (20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c129 (.cons c203 (.cons c205 (.cons c68 (.cons c128 (.cons c41 (.cons c103 (.cons c107 (.cons c10 (.cons c122 (.cons c77 (.cons c13 .nil))))))))))))) rfl
  have c207 : Std.Sat.CNF.Clause.eval color [(17, true), (11, true), (9, true), (15, false), (19, true), (20, false)] = true :=
    rupStep (.cons c113 (.cons c125 (.cons c126 (.cons c129 (.cons c157 (.cons c68 (.cons c102 (.cons c8 (.cons c5 (.cons c52 (.cons c14 (.cons c56 (.cons c109 (.cons c44 .nil)))))))))))))) rfl
  have c208 : Std.Sat.CNF.Clause.eval color [(9, true), (20, false), (21, false)] = true :=
    rupStep (.cons c203 (.cons c193 (.cons c129 (.cons c206 (.cons c126 (.cons c125 (.cons c207 (.cons c45 (.cons c77 (.cons c109 (.cons c14 (.cons c59 (.cons c95 (.cons c5 (.cons c2 (.cons c99 .nil)))))))))))))))) rfl
  have c209 : Std.Sat.CNF.Clause.eval color [(13, false), (17, false), (14, false), (11, true), (20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c87 (.cons c208 (.cons c203 (.cons c26 (.cons c45 (.cons c103 (.cons c109 (.cons c17 .nil))))))))) rfl
  have c210 : Std.Sat.CNF.Clause.eval color [(17, false), (14, false), (11, true), (20, false), (21, false)] = true :=
    rupStep (.cons c203 (.cons c193 (.cons c209 (.cons c147 (.cons c204 (.cons c136 (.cons c47 (.cons c22 (.cons c95 .nil))))))))) rfl
  have c211 : Std.Sat.CNF.Clause.eval color [(14, false), (11, true), (20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c87 (.cons c208 (.cons c203 (.cons c210 (.cons c157 (.cons c102 (.cons c38 (.cons c116 (.cons c131 (.cons c7 (.cons c5 (.cons c65 (.cons c51 (.cons c14 .nil))))))))))))))) rfl
  have c212 : Std.Sat.CNF.Clause.eval color [(12, true), (11, true), (20, false), (21, false)] = true :=
    rupStep (.cons c211 (.cons c138 (.cons c208 (.cons c193 (.cons c103 (.cons c141 (.cons c26 .nil))))))) rfl
  have c213 : Std.Sat.CNF.Clause.eval color [(11, true), (20, false), (21, false)] = true :=
    rupStep (.cons c208 (.cons c203 (.cons c211 (.cons c121 (.cons c212 (.cons c38 (.cons c95 (.cons c150 (.cons c22 .nil))))))))) rfl
  have c214 : Std.Sat.CNF.Clause.eval color [(12, false), (14, true), (20, false), (21, false)] = true :=
    rupStep (.cons c213 (.cons c208 (.cons c203 (.cons c193 (.cons c38 (.cons c157 (.cons c134 (.cons c37 (.cons c33 (.cons c123 .nil)))))))))) rfl
  have c215 : Std.Sat.CNF.Clause.eval color [(14, true), (20, false), (21, false)] = true :=
    rupStep (.cons c213 (.cons c208 (.cons c203 (.cons c193 (.cons c214 (.cons c103 (.cons c132 (.cons c141 (.cons c5 (.cons c24 (.cons c57 .nil))))))))))) rfl
  have c216 : Std.Sat.CNF.Clause.eval color [(20, false), (21, false)] = true :=
    rupStep (.cons c193 (.cons c203 (.cons c208 (.cons c213 (.cons c215 (.cons c205 (.cons c157 (.cons c38 (.cons c103 (.cons c116 (.cons c16 (.cons c31 (.cons c86 (.cons c84 (.cons c30 .nil))))))))))))))) rfl
  have c217 : Std.Sat.CNF.Clause.eval color [(19, true), (15, false), (9, false), (12, true), (14, false), (11, false), (20, true)] = true :=
    rupStep (.cons c144 (.cons c159 (.cons c103 (.cons c47 (.cons c116 (.cons c16 (.cons c31 (.cons c86 (.cons c84 (.cons c30 .nil)))))))))) rfl
  have c218 : Std.Sat.CNF.Clause.eval color [(15, false), (9, false), (12, true), (14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c144 (.cons c217 (.cons c162 (.cons c48 (.cons c46 (.cons c110 (.cons c123 (.cons c10 (.cons c25 (.cons c66 (.cons c62 (.cons c18 .nil))))))))))))) rfl
  have c219 : Std.Sat.CNF.Clause.eval color [(13, true), (15, true), (9, false), (16, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c135 (.cons c111 (.cons c10 (.cons c67 (.cons c66 (.cons c30 .nil))))))) rfl
  have c220 : Std.Sat.CNF.Clause.eval color [(9, false), (12, true), (14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c144 (.cons c96 (.cons c218 (.cons c135 (.cons c143 (.cons c219 (.cons c21 (.cons c116 (.cons c75 (.cons c26 (.cons c14 (.cons c97 .nil))))))))))))) rfl
  have c221 : Std.Sat.CNF.Clause.eval color [(12, true), (14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c144 (.cons c220 (.cons c127 (.cons c107 (.cons c10 (.cons c68 (.cons c64 (.cons c47 (.cons c45 (.cons c25 (.cons c123 .nil)))))))))))) rfl
  have c222 : Std.Sat.CNF.Clause.eval color [(15, false), (9, true), (12, false), (14, false), (11, false)] = true :=
    rupStep (.cons c41 (.cons c128 (.cons c100 (.cons c25 (.cons c112 (.cons c204 (.cons c84 (.cons c18 .nil)))))))) rfl
  have c223 : Std.Sat.CNF.Clause.eval color [(9, true), (14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c221 (.cons c216 (.cons c222 (.cons c135 (.cons c39 (.cons c111 (.cons c28 (.cons c67 (.cons c123 (.cons c10 (.cons c14 (.cons c77 .nil)))))))))))) rfl
  have c224 : Std.Sat.CNF.Clause.eval color [(15, true), (14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c223 (.cons c221 (.cons c216 (.cons c135 (.cons c33 (.cons c36 (.cons c84 (.cons c111 (.cons c219 (.cons c3 (.cons c58 .nil))))))))))) rfl
  have c225 : Std.Sat.CNF.Clause.eval color [(14, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c221 (.cons c223 (.cons c224 (.cons c41 (.cons c38 (.cons c111 (.cons c156 (.cons c123 (.cons c17 (.cons c10 (.cons c61 (.cons c62 (.cons c13 .nil)))))))))))))) rfl
  have c226 : Std.Sat.CNF.Clause.eval color [(9, false), (12, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c225 (.cons c124 (.cons c33 (.cons c134 (.cons c135 (.cons c38 .nil))))))) rfl
  have c227 : Std.Sat.CNF.Clause.eval color [(13, true), (4, false), (9, true), (12, false), (8, false), (20, true)] = true :=
    rupStep (.cons c111 (.cons c100 (.cons c20 (.cons c19 (.cons c114 .nil))))) rfl
  have c228 : Std.Sat.CNF.Clause.eval color [(12, false), (11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c225 (.cons c151 (.cons c124 (.cons c226 (.cons c129 (.cons c93 (.cons c227 (.cons c46 (.cons c135 (.cons c149 (.cons c32 (.cons c4 (.cons c57 .nil)))))))))))))) rfl
  have c229 : Std.Sat.CNF.Clause.eval color [(11, false), (21, false)] = true :=
    rupStep (.cons c216 (.cons c225 (.cons c124 (.cons c151 (.cons c228 (.cons c96 (.cons c132 (.cons c141 (.cons c142 (.cons c21 (.cons c75 (.cons c12 (.cons c107 (.cons c97 (.cons c26 .nil))))))))))))))) rfl
  have c230 : Std.Sat.CNF.Clause.eval color [(12, true), (14, true), (21, false)] = true :=
    rupStep (.cons c229 (.cons c138 (.cons c216 (.cons c124 (.cons c79 (.cons c96 (.cons c132 (.cons c141 (.cons c142 (.cons c12 (.cons c21 (.cons c65 (.cons c107 (.cons c97 (.cons c9 .nil))))))))))))))) rfl
  have c231 : Std.Sat.CNF.Clause.eval color [(7, true), (5, true), (9, false), (12, false), (14, true), (11, true)] = true :=
    rupStep (.cons c57 (.cons c83 (.cons c97 (.cons c3 .nil)))) rfl
  have c232 : Std.Sat.CNF.Clause.eval color [(13, false), (10, false), (9, false), (14, true), (21, false)] = true :=
    rupStep (.cons c230 (.cons c229 (.cons c138 (.cons c216 (.cons c124 (.cons c26 (.cons c231 (.cons c27 (.cons c65 (.cons c89 (.cons c8 .nil))))))))))) rfl
  have c233 : Std.Sat.CNF.Clause.eval color [(10, false), (9, false), (14, true), (21, false)] = true :=
    rupStep (.cons c230 (.cons c216 (.cons c124 (.cons c229 (.cons c232 (.cons c111 (.cons c137 (.cons c17 (.cons c27 (.cons c83 .nil)))))))))) rfl
  have c234 : Std.Sat.CNF.Clause.eval color [(9, false), (14, true), (21, false)] = true :=
    rupStep (.cons c230 (.cons c216 (.cons c233 (.cons c134 (.cons c135 (.cons c38 .nil)))))) rfl
  have c235 : Std.Sat.CNF.Clause.eval color [(14, true), (21, false)] = true :=
    rupStep (.cons c229 (.cons c138 (.cons c234 (.cons c129 (.cons c126 (.cons c125 (.cons c113 (.cons c32 (.cons c46 (.cons c149 .nil)))))))))) rfl
  have c236 : Std.Sat.CNF.Clause.eval color [(16, true), (10, false), (21, false)] = true :=
    rupStep (.cons c235 (.cons c216 (.cons c229 (.cons c79 (.cons c156 (.cons c109 (.cons c14 .nil))))))) rfl
  have c237 : Std.Sat.CNF.Clause.eval color [(9, true), (21, false)] = true :=
    rupStep (.cons c235 (.cons c229 (.cons c216 (.cons c126 (.cons c125 (.cons c113 (.cons c236 (.cons c21 (.cons c96 (.cons c95 (.cons c40 .nil))))))))))) rfl
  have c238 : Std.Sat.CNF.Clause.eval color [(4, true), (10, false), (21, false)] = true :=
    rupStep (.cons c236 (.cons c235 (.cons c229 (.cons c216 (.cons c96 (.cons c95 (.cons c40 .nil))))))) rfl
  have c239 : Std.Sat.CNF.Clause.eval color [(13, false), (10, false), (21, false)] = true :=
    rupStep (.cons c238 (.cons c236 (.cons c235 (.cons c229 (.cons c21 (.cons c115 (.cons c45 (.cons c43 (.cons c116 .nil))))))))) rfl
  have c240 : Std.Sat.CNF.Clause.eval color [(10, false), (21, false)] = true :=
    rupStep (.cons c237 (.cons c235 (.cons c229 (.cons c216 (.cons c239 (.cons c111 (.cons c137 (.cons c136 (.cons c17 (.cons c28 (.cons c84 .nil))))))))))) rfl
  have c241 : Std.Sat.CNF.Clause.eval color [(21, false)] = true :=
    rupStep (.cons c216 (.cons c229 (.cons c235 (.cons c237 (.cons c240 (.cons c60 (.cons c131 (.cons c135 (.cons c38 (.cons c156 (.cons c95 (.cons c4 (.cons c43 (.cons c123 .nil)))))))))))))) rfl
  have c242 : Std.Sat.CNF.Clause.eval color [(13, true), (11, true), (10, true), (14, false)] = true :=
    rupStep (.cons c241 (.cons c131 (.cons c140 (.cons c137 (.cons c148 (.cons c47 (.cons c95 (.cons c123 (.cons c22 (.cons c4 (.cons c60 .nil))))))))))) rfl
  have c243 : Std.Sat.CNF.Clause.eval color [(11, true), (10, true), (14, false)] = true :=
    rupStep (.cons c241 (.cons c140 (.cons c131 (.cons c242 (.cons c43 (.cons c135 (.cons c154 (.cons c44 .nil)))))))) rfl
  have c244 : Std.Sat.CNF.Clause.eval color [(12, false), (13, false), (10, true), (14, false)] = true :=
    rupStep (.cons c241 (.cons c243 (.cons c41 (.cons c130 (.cons c135 (.cons c154 (.cons c101 (.cons c44 (.cons c152 (.cons c25 (.cons c9 (.cons c67 .nil)))))))))))) rfl
  have c245 : Std.Sat.CNF.Clause.eval color [(15, true), (13, false), (10, true), (14, false)] = true :=
    rupStep (.cons c241 (.cons c244 (.cons c120 (.cons c243 (.cons c130 (.cons c135 (.cons c101 (.cons c35 (.cons c24 (.cons c116 .nil)))))))))) rfl
  have c246 : Std.Sat.CNF.Clause.eval color [(17, true), (15, false), (12, true), (10, true)] = true :=
    rupStep (.cons c241 (.cons c158 (.cons c161 .nil))) rfl
  have c247 : Std.Sat.CNF.Clause.eval color [(13, false), (10, true), (14, false)] = true :=
    rupStep (.cons c243 (.cons c244 (.cons c120 (.cons c245 (.cons c246 (.cons c25 (.cons c42 (.cons c103 .nil)))))))) rfl
  have c248 : Std.Sat.CNF.Clause.eval color [(10, true), (14, false)] = true :=
    rupStep (.cons c241 (.cons c243 (.cons c247 (.cons c104 (.cons c148 (.cons c114 (.cons c25 (.cons c119 (.cons c84 (.cons c16 .nil)))))))))) rfl
  have c249 : Std.Sat.CNF.Clause.eval color [(9, false), (13, true), (11, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c104 (.cons c148 (.cons c25 (.cons c84 (.cons c123 (.cons c248 (.cons c16 (.cons c105 (.cons c14 (.cons c75 (.cons c40 (.cons c3 (.cons c58 .nil)))))))))))))) rfl
  have c250 : Std.Sat.CNF.Clause.eval color [(13, true), (11, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c104 (.cons c148 (.cons c25 (.cons c84 (.cons c249 (.cons c130 (.cons c112 (.cons c204 (.cons c18 .nil)))))))))) rfl
  have c251 : Std.Sat.CNF.Clause.eval color [(8, true), (11, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c248 (.cons c250 (.cons c39 (.cons c92 (.cons c122 (.cons c21 (.cons c112 (.cons c116 (.cons c105 (.cons c75 (.cons c37 (.cons c14 (.cons c154 .nil)))))))))))))) rfl
  have c252 : Std.Sat.CNF.Clause.eval color [(7, true), (11, false), (14, false)] = true :=
    rupStep (.cons c251 (.cons c248 (.cons c250 (.cons c39 (.cons c116 (.cons c75 (.cons c25 (.cons c35 (.cons c97 (.cons c96 (.cons c12 .nil))))))))))) rfl
  have c253 : Std.Sat.CNF.Clause.eval color [(13, false), (11, false), (14, false), (10, false)] = true :=
    rupStep (.cons c241 (.cons c39 (.cons c88 (.cons c251 (.cons c252 (.cons c30 (.cons c130 (.cons c18 (.cons c158 (.cons c160 (.cons c205 .nil))))))))))) rfl
  have c254 : Std.Sat.CNF.Clause.eval color [(11, false), (14, false)] = true :=
    rupStep (.cons c248 (.cons c250 (.cons c253 .nil))) rfl
  have c255 : Std.Sat.CNF.Clause.eval color [(9, true), (13, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c254 (.cons c140 (.cons c248 (.cons c113 (.cons c130 (.cons c32 (.cons c45 (.cons c158 .nil))))))))) rfl
  have c256 : Std.Sat.CNF.Clause.eval color [(7, false), (12, true), (13, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c88 (.cons c255 (.cons c254 (.cons c140 (.cons c70 (.cons c248 (.cons c7 (.cons c32 (.cons c103 .nil)))))))))) rfl
  have c257 : Std.Sat.CNF.Clause.eval color [(12, true), (13, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c254 (.cons c140 (.cons c256 (.cons c115 (.cons c116 (.cons c45 .nil))))))) rfl
  have c258 : Std.Sat.CNF.Clause.eval color [(13, false), (14, false)] = true :=
    rupStep (.cons c241 (.cons c254 (.cons c140 (.cons c248 (.cons c257 (.cons c40 (.cons c43 (.cons c154 .nil)))))))) rfl
  have c259 : Std.Sat.CNF.Clause.eval color [(14, false)] = true :=
    rupStep (.cons c241 (.cons c248 (.cons c254 (.cons c140 (.cons c258 (.cons c137 (.cons c148 (.cons c136 (.cons c47 (.cons c34 (.cons c123 .nil))))))))))) rfl
  have c260 : Std.Sat.CNF.Clause.eval color [(7, true)] = true :=
    rupStep (.cons c259 (.cons c241 (.cons c118 .nil))) rfl
  have c261 : Std.Sat.CNF.Clause.eval color [(6, false), (8, false), (12, false), (10, false)] = true :=
    rupStep (.cons c259 (.cons c260 (.cons c20 (.cons c27 (.cons c93 .nil))))) rfl
  have c262 : Std.Sat.CNF.Clause.eval color [(18, true), (16, false), (13, true), (10, false)] = true :=
    rupStep (.cons c259 (.cons c141 (.cons c123 (.cons c187 (.cons c111 (.cons c261 .nil)))))) rfl
  have c263 : Std.Sat.CNF.Clause.eval color [(3, false), (9, false), (5, false)] = true :=
    rupStep (.cons c241 (.cons c260 (.cons c7 (.cons c16 (.cons c70 .nil))))) rfl
  have c264 : Std.Sat.CNF.Clause.eval color [(16, false), (13, true), (10, false)] = true :=
    rupStep (.cons c241 (.cons c259 (.cons c141 (.cons c148 (.cons c145 (.cons c104 (.cons c262 (.cons c48 (.cons c160 (.cons c129 (.cons c5 (.cons c29 (.cons c53 (.cons c263 .nil)))))))))))))) rfl
  have c265 : Std.Sat.CNF.Clause.eval color [(13, true), (10, false)] = true :=
    rupStep (.cons c259 (.cons c241 (.cons c260 (.cons c145 (.cons c141 (.cons c264 (.cons c140 (.cons c147 (.cons c18 (.cons c84 (.cons c261 (.cons c33 (.cons c82 .nil))))))))))))) rfl
  have c266 : Std.Sat.CNF.Clause.eval color [(9, true), (10, false)] = true :=
    rupStep (.cons c259 (.cons c260 (.cons c241 (.cons c265 (.cons c129 (.cons c93 (.cons c130 (.cons c32 (.cons c8 (.cons c140 (.cons c68 (.cons c42 .nil)))))))))))) rfl
  have c267 : Std.Sat.CNF.Clause.eval color [(16, true), (10, false)] = true :=
    rupStep (.cons c241 (.cons c259 (.cons c260 (.cons c266 (.cons c265 (.cons c140 (.cons c149 (.cons c31 .nil)))))))) rfl
  have c268 : Std.Sat.CNF.Clause.eval color [(11, true), (10, false)] = true :=
    rupStep (.cons c241 (.cons c259 (.cons c260 (.cons c265 (.cons c267 (.cons c32 (.cons c158 (.cons c21 (.cons c266 (.cons c70 (.cons c121 (.cons c9 (.cons c27 (.cons c89 .nil)))))))))))))) rfl
  have c269 : Std.Sat.CNF.Clause.eval color [(10, false)] = true :=
    rupStep (.cons c260 (.cons c265 (.cons c266 (.cons c267 (.cons c21 (.cons c268 (.cons c36 (.cons c30 (.cons c92 .nil))))))))) rfl
  have c270 : Std.Sat.CNF.Clause.eval color [(18, true)] = true :=
    rupStep (.cons c269 (.cons c259 (.cons c134 .nil))) rfl
  have c271 : Std.Sat.CNF.Clause.eval color [(6, true)] = true :=
    rupStep (.cons c269 (.cons c259 (.cons c108 .nil))) rfl
  have c272 : Std.Sat.CNF.Clause.eval color [(12, true)] = true :=
    rupStep (.cons c269 (.cons c259 (.cons c132 .nil))) rfl
  have c273 : Std.Sat.CNF.Clause.eval color [(5, false), (9, false), (13, false)] = true :=
    rupStep (.cons c259 (.cons c271 (.cons c260 (.cons c24 (.cons c23 (.cons c121 .nil)))))) rfl
  have c274 : Std.Sat.CNF.Clause.eval color [(9, false), (13, false)] = true :=
    rupStep (.cons c272 (.cons c270 (.cons c271 (.cons c269 (.cons c29 (.cons c101 (.cons c273 .nil))))))) rfl
  have c275 : Std.Sat.CNF.Clause.eval color [(13, false)] = true :=
    rupStep (.cons c259 (.cons c241 (.cons c260 (.cons c269 (.cons c274 (.cons c129 (.cons c125 (.cons c130 (.cons c18 (.cons c42 (.cons c86 .nil))))))))))) rfl
  have c277 : Std.Sat.CNF.Clause.eval color [(15, true)] = true :=
    rupStep (.cons c275 (.cons c259 (.cons c145 .nil))) rfl
  have c278 : Std.Sat.CNF.Clause.eval color [(17, true)] = true :=
    rupStep (.cons c275 (.cons c241 (.cons c148 .nil))) rfl
  have c279 : Std.Sat.CNF.Clause.eval color [(16, true)] = true :=
    rupStep (.cons c275 (.cons c269 (.cons c133 .nil))) rfl
  have c280 : Std.Sat.CNF.Clause.eval color [(9, false)] = true :=
    rupStep (.cons c277 (.cons c271 (.cons c270 (.cons c272 (.cons c29 .nil))))) rfl
  have c281 : Std.Sat.CNF.Clause.eval color [(19, false)] = true :=
    rupStep (.cons c279 (.cons c270 (.cons c278 (.cons c277 (.cons c48 .nil))))) rfl
  have c282 : Std.Sat.CNF.Clause.eval color [] = true :=
    rupStep (.cons c280 (.cons c281 (.cons c259 (.cons c129 .nil)))) rfl
  simp at c282

private lemma fourth_4 : w (4 + 1) (4 - 1) ≤ w 4 4 :=
  (certificate_upper (by decide) (by decide) (by decide) forces_22).trans
    (bit_certificate_lower (k := 4) (l := 4) (m := 21) (by decide) (by decide)
      (BitVec.ofNat 22 1347216) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private lemma forces_32 : (progressionCNF 32 6 3).Unsat := by
  intro color
  by_contra hn
  have hsat : (progressionCNF 32 6 3).eval color = true := by
    cases he : (progressionCNF 32 6 3).eval color <;> simp_all
  have c1 : Std.Sat.CNF.Clause.eval color [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false)] = true :=
    originalClause hsat 0 rfl
  have c2 : Std.Sat.CNF.Clause.eval color [(0, false), (2, false), (4, false), (6, false), (8, false), (10, false)] = true :=
    originalClause hsat 1 rfl
  have c3 : Std.Sat.CNF.Clause.eval color [(0, false), (3, false), (6, false), (9, false), (12, false), (15, false)] = true :=
    originalClause hsat 2 rfl
  have c4 : Std.Sat.CNF.Clause.eval color [(0, false), (4, false), (8, false), (12, false), (16, false), (20, false)] = true :=
    originalClause hsat 3 rfl
  have c5 : Std.Sat.CNF.Clause.eval color [(0, false), (5, false), (10, false), (15, false), (20, false), (25, false)] = true :=
    originalClause hsat 4 rfl
  have c6 : Std.Sat.CNF.Clause.eval color [(0, false), (6, false), (12, false), (18, false), (24, false), (30, false)] = true :=
    originalClause hsat 5 rfl
  have c8 : Std.Sat.CNF.Clause.eval color [(1, false), (3, false), (5, false), (7, false), (9, false), (11, false)] = true :=
    originalClause hsat 7 rfl
  have c9 : Std.Sat.CNF.Clause.eval color [(1, false), (4, false), (7, false), (10, false), (13, false), (16, false)] = true :=
    originalClause hsat 8 rfl
  have c10 : Std.Sat.CNF.Clause.eval color [(1, false), (5, false), (9, false), (13, false), (17, false), (21, false)] = true :=
    originalClause hsat 9 rfl
  have c11 : Std.Sat.CNF.Clause.eval color [(1, false), (6, false), (11, false), (16, false), (21, false), (26, false)] = true :=
    originalClause hsat 10 rfl
  have c12 : Std.Sat.CNF.Clause.eval color [(1, false), (7, false), (13, false), (19, false), (25, false), (31, false)] = true :=
    originalClause hsat 11 rfl
  have c15 : Std.Sat.CNF.Clause.eval color [(2, false), (5, false), (8, false), (11, false), (14, false), (17, false)] = true :=
    originalClause hsat 14 rfl
  have c16 : Std.Sat.CNF.Clause.eval color [(2, false), (6, false), (10, false), (14, false), (18, false), (22, false)] = true :=
    originalClause hsat 15 rfl
  have c17 : Std.Sat.CNF.Clause.eval color [(2, false), (7, false), (12, false), (17, false), (22, false), (27, false)] = true :=
    originalClause hsat 16 rfl
  have c18 : Std.Sat.CNF.Clause.eval color [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false)] = true :=
    originalClause hsat 17 rfl
  have c19 : Std.Sat.CNF.Clause.eval color [(3, false), (5, false), (7, false), (9, false), (11, false), (13, false)] = true :=
    originalClause hsat 18 rfl
  have c20 : Std.Sat.CNF.Clause.eval color [(3, false), (6, false), (9, false), (12, false), (15, false), (18, false)] = true :=
    originalClause hsat 19 rfl
  have c21 : Std.Sat.CNF.Clause.eval color [(3, false), (7, false), (11, false), (15, false), (19, false), (23, false)] = true :=
    originalClause hsat 20 rfl
  have c22 : Std.Sat.CNF.Clause.eval color [(3, false), (8, false), (13, false), (18, false), (23, false), (28, false)] = true :=
    originalClause hsat 21 rfl
  have c23 : Std.Sat.CNF.Clause.eval color [(4, false), (5, false), (6, false), (7, false), (8, false), (9, false)] = true :=
    originalClause hsat 22 rfl
  have c24 : Std.Sat.CNF.Clause.eval color [(4, false), (6, false), (8, false), (10, false), (12, false), (14, false)] = true :=
    originalClause hsat 23 rfl
  have c25 : Std.Sat.CNF.Clause.eval color [(4, false), (7, false), (10, false), (13, false), (16, false), (19, false)] = true :=
    originalClause hsat 24 rfl
  have c26 : Std.Sat.CNF.Clause.eval color [(4, false), (8, false), (12, false), (16, false), (20, false), (24, false)] = true :=
    originalClause hsat 25 rfl
  have c27 : Std.Sat.CNF.Clause.eval color [(4, false), (9, false), (14, false), (19, false), (24, false), (29, false)] = true :=
    originalClause hsat 26 rfl
  have c28 : Std.Sat.CNF.Clause.eval color [(5, false), (6, false), (7, false), (8, false), (9, false), (10, false)] = true :=
    originalClause hsat 27 rfl
  have c29 : Std.Sat.CNF.Clause.eval color [(5, false), (7, false), (9, false), (11, false), (13, false), (15, false)] = true :=
    originalClause hsat 28 rfl
  have c30 : Std.Sat.CNF.Clause.eval color [(5, false), (8, false), (11, false), (14, false), (17, false), (20, false)] = true :=
    originalClause hsat 29 rfl
  have c31 : Std.Sat.CNF.Clause.eval color [(5, false), (9, false), (13, false), (17, false), (21, false), (25, false)] = true :=
    originalClause hsat 30 rfl
  have c32 : Std.Sat.CNF.Clause.eval color [(5, false), (10, false), (15, false), (20, false), (25, false), (30, false)] = true :=
    originalClause hsat 31 rfl
  have c33 : Std.Sat.CNF.Clause.eval color [(6, false), (7, false), (8, false), (9, false), (10, false), (11, false)] = true :=
    originalClause hsat 32 rfl
  have c34 : Std.Sat.CNF.Clause.eval color [(6, false), (8, false), (10, false), (12, false), (14, false), (16, false)] = true :=
    originalClause hsat 33 rfl
  have c35 : Std.Sat.CNF.Clause.eval color [(6, false), (9, false), (12, false), (15, false), (18, false), (21, false)] = true :=
    originalClause hsat 34 rfl
  have c36 : Std.Sat.CNF.Clause.eval color [(6, false), (10, false), (14, false), (18, false), (22, false), (26, false)] = true :=
    originalClause hsat 35 rfl
  have c37 : Std.Sat.CNF.Clause.eval color [(6, false), (11, false), (16, false), (21, false), (26, false), (31, false)] = true :=
    originalClause hsat 36 rfl
  have c38 : Std.Sat.CNF.Clause.eval color [(7, false), (8, false), (9, false), (10, false), (11, false), (12, false)] = true :=
    originalClause hsat 37 rfl
  have c39 : Std.Sat.CNF.Clause.eval color [(7, false), (9, false), (11, false), (13, false), (15, false), (17, false)] = true :=
    originalClause hsat 38 rfl
  have c40 : Std.Sat.CNF.Clause.eval color [(7, false), (10, false), (13, false), (16, false), (19, false), (22, false)] = true :=
    originalClause hsat 39 rfl
  have c41 : Std.Sat.CNF.Clause.eval color [(7, false), (11, false), (15, false), (19, false), (23, false), (27, false)] = true :=
    originalClause hsat 40 rfl
  have c42 : Std.Sat.CNF.Clause.eval color [(8, false), (9, false), (10, false), (11, false), (12, false), (13, false)] = true :=
    originalClause hsat 41 rfl
  have c43 : Std.Sat.CNF.Clause.eval color [(8, false), (10, false), (12, false), (14, false), (16, false), (18, false)] = true :=
    originalClause hsat 42 rfl
  have c44 : Std.Sat.CNF.Clause.eval color [(8, false), (11, false), (14, false), (17, false), (20, false), (23, false)] = true :=
    originalClause hsat 43 rfl
  have c45 : Std.Sat.CNF.Clause.eval color [(8, false), (12, false), (16, false), (20, false), (24, false), (28, false)] = true :=
    originalClause hsat 44 rfl
  have c46 : Std.Sat.CNF.Clause.eval color [(9, false), (10, false), (11, false), (12, false), (13, false), (14, false)] = true :=
    originalClause hsat 45 rfl
  have c47 : Std.Sat.CNF.Clause.eval color [(9, false), (11, false), (13, false), (15, false), (17, false), (19, false)] = true :=
    originalClause hsat 46 rfl
  have c48 : Std.Sat.CNF.Clause.eval color [(9, false), (12, false), (15, false), (18, false), (21, false), (24, false)] = true :=
    originalClause hsat 47 rfl
  have c49 : Std.Sat.CNF.Clause.eval color [(9, false), (13, false), (17, false), (21, false), (25, false), (29, false)] = true :=
    originalClause hsat 48 rfl
  have c50 : Std.Sat.CNF.Clause.eval color [(10, false), (11, false), (12, false), (13, false), (14, false), (15, false)] = true :=
    originalClause hsat 49 rfl
  have c51 : Std.Sat.CNF.Clause.eval color [(10, false), (12, false), (14, false), (16, false), (18, false), (20, false)] = true :=
    originalClause hsat 50 rfl
  have c52 : Std.Sat.CNF.Clause.eval color [(10, false), (13, false), (16, false), (19, false), (22, false), (25, false)] = true :=
    originalClause hsat 51 rfl
  have c53 : Std.Sat.CNF.Clause.eval color [(10, false), (14, false), (18, false), (22, false), (26, false), (30, false)] = true :=
    originalClause hsat 52 rfl
  have c54 : Std.Sat.CNF.Clause.eval color [(11, false), (12, false), (13, false), (14, false), (15, false), (16, false)] = true :=
    originalClause hsat 53 rfl
  have c55 : Std.Sat.CNF.Clause.eval color [(11, false), (13, false), (15, false), (17, false), (19, false), (21, false)] = true :=
    originalClause hsat 54 rfl
  have c56 : Std.Sat.CNF.Clause.eval color [(11, false), (14, false), (17, false), (20, false), (23, false), (26, false)] = true :=
    originalClause hsat 55 rfl
  have c57 : Std.Sat.CNF.Clause.eval color [(11, false), (15, false), (19, false), (23, false), (27, false), (31, false)] = true :=
    originalClause hsat 56 rfl
  have c58 : Std.Sat.CNF.Clause.eval color [(12, false), (13, false), (14, false), (15, false), (16, false), (17, false)] = true :=
    originalClause hsat 57 rfl
  have c59 : Std.Sat.CNF.Clause.eval color [(12, false), (14, false), (16, false), (18, false), (20, false), (22, false)] = true :=
    originalClause hsat 58 rfl
  have c60 : Std.Sat.CNF.Clause.eval color [(12, false), (15, false), (18, false), (21, false), (24, false), (27, false)] = true :=
    originalClause hsat 59 rfl
  have c61 : Std.Sat.CNF.Clause.eval color [(13, false), (14, false), (15, false), (16, false), (17, false), (18, false)] = true :=
    originalClause hsat 60 rfl
  have c62 : Std.Sat.CNF.Clause.eval color [(13, false), (15, false), (17, false), (19, false), (21, false), (23, false)] = true :=
    originalClause hsat 61 rfl
  have c63 : Std.Sat.CNF.Clause.eval color [(13, false), (16, false), (19, false), (22, false), (25, false), (28, false)] = true :=
    originalClause hsat 62 rfl
  have c64 : Std.Sat.CNF.Clause.eval color [(14, false), (15, false), (16, false), (17, false), (18, false), (19, false)] = true :=
    originalClause hsat 63 rfl
  have c65 : Std.Sat.CNF.Clause.eval color [(14, false), (16, false), (18, false), (20, false), (22, false), (24, false)] = true :=
    originalClause hsat 64 rfl
  have c66 : Std.Sat.CNF.Clause.eval color [(14, false), (17, false), (20, false), (23, false), (26, false), (29, false)] = true :=
    originalClause hsat 65 rfl
  have c67 : Std.Sat.CNF.Clause.eval color [(15, false), (16, false), (17, false), (18, false), (19, false), (20, false)] = true :=
    originalClause hsat 66 rfl
  have c68 : Std.Sat.CNF.Clause.eval color [(15, false), (17, false), (19, false), (21, false), (23, false), (25, false)] = true :=
    originalClause hsat 67 rfl
  have c69 : Std.Sat.CNF.Clause.eval color [(15, false), (18, false), (21, false), (24, false), (27, false), (30, false)] = true :=
    originalClause hsat 68 rfl
  have c70 : Std.Sat.CNF.Clause.eval color [(16, false), (17, false), (18, false), (19, false), (20, false), (21, false)] = true :=
    originalClause hsat 69 rfl
  have c71 : Std.Sat.CNF.Clause.eval color [(16, false), (18, false), (20, false), (22, false), (24, false), (26, false)] = true :=
    originalClause hsat 70 rfl
  have c72 : Std.Sat.CNF.Clause.eval color [(16, false), (19, false), (22, false), (25, false), (28, false), (31, false)] = true :=
    originalClause hsat 71 rfl
  have c73 : Std.Sat.CNF.Clause.eval color [(17, false), (18, false), (19, false), (20, false), (21, false), (22, false)] = true :=
    originalClause hsat 72 rfl
  have c74 : Std.Sat.CNF.Clause.eval color [(17, false), (19, false), (21, false), (23, false), (25, false), (27, false)] = true :=
    originalClause hsat 73 rfl
  have c75 : Std.Sat.CNF.Clause.eval color [(18, false), (19, false), (20, false), (21, false), (22, false), (23, false)] = true :=
    originalClause hsat 74 rfl
  have c76 : Std.Sat.CNF.Clause.eval color [(18, false), (20, false), (22, false), (24, false), (26, false), (28, false)] = true :=
    originalClause hsat 75 rfl
  have c77 : Std.Sat.CNF.Clause.eval color [(19, false), (20, false), (21, false), (22, false), (23, false), (24, false)] = true :=
    originalClause hsat 76 rfl
  have c78 : Std.Sat.CNF.Clause.eval color [(19, false), (21, false), (23, false), (25, false), (27, false), (29, false)] = true :=
    originalClause hsat 77 rfl
  have c79 : Std.Sat.CNF.Clause.eval color [(20, false), (21, false), (22, false), (23, false), (24, false), (25, false)] = true :=
    originalClause hsat 78 rfl
  have c80 : Std.Sat.CNF.Clause.eval color [(20, false), (22, false), (24, false), (26, false), (28, false), (30, false)] = true :=
    originalClause hsat 79 rfl
  have c81 : Std.Sat.CNF.Clause.eval color [(21, false), (22, false), (23, false), (24, false), (25, false), (26, false)] = true :=
    originalClause hsat 80 rfl
  have c82 : Std.Sat.CNF.Clause.eval color [(21, false), (23, false), (25, false), (27, false), (29, false), (31, false)] = true :=
    originalClause hsat 81 rfl
  have c83 : Std.Sat.CNF.Clause.eval color [(22, false), (23, false), (24, false), (25, false), (26, false), (27, false)] = true :=
    originalClause hsat 82 rfl
  have c84 : Std.Sat.CNF.Clause.eval color [(23, false), (24, false), (25, false), (26, false), (27, false), (28, false)] = true :=
    originalClause hsat 83 rfl
  have c85 : Std.Sat.CNF.Clause.eval color [(24, false), (25, false), (26, false), (27, false), (28, false), (29, false)] = true :=
    originalClause hsat 84 rfl
  have c86 : Std.Sat.CNF.Clause.eval color [(25, false), (26, false), (27, false), (28, false), (29, false), (30, false)] = true :=
    originalClause hsat 85 rfl
  have c87 : Std.Sat.CNF.Clause.eval color [(26, false), (27, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    originalClause hsat 86 rfl
  have c92 : Std.Sat.CNF.Clause.eval color [(0, true), (5, true), (10, true)] = true :=
    originalClause hsat 91 rfl
  have c94 : Std.Sat.CNF.Clause.eval color [(0, true), (7, true), (14, true)] = true :=
    originalClause hsat 93 rfl
  have c95 : Std.Sat.CNF.Clause.eval color [(0, true), (8, true), (16, true)] = true :=
    originalClause hsat 94 rfl
  have c97 : Std.Sat.CNF.Clause.eval color [(0, true), (10, true), (20, true)] = true :=
    originalClause hsat 96 rfl
  have c98 : Std.Sat.CNF.Clause.eval color [(0, true), (11, true), (22, true)] = true :=
    originalClause hsat 97 rfl
  have c99 : Std.Sat.CNF.Clause.eval color [(0, true), (12, true), (24, true)] = true :=
    originalClause hsat 98 rfl
  have c100 : Std.Sat.CNF.Clause.eval color [(0, true), (13, true), (26, true)] = true :=
    originalClause hsat 99 rfl
  have c101 : Std.Sat.CNF.Clause.eval color [(0, true), (14, true), (28, true)] = true :=
    originalClause hsat 100 rfl
  have c102 : Std.Sat.CNF.Clause.eval color [(0, true), (15, true), (30, true)] = true :=
    originalClause hsat 101 rfl
  have c107 : Std.Sat.CNF.Clause.eval color [(1, true), (6, true), (11, true)] = true :=
    originalClause hsat 106 rfl
  have c108 : Std.Sat.CNF.Clause.eval color [(1, true), (7, true), (13, true)] = true :=
    originalClause hsat 107 rfl
  have c109 : Std.Sat.CNF.Clause.eval color [(1, true), (8, true), (15, true)] = true :=
    originalClause hsat 108 rfl
  have c112 : Std.Sat.CNF.Clause.eval color [(1, true), (11, true), (21, true)] = true :=
    originalClause hsat 111 rfl
  have c113 : Std.Sat.CNF.Clause.eval color [(1, true), (12, true), (23, true)] = true :=
    originalClause hsat 112 rfl
  have c114 : Std.Sat.CNF.Clause.eval color [(1, true), (13, true), (25, true)] = true :=
    originalClause hsat 113 rfl
  have c115 : Std.Sat.CNF.Clause.eval color [(1, true), (14, true), (27, true)] = true :=
    originalClause hsat 114 rfl
  have c116 : Std.Sat.CNF.Clause.eval color [(1, true), (15, true), (29, true)] = true :=
    originalClause hsat 115 rfl
  have c117 : Std.Sat.CNF.Clause.eval color [(1, true), (16, true), (31, true)] = true :=
    originalClause hsat 116 rfl
  have c121 : Std.Sat.CNF.Clause.eval color [(2, true), (6, true), (10, true)] = true :=
    originalClause hsat 120 rfl
  have c122 : Std.Sat.CNF.Clause.eval color [(2, true), (7, true), (12, true)] = true :=
    originalClause hsat 121 rfl
  have c123 : Std.Sat.CNF.Clause.eval color [(2, true), (8, true), (14, true)] = true :=
    originalClause hsat 122 rfl
  have c124 : Std.Sat.CNF.Clause.eval color [(2, true), (9, true), (16, true)] = true :=
    originalClause hsat 123 rfl
  have c125 : Std.Sat.CNF.Clause.eval color [(2, true), (10, true), (18, true)] = true :=
    originalClause hsat 124 rfl
  have c127 : Std.Sat.CNF.Clause.eval color [(2, true), (12, true), (22, true)] = true :=
    originalClause hsat 126 rfl
  have c128 : Std.Sat.CNF.Clause.eval color [(2, true), (13, true), (24, true)] = true :=
    originalClause hsat 127 rfl
  have c129 : Std.Sat.CNF.Clause.eval color [(2, true), (14, true), (26, true)] = true :=
    originalClause hsat 128 rfl
  have c130 : Std.Sat.CNF.Clause.eval color [(2, true), (15, true), (28, true)] = true :=
    originalClause hsat 129 rfl
  have c131 : Std.Sat.CNF.Clause.eval color [(2, true), (16, true), (30, true)] = true :=
    originalClause hsat 130 rfl
  have c136 : Std.Sat.CNF.Clause.eval color [(3, true), (8, true), (13, true)] = true :=
    originalClause hsat 135 rfl
  have c137 : Std.Sat.CNF.Clause.eval color [(3, true), (9, true), (15, true)] = true :=
    originalClause hsat 136 rfl
  have c138 : Std.Sat.CNF.Clause.eval color [(3, true), (10, true), (17, true)] = true :=
    originalClause hsat 137 rfl
  have c139 : Std.Sat.CNF.Clause.eval color [(3, true), (11, true), (19, true)] = true :=
    originalClause hsat 138 rfl
  have c140 : Std.Sat.CNF.Clause.eval color [(3, true), (12, true), (21, true)] = true :=
    originalClause hsat 139 rfl
  have c141 : Std.Sat.CNF.Clause.eval color [(3, true), (13, true), (23, true)] = true :=
    originalClause hsat 140 rfl
  have c142 : Std.Sat.CNF.Clause.eval color [(3, true), (14, true), (25, true)] = true :=
    originalClause hsat 141 rfl
  have c143 : Std.Sat.CNF.Clause.eval color [(3, true), (15, true), (27, true)] = true :=
    originalClause hsat 142 rfl
  have c144 : Std.Sat.CNF.Clause.eval color [(3, true), (16, true), (29, true)] = true :=
    originalClause hsat 143 rfl
  have c145 : Std.Sat.CNF.Clause.eval color [(3, true), (17, true), (31, true)] = true :=
    originalClause hsat 144 rfl
  have c146 : Std.Sat.CNF.Clause.eval color [(4, true), (5, true), (6, true)] = true :=
    originalClause hsat 145 rfl
  have c148 : Std.Sat.CNF.Clause.eval color [(4, true), (7, true), (10, true)] = true :=
    originalClause hsat 147 rfl
  have c150 : Std.Sat.CNF.Clause.eval color [(4, true), (9, true), (14, true)] = true :=
    originalClause hsat 149 rfl
  have c151 : Std.Sat.CNF.Clause.eval color [(4, true), (10, true), (16, true)] = true :=
    originalClause hsat 150 rfl
  have c152 : Std.Sat.CNF.Clause.eval color [(4, true), (11, true), (18, true)] = true :=
    originalClause hsat 151 rfl
  have c153 : Std.Sat.CNF.Clause.eval color [(4, true), (12, true), (20, true)] = true :=
    originalClause hsat 152 rfl
  have c154 : Std.Sat.CNF.Clause.eval color [(4, true), (13, true), (22, true)] = true :=
    originalClause hsat 153 rfl
  have c155 : Std.Sat.CNF.Clause.eval color [(4, true), (14, true), (24, true)] = true :=
    originalClause hsat 154 rfl
  have c156 : Std.Sat.CNF.Clause.eval color [(4, true), (15, true), (26, true)] = true :=
    originalClause hsat 155 rfl
  have c157 : Std.Sat.CNF.Clause.eval color [(4, true), (16, true), (28, true)] = true :=
    originalClause hsat 156 rfl
  have c158 : Std.Sat.CNF.Clause.eval color [(4, true), (17, true), (30, true)] = true :=
    originalClause hsat 157 rfl
  have c159 : Std.Sat.CNF.Clause.eval color [(5, true), (6, true), (7, true)] = true :=
    originalClause hsat 158 rfl
  have c161 : Std.Sat.CNF.Clause.eval color [(5, true), (8, true), (11, true)] = true :=
    originalClause hsat 160 rfl
  have c162 : Std.Sat.CNF.Clause.eval color [(5, true), (9, true), (13, true)] = true :=
    originalClause hsat 161 rfl
  have c163 : Std.Sat.CNF.Clause.eval color [(5, true), (10, true), (15, true)] = true :=
    originalClause hsat 162 rfl
  have c164 : Std.Sat.CNF.Clause.eval color [(5, true), (11, true), (17, true)] = true :=
    originalClause hsat 163 rfl
  have c165 : Std.Sat.CNF.Clause.eval color [(5, true), (12, true), (19, true)] = true :=
    originalClause hsat 164 rfl
  have c166 : Std.Sat.CNF.Clause.eval color [(5, true), (13, true), (21, true)] = true :=
    originalClause hsat 165 rfl
  have c167 : Std.Sat.CNF.Clause.eval color [(5, true), (14, true), (23, true)] = true :=
    originalClause hsat 166 rfl
  have c168 : Std.Sat.CNF.Clause.eval color [(5, true), (15, true), (25, true)] = true :=
    originalClause hsat 167 rfl
  have c169 : Std.Sat.CNF.Clause.eval color [(5, true), (16, true), (27, true)] = true :=
    originalClause hsat 168 rfl
  have c170 : Std.Sat.CNF.Clause.eval color [(5, true), (17, true), (29, true)] = true :=
    originalClause hsat 169 rfl
  have c171 : Std.Sat.CNF.Clause.eval color [(5, true), (18, true), (31, true)] = true :=
    originalClause hsat 170 rfl
  have c172 : Std.Sat.CNF.Clause.eval color [(6, true), (7, true), (8, true)] = true :=
    originalClause hsat 171 rfl
  have c173 : Std.Sat.CNF.Clause.eval color [(6, true), (8, true), (10, true)] = true :=
    originalClause hsat 172 rfl
  have c175 : Std.Sat.CNF.Clause.eval color [(6, true), (10, true), (14, true)] = true :=
    originalClause hsat 174 rfl
  have c176 : Std.Sat.CNF.Clause.eval color [(6, true), (11, true), (16, true)] = true :=
    originalClause hsat 175 rfl
  have c177 : Std.Sat.CNF.Clause.eval color [(6, true), (12, true), (18, true)] = true :=
    originalClause hsat 176 rfl
  have c178 : Std.Sat.CNF.Clause.eval color [(6, true), (13, true), (20, true)] = true :=
    originalClause hsat 177 rfl
  have c179 : Std.Sat.CNF.Clause.eval color [(6, true), (14, true), (22, true)] = true :=
    originalClause hsat 178 rfl
  have c180 : Std.Sat.CNF.Clause.eval color [(6, true), (15, true), (24, true)] = true :=
    originalClause hsat 179 rfl
  have c181 : Std.Sat.CNF.Clause.eval color [(6, true), (16, true), (26, true)] = true :=
    originalClause hsat 180 rfl
  have c182 : Std.Sat.CNF.Clause.eval color [(6, true), (17, true), (28, true)] = true :=
    originalClause hsat 181 rfl
  have c183 : Std.Sat.CNF.Clause.eval color [(6, true), (18, true), (30, true)] = true :=
    originalClause hsat 182 rfl
  have c184 : Std.Sat.CNF.Clause.eval color [(7, true), (8, true), (9, true)] = true :=
    originalClause hsat 183 rfl
  have c185 : Std.Sat.CNF.Clause.eval color [(7, true), (9, true), (11, true)] = true :=
    originalClause hsat 184 rfl
  have c186 : Std.Sat.CNF.Clause.eval color [(7, true), (10, true), (13, true)] = true :=
    originalClause hsat 185 rfl
  have c187 : Std.Sat.CNF.Clause.eval color [(7, true), (11, true), (15, true)] = true :=
    originalClause hsat 186 rfl
  have c188 : Std.Sat.CNF.Clause.eval color [(7, true), (12, true), (17, true)] = true :=
    originalClause hsat 187 rfl
  have c189 : Std.Sat.CNF.Clause.eval color [(7, true), (13, true), (19, true)] = true :=
    originalClause hsat 188 rfl
  have c190 : Std.Sat.CNF.Clause.eval color [(7, true), (14, true), (21, true)] = true :=
    originalClause hsat 189 rfl
  have c191 : Std.Sat.CNF.Clause.eval color [(7, true), (15, true), (23, true)] = true :=
    originalClause hsat 190 rfl
  have c192 : Std.Sat.CNF.Clause.eval color [(7, true), (16, true), (25, true)] = true :=
    originalClause hsat 191 rfl
  have c193 : Std.Sat.CNF.Clause.eval color [(7, true), (17, true), (27, true)] = true :=
    originalClause hsat 192 rfl
  have c194 : Std.Sat.CNF.Clause.eval color [(7, true), (18, true), (29, true)] = true :=
    originalClause hsat 193 rfl
  have c195 : Std.Sat.CNF.Clause.eval color [(7, true), (19, true), (31, true)] = true :=
    originalClause hsat 194 rfl
  have c196 : Std.Sat.CNF.Clause.eval color [(8, true), (9, true), (10, true)] = true :=
    originalClause hsat 195 rfl
  have c197 : Std.Sat.CNF.Clause.eval color [(8, true), (10, true), (12, true)] = true :=
    originalClause hsat 196 rfl
  have c198 : Std.Sat.CNF.Clause.eval color [(8, true), (11, true), (14, true)] = true :=
    originalClause hsat 197 rfl
  have c199 : Std.Sat.CNF.Clause.eval color [(8, true), (12, true), (16, true)] = true :=
    originalClause hsat 198 rfl
  have c200 : Std.Sat.CNF.Clause.eval color [(8, true), (13, true), (18, true)] = true :=
    originalClause hsat 199 rfl
  have c201 : Std.Sat.CNF.Clause.eval color [(8, true), (14, true), (20, true)] = true :=
    originalClause hsat 200 rfl
  have c202 : Std.Sat.CNF.Clause.eval color [(8, true), (15, true), (22, true)] = true :=
    originalClause hsat 201 rfl
  have c203 : Std.Sat.CNF.Clause.eval color [(8, true), (16, true), (24, true)] = true :=
    originalClause hsat 202 rfl
  have c204 : Std.Sat.CNF.Clause.eval color [(8, true), (17, true), (26, true)] = true :=
    originalClause hsat 203 rfl
  have c205 : Std.Sat.CNF.Clause.eval color [(8, true), (18, true), (28, true)] = true :=
    originalClause hsat 204 rfl
  have c206 : Std.Sat.CNF.Clause.eval color [(8, true), (19, true), (30, true)] = true :=
    originalClause hsat 205 rfl
  have c207 : Std.Sat.CNF.Clause.eval color [(9, true), (10, true), (11, true)] = true :=
    originalClause hsat 206 rfl
  have c208 : Std.Sat.CNF.Clause.eval color [(9, true), (11, true), (13, true)] = true :=
    originalClause hsat 207 rfl
  have c209 : Std.Sat.CNF.Clause.eval color [(9, true), (12, true), (15, true)] = true :=
    originalClause hsat 208 rfl
  have c210 : Std.Sat.CNF.Clause.eval color [(9, true), (13, true), (17, true)] = true :=
    originalClause hsat 209 rfl
  have c211 : Std.Sat.CNF.Clause.eval color [(9, true), (14, true), (19, true)] = true :=
    originalClause hsat 210 rfl
  have c212 : Std.Sat.CNF.Clause.eval color [(9, true), (15, true), (21, true)] = true :=
    originalClause hsat 211 rfl
  have c213 : Std.Sat.CNF.Clause.eval color [(9, true), (16, true), (23, true)] = true :=
    originalClause hsat 212 rfl
  have c214 : Std.Sat.CNF.Clause.eval color [(9, true), (17, true), (25, true)] = true :=
    originalClause hsat 213 rfl
  have c215 : Std.Sat.CNF.Clause.eval color [(9, true), (18, true), (27, true)] = true :=
    originalClause hsat 214 rfl
  have c216 : Std.Sat.CNF.Clause.eval color [(9, true), (19, true), (29, true)] = true :=
    originalClause hsat 215 rfl
  have c217 : Std.Sat.CNF.Clause.eval color [(9, true), (20, true), (31, true)] = true :=
    originalClause hsat 216 rfl
  have c218 : Std.Sat.CNF.Clause.eval color [(10, true), (11, true), (12, true)] = true :=
    originalClause hsat 217 rfl
  have c219 : Std.Sat.CNF.Clause.eval color [(10, true), (12, true), (14, true)] = true :=
    originalClause hsat 218 rfl
  have c220 : Std.Sat.CNF.Clause.eval color [(10, true), (13, true), (16, true)] = true :=
    originalClause hsat 219 rfl
  have c221 : Std.Sat.CNF.Clause.eval color [(10, true), (14, true), (18, true)] = true :=
    originalClause hsat 220 rfl
  have c222 : Std.Sat.CNF.Clause.eval color [(10, true), (15, true), (20, true)] = true :=
    originalClause hsat 221 rfl
  have c223 : Std.Sat.CNF.Clause.eval color [(10, true), (16, true), (22, true)] = true :=
    originalClause hsat 222 rfl
  have c224 : Std.Sat.CNF.Clause.eval color [(10, true), (17, true), (24, true)] = true :=
    originalClause hsat 223 rfl
  have c225 : Std.Sat.CNF.Clause.eval color [(10, true), (18, true), (26, true)] = true :=
    originalClause hsat 224 rfl
  have c226 : Std.Sat.CNF.Clause.eval color [(10, true), (19, true), (28, true)] = true :=
    originalClause hsat 225 rfl
  have c227 : Std.Sat.CNF.Clause.eval color [(10, true), (20, true), (30, true)] = true :=
    originalClause hsat 226 rfl
  have c228 : Std.Sat.CNF.Clause.eval color [(11, true), (12, true), (13, true)] = true :=
    originalClause hsat 227 rfl
  have c229 : Std.Sat.CNF.Clause.eval color [(11, true), (13, true), (15, true)] = true :=
    originalClause hsat 228 rfl
  have c230 : Std.Sat.CNF.Clause.eval color [(11, true), (14, true), (17, true)] = true :=
    originalClause hsat 229 rfl
  have c231 : Std.Sat.CNF.Clause.eval color [(11, true), (15, true), (19, true)] = true :=
    originalClause hsat 230 rfl
  have c232 : Std.Sat.CNF.Clause.eval color [(11, true), (16, true), (21, true)] = true :=
    originalClause hsat 231 rfl
  have c233 : Std.Sat.CNF.Clause.eval color [(11, true), (17, true), (23, true)] = true :=
    originalClause hsat 232 rfl
  have c234 : Std.Sat.CNF.Clause.eval color [(11, true), (18, true), (25, true)] = true :=
    originalClause hsat 233 rfl
  have c235 : Std.Sat.CNF.Clause.eval color [(11, true), (19, true), (27, true)] = true :=
    originalClause hsat 234 rfl
  have c236 : Std.Sat.CNF.Clause.eval color [(11, true), (20, true), (29, true)] = true :=
    originalClause hsat 235 rfl
  have c237 : Std.Sat.CNF.Clause.eval color [(11, true), (21, true), (31, true)] = true :=
    originalClause hsat 236 rfl
  have c238 : Std.Sat.CNF.Clause.eval color [(12, true), (13, true), (14, true)] = true :=
    originalClause hsat 237 rfl
  have c239 : Std.Sat.CNF.Clause.eval color [(12, true), (14, true), (16, true)] = true :=
    originalClause hsat 238 rfl
  have c240 : Std.Sat.CNF.Clause.eval color [(12, true), (15, true), (18, true)] = true :=
    originalClause hsat 239 rfl
  have c241 : Std.Sat.CNF.Clause.eval color [(12, true), (16, true), (20, true)] = true :=
    originalClause hsat 240 rfl
  have c242 : Std.Sat.CNF.Clause.eval color [(12, true), (17, true), (22, true)] = true :=
    originalClause hsat 241 rfl
  have c243 : Std.Sat.CNF.Clause.eval color [(12, true), (18, true), (24, true)] = true :=
    originalClause hsat 242 rfl
  have c244 : Std.Sat.CNF.Clause.eval color [(12, true), (19, true), (26, true)] = true :=
    originalClause hsat 243 rfl
  have c245 : Std.Sat.CNF.Clause.eval color [(12, true), (20, true), (28, true)] = true :=
    originalClause hsat 244 rfl
  have c246 : Std.Sat.CNF.Clause.eval color [(12, true), (21, true), (30, true)] = true :=
    originalClause hsat 245 rfl
  have c247 : Std.Sat.CNF.Clause.eval color [(13, true), (14, true), (15, true)] = true :=
    originalClause hsat 246 rfl
  have c248 : Std.Sat.CNF.Clause.eval color [(13, true), (15, true), (17, true)] = true :=
    originalClause hsat 247 rfl
  have c249 : Std.Sat.CNF.Clause.eval color [(13, true), (16, true), (19, true)] = true :=
    originalClause hsat 248 rfl
  have c250 : Std.Sat.CNF.Clause.eval color [(13, true), (17, true), (21, true)] = true :=
    originalClause hsat 249 rfl
  have c251 : Std.Sat.CNF.Clause.eval color [(13, true), (18, true), (23, true)] = true :=
    originalClause hsat 250 rfl
  have c252 : Std.Sat.CNF.Clause.eval color [(13, true), (19, true), (25, true)] = true :=
    originalClause hsat 251 rfl
  have c253 : Std.Sat.CNF.Clause.eval color [(13, true), (20, true), (27, true)] = true :=
    originalClause hsat 252 rfl
  have c254 : Std.Sat.CNF.Clause.eval color [(13, true), (21, true), (29, true)] = true :=
    originalClause hsat 253 rfl
  have c255 : Std.Sat.CNF.Clause.eval color [(13, true), (22, true), (31, true)] = true :=
    originalClause hsat 254 rfl
  have c256 : Std.Sat.CNF.Clause.eval color [(14, true), (15, true), (16, true)] = true :=
    originalClause hsat 255 rfl
  have c257 : Std.Sat.CNF.Clause.eval color [(14, true), (16, true), (18, true)] = true :=
    originalClause hsat 256 rfl
  have c258 : Std.Sat.CNF.Clause.eval color [(14, true), (17, true), (20, true)] = true :=
    originalClause hsat 257 rfl
  have c259 : Std.Sat.CNF.Clause.eval color [(14, true), (18, true), (22, true)] = true :=
    originalClause hsat 258 rfl
  have c260 : Std.Sat.CNF.Clause.eval color [(14, true), (19, true), (24, true)] = true :=
    originalClause hsat 259 rfl
  have c261 : Std.Sat.CNF.Clause.eval color [(14, true), (20, true), (26, true)] = true :=
    originalClause hsat 260 rfl
  have c262 : Std.Sat.CNF.Clause.eval color [(14, true), (21, true), (28, true)] = true :=
    originalClause hsat 261 rfl
  have c263 : Std.Sat.CNF.Clause.eval color [(14, true), (22, true), (30, true)] = true :=
    originalClause hsat 262 rfl
  have c264 : Std.Sat.CNF.Clause.eval color [(15, true), (16, true), (17, true)] = true :=
    originalClause hsat 263 rfl
  have c265 : Std.Sat.CNF.Clause.eval color [(15, true), (17, true), (19, true)] = true :=
    originalClause hsat 264 rfl
  have c266 : Std.Sat.CNF.Clause.eval color [(15, true), (18, true), (21, true)] = true :=
    originalClause hsat 265 rfl
  have c267 : Std.Sat.CNF.Clause.eval color [(15, true), (19, true), (23, true)] = true :=
    originalClause hsat 266 rfl
  have c268 : Std.Sat.CNF.Clause.eval color [(15, true), (20, true), (25, true)] = true :=
    originalClause hsat 267 rfl
  have c269 : Std.Sat.CNF.Clause.eval color [(15, true), (21, true), (27, true)] = true :=
    originalClause hsat 268 rfl
  have c270 : Std.Sat.CNF.Clause.eval color [(15, true), (22, true), (29, true)] = true :=
    originalClause hsat 269 rfl
  have c271 : Std.Sat.CNF.Clause.eval color [(15, true), (23, true), (31, true)] = true :=
    originalClause hsat 270 rfl
  have c272 : Std.Sat.CNF.Clause.eval color [(16, true), (17, true), (18, true)] = true :=
    originalClause hsat 271 rfl
  have c273 : Std.Sat.CNF.Clause.eval color [(16, true), (18, true), (20, true)] = true :=
    originalClause hsat 272 rfl
  have c274 : Std.Sat.CNF.Clause.eval color [(16, true), (19, true), (22, true)] = true :=
    originalClause hsat 273 rfl
  have c275 : Std.Sat.CNF.Clause.eval color [(16, true), (20, true), (24, true)] = true :=
    originalClause hsat 274 rfl
  have c276 : Std.Sat.CNF.Clause.eval color [(16, true), (21, true), (26, true)] = true :=
    originalClause hsat 275 rfl
  have c277 : Std.Sat.CNF.Clause.eval color [(16, true), (22, true), (28, true)] = true :=
    originalClause hsat 276 rfl
  have c278 : Std.Sat.CNF.Clause.eval color [(16, true), (23, true), (30, true)] = true :=
    originalClause hsat 277 rfl
  have c279 : Std.Sat.CNF.Clause.eval color [(17, true), (18, true), (19, true)] = true :=
    originalClause hsat 278 rfl
  have c280 : Std.Sat.CNF.Clause.eval color [(17, true), (19, true), (21, true)] = true :=
    originalClause hsat 279 rfl
  have c281 : Std.Sat.CNF.Clause.eval color [(17, true), (20, true), (23, true)] = true :=
    originalClause hsat 280 rfl
  have c282 : Std.Sat.CNF.Clause.eval color [(17, true), (21, true), (25, true)] = true :=
    originalClause hsat 281 rfl
  have c283 : Std.Sat.CNF.Clause.eval color [(17, true), (22, true), (27, true)] = true :=
    originalClause hsat 282 rfl
  have c284 : Std.Sat.CNF.Clause.eval color [(17, true), (23, true), (29, true)] = true :=
    originalClause hsat 283 rfl
  have c285 : Std.Sat.CNF.Clause.eval color [(17, true), (24, true), (31, true)] = true :=
    originalClause hsat 284 rfl
  have c286 : Std.Sat.CNF.Clause.eval color [(18, true), (19, true), (20, true)] = true :=
    originalClause hsat 285 rfl
  have c287 : Std.Sat.CNF.Clause.eval color [(18, true), (20, true), (22, true)] = true :=
    originalClause hsat 286 rfl
  have c288 : Std.Sat.CNF.Clause.eval color [(18, true), (21, true), (24, true)] = true :=
    originalClause hsat 287 rfl
  have c289 : Std.Sat.CNF.Clause.eval color [(18, true), (22, true), (26, true)] = true :=
    originalClause hsat 288 rfl
  have c290 : Std.Sat.CNF.Clause.eval color [(18, true), (23, true), (28, true)] = true :=
    originalClause hsat 289 rfl
  have c291 : Std.Sat.CNF.Clause.eval color [(18, true), (24, true), (30, true)] = true :=
    originalClause hsat 290 rfl
  have c292 : Std.Sat.CNF.Clause.eval color [(19, true), (20, true), (21, true)] = true :=
    originalClause hsat 291 rfl
  have c293 : Std.Sat.CNF.Clause.eval color [(19, true), (21, true), (23, true)] = true :=
    originalClause hsat 292 rfl
  have c294 : Std.Sat.CNF.Clause.eval color [(19, true), (22, true), (25, true)] = true :=
    originalClause hsat 293 rfl
  have c295 : Std.Sat.CNF.Clause.eval color [(19, true), (23, true), (27, true)] = true :=
    originalClause hsat 294 rfl
  have c296 : Std.Sat.CNF.Clause.eval color [(19, true), (24, true), (29, true)] = true :=
    originalClause hsat 295 rfl
  have c297 : Std.Sat.CNF.Clause.eval color [(19, true), (25, true), (31, true)] = true :=
    originalClause hsat 296 rfl
  have c298 : Std.Sat.CNF.Clause.eval color [(20, true), (21, true), (22, true)] = true :=
    originalClause hsat 297 rfl
  have c299 : Std.Sat.CNF.Clause.eval color [(20, true), (22, true), (24, true)] = true :=
    originalClause hsat 298 rfl
  have c300 : Std.Sat.CNF.Clause.eval color [(20, true), (23, true), (26, true)] = true :=
    originalClause hsat 299 rfl
  have c301 : Std.Sat.CNF.Clause.eval color [(20, true), (24, true), (28, true)] = true :=
    originalClause hsat 300 rfl
  have c302 : Std.Sat.CNF.Clause.eval color [(20, true), (25, true), (30, true)] = true :=
    originalClause hsat 301 rfl
  have c303 : Std.Sat.CNF.Clause.eval color [(21, true), (22, true), (23, true)] = true :=
    originalClause hsat 302 rfl
  have c304 : Std.Sat.CNF.Clause.eval color [(21, true), (23, true), (25, true)] = true :=
    originalClause hsat 303 rfl
  have c305 : Std.Sat.CNF.Clause.eval color [(21, true), (24, true), (27, true)] = true :=
    originalClause hsat 304 rfl
  have c306 : Std.Sat.CNF.Clause.eval color [(21, true), (25, true), (29, true)] = true :=
    originalClause hsat 305 rfl
  have c307 : Std.Sat.CNF.Clause.eval color [(21, true), (26, true), (31, true)] = true :=
    originalClause hsat 306 rfl
  have c308 : Std.Sat.CNF.Clause.eval color [(22, true), (23, true), (24, true)] = true :=
    originalClause hsat 307 rfl
  have c309 : Std.Sat.CNF.Clause.eval color [(22, true), (24, true), (26, true)] = true :=
    originalClause hsat 308 rfl
  have c310 : Std.Sat.CNF.Clause.eval color [(22, true), (25, true), (28, true)] = true :=
    originalClause hsat 309 rfl
  have c311 : Std.Sat.CNF.Clause.eval color [(22, true), (26, true), (30, true)] = true :=
    originalClause hsat 310 rfl
  have c312 : Std.Sat.CNF.Clause.eval color [(23, true), (24, true), (25, true)] = true :=
    originalClause hsat 311 rfl
  have c313 : Std.Sat.CNF.Clause.eval color [(23, true), (25, true), (27, true)] = true :=
    originalClause hsat 312 rfl
  have c314 : Std.Sat.CNF.Clause.eval color [(23, true), (26, true), (29, true)] = true :=
    originalClause hsat 313 rfl
  have c315 : Std.Sat.CNF.Clause.eval color [(23, true), (27, true), (31, true)] = true :=
    originalClause hsat 314 rfl
  have c316 : Std.Sat.CNF.Clause.eval color [(24, true), (25, true), (26, true)] = true :=
    originalClause hsat 315 rfl
  have c317 : Std.Sat.CNF.Clause.eval color [(24, true), (26, true), (28, true)] = true :=
    originalClause hsat 316 rfl
  have c318 : Std.Sat.CNF.Clause.eval color [(24, true), (27, true), (30, true)] = true :=
    originalClause hsat 317 rfl
  have c319 : Std.Sat.CNF.Clause.eval color [(25, true), (26, true), (27, true)] = true :=
    originalClause hsat 318 rfl
  have c320 : Std.Sat.CNF.Clause.eval color [(25, true), (27, true), (29, true)] = true :=
    originalClause hsat 319 rfl
  have c321 : Std.Sat.CNF.Clause.eval color [(25, true), (28, true), (31, true)] = true :=
    originalClause hsat 320 rfl
  have c322 : Std.Sat.CNF.Clause.eval color [(26, true), (27, true), (28, true)] = true :=
    originalClause hsat 321 rfl
  have c323 : Std.Sat.CNF.Clause.eval color [(26, true), (28, true), (30, true)] = true :=
    originalClause hsat 322 rfl
  have c324 : Std.Sat.CNF.Clause.eval color [(27, true), (28, true), (29, true)] = true :=
    originalClause hsat 323 rfl
  have c325 : Std.Sat.CNF.Clause.eval color [(27, true), (29, true), (31, true)] = true :=
    originalClause hsat 324 rfl
  have c326 : Std.Sat.CNF.Clause.eval color [(28, true), (29, true), (30, true)] = true :=
    originalClause hsat 325 rfl
  have c327 : Std.Sat.CNF.Clause.eval color [(29, true), (30, true), (31, true)] = true :=
    originalClause hsat 326 rfl
  have c328 : Std.Sat.CNF.Clause.eval color [(14, true), (17, false), (12, false), (22, false), (21, true), (26, true), (27, false)] = true :=
    rupStep (.cons c129 (.cons c190 (.cons c17 .nil))) rfl
  have c329 : Std.Sat.CNF.Clause.eval color [(22, false), (21, true), (24, false), (25, false), (26, true), (27, false), (28, false), (31, false)] = true :=
    rupStep (.cons c276 (.cons c72 (.cons c244 (.cons c280 (.cons c292 (.cons c45 (.cons c328 (.cons c59 (.cons c266 (.cons c200 (.cons c58 .nil))))))))))) rfl
  have c330 : Std.Sat.CNF.Clause.eval color [(14, false), (15, false), (8, true), (17, false), (12, false), (20, false), (18, false), (16, false), (24, false), (26, true), (30, false)] = true :=
    rupStep (.cons c61 (.cons c51 (.cons c100 (.cons c173 (.cons c6 .nil))))) rfl
  have c331 : Std.Sat.CNF.Clause.eval color [(19, true), (22, true), (21, true), (24, false), (26, true), (28, false), (30, false)] = true :=
    rupStep (.cons c298 (.cons c289 (.cons c276 (.cons c244 (.cons c280 (.cons c45 (.cons c202 (.cons c330 (.cons c179 (.cons c190 (.cons c211 (.cons c198 (.cons c6 (.cons c39 (.cons c100 .nil))))))))))))))) rfl
  have c332 : Std.Sat.CNF.Clause.eval color [(15, true), (19, false), (22, true), (21, true), (23, false), (24, false), (26, true), (28, false), (29, false)] = true :=
    rupStep (.cons c298 (.cons c289 (.cons c276 (.cons c156 (.cons c202 (.cons c212 (.cons c26 (.cons c27 (.cons c140 (.cons c238 (.cons c22 .nil))))))))))) rfl
  have c333 : Std.Sat.CNF.Clause.eval color [(23, false), (24, false), (25, false), (27, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c87 (.cons c82 (.cons c276 (.cons c329 (.cons c289 (.cons c298 (.cons c331 (.cons c332 (.cons c67 (.cons c204 (.cons c242 (.cons c45 .nil)))))))))))) rfl
  have c334 : Std.Sat.CNF.Clause.eval color [(17, true), (15, true), (22, true), (20, false), (24, false), (28, false)] = true :=
    rupStep (.cons c202 (.cons c242 (.cons c264 (.cons c45 .nil)))) rfl
  have c335 : Std.Sat.CNF.Clause.eval color [(22, true), (23, true), (24, false), (26, true), (27, false), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c300 (.cons c289 (.cons c303 (.cons c69 (.cons c156 (.cons c267 (.cons c334 (.cons c70 (.cons c213 (.cons c256 (.cons c27 .nil))))))))))) rfl
  have c336 : Std.Sat.CNF.Clause.eval color [(18, false), (21, false), (22, false), (20, false), (23, true), (24, false), (25, false), (27, false), (28, false), (30, false), (31, false)] = true :=
    rupStep (.cons c69 (.cons c267 (.cons c73 (.cons c72 (.cons c264 .nil))))) rfl
  have c337 : Std.Sat.CNF.Clause.eval color [(17, true), (18, true), (22, false), (25, false), (28, false), (31, false)] = true :=
    rupStep (.cons c279 (.cons c272 (.cons c72 .nil))) rfl
  have c338 : Std.Sat.CNF.Clause.eval color [(24, false), (25, false), (27, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c87 (.cons c333 (.cons c300 (.cons c335 (.cons c329 (.cons c336 (.cons c251 (.cons c337 (.cons c49 (.cons c213 (.cons c72 (.cons c244 (.cons c267 (.cons c211 (.cons c58 .nil))))))))))))))) rfl
  have c339 : Std.Sat.CNF.Clause.eval color [(18, true), (23, true), (21, false), (22, false), (24, true), (25, false), (28, false), (29, false), (31, false)] = true :=
    rupStep (.cons c243 (.cons c251 (.cons c337 (.cons c49 (.cons c213 (.cons c72 (.cons c260 (.cons c267 (.cons c58 .nil))))))))) rfl
  have c340 : Std.Sat.CNF.Clause.eval color [(19, true), (18, false), (23, true), (21, false), (24, true), (26, true)] = true :=
    rupStep (.cons c300 (.cons c309 (.cons c244 (.cons c260 (.cons c267 (.cons c59 (.cons c181 (.cons c213 (.cons c35 .nil))))))))) rfl
  have c341 : Std.Sat.CNF.Clause.eval color [(21, false), (24, true), (25, false), (26, true), (27, false), (28, false), (29, false), (31, false)] = true :=
    rupStep (.cons c309 (.cons c82 (.cons c300 (.cons c339 (.cons c340 (.cons c73 (.cons c72 (.cons c204 (.cons c224 (.cons c233 (.cons c181 (.cons c213 (.cons c264 (.cons c33 (.cons c35 (.cons c188 .nil)))))))))))))))) rfl
  have c342 : Std.Sat.CNF.Clause.eval color [(25, false), (27, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c87 (.cons c338 (.cons c309 (.cons c341 (.cons c276 (.cons c288 (.cons c72 (.cons c244 (.cons c260 (.cons c292 (.cons c59 .nil))))))))))) rfl
  have c343 : Std.Sat.CNF.Clause.eval color [(19, true), (18, false), (17, false), (21, true), (22, false), (26, true), (27, false)] = true :=
    rupStep (.cons c276 (.cons c244 (.cons c292 (.cons c59 (.cons c328 .nil))))) rfl
  have c344 : Std.Sat.CNF.Clause.eval color [(12, false), (18, false), (21, true), (22, false), (25, true), (26, true), (27, false)] = true :=
    rupStep (.cons c282 (.cons c343 (.cons c276 (.cons c328 (.cons c59 (.cons c64 (.cons c268 .nil))))))) rfl
  have c345 : Std.Sat.CNF.Clause.eval color [(20, true), (19, false), (18, false), (21, true), (25, true), (26, true)] = true :=
    rupStep (.cons c282 (.cons c276 (.cons c261 (.cons c268 (.cons c64 .nil))))) rfl
  have c346 : Std.Sat.CNF.Clause.eval color [(18, false), (21, true), (22, false), (25, true), (26, true), (27, false)] = true :=
    rupStep (.cons c282 (.cons c276 (.cons c316 (.cons c343 (.cons c344 (.cons c345 (.cons c65 (.cons c67 (.cons c190 (.cons c219 (.cons c247 (.cons c40 .nil)))))))))))) rfl
  have c347 : Std.Sat.CNF.Clause.eval color [(21, true), (22, false), (25, true), (26, true), (27, false), (31, false)] = true :=
    rupStep (.cons c276 (.cons c282 (.cons c304 (.cons c346 (.cons c234 (.cons c266 (.cons c57 (.cons c244 (.cons c252 (.cons c328 (.cons c54 .nil))))))))))) rfl
  have c348 : Std.Sat.CNF.Clause.eval color [(14, false), (8, true), (13, false), (12, false), (16, false), (11, false), (10, false), (26, true)] = true :=
    rupStep (.cons c50 (.cons c46 (.cons c156 (.cons c109 (.cons c184 (.cons c9 .nil)))))) rfl
  have c349 : Std.Sat.CNF.Clause.eval color [(19, true), (16, false), (18, true), (21, false), (22, false), (25, true), (26, true), (27, false), (28, false)] = true :=
    rupStep (.cons c234 (.cons c225 (.cons c316 (.cons c244 (.cons c252 (.cons c279 (.cons c286 (.cons c45 (.cons c348 (.cons c129 (.cons c142 (.cons c211 (.cons c17 (.cons c94 (.cons c172 (.cons c3 (.cons c168 (.cons c109 (.cons c10 .nil))))))))))))))))))) rfl
  have c350 : Std.Sat.CNF.Clause.eval color [(20, false), (19, false), (16, false), (11, false), (18, true), (21, false), (22, false), (24, false), (26, true), (28, false)] = true :=
    rupStep (.cons c225 (.cons c77 (.cons c251 (.cons c40 (.cons c191 (.cons c55 (.cons c204 (.cons c188 (.cons c45 .nil))))))))) rfl
  have c351 : Std.Sat.CNF.Clause.eval color [(16, false), (18, true), (22, false), (25, true), (26, true), (27, false), (28, false), (31, false)] = true :=
    rupStep (.cons c234 (.cons c347 (.cons c316 (.cons c349 (.cons c350 (.cons c268 (.cons c300 (.cons c57 .nil)))))))) rfl
  have c352 : Std.Sat.CNF.Clause.eval color [(19, false), (16, true), (11, false), (18, true), (21, false), (22, false), (24, false), (26, true), (29, false)] = true :=
    rupStep (.cons c273 (.cons c272 (.cons c257 (.cons c77 (.cons c251 (.cons c213 (.cons c55 (.cons c27 (.cons c156 .nil))))))))) rfl
  have c353 : Std.Sat.CNF.Clause.eval color [(18, true), (22, false), (25, true), (26, true), (27, false), (28, false), (29, false), (31, false)] = true :=
    rupStep (.cons c347 (.cons c316 (.cons c225 (.cons c234 (.cons c351 (.cons c192 (.cons c257 (.cons c272 (.cons c352 (.cons c244 (.cons c252 (.cons c17 (.cons c46 (.cons c124 .nil)))))))))))))) rfl
  have c354 : Std.Sat.CNF.Clause.eval color [(16, true), (20, false), (15, true), (18, false), (21, false), (22, false), (24, false), (26, true), (30, false)] = true :=
    rupStep (.cons c181 (.cons c256 (.cons c264 (.cons c73 (.cons c244 (.cons c267 (.cons c231 (.cons c6 (.cons c44 (.cons c95 .nil)))))))))) rfl
  have c355 : Std.Sat.CNF.Clause.eval color [(19, true), (14, true), (16, false), (20, false), (5, false), (15, true), (21, false), (24, false), (26, true), (28, false)] = true :=
    rupStep (.cons c247 (.cons c244 (.cons c265 (.cons c211 (.cons c45 (.cons c10 (.cons c109 .nil))))))) rfl
  have c356 : Std.Sat.CNF.Clause.eval color [(22, false), (27, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c87 (.cons c342 (.cons c316 (.cons c347 (.cons c353 (.cons c69 (.cons c168 (.cons c268 (.cons c354 (.cons c65 (.cons c142 (.cons c247 (.cons c355 (.cons c75 (.cons c73 (.cons c191 (.cons c214 (.cons c233 (.cons c19 .nil))))))))))))))))))) rfl
  have c357 : Std.Sat.CNF.Clause.eval color [(21, false), (16, false), (18, false), (22, true), (24, false), (25, true), (27, false), (28, false), (30, false)] = true :=
    rupStep (.cons c294 (.cons c69 (.cons c268 (.cons c334 (.cons c70 .nil))))) rfl
  have c358 : Std.Sat.CNF.Clause.eval color [(16, false), (22, true), (25, true), (26, true), (27, false), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c316 (.cons c335 (.cons c294 (.cons c289 (.cons c357 (.cons c282 (.cons c298 (.cons c332 (.cons c67 .nil))))))))) rfl
  have c359 : Std.Sat.CNF.Clause.eval color [(27, false), (28, false), (29, false), (31, false), (30, false)] = true :=
    rupStep (.cons c87 (.cons c342 (.cons c316 (.cons c356 (.cons c289 (.cons c358 (.cons c181 (.cons c192 (.cons c223 (.cons c276 (.cons c69 (.cons c156 (.cons c168 (.cons c202 (.cons c18 (.cons c28 (.cons c137 .nil))))))))))))))))) rfl
  have c360 : Std.Sat.CNF.Clause.eval color [(15, true), (22, true), (24, false), (16, true), (26, true), (29, false)] = true :=
    rupStep (.cons c274 (.cons c223 (.cons c181 (.cons c156 (.cons c202 (.cons c256 (.cons c27 (.cons c24 (.cons c209 .nil))))))))) rfl
  have c361 : Std.Sat.CNF.Clause.eval color [(22, true), (24, false), (16, true), (26, true), (27, true), (29, false), (30, false)] = true :=
    rupStep (.cons c276 (.cons c169 (.cons c319 (.cons c283 (.cons c223 (.cons c274 (.cons c360 (.cons c32 (.cons c68 (.cons c300 .nil)))))))))) rfl
  have c362 : Std.Sat.CNF.Clause.eval color [(10, false), (15, false), (22, false), (24, false), (5, false), (16, true), (18, false), (25, false), (26, true), (30, false)] = true :=
    rupStep (.cons c276 (.cons c181 (.cons c32 (.cons c261 (.cons c241 (.cons c16 (.cons c48 (.cons c124 .nil)))))))) rfl
  have c363 : Std.Sat.CNF.Clause.eval color [(20, true), (10, true), (24, false), (6, false), (16, true), (18, false), (30, false)] = true :=
    rupStep (.cons c241 (.cons c97 (.cons c6 .nil))) rfl
  have c364 : Std.Sat.CNF.Clause.eval color [(15, false), (24, false), (16, true), (18, false), (26, true), (27, true), (29, false), (30, false)] = true :=
    rupStep (.cons c361 (.cons c276 (.cons c181 (.cons c169 (.cons c319 (.cons c362 (.cons c151 (.cons c363 (.cons c79 (.cons c295 (.cons c213 (.cons c48 (.cons c27 (.cons c239 .nil)))))))))))))) rfl
  have c365 : Std.Sat.CNF.Clause.eval color [(24, false), (16, true), (18, false), (26, true), (27, true), (29, false), (30, false)] = true :=
    rupStep (.cons c276 (.cons c181 (.cons c319 (.cons c361 (.cons c364 (.cons c256 (.cons c264 (.cons c354 (.cons c253 (.cons c222 (.cons c49 (.cons c16 (.cons c124 .nil))))))))))))) rfl
  have c366 : Std.Sat.CNF.Clause.eval color [(15, true), (20, false), (8, false), (16, true), (26, true), (27, true)] = true :=
    rupStep (.cons c181 (.cons c169 (.cons c143 (.cons c156 (.cons c256 (.cons c264 (.cons c18 (.cons c30 (.cons c187 .nil))))))))) rfl
  have c367 : Std.Sat.CNF.Clause.eval color [(16, true), (18, false), (26, true), (27, true), (29, false), (30, false)] = true :=
    rupStep (.cons c319 (.cons c169 (.cons c276 (.cons c365 (.cons c309 (.cons c203 (.cons c275 (.cons c366 (.cons c32 (.cons c224 (.cons c73 (.cons c235 (.cons c260 (.cons c30 .nil)))))))))))))) rfl
  have c368 : Std.Sat.CNF.Clause.eval color [(24, true), (16, false), (18, false), (26, true), (27, true), (28, false), (31, false)] = true :=
    rupStep (.cons c319 (.cons c309 (.cons c72 (.cons c235 (.cons c244 (.cons c260 (.cons c295 (.cons c59 (.cons c253 (.cons c54 (.cons c143 (.cons c222 (.cons c22 (.cons c348 .nil)))))))))))))) rfl
  have c369 : Std.Sat.CNF.Clause.eval color [(20, true), (15, true), (16, false), (18, false), (26, true), (27, true), (28, false), (29, false)] = true :=
    rupStep (.cons c269 (.cons c156 (.cons c143 (.cons c319 (.cons c253 (.cons c300 (.cons c222 (.cons c22 (.cons c204 (.cons c109 (.cons c49 (.cons c9 (.cons c184 .nil))))))))))))) rfl
  have c370 : Std.Sat.CNF.Clause.eval color [(8, true), (20, false), (15, true), (24, false), (16, false), (18, false), (26, true), (27, true)] = true :=
    rupStep (.cons c269 (.cons c319 (.cons c204 (.cons c202 (.cons c70 (.cons c79 (.cons c295 .nil))))))) rfl
  have c371 : Std.Sat.CNF.Clause.eval color [(15, true), (16, false), (18, false), (26, true), (27, true), (28, false), (29, false), (31, false)] = true :=
    rupStep (.cons c368 (.cons c319 (.cons c269 (.cons c369 (.cons c370 (.cons c45 (.cons c244 (.cons c72 (.cons c70 (.cons c283 .nil)))))))))) rfl
  have c372 : Std.Sat.CNF.Clause.eval color [(19, false), (20, false), (15, false), (16, false), (18, false), (25, false), (27, true), (28, false), (31, false)] = true :=
    rupStep (.cons c72 (.cons c67 (.cons c283 .nil))) rfl
  have c373 : Std.Sat.CNF.Clause.eval color [(20, false), (15, false), (16, false), (18, false), (26, true), (27, true), (28, false), (30, false), (31, false)] = true :=
    rupStep (.cons c368 (.cons c319 (.cons c372 (.cons c235 (.cons c244 (.cons c45 (.cons c204 (.cons c330 (.cons c115 (.cons c211 (.cons c48 (.cons c190 (.cons c39 (.cons c166 (.cons c136 (.cons c8 .nil)))))))))))))))) rfl
  have c374 : Std.Sat.CNF.Clause.eval color [(18, false), (26, true), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c359 (.cons c319 (.cons c367 (.cons c371 (.cons c373 (.cons c253 (.cons c261 (.cons c300 (.cons c61 (.cons c204 (.cons c283 (.cons c22 (.cons c72 (.cons c139 (.cons c244 (.cons c54 .nil)))))))))))))))) rfl
  have c375 : Std.Sat.CNF.Clause.eval color [(8, false), (20, false), (23, false), (12, false), (11, false), (19, true), (16, false), (17, false), (28, false)] = true :=
    rupStep (.cons c45 (.cons c44 (.cons c260 .nil))) rfl
  have c376 : Std.Sat.CNF.Clause.eval color [(16, false), (18, true), (26, true), (27, true), (28, false), (29, false), (31, false)] = true :=
    rupStep (.cons c319 (.cons c289 (.cons c337 (.cons c225 (.cons c215 (.cons c72 (.cons c235 (.cons c244 (.cons c295 (.cons c286 (.cons c375 (.cons c200 (.cons c348 (.cons c49 (.cons c190 (.cons c269 (.cons c39 .nil))))))))))))))))) rfl
  have c377 : Std.Sat.CNF.Clause.eval color [(26, true), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c359 (.cons c319 (.cons c374 (.cons c215 (.cons c225 (.cons c289 (.cons c337 (.cons c376 (.cons c169 (.cons c273 (.cons c276 (.cons c32 (.cons c366 (.cons c49 (.cons c200 .nil))))))))))))))) rfl
  have c378 : Std.Sat.CNF.Clause.eval color [(18, true), (25, false), (20, false), (16, true), (26, false), (27, true), (29, false)] = true :=
    rupStep (.cons c169 (.cons c215 (.cons c257 (.cons c272 (.cons c66 (.cons c295 (.cons c251 (.cons c31 (.cons c269 (.cons c232 (.cons c47 .nil))))))))))) rfl
  have c379 : Std.Sat.CNF.Clause.eval color [(10, true), (17, false), (25, false), (20, false), (16, true), (26, false), (27, true), (28, false), (29, false)] = true :=
    rupStep (.cons c378 (.cons c169 (.cons c223 (.cons c220 (.cons c76 (.cons c305 (.cons c203 (.cons c49 (.cons c73 (.cons c207 (.cons c211 (.cons c30 .nil)))))))))))) rfl
  have c380 : Std.Sat.CNF.Clause.eval color [(17, false), (25, false), (20, false), (16, true), (26, false), (27, true), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c378 (.cons c169 (.cons c379 (.cons c32 (.cons c269 (.cons c256 (.cons c66 (.cons c53 (.cons c295 (.cons c213 (.cons c308 (.cons c31 (.cons c27 (.cons c154 .nil)))))))))))))) rfl
  have c381 : Std.Sat.CNF.Clause.eval color [(25, false), (20, false), (16, true), (26, false), (27, true), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c169 (.cons c378 (.cons c380 (.cons c283 (.cons c264 (.cons c76 (.cons c32 (.cons c224 .nil)))))))) rfl
  have c382 : Std.Sat.CNF.Clause.eval color [(17, true), (18, false), (25, true), (20, false), (26, false), (27, true), (28, false), (30, false)] = true :=
    rupStep (.cons c313 (.cons c283 (.cons c282 (.cons c76 (.cons c75 (.cons c224 (.cons c260 (.cons c53 .nil)))))))) rfl
  have c383 : Std.Sat.CNF.Clause.eval color [(22, false), (14, true), (17, false), (18, false), (20, false), (26, false), (27, true), (28, false)] = true :=
    rupStep (.cons c76 (.cons c305 (.cons c260 (.cons c73 .nil)))) rfl
  have c384 : Std.Sat.CNF.Clause.eval color [(18, false), (20, false), (16, true), (26, false), (27, true), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c381 (.cons c192 (.cons c313 (.cons c382 (.cons c66 (.cons c142 (.cons c239 (.cons c256 (.cons c383 (.cons c294 (.cons c223 (.cons c179 (.cons c21 (.cons c20 (.cons c98 (.cons c198 (.cons c150 (.cons c124 (.cons c2 .nil))))))))))))))))))) rfl
  have c385 : Std.Sat.CNF.Clause.eval color [(20, false), (16, true), (30, false), (26, false), (27, true), (28, false), (29, false)] = true :=
    rupStep (.cons c381 (.cons c313 (.cons c384 (.cons c234 (.cons c257 (.cons c272 (.cons c56 .nil))))))) rfl
  have c386 : Std.Sat.CNF.Clause.eval color [(11, false), (14, false), (17, false), (15, false), (7, false), (12, false), (13, false), (5, false), (16, true)] = true :=
    rupStep (.cons c39 (.cons c50 (.cons c196 (.cons c124 (.cons c15 .nil))))) rfl
  have c387 : Std.Sat.CNF.Clause.eval color [(11, true), (17, false), (15, false), (23, false), (13, false), (16, true), (27, true)] = true :=
    rupStep (.cons c232 (.cons c235 (.cons c62 .nil))) rfl
  have c388 : Std.Sat.CNF.Clause.eval color [(17, false), (15, false), (25, true), (12, false), (13, false), (16, true), (27, true)] = true :=
    rupStep (.cons c192 (.cons c313 (.cons c169 (.cons c387 (.cons c39 (.cons c386 (.cons c211 (.cons c142 (.cons c21 .nil))))))))) rfl
  have c389 : Std.Sat.CNF.Clause.eval color [(25, true), (20, true), (16, true), (27, true)] = true :=
    rupStep (.cons c273 (.cons c241 (.cons c275 (.cons c253 (.cons c268 (.cons c388 (.cons c214 (.cons c282 (.cons c48 .nil))))))))) rfl
  have c390 : Std.Sat.CNF.Clause.eval color [(17, true), (20, true), (16, true), (26, false), (27, true), (30, false)] = true :=
    rupStep (.cons c389 (.cons c273 (.cons c275 (.cons c193 (.cons c258 (.cons c281 (.cons c283 (.cons c264 (.cons c81 (.cons c53 (.cons c232 (.cons c280 (.cons c138 (.cons c21 .nil)))))))))))))) rfl
  have c391 : Std.Sat.CNF.Clause.eval color [(14, false), (9, true), (11, false), (15, false), (17, false), (12, false), (13, false), (5, false), (16, true)] = true :=
    rupStep (.cons c124 (.cons c386 (.cons c15 (.cons c184 .nil)))) rfl
  have c392 : Std.Sat.CNF.Clause.eval color [(21, true), (15, false), (17, false), (20, true), (16, true), (27, true), (31, false)] = true :=
    rupStep (.cons c389 (.cons c241 (.cons c253 (.cons c169 (.cons c232 (.cons c292 (.cons c47 (.cons c391 (.cons c115 (.cons c190 (.cons c12 .nil))))))))))) rfl
  have c393 : Std.Sat.CNF.Clause.eval color [(15, false), (17, false), (20, true), (16, true), (26, false), (27, true), (31, false)] = true :=
    rupStep (.cons c389 (.cons c273 (.cons c241 (.cons c275 (.cons c253 (.cons c392 (.cons c48 (.cons c213 (.cons c81 (.cons c62 (.cons c274 .nil))))))))))) rfl
  have c394 : Std.Sat.CNF.Clause.eval color [(16, true), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c377 (.cons c359 (.cons c385 (.cons c253 (.cons c273 (.cons c389 (.cons c390 (.cons c393 (.cons c143 (.cons c269 (.cons c256 (.cons c222 (.cons c49 (.cons c53 (.cons c213 (.cons c202 (.cons c22 .nil))))))))))))))))) rfl
  have c395 : Std.Sat.CNF.Clause.eval color [(8, true), (18, false), (15, true), (20, true), (26, false), (30, false)] = true :=
    rupStep (.cons c222 (.cons c202 (.cons c201 (.cons c53 .nil)))) rfl
  have c396 : Std.Sat.CNF.Clause.eval color [(15, true), (17, false), (20, true), (16, false), (26, false), (27, true), (28, false), (29, false), (30, false)] = true :=
    rupStep (.cons c253 (.cons c143 (.cons c268 (.cons c269 (.cons c222 (.cons c49 (.cons c209 (.cons c215 (.cons c395 (.cons c43 (.cons c22 (.cons c115 (.cons c150 (.cons c191 (.cons c9 .nil))))))))))))))) rfl
  have c397 : Std.Sat.CNF.Clause.eval color [(7, true), (14, true), (9, true), (15, false), (17, false), (13, false)] = true :=
    rupStep (.cons c211 (.cons c190 (.cons c185 (.cons c55 .nil)))) rfl
  have c398 : Std.Sat.CNF.Clause.eval color [(9, true), (15, false), (17, false), (20, true), (16, false), (27, true), (28, false), (31, false)] = true :=
    rupStep (.cons c253 (.cons c215 (.cons c61 (.cons c115 (.cons c201 (.cons c211 (.cons c397 (.cons c12 (.cons c313 (.cons c142 (.cons c22 .nil))))))))))) rfl
  have c399 : Std.Sat.CNF.Clause.eval color [(25, true), (8, false), (14, true), (18, false), (13, false), (27, true), (28, false)] = true :=
    rupStep (.cons c313 (.cons c142 (.cons c22 .nil))) rfl
  have c400 : Std.Sat.CNF.Clause.eval color [(25, false), (9, false), (17, false), (13, false), (20, true), (16, false), (28, false), (29, false)] = true :=
    rupStep (.cons c49 (.cons c298 (.cons c292 (.cons c63 .nil)))) rfl
  have c401 : Std.Sat.CNF.Clause.eval color [(18, false), (25, true), (15, false), (17, false), (20, true), (16, false), (27, true), (28, false)] = true :=
    rupStep (.cons c253 (.cons c61 (.cons c201 (.cons c399 .nil)))) rfl
  have c402 : Std.Sat.CNF.Clause.eval color [(17, false), (20, true), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c359 (.cons c253 (.cons c394 (.cons c377 (.cons c396 (.cons c398 (.cons c400 (.cons c401 (.cons c234 (.cons c286 (.cons c47 .nil))))))))))) rfl
  have c403 : Std.Sat.CNF.Clause.eval color [(18, true), (15, false), (22, false), (7, false), (17, true), (13, false), (20, true), (16, false), (28, false), (31, false)] = true :=
    rupStep (.cons c281 (.cons c286 (.cons c337 (.cons c40 (.cons c234 (.cons c138 (.cons c21 .nil))))))) rfl
  have c404 : Std.Sat.CNF.Clause.eval color [(15, false), (22, false), (7, false), (17, true), (13, false), (20, true), (16, false), (26, false), (28, false), (30, false), (31, false)] = true :=
    rupStep (.cons c281 (.cons c258 (.cons c403 (.cons c53 (.cons c138 (.cons c22 (.cons c173 (.cons c197 (.cons c196 (.cons c20 .nil)))))))))) rfl
  have c405 : Std.Sat.CNF.Clause.eval color [(22, false), (7, false), (31, false), (17, true), (13, false), (20, true), (16, false), (26, false), (28, false), (30, false)] = true :=
    rupStep (.cons c404 (.cons c268 (.cons c265 (.cons c63 .nil)))) rfl
  have c406 : Std.Sat.CNF.Clause.eval color [(20, true), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c394 (.cons c377 (.cons c359 (.cons c253 (.cons c402 (.cons c193 (.cons c283 (.cons c405 .nil)))))))) rfl
  have c407 : Std.Sat.CNF.Clause.eval color [(17, true), (13, false), (20, false), (16, false), (26, false), (27, true), (28, false), (30, false)] = true :=
    rupStep (.cons c193 (.cons c283 (.cons c80 (.cons c224 (.cons c40 (.cons c279 (.cons c260 (.cons c53 .nil)))))))) rfl
  have c408 : Std.Sat.CNF.Clause.eval color [(19, true), (24, true), (17, false), (20, false), (26, false), (27, true)] = true :=
    rupStep (.cons c235 (.cons c295 (.cons c260 (.cons c56 .nil)))) rfl
  have c409 : Std.Sat.CNF.Clause.eval color [(22, false), (13, false), (20, false), (16, false), (26, false), (27, true), (28, false), (30, false), (31, false)] = true :=
    rupStep (.cons c407 (.cons c80 (.cons c305 (.cons c408 (.cons c70 (.cons c72 (.cons c313 (.cons c234 (.cons c62 (.cons c37 (.cons c180 .nil))))))))))) rfl
  have c410 : Std.Sat.CNF.Clause.eval color [(24, true), (19, false), (22, true), (17, false), (20, false), (16, false), (26, false), (27, true), (29, false)] = true :=
    rupStep (.cons c305 (.cons c308 (.cons c70 (.cons c66 (.cons c259 .nil))))) rfl
  have c411 : Std.Sat.CNF.Clause.eval color [(18, false), (19, false), (17, false), (20, false), (16, false), (27, true)] = true :=
    rupStep (.cons c70 (.cons c67 (.cons c269 .nil))) rfl
  have c412 : Std.Sat.CNF.Clause.eval color [(18, true), (22, true), (17, false), (13, false), (20, false), (26, false), (27, true), (29, false)] = true :=
    rupStep (.cons c215 (.cons c259 (.cons c66 (.cons c313 (.cons c303 (.cons c49 .nil)))))) rfl
  have c413 : Std.Sat.CNF.Clause.eval color [(13, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c406 (.cons c394 (.cons c377 (.cons c359 (.cons c407 (.cons c409 (.cons c412 (.cons c411 (.cons c235 (.cons c294 (.cons c295 (.cons c56 (.cons c211 (.cons c49 (.cons c269 (.cons c190 (.cons c39 .nil))))))))))))))))) rfl
  have c414 : Std.Sat.CNF.Clause.eval color [(19, true), (22, true), (17, false), (13, true), (20, false), (16, false), (26, false), (27, true), (28, false)] = true :=
    rupStep (.cons c235 (.cons c295 (.cons c408 (.cons c56 (.cons c259 (.cons c247 (.cons c238 (.cons c211 (.cons c179 (.cons c20 (.cons c45 (.cons c136 .nil)))))))))))) rfl
  have c415 : Std.Sat.CNF.Clause.eval color [(22, true), (17, false), (13, true), (20, false), (16, false), (26, false), (27, true), (28, false), (29, false)] = true :=
    rupStep (.cons c154 (.cons c414 (.cons c410 (.cons c411 (.cons c215 (.cons c259 (.cons c27 .nil))))))) rfl
  have c416 : Std.Sat.CNF.Clause.eval color [(17, false), (28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c413 (.cons c406 (.cons c394 (.cons c377 (.cons c359 (.cons c415 (.cons c80 (.cons c408 (.cons c72 (.cons c411 (.cons c313 (.cons c234 (.cons c243 (.cons c200 (.cons c66 (.cons c247 (.cons c155 (.cons c142 (.cons c4 (.cons c21 (.cons c94 .nil))))))))))))))))))))) rfl
  have c417 : Std.Sat.CNF.Clause.eval color [(25, true), (17, true), (13, true), (20, false), (26, false), (27, true), (28, false), (30, false)] = true :=
    rupStep (.cons c283 (.cons c80 (.cons c224 (.cons c210 (.cons c193 (.cons c382 (.cons c234 (.cons c243 (.cons c200 (.cons c38 .nil)))))))))) rfl
  have c418 : Std.Sat.CNF.Clause.eval color [(28, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c359 (.cons c377 (.cons c394 (.cons c406 (.cons c413 (.cons c416 (.cons c283 (.cons c80 (.cons c224 (.cons c417 (.cons c337 (.cons c72 (.cons c53 (.cons c260 .nil)))))))))))))) rfl
  have c419 : Std.Sat.CNF.Clause.eval color [(11, true), (22, false), (16, false), (17, true), (13, true), (20, false), (28, true)] = true :=
    rupStep (.cons c182 (.cons c230 (.cons c228 (.cons c59 (.cons c205 (.cons c152 (.cons c34 (.cons c26 (.cons c224 .nil))))))))) rfl
  have c420 : Std.Sat.CNF.Clause.eval color [(11, false), (16, false), (21, false), (15, false), (17, true), (28, true), (30, false), (31, false)] = true :=
    rupStep (.cons c182 (.cons c37 (.cons c317 (.cons c322 (.cons c69 (.cons c290 (.cons c279 (.cons c57 .nil)))))))) rfl
  have c421 : Std.Sat.CNF.Clause.eval color [(16, false), (17, true), (13, true), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c250 (.cons c248 (.cons c418 (.cons c420 (.cons c233 (.cons c419 (.cons c283 (.cons c310 (.cons c82 .nil))))))))) rfl
  have c422 : Std.Sat.CNF.Clause.eval color [(17, true), (13, true), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c182 (.cons c248 (.cons c210 (.cons c250 (.cons c421 (.cons c277 (.cons c220 (.cons c249 (.cons c272 (.cons c75 (.cons c35 (.cons c233 (.cons c199 (.cons c188 (.cons c33 .nil)))))))))))))))) rfl
  have c423 : Std.Sat.CNF.Clause.eval color [(18, true), (11, false), (16, true), (17, false), (20, false), (28, true)] = true :=
    rupStep (.cons c205 (.cons c290 (.cons c257 (.cons c44 .nil)))) rfl
  have c424 : Std.Sat.CNF.Clause.eval color [(18, false), (19, false), (10, false), (16, true), (17, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c277 (.cons c73 (.cons c262 (.cons c276 (.cons c53 .nil))))) rfl
  have c425 : Std.Sat.CNF.Clause.eval color [(16, true), (17, false), (13, true), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c157 (.cons c220 (.cons c249 (.cons c424 (.cons c205 (.cons c257 (.cons c423 (.cons c176 (.cons c228 (.cons c24 .nil)))))))))) rfl
  have c426 : Std.Sat.CNF.Clause.eval color [(18, true), (12, false), (11, true), (16, false), (17, false), (20, false), (28, true), (29, false)] = true :=
    rupStep (.cons c205 (.cons c290 (.cons c152 (.cons c26 (.cons c4 (.cons c317 (.cons c101 (.cons c66 .nil)))))))) rfl
  have c427 : Std.Sat.CNF.Clause.eval color [(11, true), (17, false), (13, true), (20, false), (28, true), (29, false), (30, false)] = true :=
    rupStep (.cons c425 (.cons c229 (.cons c228 (.cons c208 (.cons c426 (.cons c67 (.cons c226 (.cons c252 (.cons c139 (.cons c32 (.cons c51 (.cons c20 (.cons c161 (.cons c260 (.cons c146 (.cons c26 .nil)))))))))))))))) rfl
  have c428 : Std.Sat.CNF.Clause.eval color [(14, true), (18, false), (16, false), (17, false), (13, true), (20, false), (28, true)] = true :=
    rupStep (.cons c262 (.cons c247 (.cons c238 (.cons c70 (.cons c211 (.cons c260 (.cons c48 .nil))))))) rfl
  have c429 : Std.Sat.CNF.Clause.eval color [(12, false), (14, false), (18, false), (11, false), (16, false), (17, false), (20, false), (28, true)] = true :=
    rupStep (.cons c59 (.cons c51 (.cons c226 (.cons c67 (.cons c130 (.cons c163 (.cons c202 (.cons c15 .nil)))))))) rfl
  have c430 : Std.Sat.CNF.Clause.eval color [(19, false), (18, false), (11, false), (17, false), (13, true), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c425 (.cons c428 (.cons c429 (.cons c67 (.cons c70 (.cons c166 (.cons c30 (.cons c202 (.cons c197 (.cons c65 (.cons c53 (.cons c317 .nil)))))))))))) rfl
  have c431 : Std.Sat.CNF.Clause.eval color [(18, false), (11, false), (17, false), (13, true), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c425 (.cons c428 (.cons c429 (.cons c430 (.cons c226 (.cons c244 (.cons c252 (.cons c165 (.cons c53 (.cons c32 (.cons c30 (.cons c202 .nil)))))))))))) rfl
  have c432 : Std.Sat.CNF.Clause.eval color [(13, true), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c422 (.cons c425 (.cons c427 (.cons c431 (.cons c205 (.cons c290 (.cons c44 (.cons c101 (.cons c259 (.cons c262 (.cons c238 (.cons c221 (.cons c4 (.cons c150 (.cons c155 (.cons c38 (.cons c77 (.cons c189 .nil))))))))))))))))))) rfl
  have c433 : Std.Sat.CNF.Clause.eval color [(12, false), (14, true), (18, true), (16, false), (17, false), (13, false), (20, false), (28, true), (29, false)] = true :=
    rupStep (.cons c221 (.cons c101 (.cons c205 (.cons c426 (.cons c4 (.cons c42 (.cons c150 .nil))))))) rfl
  have c434 : Std.Sat.CNF.Clause.eval color [(14, true), (18, true), (16, false), (17, false), (13, false), (20, false), (28, true), (29, false), (31, false)] = true :=
    rupStep (.cons c290 (.cons c259 (.cons c262 (.cons c433 (.cons c177 (.cons c240 (.cons c243 (.cons c62 (.cons c79 (.cons c244 (.cons c234 (.cons c37 .nil)))))))))))) rfl
  have c435 : Std.Sat.CNF.Clause.eval color [(18, true), (16, false), (17, false), (13, false), (20, false), (28, true), (29, false), (31, false)] = true :=
    rupStep (.cons c205 (.cons c290 (.cons c434 (.cons c44 (.cons c66 (.cons c234 (.cons c426 (.cons c289 (.cons c225 (.cons c244 (.cons c52 .nil))))))))))) rfl
  have c436 : Std.Sat.CNF.Clause.eval color [(11, true), (12, true), (15, true), (18, false), (16, false), (17, false), (13, false), (20, false), (28, true), (31, false)] = true :=
    rupStep (.cons c187 (.cons c231 (.cons c218 (.cons c40 (.cons c70 (.cons c310 (.cons c112 (.cons c12 .nil)))))))) rfl
  have c437 : Std.Sat.CNF.Clause.eval color [(22, true), (21, true), (11, false), (15, true), (14, false), (17, false), (20, false)] = true :=
    rupStep (.cons c202 (.cons c303 (.cons c44 .nil))) rfl
  have c438 : Std.Sat.CNF.Clause.eval color [(10, true), (11, false), (12, true), (2, false), (15, true), (14, false), (17, false)] = true :=
    rupStep (.cons c197 (.cons c163 (.cons c15 .nil))) rfl
  have c439 : Std.Sat.CNF.Clause.eval color [(22, false), (10, false), (14, false), (18, false), (16, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c65 (.cons c53 (.cons c317 .nil))) rfl
  have c440 : Std.Sat.CNF.Clause.eval color [(12, true), (14, false), (16, false), (17, false), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c432 (.cons c435 (.cons c61 (.cons c130 (.cons c209 (.cons c436 (.cons c438 (.cons c439 (.cons c310 (.cons c437 (.cons c49 .nil)))))))))))) rfl
  have c441 : Std.Sat.CNF.Clause.eval color [(14, false), (16, false), (17, false), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c432 (.cons c435 (.cons c61 (.cons c440 (.cons c59 (.cons c51 (.cons c429 (.cons c310 (.cons c226 (.cons c207 (.cons c187 (.cons c49 (.cons c12 (.cons c112 .nil))))))))))))))) rfl
  have c442 : Std.Sat.CNF.Clause.eval color [(16, false), (17, false), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c432 (.cons c418 (.cons c435 (.cons c441 (.cons c101 (.cons c262 (.cons c70 (.cons c226 (.cons c211 (.cons c260 (.cons c49 (.cons c310 (.cons c71 (.cons c322 (.cons c129 (.cons c244 (.cons c69 (.cons c6 (.cons c17 (.cons c231 (.cons c172 (.cons c42 .nil)))))))))))))))))))))) rfl
  have c443 : Std.Sat.CNF.Clause.eval color [(14, true), (18, false), (16, true), (17, false), (20, false), (28, true)] = true :=
    rupStep (.cons c277 (.cons c239 (.cons c256 (.cons c262 (.cons c73 (.cons c211 (.cons c260 (.cons c48 .nil)))))))) rfl
  have c444 : Std.Sat.CNF.Clause.eval color [(21, false), (15, false), (12, false), (14, false), (18, false), (22, false), (17, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c73 (.cons c226 (.cons c53 (.cons c317 (.cons c322 (.cons c60 .nil)))))) rfl
  have c445 : Std.Sat.CNF.Clause.eval color [(15, false), (12, false), (18, false), (16, true), (17, false), (13, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c443 (.cons c277 (.cons c444 (.cons c276 (.cons c232 (.cons c53 (.cons c56 (.cons c226 (.cons c213 (.cons c47 .nil)))))))))) rfl
  have c446 : Std.Sat.CNF.Clause.eval color [(21, true), (2, false), (15, true), (12, false), (14, false), (22, false), (16, true), (17, false), (20, false)] = true :=
    rupStep (.cons c276 (.cons c232 (.cons c269 (.cons c56 (.cons c17 (.cons c191 .nil)))))) rfl
  have c447 : Std.Sat.CNF.Clause.eval color [(12, false), (18, false), (16, true), (17, false), (13, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c443 (.cons c277 (.cons c445 (.cons c130 (.cons c446 (.cons c73 (.cons c226 (.cons c53 (.cons c317 (.cons c354 .nil)))))))))) rfl
  have c448 : Std.Sat.CNF.Clause.eval color [(19, true), (12, true), (14, false), (18, false), (22, false), (28, true), (30, false)] = true :=
    rupStep (.cons c226 (.cons c244 (.cons c53 .nil))) rfl
  have c449 : Std.Sat.CNF.Clause.eval color [(15, true), (10, true), (12, true), (14, false), (17, false), (28, true)] = true :=
    rupStep (.cons c218 (.cons c130 (.cons c438 .nil))) rfl
  have c450 : Std.Sat.CNF.Clause.eval color [(18, false), (16, true), (17, false), (13, false), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c277 (.cons c443 (.cons c447 (.cons c199 (.cons c448 (.cons c424 (.cons c218 (.cons c449 (.cons c47 (.cons c44 (.cons c213 .nil))))))))))) rfl
  have c451 : Std.Sat.CNF.Clause.eval color [(17, false), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c432 (.cons c418 (.cons c442 (.cons c277 (.cons c450 (.cons c290 (.cons c257 (.cons c423 (.cons c66 (.cons c232 (.cons c234 (.cons c317 (.cons c79 .nil))))))))))))) rfl
  have c452 : Std.Sat.CNF.Clause.eval color [(11, true), (14, false), (16, true), (17, true), (20, false), (28, true), (30, false)] = true :=
    rupStep (.cons c264 (.cons c272 (.cons c277 (.cons c232 (.cons c233 (.cons c75 (.cons c226 (.cons c235 (.cons c53 (.cons c69 (.cons c317 .nil))))))))))) rfl
  have c453 : Std.Sat.CNF.Clause.eval color [(19, true), (11, false), (14, false), (15, false), (18, false), (22, false), (13, false), (28, true), (30, false)] = true :=
    rupStep (.cons c226 (.cons c448 (.cons c50 .nil))) rfl
  have c454 : Std.Sat.CNF.Clause.eval color [(23, false), (19, false), (11, false), (14, false), (22, false), (16, true), (17, true), (20, false), (30, false), (31, false)] = true :=
    rupStep (.cons c264 (.cons c272 (.cons c75 (.cons c57 (.cons c276 (.cons c193 (.cons c53 (.cons c21 (.cons c138 .nil))))))))) rfl
  have c455 : Std.Sat.CNF.Clause.eval color [(14, false), (16, true), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c451 (.cons c264 (.cons c272 (.cons c418 (.cons c277 (.cons c157 (.cons c432 (.cons c452 (.cons c453 (.cons c454 (.cons c213 (.cons c27 (.cons c317 (.cons c224 (.cons c53 .nil))))))))))))))) rfl
  have c456 : Std.Sat.CNF.Clause.eval color [(16, true), (20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c451 (.cons c182 (.cons c157 (.cons c272 (.cons c264 (.cons c455 (.cons c101 (.cons c239 (.cons c262 (.cons c6 (.cons c35 (.cons c203 (.cons c224 (.cons c124 (.cons c2 .nil)))))))))))))))) rfl
  have c457 : Std.Sat.CNF.Clause.eval color [(14, true), (18, false), (16, false), (17, true), (28, true), (30, false), (31, false)] = true :=
    rupStep (.cons c182 (.cons c101 (.cons c262 (.cons c230 (.cons c420 (.cons c37 (.cons c130 (.cons c156 (.cons c317 (.cons c204 (.cons c6 (.cons c2 (.cons c219 .nil))))))))))))) rfl
  have c458 : Std.Sat.CNF.Clause.eval color [(10, true), (14, false), (18, false), (16, false), (6, false), (17, true), (13, false), (20, false), (30, false), (31, false)] = true :=
    rupStep (.cons c224 (.cons c138 (.cons c65 (.cons c242 (.cons c6 (.cons c98 (.cons c92 (.cons c54 (.cons c202 (.cons c26 (.cons c156 (.cons c148 (.cons c37 (.cons c19 (.cons c212 .nil))))))))))))))) rfl
  have c459 : Std.Sat.CNF.Clause.eval color [(18, false), (16, false), (17, true), (13, false), (20, false), (28, true), (30, false), (31, false)] = true :=
    rupStep (.cons c182 (.cons c457 (.cons c458 (.cons c51 (.cons c439 (.cons c242 .nil)))))) rfl
  have c460 : Std.Sat.CNF.Clause.eval color [(10, false), (14, false), (19, false), (8, false), (16, false), (6, false), (17, true), (13, false)] = true :=
    rupStep (.cons c34 (.cons c242 (.cons c188 (.cons c40 .nil)))) rfl
  have c461 : Std.Sat.CNF.Clause.eval color [(12, true), (10, true), (23, false), (18, true), (17, true)] = true :=
    rupStep (.cons c138 (.cons c279 (.cons c240 (.cons c188 (.cons c218 (.cons c21 .nil)))))) rfl
  have c462 : Std.Sat.CNF.Clause.eval color [(14, false), (23, false), (8, false), (18, true), (16, false), (6, false), (17, true), (13, false), (20, false), (31, false)] = true :=
    rupStep (.cons c279 (.cons c460 (.cons c225 (.cons c224 (.cons c461 (.cons c26 (.cons c152 (.cons c54 (.cons c37 (.cons c266 .nil)))))))))) rfl
  have c463 : Std.Sat.CNF.Clause.eval color [(20, false), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c432 (.cons c451 (.cons c182 (.cons c456 (.cons c459 (.cons c205 (.cons c290 (.cons c279 (.cons c462 (.cons c259 (.cons c262 (.cons c230 (.cons c221 (.cons c52 (.cons c77 (.cons c37 (.cons c316 .nil)))))))))))))))))) rfl
  have c464 : Std.Sat.CNF.Clause.eval color [(10, true), (16, false), (6, false), (17, true), (12, false), (20, true)] = true :=
    rupStep (.cons c258 (.cons c222 (.cons c97 (.cons c138 (.cons c3 (.cons c210 (.cons c207 (.cons c54 .nil)))))))) rfl
  have c465 : Std.Sat.CNF.Clause.eval color [(16, false), (17, true), (20, true), (28, true), (30, false)] = true :=
    rupStep (.cons c258 (.cons c182 (.cons c301 (.cons c245 (.cons c464 (.cons c34 (.cons c204 (.cons c205 (.cons c53 (.cons c395 (.cons c283 (.cons c298 (.cons c60 .nil))))))))))))) rfl
  have c466 : Std.Sat.CNF.Clause.eval color [(17, true), (20, true), (28, true), (30, false)] = true :=
    rupStep (.cons c301 (.cons c245 (.cons c182 (.cons c258 (.cons c465 (.cons c157 (.cons c277 (.cons c272 (.cons c363 (.cons c53 (.cons c24 (.cons c204 .nil)))))))))))) rfl
  have c467 : Std.Sat.CNF.Clause.eval color [(10, false), (14, false), (18, false), (22, false), (4, false), (16, true), (24, false), (12, false), (30, false)] = true :=
    rupStep (.cons c53 (.cons c181 (.cons c6 (.cons c24 (.cons c95 .nil))))) rfl
  have c468 : Std.Sat.CNF.Clause.eval color [(14, false), (16, true), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c463 (.cons c273 (.cons c418 (.cons c277 (.cons c157 (.cons c466 (.cons c301 (.cons c245 (.cons c467 (.cons c222 (.cons c226 (.cons c363 (.cons c27 (.cons c176 (.cons c181 (.cons c213 (.cons c57 (.cons c393 .nil)))))))))))))))))) rfl
  have c469 : Std.Sat.CNF.Clause.eval color [(16, true), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c463 (.cons c466 (.cons c301 (.cons c245 (.cons c273 (.cons c468 (.cons c256 (.cons c261 (.cons c262 (.cons c393 (.cons c60 .nil)))))))))))) rfl
  have c470 : Std.Sat.CNF.Clause.eval color [(15, false), (13, false), (10, false), (18, false), (21, false), (14, true), (16, false), (17, false), (24, false), (12, false)] = true :=
    rupStep (.cons c60 (.cons c48 (.cons c115 (.cons c150 (.cons c397 (.cons c9 .nil)))))) rfl
  have c471 : Std.Sat.CNF.Clause.eval color [(18, false), (21, false), (0, false), (14, true), (16, false), (17, false), (24, false), (12, false), (20, true), (29, false), (30, false)] = true :=
    rupStep (.cons c6 (.cons c175 (.cons c178 (.cons c179 (.cons c470 (.cons c268 (.cons c52 (.cons c49 (.cons c211 .nil))))))))) rfl
  have c472 : Std.Sat.CNF.Clause.eval color [(14, true), (29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c469 (.cons c418 (.cons c463 (.cons c466 (.cons c301 (.cons c245 (.cons c101 (.cons c261 (.cons c262 (.cons c471 (.cons c290 (.cons c287 (.cons c286 (.cons c81 (.cons c268 (.cons c234 (.cons c62 (.cons c37 (.cons c178 .nil))))))))))))))))))) rfl
  have c473 : Std.Sat.CNF.Clause.eval color [(13, true), (8, false), (18, true), (14, false), (16, false), (17, false), (12, false), (20, true)] = true :=
    rupStep (.cons c287 (.cons c178 (.cons c253 (.cons c34 (.cons c125 (.cons c186 (.cons c17 .nil))))))) rfl
  have c474 : Std.Sat.CNF.Clause.eval color [(18, true), (14, false), (16, false), (17, false), (20, true), (28, true)] = true :=
    rupStep (.cons c245 (.cons c205 (.cons c287 (.cons c286 (.cons c473 (.cons c58 (.cons c268 (.cons c222 (.cons c52 .nil))))))))) rfl
  have c475 : Std.Sat.CNF.Clause.eval color [(15, true), (14, false), (16, false), (20, true), (28, true), (30, false)] = true :=
    rupStep (.cons c466 (.cons c474 (.cons c245 (.cons c130 (.cons c222 (.cons c43 (.cons c395 (.cons c202 (.cons c322 (.cons c16 (.cons c17 (.cons c172 .nil)))))))))))) rfl
  have c476 : Std.Sat.CNF.Clause.eval color [(29, false), (30, false), (31, false)] = true :=
    rupStep (.cons c418 (.cons c463 (.cons c245 (.cons c301 (.cons c466 (.cons c469 (.cons c472 (.cons c474 (.cons c475 (.cons c64 (.cons c58 (.cons c292 (.cons c253 (.cons c60 .nil)))))))))))))) rfl
  have c477 : Std.Sat.CNF.Clause.eval color [(14, false), (16, false), (27, false), (28, true), (20, true), (30, false)] = true :=
    rupStep (.cons c466 (.cons c301 (.cons c474 (.cons c475 (.cons c64 (.cons c69 (.cons c292 .nil))))))) rfl
  have c478 : Std.Sat.CNF.Clause.eval color [(16, false), (28, true), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c466 (.cons c245 (.cons c476 (.cons c324 (.cons c236 (.cons c477 (.cons c261 (.cons c262 (.cons c201 (.cons c37 (.cons c175 (.cons c178 (.cons c179 (.cons c42 (.cons c211 (.cons c52 (.cons c55 (.cons c268 .nil)))))))))))))))))) rfl
  have c479 : Std.Sat.CNF.Clause.eval color [(14, true), (18, false), (16, true), (24, false), (27, false), (28, true), (30, false)] = true :=
    rupStep (.cons c256 (.cons c262 (.cons c69 .nil))) rfl
  have c480 : Std.Sat.CNF.Clause.eval color [(28, true), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c236 (.cons c324 (.cons c245 (.cons c301 (.cons c466 (.cons c478 (.cons c157 (.cons c277 (.cons c273 (.cons c479 (.cons c467 (.cons c222 (.cons c226 (.cons c220 (.cons c57 (.cons c47 (.cons c213 .nil)))))))))))))))))) rfl
  have c481 : Std.Sat.CNF.Clause.eval color [(27, false), (15, false), (16, true), (20, true), (29, true), (30, false)] = true :=
    rupStep (.cons c273 (.cons c275 (.cons c236 (.cons c69 (.cons c254 (.cons c276 (.cons c306 (.cons c298 (.cons c292 (.cons c83 (.cons c281 (.cons c213 (.cons c47 .nil))))))))))))) rfl
  have c482 : Std.Sat.CNF.Clause.eval color [(15, false), (14, false), (16, true), (20, true), (29, true), (30, false)] = true :=
    rupStep (.cons c241 (.cons c273 (.cons c275 (.cons c236 (.cons c481 (.cons c169 (.cons c253 (.cons c50 (.cons c363 (.cons c121 (.cons c173 (.cons c181 (.cons c15 (.cons c390 .nil)))))))))))))) rfl
  have c483 : Std.Sat.CNF.Clause.eval color [(14, false), (16, true), (20, true), (29, true), (30, false)] = true :=
    rupStep (.cons c241 (.cons c273 (.cons c275 (.cons c482 (.cons c270 (.cons c222 (.cons c467 (.cons c53 (.cons c156 .nil))))))))) rfl
  have c484 : Std.Sat.CNF.Clause.eval color [(16, true), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c483 (.cons c256 (.cons c261 (.cons c258 (.cons c481 (.cons c393 .nil))))))) rfl
  have c485 : Std.Sat.CNF.Clause.eval color [(27, true), (14, true), (26, false), (15, false), (16, false), (28, false), (20, true), (29, true), (31, false)] = true :=
    rupStep (.cons c258 (.cons c236 (.cons c320 (.cons c253 (.cons c398 (.cons c47 (.cons c296 (.cons c292 (.cons c295 (.cons c37 (.cons c81 (.cons c179 .nil)))))))))))) rfl
  have c486 : Std.Sat.CNF.Clause.eval color [(22, true), (14, true), (26, false), (16, false), (11, false), (20, true), (31, false)] = true :=
    rupStep (.cons c298 (.cons c179 (.cons c37 .nil))) rfl
  have c487 : Std.Sat.CNF.Clause.eval color [(21, true), (22, false), (16, false), (28, false), (20, true), (29, true)] = true :=
    rupStep (.cons c254 (.cons c306 (.cons c292 (.cons c63 .nil)))) rfl
  have c488 : Std.Sat.CNF.Clause.eval color [(14, true), (26, false), (15, false), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c484 (.cons c480 (.cons c476 (.cons c236 (.cons c258 (.cons c485 (.cons c486 (.cons c487 (.cons c37 (.cons c178 (.cons c55 (.cons c296 (.cons c286 (.cons c69 .nil)))))))))))))) rfl
  have c489 : Std.Sat.CNF.Clause.eval color [(22, false), (26, false), (15, false), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c488 (.cons c484 (.cons c480 (.cons c476 (.cons c236 (.cons c487 (.cons c37 (.cons c178 (.cons c54 (.cons c177 (.cons c61 (.cons c405 (.cons c188 .nil))))))))))))) rfl
  have c490 : Std.Sat.CNF.Clause.eval color [(26, false), (15, false), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c484 (.cons c488 (.cons c489 (.cons c299 (.cons c298 (.cons c287 (.cons c69 (.cons c253 (.cons c283 (.cons c61 .nil)))))))))) rfl
  have c491 : Std.Sat.CNF.Clause.eval color [(22, true), (14, false), (15, false), (16, false), (20, true), (30, false)] = true :=
    rupStep (.cons c299 (.cons c298 (.cons c287 (.cons c69 (.cons c253 (.cons c283 (.cons c61 .nil))))))) rfl
  have c492 : Std.Sat.CNF.Clause.eval color [(19, false), (22, false), (23, false), (15, false), (16, false), (28, false), (11, false), (29, true), (31, false)] = true :=
    rupStep (.cons c72 (.cons c57 (.cons c320 .nil))) rfl
  have c493 : Std.Sat.CNF.Clause.eval color [(15, false), (20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c484 (.cons c480 (.cons c476 (.cons c236 (.cons c490 (.cons c314 (.cons c261 (.cons c491 (.cons c487 (.cons c492 (.cons c216 (.cons c296 (.cons c286 (.cons c244 (.cons c48 .nil))))))))))))))) rfl
  have c494 : Std.Sat.CNF.Clause.eval color [(20, true), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c236 (.cons c480 (.cons c484 (.cons c493 (.cons c268 (.cons c270 (.cons c222 (.cons c72 (.cons c487 (.cons c216 (.cons c296 (.cons c286 (.cons c267 (.cons c81 (.cons c261 (.cons c244 (.cons c46 (.cons c178 (.cons c100 (.cons c6 .nil))))))))))))))))))))) rfl
  have c495 : Std.Sat.CNF.Clause.eval color [(18, true), (11, false), (15, true), (14, false), (26, true), (16, false), (20, false), (29, true)] = true :=
    rupStep (.cons c156 (.cons c116 (.cons c314 (.cons c194 (.cons c225 (.cons c9 (.cons c248 (.cons c200 (.cons c44 .nil))))))))) rfl
  have c496 : Std.Sat.CNF.Clause.eval color [(18, false), (22, false), (14, false), (26, true), (16, false), (20, false), (31, false)] = true :=
    rupStep (.cons c59 (.cons c65 (.cons c244 (.cons c316 (.cons c72 (.cons c317 .nil)))))) rfl
  have c497 : Std.Sat.CNF.Clause.eval color [(15, true), (18, true), (14, false), (26, true), (16, false), (20, false), (29, true)] = true :=
    rupStep (.cons c225 (.cons c194 (.cons c116 (.cons c156 (.cons c495 (.cons c9 (.cons c229 .nil))))))) rfl
  have c498 : Std.Sat.CNF.Clause.eval color [(13, true), (8, false), (4, false), (11, true), (26, true), (16, false), (20, false)] = true :=
    rupStep (.cons c100 (.cons c228 (.cons c4 .nil))) rfl
  have c499 : Std.Sat.CNF.Clause.eval color [(11, true), (15, false), (7, false), (18, true), (22, false), (14, false), (26, true), (16, false), (20, false), (30, false)] = true :=
    rupStep (.cons c225 (.cons c152 (.cons c234 (.cons c32 (.cons c161 (.cons c164 (.cons c498 (.cons c58 (.cons c40 (.cons c244 .nil)))))))))) rfl
  have c500 : Std.Sat.CNF.Clause.eval color [(13, false), (11, false), (15, false), (10, false), (7, false), (22, false), (14, false), (26, true), (16, false)] = true :=
    rupStep (.cons c54 (.cons c40 (.cons c244 .nil))) rfl
  have c501 : Std.Sat.CNF.Clause.eval color [(22, false), (14, false), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c314 (.cons c494 (.cons c496 (.cons c194 (.cons c225 (.cons c497 (.cons c499 (.cons c500 (.cons c254 (.cons c200 (.cons c44 (.cons c420 (.cons c279 (.cons c492 .nil))))))))))))))) rfl
  have c502 : Std.Sat.CNF.Clause.eval color [(27, true), (22, true), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c289 (.cons c476 (.cons c270 (.cons c494 (.cons c322 (.cons c373 .nil)))))) rfl
  have c504 : Std.Sat.CNF.Clause.eval color [(14, false), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c494 (.cons c476 (.cons c501 (.cons c270 (.cons c289 (.cons c309 (.cons c502 (.cons c69 (.cons c254 (.cons c61 (.cons c242 (.cons c204 (.cons c459 (.cons c45 .nil)))))))))))))) rfl
  have c505 : Std.Sat.CNF.Clause.eval color [(22, true), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c504 (.cons c476 (.cons c314 (.cons c494 (.cons c270 (.cons c289 (.cons c309 (.cons c502 (.cons c69 (.cons c262 (.cons c331 (.cons c67 (.cons c57 (.cons c230 .nil)))))))))))))) rfl
  have c506 : Std.Sat.CNF.Clause.eval color [(21, true), (15, false), (22, false), (14, true), (26, true), (16, false), (29, true), (31, false)] = true :=
    rupStep (.cons c254 (.cons c262 (.cons c306 (.cons c190 (.cons c72 (.cons c216 (.cons c296 (.cons c280 (.cons c329 (.cons c39 (.cons c235 .nil))))))))))) rfl
  have c507 : Std.Sat.CNF.Clause.eval color [(27, true), (21, false), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c505 (.cons c476 (.cons c314 (.cons c494 (.cons c320 (.cons c322 (.cons c79 (.cons c72 (.cons c296 .nil))))))))) rfl
  have c508 : Std.Sat.CNF.Clause.eval color [(24, true), (28, false), (22, false), (26, true), (16, false), (29, true), (31, false)] = true :=
    rupStep (.cons c296 (.cons c316 (.cons c72 .nil))) rfl
  have c509 : Std.Sat.CNF.Clause.eval color [(28, false), (15, false), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c504 (.cons c505 (.cons c506 (.cons c507 (.cons c314 (.cons c494 (.cons c508 (.cons c79 (.cons c69 (.cons c351 .nil))))))))))) rfl
  have c510 : Std.Sat.CNF.Clause.eval color [(15, false), (26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c505 (.cons c504 (.cons c476 (.cons c314 (.cons c494 (.cons c506 (.cons c507 (.cons c509 (.cons c317 (.cons c79 (.cons c69 (.cons c77 (.cons c234 (.cons c194 (.cons c216 (.cons c279 (.cons c252 (.cons c39 .nil)))))))))))))))))) rfl
  have c511 : Std.Sat.CNF.Clause.eval color [(28, true), (1, false), (15, true), (22, false), (14, true), (23, false), (26, true), (20, false)] = true :=
    rupStep (.cons c156 (.cons c129 (.cons c317 (.cons c101 (.cons c262 (.cons c79 (.cons c142 (.cons c168 (.cons c1 .nil))))))))) rfl
  have c512 : Std.Sat.CNF.Clause.eval color [(25, true), (24, false), (15, true), (22, false), (14, true), (26, true), (16, false), (20, false), (29, true)] = true :=
    rupStep (.cons c314 (.cons c116 (.cons c511 (.cons c306 (.cons c168 (.cons c77 (.cons c355 .nil))))))) rfl
  have c513 : Std.Sat.CNF.Clause.eval color [(26, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c494 (.cons c476 (.cons c314 (.cons c504 (.cons c505 (.cons c510 (.cons c116 (.cons c511 (.cons c508 (.cons c512 (.cons c79 (.cons c269 (.cons c329 .nil))))))))))))) rfl
  have c514 : Std.Sat.CNF.Clause.eval color [(28, false), (22, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c513 (.cons c494 (.cons c476 (.cons c80 (.cons c296 (.cons c72 (.cons c306 (.cons c320 (.cons c312 (.cons c75 (.cons c234 (.cons c57 (.cons c37 (.cons c180 .nil)))))))))))))) rfl
  have c515 : Std.Sat.CNF.Clause.eval color [(25, true), (24, true), (22, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c296 (.cons c514 (.cons c324 (.cons c513 (.cons c494 (.cons c306 (.cons c312 (.cons c75 (.cons c234 (.cons c57 (.cons c37 (.cons c180 .nil))))))))))))) rfl
  have c516 : Std.Sat.CNF.Clause.eval color [(11, true), (1, false), (15, true), (25, false), (19, false), (31, false)] = true :=
    rupStep (.cons c229 (.cons c187 (.cons c12 .nil))) rfl
  have c517 : Std.Sat.CNF.Clause.eval color [(15, true), (24, true), (22, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c515 (.cons c476 (.cons c296 (.cons c514 (.cons c513 (.cons c494 (.cons c116 (.cons c180 (.cons c516 (.cons c37 (.cons c254 (.cons c262 (.cons c266 (.cons c52 (.cons c59 (.cons c459 (.cons c449 .nil))))))))))))))))) rfl
  have c518 : Std.Sat.CNF.Clause.eval color [(21, true), (15, false), (24, true), (28, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c494 (.cons c476 (.cons c254 (.cons c262 (.cons c288 (.cons c61 (.cons c459 .nil))))))) rfl
  have c519 : Std.Sat.CNF.Clause.eval color [(17, false), (21, false), (15, false), (25, false), (19, false), (28, true), (16, false), (20, false)] = true :=
    rupStep (.cons c68 (.cons c67 (.cons c290 .nil))) rfl
  have c520 : Std.Sat.CNF.Clause.eval color [(24, true), (22, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c514 (.cons c494 (.cons c476 (.cons c296 (.cons c515 (.cons c517 (.cons c518 (.cons c519 (.cons c170 (.cons c224 (.cons c32 .nil))))))))))) rfl
  have c521 : Std.Sat.CNF.Clause.eval color [(22, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c513 (.cons c494 (.cons c476 (.cons c514 (.cons c324 (.cons c520 (.cons c71 (.cons c290 (.cons c205 (.cons c83 (.cons c306 (.cons c234 (.cons c77 (.cons c37 (.cons c216 (.cons c252 (.cons c226 (.cons c177 (.cons c42 .nil))))))))))))))))))) rfl
  have c522 : Std.Sat.CNF.Clause.eval color [(19, true), (18, true), (28, true), (15, false), (22, true), (16, false), (20, false), (30, false)] = true :=
    rupStep (.cons c205 (.cons c259 (.cons c290 (.cons c310 (.cons c279 (.cons c226 (.cons c44 (.cons c32 (.cons c98 (.cons c152 (.cons c165 (.cons c4 .nil)))))))))))) rfl
  have c523 : Std.Sat.CNF.Clause.eval color [(28, true), (21, false), (24, false), (22, true), (16, false), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c270 (.cons c324 (.cons c310 (.cons c69 (.cons c194 (.cons c290 (.cons c205 (.cons c522 (.cons c41 (.cons c74 (.cons c98 (.cons c152 (.cons c242 (.cons c4 .nil)))))))))))))) rfl
  have c524 : Std.Sat.CNF.Clause.eval color [(23, false), (19, false), (25, false), (28, false), (21, false), (24, false), (15, false), (22, true), (26, false)] = true :=
    rupStep (.cons c84 (.cons c68 (.cons c283 .nil))) rfl
  have c525 : Std.Sat.CNF.Clause.eval color [(18, true), (23, true), (19, false), (25, false), (22, true), (16, false), (29, true), (31, false)] = true :=
    rupStep (.cons c284 (.cons c270 (.cons c194 (.cons c259 (.cons c251 (.cons c12 (.cons c58 (.cons c113 .nil)))))))) rfl
  have c526 : Std.Sat.CNF.Clause.eval color [(19, false), (25, false), (21, false), (24, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c494 (.cons c521 (.cons c523 (.cons c270 (.cons c513 (.cons c524 (.cons c284 (.cons c525 (.cons c67 .nil)))))))))) rfl
  have c527 : Std.Sat.CNF.Clause.eval color [(23, true), (19, true), (25, false), (21, false), (24, false), (22, true), (16, false), (29, true), (30, false)] = true :=
    rupStep (.cons c216 (.cons c270 (.cons c295 (.cons c284 (.cons c69 (.cons c259 (.cons c251 (.cons c58 (.cons c31 (.cons c165 .nil)))))))))) rfl
  have c528 : Std.Sat.CNF.Clause.eval color [(25, false), (21, false), (24, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c494 (.cons c521 (.cons c523 (.cons c270 (.cons c513 (.cons c526 (.cons c216 (.cons c527 (.cons c84 (.cons c283 (.cons c414 (.cons c235 (.cons c31 (.cons c37 (.cons c39 (.cons c159 .nil))))))))))))))))) rfl
  have c529 : Std.Sat.CNF.Clause.eval color [(21, false), (24, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c521 (.cons c270 (.cons c494 (.cons c523 (.cons c528 (.cons c320 (.cons c294 (.cons c357 (.cons c234 (.cons c57 (.cons c284 (.cons c251 (.cons c55 .nil)))))))))))))) rfl
  have c530 : Std.Sat.CNF.Clause.eval color [(17, false), (19, false), (21, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c521 (.cons c303 (.cons c476 (.cons c306 (.cons c254 (.cons c270 (.cons c513 (.cons c494 (.cons c67 (.cons c194 (.cons c259 (.cons c12 (.cons c56 (.cons c112 .nil)))))))))))))) rfl
  have c531 : Std.Sat.CNF.Clause.eval color [(19, false), (24, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c521 (.cons c529 (.cons c303 (.cons c476 (.cons c306 (.cons c270 (.cons c513 (.cons c494 (.cons c530 (.cons c170 (.cons c283 (.cons c242 (.cons c32 (.cons c84 (.cons c57 (.cons c138 (.cons c207 (.cons c182 (.cons c98 (.cons c3 .nil)))))))))))))))))))) rfl
  have c532 : Std.Sat.CNF.Clause.eval color [(28, true), (19, true), (13, false), (21, true), (15, false), (22, true), (16, false), (20, false), (30, false)] = true :=
    rupStep (.cons c280 (.cons c262 (.cons c522 (.cons c61 .nil)))) rfl
  have c533 : Std.Sat.CNF.Clause.eval color [(24, false), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c521 (.cons c270 (.cons c513 (.cons c494 (.cons c529 (.cons c254 (.cons c306 (.cons c303 (.cons c531 (.cons c216 (.cons c280 (.cons c532 (.cons c84 (.cons c235 (.cons c56 (.cons c39 (.cons c190 .nil)))))))))))))))))) rfl
  have c534 : Std.Sat.CNF.Clause.eval color [(21, true), (16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c533 (.cons c296 (.cons c521 (.cons c270 (.cons c494 (.cons c306 (.cons c530 (.cons c170 (.cons c224 (.cons c32 .nil))))))))))) rfl
  have c535 : Std.Sat.CNF.Clause.eval color [(25, false), (21, false), (23, false), (24, true), (15, false), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c296 (.cons c68 (.cons c170 (.cons c224 (.cons c32 .nil))))) rfl
  have c536 : Std.Sat.CNF.Clause.eval color [(16, false), (30, false), (31, false)] = true :=
    rupStep (.cons c494 (.cons c476 (.cons c521 (.cons c270 (.cons c533 (.cons c296 (.cons c308 (.cons c534 (.cons c535 (.cons c320 (.cons c57 (.cons c234 (.cons c67 (.cons c242 (.cons c224 (.cons c230 (.cons c51 .nil))))))))))))))))) rfl
  have c537 : Std.Sat.CNF.Clause.eval color [(11, true), (25, true), (21, false), (19, false), (24, true), (3, false), (16, true), (20, false)] = true :=
    rupStep (.cons c312 (.cons c203 (.cons c176 (.cons c234 (.cons c75 (.cons c277 (.cons c223 (.cons c98 (.cons c22 (.cons c154 (.cons c128 (.cons c2 .nil)))))))))))) rfl
  have c538 : Std.Sat.CNF.Clause.eval color [(25, true), (21, false), (24, true), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c296 (.cons c536 (.cons c144 (.cons c494 (.cons c316 (.cons c320 (.cons c312 (.cons c537 (.cons c57 (.cons c256 (.cons c264 (.cons c56 .nil))))))))))))) rfl
  have c539 : Std.Sat.CNF.Clause.eval color [(15, true), (21, false), (24, true), (30, false), (31, false)] = true :=
    rupStep (.cons c538 (.cons c536 (.cons c203 (.cons c476 (.cons c296 (.cons c494 (.cons c116 (.cons c270 (.cons c256 (.cons c264 (.cons c516 (.cons c30 (.cons c73 (.cons c44 (.cons c163 (.cons c194 (.cons c243 (.cons c213 (.cons c38 .nil))))))))))))))))))) rfl
  have c540 : Std.Sat.CNF.Clause.eval color [(21, false), (24, true), (30, false), (31, false)] = true :=
    rupStep (.cons c536 (.cons c203 (.cons c476 (.cons c296 (.cons c144 (.cons c494 (.cons c538 (.cons c539 (.cons c535 (.cons c213 (.cons c308 (.cons c284 (.cons c73 (.cons c194 (.cons c257 (.cons c243 (.cons c251 (.cons c12 (.cons c47 (.cons c31 (.cons c107 (.cons c152 (.cons c3 (.cons c24 (.cons c92 .nil))))))))))))))))))))))))) rfl
  have c541 : Std.Sat.CNF.Clause.eval color [(15, false), (24, true), (30, false), (31, false)] = true :=
    rupStep (.cons c540 (.cons c305 (.cons c536 (.cons c232 (.cons c476 (.cons c254 (.cons c296 (.cons c57 (.cons c213 (.cons c284 (.cons c47 .nil))))))))))) rfl
  have c542 : Std.Sat.CNF.Clause.eval color [(24, true), (30, false), (31, false)] = true :=
    rupStep (.cons c536 (.cons c494 (.cons c476 (.cons c296 (.cons c203 (.cons c540 (.cons c254 (.cons c306 (.cons c232 (.cons c541 (.cons c116 (.cons c256 (.cons c264 (.cons c12 (.cons c44 (.cons c191 .nil)))))))))))))))) rfl
  have c543 : Std.Sat.CNF.Clause.eval color [(23, true), (15, true), (24, false), (16, true), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c264 (.cons c270 (.cons c314 (.cons c80 (.cons c425 (.cons c290 (.cons c450 .nil))))))) rfl
  have c544 : Std.Sat.CNF.Clause.eval color [(15, true), (19, false), (24, false), (16, true), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c270 (.cons c543 (.cons c77 (.cons c276 (.cons c306 (.cons c269 (.cons c83 .nil))))))) rfl
  have c545 : Std.Sat.CNF.Clause.eval color [(22, false), (23, false), (19, false), (24, false), (16, true), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c77 (.cons c276 (.cons c306 (.cons c83 (.cons c80 (.cons c324 .nil)))))) rfl
  have c546 : Std.Sat.CNF.Clause.eval color [(25, false), (26, false), (10, false), (28, false), (23, false), (15, false), (24, false), (16, true), (20, false), (30, false)] = true :=
    rupStep (.cons c32 (.cons c84 (.cons c169 .nil))) rfl
  have c547 : Std.Sat.CNF.Clause.eval color [(25, true), (23, false), (19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c494 (.cons c536 (.cons c542 (.cons c544 (.cons c306 (.cons c320 (.cons c69 (.cons c57 (.cons c234 .nil)))))))))) rfl
  have c548 : Std.Sat.CNF.Clause.eval color [(23, false), (19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c494 (.cons c536 (.cons c542 (.cons c544 (.cons c545 (.cons c277 (.cons c223 (.cons c547 (.cons c32 (.cons c546 (.cons c169 (.cons c170 (.cons c276 (.cons c74 .nil))))))))))))))) rfl
  have c549 : Std.Sat.CNF.Clause.eval color [(18, true), (25, false), (19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c548 (.cons c314 (.cons c284 (.cons c536 (.cons c213 (.cons c494 (.cons c542 (.cons c544 (.cons c144 (.cons c194 (.cons c290 (.cons c251 (.cons c12 (.cons c80 (.cons c39 (.cons c113 (.cons c107 (.cons c98 (.cons c3 .nil)))))))))))))))))))) rfl
  have c550 : Std.Sat.CNF.Clause.eval color [(25, false), (21, false), (19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c548 (.cons c284 (.cons c494 (.cons c536 (.cons c542 (.cons c544 (.cons c549 (.cons c69 (.cons c73 (.cons c169 (.cons c223 (.cons c32 .nil))))))))))))) rfl
  have c551 : Std.Sat.CNF.Clause.eval color [(21, false), (19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c548 (.cons c284 (.cons c494 (.cons c536 (.cons c542 (.cons c544 (.cons c550 (.cons c320 (.cons c69 (.cons c234 (.cons c251 (.cons c55 .nil))))))))))))) rfl
  have c552 : Std.Sat.CNF.Clause.eval color [(19, false), (30, false), (31, false)] = true :=
    rupStep (.cons c542 (.cons c536 (.cons c494 (.cons c476 (.cons c544 (.cons c548 (.cons c213 (.cons c284 (.cons c551 (.cons c254 (.cons c232 (.cons c47 .nil)))))))))))) rfl
  have c553 : Std.Sat.CNF.Clause.eval color [(21, true), (19, true), (24, false), (16, true), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c274 (.cons c276 (.cons c306 (.cons c293 (.cons c80 (.cons c83 (.cons c324 .nil))))))) rfl
  have c554 : Std.Sat.CNF.Clause.eval color [(18, true), (28, true), (25, true), (16, true), (20, false)] = true :=
    rupStep (.cons c272 (.cons c234 (.cons c423 .nil))) rfl
  have c555 : Std.Sat.CNF.Clause.eval color [(26, false), (27, false), (25, true), (19, true), (24, false), (16, true), (20, false), (30, false)] = true :=
    rupStep (.cons c274 (.cons c80 (.cons c226 (.cons c554 (.cons c479 (.cons c53 .nil)))))) rfl
  have c556 : Std.Sat.CNF.Clause.eval color [(18, false), (26, true), (27, false), (21, false), (22, false), (24, false), (16, true), (20, false), (30, false)] = true :=
    rupStep (.cons c69 (.cons c354 .nil)) rfl
  have c557 : Std.Sat.CNF.Clause.eval color [(25, true), (19, true), (24, false), (16, true), (20, false), (29, true), (30, false)] = true :=
    rupStep (.cons c553 (.cons c249 (.cons c274 (.cons c216 (.cons c320 (.cons c555 (.cons c244 (.cons c556 (.cons c257 (.cons c225 (.cons c234 (.cons c46 .nil)))))))))))) rfl
  have c558 : Std.Sat.CNF.Clause.eval color [(30, false), (31, false)] = true :=
    rupStep (.cons c476 (.cons c494 (.cons c536 (.cons c542 (.cons c552 (.cons c274 (.cons c553 (.cons c557 (.cons c79 (.cons c295 (.cons c267 (.cons c314 (.cons c69 (.cons c80 (.cons c290 .nil))))))))))))))) rfl
  have c559 : Std.Sat.CNF.Clause.eval color [(25, false), (16, true), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c278 (.cons c79 (.cons c263 (.cons c277 (.cons c311 (.cons c274 (.cons c84 (.cons c524 (.cons c283 (.cons c270 (.cons c66 .nil))))))))))) rfl
  have c560 : Std.Sat.CNF.Clause.eval color [(22, true), (26, false), (29, false), (27, true), (23, false), (20, false), (30, true)] = true :=
    rupStep (.cons c263 (.cons c283 (.cons c66 .nil))) rfl
  have c561 : Std.Sat.CNF.Clause.eval color [(17, true), (11, false), (13, false), (5, false), (25, true), (16, true)] = true :=
    rupStep (.cons c192 (.cons c264 (.cons c214 (.cons c29 .nil)))) rfl
  have c562 : Std.Sat.CNF.Clause.eval color [(27, true), (16, true), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c559 (.cons c278 (.cons c320 (.cons c319 (.cons c169 (.cons c560 (.cons c77 (.cons c206 (.cons c249 (.cons c235 (.cons c561 (.cons c66 (.cons c257 (.cons c443 (.cons c399 .nil))))))))))))))) rfl
  have c563 : Std.Sat.CNF.Clause.eval color [(14, true), (27, false), (16, true), (21, false), (24, false)] = true :=
    rupStep (.cons c239 (.cons c256 (.cons c257 (.cons c60 .nil)))) rfl
  have c564 : Std.Sat.CNF.Clause.eval color [(29, false), (26, false), (16, true), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c562 (.cons c563 (.cons c559 (.cons c192 (.cons c278 (.cons c66 (.cons c158 (.cons c272 (.cons c264 (.cons c214 (.cons c60 (.cons c27 (.cons c199 (.cons c242 (.cons c165 (.cons c76 (.cons c23 (.cons c182 .nil)))))))))))))))))) rfl
  have c565 : Std.Sat.CNF.Clause.eval color [(18, false), (28, false), (29, true), (26, false), (27, false), (7, false), (23, false), (16, true), (20, false), (21, false), (24, false)] = true :=
    rupStep (.cons c144 (.cons c76 (.cons c274 (.cons c270 (.cons c21 (.cons c60 (.cons c228 (.cons c199 (.cons c22 .nil))))))))) rfl
  have c566 : Std.Sat.CNF.Clause.eval color [(26, false), (16, true), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c562 (.cons c563 (.cons c559 (.cons c192 (.cons c278 (.cons c564 (.cons c326 (.cons c565 (.cons c272 (.cons c234 (.cons c56 .nil))))))))))) rfl
  have c567 : Std.Sat.CNF.Clause.eval color [(16, true), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c131 (.cons c278 (.cons c559 (.cons c192 (.cons c562 (.cons c566 (.cons c311 (.cons c77 (.cons c244 (.cons c17 (.cons c272 (.cons c264 (.cons c60 .nil))))))))))))) rfl
  have c568 : Std.Sat.CNF.Clause.eval color [(19, true), (26, true), (16, false), (20, false), (24, false), (30, true)] = true :=
    rupStep (.cons c323 (.cons c206 (.cons c244 (.cons c45 .nil)))) rfl
  have c569 : Std.Sat.CNF.Clause.eval color [(26, true), (18, false), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c567 (.cons c311 (.cons c65 (.cons c568 (.cons c73 (.cons c158 (.cons c204 (.cons c26 (.cons c219 (.cons c238 (.cons c188 (.cons c40 .nil)))))))))))) rfl
  have c570 : Std.Sat.CNF.Clause.eval color [(25, true), (22, true), (18, false), (27, false), (16, false), (20, false), (21, false), (24, false)] = true :=
    rupStep (.cons c310 (.cons c294 (.cons c70 (.cons c334 (.cons c242 (.cons c60 .nil)))))) rfl
  have c571 : Std.Sat.CNF.Clause.eval color [(12, false), (18, false), (27, false), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c567 (.cons c569 (.cons c71 (.cons c570 (.cons c263 (.cons c51 (.cons c60 (.cons c102 (.cons c270 (.cons c202 (.cons c4 (.cons c85 (.cons c158 (.cons c226 (.cons c70 .nil))))))))))))))) rfl
  have c572 : Std.Sat.CNF.Clause.eval color [(18, false), (27, false), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c567 (.cons c569 (.cons c71 (.cons c263 (.cons c571 (.cons c242 (.cons c70 (.cons c206 (.cons c165 (.cons c30 (.cons c231 (.cons c228 (.cons c61 .nil))))))))))))) rfl
  have c573 : Std.Sat.CNF.Clause.eval color [(19, true), (12, true), (11, true), (18, true), (21, false), (30, true)] = true :=
    rupStep (.cons c228 (.cons c152 (.cons c234 (.cons c183 (.cons c206 (.cons c165 (.cons c279 (.cons c139 (.cons c18 (.cons c31 (.cons c185 .nil))))))))))) rfl
  have c574 : Std.Sat.CNF.Clause.eval color [(12, true), (11, true), (26, false), (27, false), (20, false), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c572 (.cons c152 (.cons c234 (.cons c567 (.cons c240 (.cons c228 (.cons c218 (.cons c573 (.cons c52 (.cons c25 (.cons c242 (.cons c194 (.cons c519 (.cons c85 .nil)))))))))))))) rfl
  have c575 : Std.Sat.CNF.Clause.eval color [(26, false), (27, false), (20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c572 (.cons c183 (.cons c567 (.cons c37 (.cons c234 (.cons c152 (.cons c574 (.cons c26 (.cons c205 (.cons c206 (.cons c72 (.cons c84 (.cons c85 (.cons c525 .nil))))))))))))))) rfl
  have c576 : Std.Sat.CNF.Clause.eval color [(27, false), (20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c567 (.cons c572 (.cons c575 (.cons c311 (.cons c323 (.cons c568 (.cons c72 (.cons c351 .nil))))))))) rfl
  have c577 : Std.Sat.CNF.Clause.eval color [(26, true), (27, true), (16, false), (20, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c311 (.cons c323 (.cons c319 (.cons c568 (.cons c72 .nil)))))) rfl
  have c578 : Std.Sat.CNF.Clause.eval color [(22, false), (25, false), (19, false), (20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c567 (.cons c576 (.cons c577 (.cons c71 (.cons c81 (.cons c72 (.cons c290 .nil)))))))) rfl
  have c579 : Std.Sat.CNF.Clause.eval color [(25, false), (19, false), (20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c567 (.cons c576 (.cons c577 (.cons c578 (.cons c263 (.cons c283 (.cons c70 (.cons c183 (.cons c215 (.cons c37 (.cons c152 (.cons c27 (.cons c326 (.cons c270 (.cons c525 (.cons c524 .nil))))))))))))))))) rfl
  have c580 : Std.Sat.CNF.Clause.eval color [(19, false), (20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c567 (.cons c576 (.cons c577 (.cons c579 (.cons c313 (.cons c320 (.cons c77 (.cons c560 .nil))))))))) rfl
  have c581 : Std.Sat.CNF.Clause.eval color [(20, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c567 (.cons c576 (.cons c577 (.cons c580 (.cons c206 (.cons c235 (.cons c295 (.cons c37 (.cons c183 (.cons c71 (.cons c263 (.cons c283 (.cons c44 .nil)))))))))))))) rfl
  have c582 : Std.Sat.CNF.Clause.eval color [(22, true), (19, true), (26, false), (20, true), (24, false), (30, true)] = true :=
    rupStep (.cons c286 (.cons c206 (.cons c302 (.cons c227 (.cons c263 (.cons c274 (.cons c43 (.cons c245 (.cons c127 (.cons c165 (.cons c242 (.cons c15 (.cons c236 (.cons c235 (.cons c85 .nil))))))))))))))) rfl
  have c583 : Std.Sat.CNF.Clause.eval color [(19, true), (26, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c581 (.cons c302 (.cons c286 (.cons c582 (.cons c81 (.cons c295 (.cons c278 (.cons c267 (.cons c281 (.cons c60 (.cons c245 (.cons c165 (.cons c85 (.cons c216 (.cons c236 (.cons c31 (.cons c37 (.cons c178 .nil))))))))))))))))))) rfl
  have c584 : Std.Sat.CNF.Clause.eval color [(22, false), (26, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c583 (.cons c558 (.cons c581 (.cons c302 (.cons c227 (.cons c81 (.cons c278 (.cons c72 (.cons c52 (.cons c245 (.cons c290 (.cons c178 (.cons c253 (.cons c60 (.cons c36 (.cons c247 .nil)))))))))))))))) rfl
  have c585 : Std.Sat.CNF.Clause.eval color [(12, false), (16, false), (27, false), (18, false), (14, false), (22, true), (10, false), (21, false), (24, false)] = true :=
    rupStep (.cons c60 (.cons c43 (.cons c202 .nil))) rfl
  have c586 : Std.Sat.CNF.Clause.eval color [(16, false), (27, false), (14, false), (22, true), (19, false), (26, false), (25, false), (10, false), (20, true), (21, false), (24, false)] = true :=
    rupStep (.cons c287 (.cons c585 (.cons c245 (.cons c242 (.cons c85 (.cons c64 (.cons c270 .nil))))))) rfl
  have c587 : Std.Sat.CNF.Clause.eval color [(27, false), (22, true), (19, false), (26, false), (20, true), (21, false), (24, false), (30, true)] = true :=
    rupStep (.cons c263 (.cons c302 (.cons c227 (.cons c586 (.cons c278 (.cons c277 (.cons c84 .nil))))))) rfl
  have c588 : Std.Sat.CNF.Clause.eval color [(16, true), (27, true), (22, true), (26, false), (20, true), (31, false)] = true :=
    rupStep (.cons c283 (.cons c253 (.cons c287 (.cons c558 (.cons c278 (.cons c277 (.cons c393 (.cons c202 (.cons c143 (.cons c22 .nil)))))))))) rfl
  have c589 : Std.Sat.CNF.Clause.eval color [(26, false), (21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c581 (.cons c302 (.cons c227 (.cons c583 (.cons c584 (.cons c263 (.cons c287 (.cons c587 (.cons c253 (.cons c283 (.cons c588 (.cons c61 (.cons c270 (.cons c202 (.cons c49 (.cons c43 (.cons c209 .nil)))))))))))))))))) rfl
  have c590 : Std.Sat.CNF.Clause.eval color [(16, false), (26, true), (20, true), (31, false)] = true :=
    rupStep (.cons c261 (.cons c558 (.cons c323 (.cons c311 (.cons c302 (.cons c227 (.cons c72 (.cons c206 (.cons c286 (.cons c244 (.cons c43 .nil))))))))))) rfl
  have c591 : Std.Sat.CNF.Clause.eval color [(21, false), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c581 (.cons c227 (.cons c589 (.cons c311 (.cons c261 (.cons c590 (.cons c131 (.cons c273 (.cons c181 (.cons c16 .nil))))))))))) rfl
  have c592 : Std.Sat.CNF.Clause.eval color [(26, true), (20, true), (21, true), (31, false)] = true :=
    rupStep (.cons c276 (.cons c590 .nil)) rfl
  have c593 : Std.Sat.CNF.Clause.eval color [(16, false), (20, true), (21, true), (31, false)] = true :=
    rupStep (.cons c592 (.cons c292 (.cons c298 (.cons c558 (.cons c302 (.cons c227 (.cons c72 (.cons c52 (.cons c262 (.cons c178 (.cons c250 (.cons c36 (.cons c474 .nil))))))))))))) rfl
  have c594 : Std.Sat.CNF.Clause.eval color [(20, true), (24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c591 (.cons c246 (.cons c227 (.cons c302 (.cons c298 (.cons c592 (.cons c593 (.cons c278 (.cons c232 (.cons c83 (.cons c269 (.cons c253 (.cons c50 (.cons c393 (.cons c258 .nil)))))))))))))))) rfl
  have c595 : Std.Sat.CNF.Clause.eval color [(14, true), (22, false), (16, true), (26, false), (20, false), (21, true), (24, false)] = true :=
    rupStep (.cons c257 (.cons c262 (.cons c76 .nil))) rfl
  have c596 : Std.Sat.CNF.Clause.eval color [(22, false), (23, false), (16, true), (26, false), (20, false), (12, false), (21, true), (24, false)] = true :=
    rupStep (.cons c232 (.cons c595 (.cons c56 (.cons c264 (.cons c282 (.cons c280 (.cons c250 (.cons c83 (.cons c50 (.cons c193 (.cons c138 (.cons c21 .nil)))))))))))) rfl
  have c597 : Std.Sat.CNF.Clause.eval color [(16, true), (26, false), (20, false), (21, true), (24, false), (30, true)] = true :=
    rupStep (.cons c246 (.cons c278 (.cons c232 (.cons c596 (.cons c263 (.cons c223 (.cons c56 (.cons c264 (.cons c250 (.cons c50 .nil)))))))))) rfl
  have c598 : Std.Sat.CNF.Clause.eval color [(10, false), (22, true), (26, false), (20, false), (21, true), (24, false), (30, true)] = true :=
    rupStep (.cons c303 (.cons c263 (.cons c597 (.cons c246 (.cons c51 (.cons c183 (.cons c266 (.cons c34 (.cons c205 (.cons c200 (.cons c54 (.cons c58 (.cons c234 (.cons c283 (.cons c84 .nil))))))))))))))) rfl
  have c599 : Std.Sat.CNF.Clause.eval color [(17, true), (22, true), (26, false), (20, false), (21, true), (24, false), (30, true)] = true :=
    rupStep (.cons c598 (.cons c303 (.cons c597 (.cons c246 (.cons c158 (.cons c282 (.cons c283 (.cons c138 (.cons c26 (.cons c84 (.cons c173 (.cons c202 (.cons c196 (.cons c205 (.cons c20 .nil))))))))))))))) rfl
  have c600 : Std.Sat.CNF.Clause.eval color [(22, true), (26, false), (20, false), (21, true), (24, false), (30, true)] = true :=
    rupStep (.cons c597 (.cons c246 (.cons c263 (.cons c303 (.cons c599 (.cons c66 (.cons c270 (.cons c254 (.cons c58 .nil))))))))) rfl
  have c601 : Std.Sat.CNF.Clause.eval color [(14, false), (23, false), (17, false), (15, false), (16, false), (26, false), (20, false), (12, false), (21, true)] = true :=
    rupStep (.cons c58 (.cons c66 (.cons c254 .nil))) rfl
  have c602 : Std.Sat.CNF.Clause.eval color [(14, true), (26, false), (20, false), (21, true), (24, false), (30, true)] = true :=
    rupStep (.cons c597 (.cons c600 (.cons c71 (.cons c246 (.cons c262 (.cons c190 (.cons c221 (.cons c45 (.cons c200 (.cons c206 (.cons c40 .nil))))))))))) rfl
  have c603 : Std.Sat.CNF.Clause.eval color [(17, false), (14, false), (18, true), (16, false), (26, false), (20, false), (12, false), (21, true)] = true :=
    rupStep (.cons c266 (.cons c58 (.cons c601 (.cons c251 .nil)))) rfl
  have c604 : Std.Sat.CNF.Clause.eval color [(26, false), (24, false), (31, false)] = true :=
    rupStep (.cons c594 (.cons c558 (.cons c591 (.cons c246 (.cons c597 (.cons c600 (.cons c71 (.cons c602 (.cons c603 (.cons c158 (.cons c282 (.cons c26 (.cons c337 (.cons c205 .nil)))))))))))))) rfl
  have c605 : Std.Sat.CNF.Clause.eval color [(24, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c591 (.cons c594 (.cons c604 (.cons c311 (.cons c323 (.cons c276 (.cons c568 (.cons c577 (.cons c72 (.cons c347 .nil))))))))))) rfl
  have c606 : Std.Sat.CNF.Clause.eval color [(26, true), (21, true), (20, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c605 (.cons c291 (.cons c311 (.cons c323 (.cons c276 (.cons c316 (.cons c496 (.cons c72 (.cons c260 .nil)))))))))) rfl
  have c607 : Std.Sat.CNF.Clause.eval color [(22, false), (16, false), (21, true), (20, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c246 (.cons c605 (.cons c318 (.cons c291 (.cons c59 (.cons c155 (.cons c262 (.cons c190 (.cons c260 (.cons c72 (.cons c282 (.cons c17 (.cons c67 (.cons c123 (.cons c102 (.cons c4 .nil))))))))))))))))) rfl
  have c608 : Std.Sat.CNF.Clause.eval color [(16, false), (21, true), (20, false), (31, false)] = true :=
    rupStep (.cons c606 (.cons c558 (.cons c246 (.cons c605 (.cons c291 (.cons c607 (.cons c263 (.cons c308 (.cons c51 (.cons c224 (.cons c601 (.cons c66 (.cons c270 .nil))))))))))))) rfl
  have c609 : Std.Sat.CNF.Clause.eval color [(22, true), (21, true), (20, false), (31, false)] = true :=
    rupStep (.cons c608 (.cons c232 (.cons c558 (.cons c278 (.cons c606 (.cons c605 (.cons c318 (.cons c263 (.cons c274 (.cons c56 (.cons c57 (.cons c264 .nil)))))))))))) rfl
  have c610 : Std.Sat.CNF.Clause.eval color [(17, true), (16, true), (21, true), (31, false)] = true :=
    rupStep (.cons c232 (.cons c558 (.cons c278 (.cons c605 (.cons c318 (.cons c264 (.cons c280 (.cons c57 .nil)))))))) rfl
  have c611 : Std.Sat.CNF.Clause.eval color [(21, true), (20, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c605 (.cons c318 (.cons c246 (.cons c606 (.cons c608 (.cons c131 (.cons c278 (.cons c232 (.cons c609 (.cons c610 (.cons c56 (.cons c17 (.cons c190 .nil)))))))))))))) rfl
  have c612 : Std.Sat.CNF.Clause.eval color [(14, true), (23, false), (20, false), (31, false)] = true :=
    rupStep (.cons c611 (.cons c558 (.cons c605 (.cons c291 (.cons c263 (.cons c260 (.cons c75 .nil))))))) rfl
  have c613 : Std.Sat.CNF.Clause.eval color [(22, false), (16, true), (20, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c278 (.cons c612 (.cons c611 (.cons c605 (.cons c318 (.cons c291 (.cons c75 (.cons c296 (.cons c249 (.cons c82 (.cons c316 (.cons c66 (.cons c264 (.cons c224 (.cons c36 (.cons c176 (.cons c50 (.cons c561 (.cons c165 .nil)))))))))))))))))))) rfl
  have c614 : Std.Sat.CNF.Clause.eval color [(17, true), (22, true), (14, false), (16, true), (31, false)] = true :=
    rupStep (.cons c274 (.cons c223 (.cons c605 (.cons c203 (.cons c558 (.cons c278 (.cons c318 (.cons c158 (.cons c264 (.cons c242 (.cons c57 (.cons c24 (.cons c176 .nil))))))))))))) rfl
  have c615 : Std.Sat.CNF.Clause.eval color [(16, true), (20, false), (31, false)] = true :=
    rupStep (.cons c611 (.cons c558 (.cons c605 (.cons c318 (.cons c278 (.cons c612 (.cons c613 (.cons c311 (.cons c274 (.cons c614 (.cons c74 (.cons c56 (.cons c66 (.cons c537 (.cons c144 .nil))))))))))))))) rfl
  have c616 : Std.Sat.CNF.Clause.eval color [(17, true), (22, true), (14, false), (20, false), (31, false)] = true :=
    rupStep (.cons c615 (.cons c558 (.cons c605 (.cons c291 (.cons c224 (.cons c242 (.cons c51 .nil))))))) rfl
  have c617 : Std.Sat.CNF.Clause.eval color [(22, true), (23, false), (14, false), (20, false), (31, false)] = true :=
    rupStep (.cons c615 (.cons c611 (.cons c558 (.cons c605 (.cons c291 (.cons c311 (.cons c616 (.cons c66 (.cons c70 (.cons c296 .nil)))))))))) rfl
  have c618 : Std.Sat.CNF.Clause.eval color [(23, false), (14, false), (20, false), (31, false)] = true :=
    rupStep (.cons c615 (.cons c611 (.cons c558 (.cons c605 (.cons c318 (.cons c291 (.cons c617 (.cons c59 (.cons c75 (.cons c496 (.cons c165 (.cons c296 (.cons c82 (.cons c66 (.cons c252 (.cons c214 (.cons c158 (.cons c265 (.cons c224 (.cons c188 (.cons c29 (.cons c36 (.cons c9 (.cons c107 .nil)))))))))))))))))))))))) rfl
  have c619 : Std.Sat.CNF.Clause.eval color [(19, true), (14, false), (20, false), (31, false)] = true :=
    rupStep (.cons c605 (.cons c558 (.cons c291 (.cons c615 (.cons c618 (.cons c308 (.cons c59 (.cons c99 (.cons c312 (.cons c206 (.cons c267 (.cons c165 (.cons c5 (.cons c224 (.cons c218 (.cons c30 .nil)))))))))))))))) rfl
  have c620 : Std.Sat.CNF.Clause.eval color [(14, false), (20, false), (31, false)] = true :=
    rupStep (.cons c615 (.cons c611 (.cons c558 (.cons c605 (.cons c291 (.cons c618 (.cons c308 (.cons c312 (.cons c496 (.cons c619 (.cons c70 (.cons c72 (.cons c224 (.cons c182 (.cons c36 .nil))))))))))))))) rfl
  have c621 : Std.Sat.CNF.Clause.eval color [(20, false), (31, false)] = true :=
    rupStep (.cons c558 (.cons c605 (.cons c291 (.cons c611 (.cons c615 (.cons c620 (.cons c263 (.cons c260 (.cons c612 (.cons c70 (.cons c312 (.cons c230 (.cons c72 (.cons c323 (.cons c182 (.cons c37 .nil)))))))))))))))) rfl
  have c622 : Std.Sat.CNF.Clause.eval color [(31, false)] = true :=
    rupStep (.cons c558 (.cons c605 (.cons c291 (.cons c318 (.cons c621 (.cons c227 (.cons c302 (.cons c301 (.cons c275 (.cons c299 (.cons c72 (.cons c590 (.cons c593 (.cons c296 (.cons c260 (.cons c36 (.cons c82 (.cons c178 (.cons c180 (.cons c281 (.cons c61 .nil))))))))))))))))))))) rfl
  have c623 : Std.Sat.CNF.Clause.eval color [(24, true), (17, false), (19, true), (14, false), (20, true)] = true :=
    rupStep (.cons c622 (.cons c292 (.cons c286 (.cons c297 (.cons c195 (.cons c217 (.cons c301 (.cons c299 (.cons c296 (.cons c49 (.cons c178 (.cons c253 (.cons c128 (.cons c16 (.cons c17 (.cons c227 (.cons c244 (.cons c86 .nil)))))))))))))))))) rfl
  have c624 : Std.Sat.CNF.Clause.eval color [(26, false), (22, false), (24, false), (19, true), (20, true)] = true :=
    rupStep (.cons c622 (.cons c292 (.cons c286 (.cons c297 (.cons c217 (.cons c81 (.cons c271 (.cons c295 (.cons c69 (.cons c48 (.cons c327 (.cons c245 (.cons c85 .nil))))))))))))) rfl
  have c625 : Std.Sat.CNF.Clause.eval color [(26, true), (24, false), (19, true), (14, false), (20, true)] = true :=
    rupStep (.cons c622 (.cons c292 (.cons c286 (.cons c195 (.cons c217 (.cons c244 (.cons c48 (.cons c222 (.cons c231 (.cons c46 (.cons c38 (.cons c178 (.cons c100 (.cons c206 (.cons c6 .nil))))))))))))))) rfl
  have c626 : Std.Sat.CNF.Clause.eval color [(17, false), (19, true), (14, false), (20, true)] = true :=
    rupStep (.cons c622 (.cons c292 (.cons c286 (.cons c297 (.cons c217 (.cons c623 (.cons c625 (.cons c624 (.cons c255 (.cons c274 (.cons c49 (.cons c61 (.cons c270 .nil))))))))))))) rfl
  have c627 : Std.Sat.CNF.Clause.eval color [(19, true), (14, false), (20, true)] = true :=
    rupStep (.cons c622 (.cons c217 (.cons c286 (.cons c292 (.cons c626 (.cons c285 (.cons c265 (.cons c625 (.cons c48 (.cons c624 (.cons c242 .nil))))))))))) rfl
  have c628 : Std.Sat.CNF.Clause.eval color [(16, true), (1, true)] = true :=
    rupStep (.cons c622 (.cons c117 .nil)) rfl
  have c629 : Std.Sat.CNF.Clause.eval color [(17, true), (3, true)] = true :=
    rupStep (.cons c622 (.cons c145 .nil)) rfl
  have c630 : Std.Sat.CNF.Clause.eval color [(18, true), (5, true)] = true :=
    rupStep (.cons c622 (.cons c171 .nil)) rfl
  have c631 : Std.Sat.CNF.Clause.eval color [(7, true), (19, true)] = true :=
    rupStep (.cons c622 (.cons c195 .nil)) rfl
  have c632 : Std.Sat.CNF.Clause.eval color [(20, true), (9, true)] = true :=
    rupStep (.cons c622 (.cons c217 .nil)) rfl
  have c633 : Std.Sat.CNF.Clause.eval color [(11, true), (21, true)] = true :=
    rupStep (.cons c622 (.cons c237 .nil)) rfl
  have c634 : Std.Sat.CNF.Clause.eval color [(13, true), (22, true)] = true :=
    rupStep (.cons c622 (.cons c255 .nil)) rfl
  have c635 : Std.Sat.CNF.Clause.eval color [(23, true), (15, true)] = true :=
    rupStep (.cons c622 (.cons c271 .nil)) rfl
  have c636 : Std.Sat.CNF.Clause.eval color [(17, true), (24, true)] = true :=
    rupStep (.cons c622 (.cons c285 .nil)) rfl
  have c637 : Std.Sat.CNF.Clause.eval color [(19, true), (25, true)] = true :=
    rupStep (.cons c622 (.cons c297 .nil)) rfl
  have c638 : Std.Sat.CNF.Clause.eval color [(21, true), (26, true)] = true :=
    rupStep (.cons c622 (.cons c307 .nil)) rfl
  have c639 : Std.Sat.CNF.Clause.eval color [(27, true), (23, true)] = true :=
    rupStep (.cons c622 (.cons c315 .nil)) rfl
  have c640 : Std.Sat.CNF.Clause.eval color [(25, true), (28, true)] = true :=
    rupStep (.cons c622 (.cons c321 .nil)) rfl
  have c641 : Std.Sat.CNF.Clause.eval color [(27, true), (29, true)] = true :=
    rupStep (.cons c622 (.cons c325 .nil)) rfl
  have c642 : Std.Sat.CNF.Clause.eval color [(29, true), (30, true)] = true :=
    rupStep (.cons c622 (.cons c327 .nil)) rfl
  have c643 : Std.Sat.CNF.Clause.eval color [(22, true), (17, true), (19, false), (20, true)] = true :=
    rupStep (.cons c281 (.cons c636 (.cons c298 (.cons c287 (.cons c283 (.cons c242 (.cons c60 (.cons c268 (.cons c270 (.cons c78 .nil)))))))))) rfl
  have c644 : Std.Sat.CNF.Clause.eval color [(15, true), (17, true), (19, false), (20, true)] = true :=
    rupStep (.cons c643 (.cons c268 (.cons c264 (.cons c222 (.cons c248 (.cons c52 .nil)))))) rfl
  have c645 : Std.Sat.CNF.Clause.eval color [(12, true), (17, true), (14, false), (20, true)] = true :=
    rupStep (.cons c627 (.cons c644 (.cons c281 (.cons c636 (.cons c629 (.cons c632 (.cons c153 (.cons c188 (.cons c27 (.cons c21 (.cons c236 .nil))))))))))) rfl
  have c646 : Std.Sat.CNF.Clause.eval color [(29, true), (18, true), (17, true), (19, false), (20, true)] = true :=
    rupStep (.cons c644 (.cons c281 (.cons c641 (.cons c236 (.cons c194 (.cons c41 .nil)))))) rfl
  have c647 : Std.Sat.CNF.Clause.eval color [(18, true), (17, true), (14, false), (20, true)] = true :=
    rupStep (.cons c645 (.cons c627 (.cons c644 (.cons c281 (.cons c636 (.cons c629 (.cons c632 (.cons c272 (.cons c646 (.cons c27 (.cons c152 (.cons c54 (.cons c21 (.cons c178 (.cons c200 (.cons c186 (.cons c34 .nil))))))))))))))))) rfl
  have c648 : Std.Sat.CNF.Clause.eval color [(17, true), (14, false), (20, true)] = true :=
    rupStep (.cons c627 (.cons c632 (.cons c629 (.cons c636 (.cons c281 (.cons c644 (.cons c645 (.cons c647 (.cons c20 (.cons c48 (.cons c178 (.cons c182 (.cons c633 (.cons c22 (.cons c50 (.cons c173 .nil)))))))))))))))) rfl
  have c649 : Std.Sat.CNF.Clause.eval color [(18, false), (6, false), (13, true), (22, false), (26, false), (15, false), (17, false), (19, false), (14, false)] = true :=
    rupStep (.cons c64 (.cons c36 (.cons c220 .nil))) rfl
  have c650 : Std.Sat.CNF.Clause.eval color [(21, true), (24, false), (15, false), (14, false), (20, true)] = true :=
    rupStep (.cons c648 (.cons c627 (.cons c632 (.cons c633 (.cons c638 (.cons c298 (.cons c47 (.cons c178 (.cons c254 (.cons c27 (.cons c153 (.cons c649 (.cons c273 (.cons c200 (.cons c473 .nil))))))))))))))) rfl
  have c651 : Std.Sat.CNF.Clause.eval color [(11, false), (18, true), (21, false), (15, false), (14, false), (20, true)] = true :=
    rupStep (.cons c273 (.cons c630 (.cons c648 (.cons c627 (.cons c55 (.cons c253 (.cons c200 (.cons c251 (.cons c473 (.cons c15 (.cons c41 (.cons c122 .nil)))))))))))) rfl
  have c652 : Std.Sat.CNF.Clause.eval color [(18, true), (24, false), (15, false), (14, false), (20, true)] = true :=
    rupStep (.cons c650 (.cons c627 (.cons c632 (.cons c651 (.cons c236 (.cons c152 (.cons c27 .nil))))))) rfl
  have c653 : Std.Sat.CNF.Clause.eval color [(24, false), (15, false), (14, false), (20, true)] = true :=
    rupStep (.cons c648 (.cons c627 (.cons c632 (.cons c650 (.cons c652 (.cons c48 (.cons c64 (.cons c241 .nil)))))))) rfl
  have c654 : Std.Sat.CNF.Clause.eval color [(15, false), (14, false), (20, true)] = true :=
    rupStep (.cons c648 (.cons c627 (.cons c653 (.cons c275 (.cons c64 (.cons c243 (.cons c58 (.cons c200 (.cons c473 .nil))))))))) rfl
  have c655 : Std.Sat.CNF.Clause.eval color [(18, true), (14, false), (20, true)] = true :=
    rupStep (.cons c654 (.cons c268 (.cons c635 (.cons c648 (.cons c627 (.cons c632 (.cons c630 (.cons c266 (.cons c31 (.cons c74 (.cons c253 .nil))))))))))) rfl
  have c656 : Std.Sat.CNF.Clause.eval color [(13, true), (14, false), (20, true)] = true :=
    rupStep (.cons c655 (.cons c654 (.cons c222 (.cons c268 (.cons c635 (.cons c648 (.cons c627 (.cons c634 (.cons c178 (.cons c253 (.cons c36 (.cons c74 (.cons c638 .nil))))))))))))) rfl
  have c657 : Std.Sat.CNF.Clause.eval color [(21, true), (14, false), (20, true)] = true :=
    rupStep (.cons c656 (.cons c655 (.cons c654 (.cons c222 (.cons c632 (.cons c633 (.cons c638 (.cons c298 (.cons c46 (.cons c53 (.cons c246 .nil))))))))))) rfl
  have c658 : Std.Sat.CNF.Clause.eval color [(14, false), (20, true)] = true :=
    rupStep (.cons c632 (.cons c627 (.cons c648 (.cons c654 (.cons c635 (.cons c268 (.cons c656 (.cons c657 (.cons c74 (.cons c49 (.cons c641 .nil))))))))))) rfl
  have c659 : Std.Sat.CNF.Clause.eval color [(23, false), (19, false), (21, false), (13, false), (20, true)] = true :=
    rupStep (.cons c658 (.cons c258 (.cons c632 (.cons c62 (.cons c268 (.cons c49 (.cons c74 (.cons c641 .nil)))))))) rfl
  have c660 : Std.Sat.CNF.Clause.eval color [(19, false), (21, false), (13, false), (20, true)] = true :=
    rupStep (.cons c658 (.cons c258 (.cons c632 (.cons c659 (.cons c635 (.cons c639 (.cons c167 (.cons c47 (.cons c31 (.cons c302 (.cons c312 (.cons c234 (.cons c69 .nil))))))))))))) rfl
  have c661 : Std.Sat.CNF.Clause.eval color [(21, false), (13, false), (20, true)] = true :=
    rupStep (.cons c658 (.cons c258 (.cons c261 (.cons c632 (.cons c660 (.cons c637 (.cons c286 (.cons c260 (.cons c624 (.cons c49 (.cons c263 (.cons c641 (.cons c270 (.cons c69 .nil)))))))))))))) rfl
  have c662 : Std.Sat.CNF.Clause.eval color [(13, false), (20, true)] = true :=
    rupStep (.cons c658 (.cons c258 (.cons c632 (.cons c661 (.cons c633 (.cons c298 (.cons c292 (.cons c47 (.cons c268 (.cons c256 (.cons c222 (.cons c52 .nil)))))))))))) rfl
  have c663 : Std.Sat.CNF.Clause.eval color [(21, true), (20, true)] = true :=
    rupStep (.cons c658 (.cons c662 (.cons c247 (.cons c253 (.cons c178 (.cons c201 (.cons c261 (.cons c632 (.cons c633 (.cons c292 (.cons c254 (.cons c262 (.cons c190 (.cons c33 (.cons c41 (.cons c227 (.cons c304 (.cons c86 .nil)))))))))))))))))) rfl
  have c664 : Std.Sat.CNF.Clause.eval color [(20, true)] = true :=
    rupStep (.cons c632 (.cons c658 (.cons c261 (.cons c201 (.cons c258 (.cons c662 (.cons c178 (.cons c238 (.cons c247 (.cons c663 (.cons c35 (.cons c630 (.cons c257 (.cons c286 (.cons c221 (.cons c251 (.cons c28 (.cons c68 (.cons c108 (.cons c234 (.cons c11 .nil))))))))))))))))))))) rfl
  have c665 : Std.Sat.CNF.Clause.eval color [(24, true), (27, false), (3, false), (14, true), (1, false), (19, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c238 (.cons c634 (.cons c636 (.cons c128 (.cons c155 (.cons c73 (.cons c17 (.cons c630 (.cons c94 (.cons c1 .nil))))))))))) rfl
  have c667 : Std.Sat.CNF.Clause.eval color [(27, false), (3, false), (14, true), (15, false), (1, false), (19, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c238 (.cons c634 (.cons c665 (.cons c77 (.cons c60 (.cons c251 .nil))))))) rfl
  have c668 : Std.Sat.CNF.Clause.eval color [(14, true), (15, false), (25, true), (19, false), (9, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c114 (.cons c634 (.cons c142 (.cons c667 (.cons c639 (.cons c77 (.cons c75 (.cons c128 (.cons c155 (.cons c630 (.cons c1 (.cons c234 (.cons c8 (.cons c94 .nil))))))))))))))) rfl
  have c669 : Std.Sat.CNF.Clause.eval color [(27, true), (14, false), (25, true), (19, false), (21, false), (22, false)] = true :=
    rupStep (.cons c664 (.cons c639 (.cons c641 (.cons c319 (.cons c66 (.cons c77 (.cons c636 .nil))))))) rfl
  have c670 : Std.Sat.CNF.Clause.eval color [(24, true), (14, false), (25, true), (19, false), (21, false), (22, false)] = true :=
    rupStep (.cons c664 (.cons c636 (.cons c312 (.cons c316 (.cons c73 (.cons c56 (.cons c234 .nil))))))) rfl
  have c671 : Std.Sat.CNF.Clause.eval color [(15, false), (25, true), (19, false), (9, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c668 (.cons c669 (.cons c670 (.cons c77 (.cons c251 (.cons c572 (.cons c69 .nil))))))))) rfl
  have c672 : Std.Sat.CNF.Clause.eval color [(25, true), (19, false), (9, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c671 (.cons c635 (.cons c247 (.cons c77 (.cons c670 .nil))))))) rfl
  have c673 : Std.Sat.CNF.Clause.eval color [(24, true), (14, false), (25, false), (19, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c636 (.cons c128 (.cons c73 (.cons c630 (.cons c251 (.cons c200 (.cons c15 (.cons c68 (.cons c229 .nil))))))))))) rfl
  have c674 : Std.Sat.CNF.Clause.eval color [(24, false), (25, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c79 (.cons c635 (.cons c639 (.cons c251 (.cons c572 (.cons c69 .nil)))))))) rfl
  have c675 : Std.Sat.CNF.Clause.eval color [(19, false), (9, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c672 (.cons c674 (.cons c636 (.cons c673 (.cons c73 (.cons c247 (.cons c251 (.cons c68 .nil)))))))))) rfl
  have c676 : Std.Sat.CNF.Clause.eval color [(12, false), (14, false), (2, false), (17, false), (19, true), (13, true)] = true :=
    rupStep (.cons c664 (.cons c249 (.cons c631 (.cons c634 (.cons c59 (.cons c17 (.cons c630 (.cons c200 (.cons c235 (.cons c15 .nil)))))))))) rfl
  have c677 : Std.Sat.CNF.Clause.eval color [(9, false), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c675 (.cons c631 (.cons c637 (.cons c674 (.cons c636 (.cons c296 (.cons c128 (.cons c260 (.cons c676 (.cons c244 (.cons c165 (.cons c228 (.cons c66 (.cons c141 (.cons c113 (.cons c8 .nil))))))))))))))))) rfl
  have c678 : Std.Sat.CNF.Clause.eval color [(19, true), (21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c677 (.cons c208 (.cons c162 (.cons c210 (.cons c634 (.cons c637 (.cons c211 (.cons c674 (.cons c30 (.cons c128 (.cons c206 (.cons c196 (.cons c200 (.cons c676 (.cons c53 (.cons c244 .nil))))))))))))))))) rfl
  have c679 : Std.Sat.CNF.Clause.eval color [(21, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c677 (.cons c210 (.cons c208 (.cons c678 (.cons c73 (.cons c251 (.cons c200 (.cons c215 (.cons c44 (.cons c74 (.cons c247 (.cons c142 (.cons c114 (.cons c667 .nil)))))))))))))))) rfl
  have c680 : Std.Sat.CNF.Clause.eval color [(25, true), (15, false), (14, true), (19, false), (21, true)] = true :=
    rupStep (.cons c190 (.cons c633 (.cons c304 (.cons c142 (.cons c21 .nil))))) rfl
  have c682 : Std.Sat.CNF.Clause.eval color [(27, false), (25, false), (7, false), (28, false), (12, false), (13, true)] = true :=
    rupStep (.cons c679 (.cons c254 (.cons c250 (.cons c638 (.cons c634 (.cons c85 (.cons c17 (.cons c128 .nil)))))))) rfl
  have c683 : Std.Sat.CNF.Clause.eval color [(14, true), (19, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c679 (.cons c638 (.cons c634 (.cons c238 (.cons c247 (.cons c262 (.cons c190 (.cons c680 (.cons c682 (.cons c305 (.cons c602 (.cons c80 .nil))))))))))))) rfl
  have c684 : Std.Sat.CNF.Clause.eval color [(19, false), (13, true)] = true :=
    rupStep (.cons c664 (.cons c679 (.cons c166 (.cons c250 (.cons c638 (.cons c633 (.cons c634 (.cons c683 (.cons c30 (.cons c56 (.cons c200 (.cons c635 (.cons c649 (.cons c64 (.cons c173 (.cons c278 (.cons c53 .nil))))))))))))))))) rfl
  have c685 : Std.Sat.CNF.Clause.eval color [(13, true)] = true :=
    rupStep (.cons c664 (.cons c634 (.cons c679 (.cons c633 (.cons c638 (.cons c250 (.cons c684 (.cons c293 (.cons c56 (.cons c260 (.cons c262 (.cons c602 (.cons c80 .nil))))))))))))) rfl
  have c686 : Std.Sat.CNF.Clause.eval color [(30, false), (26, false), (22, false), (15, false), (14, true), (19, true)] = true :=
    rupStep (.cons c664 (.cons c260 (.cons c637 (.cons c80 (.cons c262 (.cons c226 (.cons c79 (.cons c32 (.cons c167 .nil))))))))) rfl
  have c687 : Std.Sat.CNF.Clause.eval color [(26, false), (22, false), (15, false), (14, true), (19, true)] = true :=
    rupStep (.cons c685 (.cons c664 (.cons c211 (.cons c260 (.cons c637 (.cons c686 (.cons c642 (.cons c602 (.cons c49 (.cons c567 (.cons c279 (.cons c71 .nil)))))))))))) rfl
  have c688 : Std.Sat.CNF.Clause.eval color [(22, false), (15, false), (14, true), (19, true)] = true :=
    rupStep (.cons c664 (.cons c211 (.cons c260 (.cons c637 (.cons c631 (.cons c687 (.cons c638 (.cons c244 (.cons c129 (.cons c79 (.cons c48 (.cons c639 (.cons c279 (.cons c17 .nil)))))))))))))) rfl
  have c690 : Std.Sat.CNF.Clause.eval color [(21, false), (18, false), (30, false), (22, true), (15, false), (9, false), (24, false), (25, false)] = true :=
    rupStep (.cons c685 (.cons c48 (.cons c69 (.cons c242 (.cons c641 (.cons c49 .nil)))))) rfl
  have c691 : Std.Sat.CNF.Clause.eval color [(15, false), (14, true), (19, true)] = true :=
    rupStep (.cons c685 (.cons c211 (.cons c260 (.cons c637 (.cons c631 (.cons c688 (.cons c263 (.cons c259 (.cons c690 (.cons c633 (.cons c280 (.cons c39 .nil)))))))))))) rfl
  have c692 : Std.Sat.CNF.Clause.eval color [(21, true), (15, true), (24, false), (14, true), (25, false)] = true :=
    rupStep (.cons c635 (.cons c638 (.cons c262 (.cons c269 (.cons c84 .nil))))) rfl
  have c693 : Std.Sat.CNF.Clause.eval color [(14, true), (19, true)] = true :=
    rupStep (.cons c664 (.cons c685 (.cons c637 (.cons c260 (.cons c211 (.cons c691 (.cons c635 (.cons c265 (.cons c692 (.cons c79 (.cons c49 (.cons c270 .nil)))))))))))) rfl
  have c694 : Std.Sat.CNF.Clause.eval color [(15, true), (19, true)] = true :=
    rupStep (.cons c664 (.cons c685 (.cons c693 (.cons c637 (.cons c635 (.cons c231 (.cons c265 (.cons c56 (.cons c44 (.cons c638 (.cons c244 (.cons c202 (.cons c79 (.cons c296 (.cons c203 (.cons c49 (.cons c348 (.cons c196 .nil)))))))))))))))))) rfl
  have c695 : Std.Sat.CNF.Clause.eval color [(23, false), (9, true), (24, true), (19, true)] = true :=
    rupStep (.cons c685 (.cons c664 (.cons c296 (.cons c636 (.cons c694 (.cons c693 (.cons c631 (.cons c66 (.cons c244 (.cons c309 (.cons c58 (.cons c203 (.cons c124 (.cons c44 (.cons c17 (.cons c235 .nil)))))))))))))))) rfl
  have c696 : Std.Sat.CNF.Clause.eval color [(24, true), (21, false), (19, true)] = true :=
    rupStep (.cons c685 (.cons c694 (.cons c693 (.cons c637 (.cons c636 (.cons c296 (.cons c49 (.cons c695 (.cons c213 (.cons c58 (.cons c61 (.cons c243 .nil)))))))))))) rfl
  have c697 : Std.Sat.CNF.Clause.eval color [(17, false), (9, true), (23, true), (24, false), (19, true)] = true :=
    rupStep (.cons c685 (.cons c213 (.cons c216 (.cons c639 (.cons c694 (.cons c693 (.cons c637 (.cons c58 (.cons c61 (.cons c244 (.cons c290 (.cons c85 .nil)))))))))))) rfl
  have c698 : Std.Sat.CNF.Clause.eval color [(18, false), (27, false), (24, false), (21, false), (15, false)] = true :=
    rupStep (.cons c664 (.cons c572 (.cons c69 .nil))) rfl
  have c699 : Std.Sat.CNF.Clause.eval color [(23, true), (21, false), (19, true)] = true :=
    rupStep (.cons c685 (.cons c696 (.cons c694 (.cons c637 (.cons c639 (.cons c698 (.cons c630 (.cons c279 (.cons c31 (.cons c697 .nil)))))))))) rfl
  have c700 : Std.Sat.CNF.Clause.eval color [(17, false), (21, false), (19, true)] = true :=
    rupStep (.cons c685 (.cons c664 (.cons c696 (.cons c637 (.cons c699 (.cons c79 (.cons c274 (.cons c694 (.cons c693 (.cons c61 (.cons c630 (.cons c289 (.cons c31 (.cons c66 (.cons c216 .nil))))))))))))))) rfl
  have c701 : Std.Sat.CNF.Clause.eval color [(21, false), (19, true)] = true :=
    rupStep (.cons c664 (.cons c694 (.cons c637 (.cons c696 (.cons c699 (.cons c79 (.cons c700 (.cons c279 (.cons c283 (.cons c572 (.cons c69 .nil))))))))))) rfl
  have c702 : Std.Sat.CNF.Clause.eval color [(19, true)] = true :=
    rupStep (.cons c664 (.cons c693 (.cons c701 (.cons c633 (.cons c638 (.cons c280 (.cons c293 (.cons c56 .nil)))))))) rfl
  have c703 : Std.Sat.CNF.Clause.eval color [(17, false), (23, false), (21, true), (15, false)] = true :=
    rupStep (.cons c685 (.cons c702 (.cons c664 (.cons c638 (.cons c633 (.cons c47 (.cons c56 (.cons c190 (.cons c262 (.cons c41 (.cons c641 (.cons c305 (.cons c215 (.cons c602 (.cons c67 (.cons c384 .nil)))))))))))))))) rfl
  have c704 : Std.Sat.CNF.Clause.eval color [(23, false), (21, true), (15, false)] = true :=
    rupStep (.cons c702 (.cons c685 (.cons c638 (.cons c633 (.cons c703 (.cons c629 (.cons c636 (.cons c282 (.cons c21 (.cons c190 (.cons c193 (.cons c188 (.cons c83 (.cons c84 (.cons c54 (.cons c277 .nil)))))))))))))))) rfl
  have c705 : Std.Sat.CNF.Clause.eval color [(17, true), (23, true), (21, true)] = true :=
    rupStep (.cons c664 (.cons c702 (.cons c303 (.cons c304 (.cons c639 (.cons c638 (.cons c636 (.cons c284 (.cons c85 (.cons c262 (.cons c182 (.cons c290 (.cons c36 (.cons c65 (.cons c151 (.cons c213 (.cons c27 .nil))))))))))))))))) rfl
  have c706 : Std.Sat.CNF.Clause.eval color [(21, true), (15, false)] = true :=
    rupStep (.cons c685 (.cons c702 (.cons c664 (.cons c633 (.cons c704 (.cons c304 (.cons c303 (.cons c705 (.cons c47 (.cons c213 (.cons c63 (.cons c67 (.cons c290 .nil))))))))))))) rfl
  have c707 : Std.Sat.CNF.Clause.eval color [(16, false), (11, true), (17, false), (21, false)] = true :=
    rupStep (.cons c664 (.cons c702 (.cons c685 (.cons c70 (.cons c630 (.cons c234 (.cons c152 (.cons c31 (.cons c185 (.cons c207 (.cons c25 .nil))))))))))) rfl
  have c708 : Std.Sat.CNF.Clause.eval color [(17, false), (23, true), (15, false)] = true :=
    rupStep (.cons c685 (.cons c702 (.cons c664 (.cons c639 (.cons c706 (.cons c55 (.cons c707 (.cons c628 (.cons c278 (.cons c213 (.cons c10 (.cons c630 (.cons c73 (.cons c69 (.cons c308 .nil))))))))))))))) rfl
  have c709 : Std.Sat.CNF.Clause.eval color [(9, false), (23, true), (15, false)] = true :=
    rupStep (.cons c685 (.cons c664 (.cons c708 (.cons c706 (.cons c639 (.cons c636 (.cons c698 (.cons c272 (.cons c290 (.cons c630 (.cons c233 (.cons c629 (.cons c19 (.cons c188 (.cons c54 (.cons c45 (.cons c94 (.cons c172 (.cons c3 .nil))))))))))))))))))) rfl
  have c710 : Std.Sat.CNF.Clause.eval color [(23, true), (15, false)] = true :=
    rupStep (.cons c685 (.cons c702 (.cons c706 (.cons c639 (.cons c708 (.cons c636 (.cons c284 (.cons c698 (.cons c290 (.cons c272 (.cons c709 (.cons c214 (.cons c63 (.cons c85 (.cons c289 .nil))))))))))))))) rfl
  have c711 : Std.Sat.CNF.Clause.eval color [(23, false), (15, false), (21, false)] = true :=
    rupStep (.cons c664 (.cons c702 (.cons c685 (.cons c62 (.cons c636 (.cons c77 (.cons c283 (.cons c242 (.cons c698 (.cons c272 (.cons c259 (.cons c289 (.cons c54 (.cons c234 (.cons c78 (.cons c524 (.cons c642 (.cons c523 .nil)))))))))))))))))) rfl
  have c712 : Std.Sat.CNF.Clause.eval color [(15, false)] = true :=
    rupStep (.cons c706 (.cons c710 (.cons c711 .nil))) rfl
  have c713 : Std.Sat.CNF.Clause.eval color [(23, true)] = true :=
    rupStep (.cons c712 (.cons c635 .nil)) rfl
  have c714 : Std.Sat.CNF.Clause.eval color [(21, false), (25, false), (17, true)] = true :=
    rupStep (.cons c664 (.cons c712 (.cons c702 (.cons c713 (.cons c636 (.cons c77 (.cons c270 (.cons c283 (.cons c78 .nil))))))))) rfl
  have c715 : Std.Sat.CNF.Clause.eval color [(25, false), (17, true)] = true :=
    rupStep (.cons c664 (.cons c712 (.cons c685 (.cons c264 (.cons c636 (.cons c629 (.cons c714 (.cons c633 (.cons c266 (.cons c692 (.cons c212 (.cons c65 (.cons c202 (.cons c242 (.cons c26 (.cons c42 (.cons c163 (.cons c148 (.cons c19 .nil))))))))))))))))))) rfl
  have c716 : Std.Sat.CNF.Clause.eval color [(17, true)] = true :=
    rupStep (.cons c712 (.cons c702 (.cons c713 (.cons c664 (.cons c636 (.cons c715 (.cons c640 (.cons c282 (.cons c334 (.cons c77 .nil)))))))))) rfl
  have c717 : Std.Sat.CNF.Clause.eval color [(16, false), (21, false), (28, false), (24, false)] = true :=
    rupStep (.cons c713 (.cons c702 (.cons c716 (.cons c664 (.cons c712 (.cons c77 (.cons c202 (.cons c70 (.cons c45 (.cons c240 .nil)))))))))) rfl
  have c718 : Std.Sat.CNF.Clause.eval color [(16, true), (29, false), (24, false), (22, true)] = true :=
    rupStep (.cons c664 (.cons c713 (.cons c716 (.cons c712 (.cons c360 (.cons c256 (.cons c66 .nil))))))) rfl
  have c719 : Std.Sat.CNF.Clause.eval color [(21, false), (28, false), (24, false)] = true :=
    rupStep (.cons c702 (.cons c713 (.cons c664 (.cons c712 (.cons c77 (.cons c270 (.cons c717 (.cons c718 .nil)))))))) rfl
  have c720 : Std.Sat.CNF.Clause.eval color [(28, false), (24, false)] = true :=
    rupStep (.cons c685 (.cons c712 (.cons c713 (.cons c716 (.cons c664 (.cons c719 (.cons c633 (.cons c638 (.cons c269 (.cons c212 (.cons c84 (.cons c56 (.cons c168 (.cons c190 (.cons c142 (.cons c19 .nil)))))))))))))))) rfl
  have c721 : Std.Sat.CNF.Clause.eval color [(21, true), (28, true)] = true :=
    rupStep (.cons c664 (.cons c716 (.cons c713 (.cons c633 (.cons c638 (.cons c262 (.cons c56 .nil))))))) rfl
  have c722 : Std.Sat.CNF.Clause.eval color [(24, false)] = true :=
    rupStep (.cons c713 (.cons c712 (.cons c702 (.cons c685 (.cons c664 (.cons c716 (.cons c720 (.cons c640 (.cons c721 (.cons c77 (.cons c74 (.cons c270 (.cons c277 (.cons c322 (.cons c411 (.cons c412 .nil)))))))))))))))) rfl
  have c723 : Std.Sat.CNF.Clause.eval color [(6, true)] = true :=
    rupStep (.cons c722 (.cons c712 (.cons c180 .nil))) rfl
  have c724 : Std.Sat.CNF.Clause.eval color [(28, true)] = true :=
    rupStep (.cons c722 (.cons c713 (.cons c685 (.cons c712 (.cons c664 (.cons c702 (.cons c716 (.cons c640 (.cons c317 (.cons c721 (.cons c74 (.cons c641 (.cons c66 (.cons c49 (.cons c256 (.cons c215 (.cons c70 .nil))))))))))))))))) rfl
  have c725 : Std.Sat.CNF.Clause.eval color [(14, true), (21, false)] = true :=
    rupStep (.cons c716 (.cons c724 (.cons c685 (.cons c702 (.cons c722 (.cons c723 (.cons c664 (.cons c712 (.cons c256 (.cons c155 (.cons c707 (.cons c70 (.cons c240 (.cons c259 (.cons c221 (.cons c63 (.cons c40 (.cons c316 (.cons c94 (.cons c11 (.cons c4 (.cons c109 .nil)))))))))))))))))))))) rfl
  have c726 : Std.Sat.CNF.Clause.eval color [(26, false), (21, false)] = true :=
    rupStep (.cons c713 (.cons c716 (.cons c664 (.cons c722 (.cons c702 (.cons c725 (.cons c56 (.cons c66 (.cons c707 (.cons c641 (.cons c144 (.cons c74 (.cons c537 .nil))))))))))))) rfl
  have c727 : Std.Sat.CNF.Clause.eval color [(16, true), (27, true), (26, true)] = true :=
    rupStep (.cons c722 (.cons c712 (.cons c664 (.cons c366 (.cons c203 .nil))))) rfl
  have c728 : Std.Sat.CNF.Clause.eval color [(21, false)] = true :=
    rupStep (.cons c722 (.cons c713 (.cons c716 (.cons c724 (.cons c685 (.cons c702 (.cons c726 (.cons c316 (.cons c309 (.cons c74 (.cons c63 (.cons c727 .nil)))))))))))) rfl
  have c729 : Std.Sat.CNF.Clause.eval color [(11, true)] = true :=
    rupStep (.cons c728 (.cons c633 .nil)) rfl
  have c730 : Std.Sat.CNF.Clause.eval color [(26, true)] = true :=
    rupStep (.cons c728 (.cons c638 .nil)) rfl
  have c733 : Std.Sat.CNF.Clause.eval color [(9, true)] = true :=
    rupStep (.cons c728 (.cons c712 (.cons c212 .nil))) rfl
  have c734 : Std.Sat.CNF.Clause.eval color [(14, false)] = true :=
    rupStep (.cons c730 (.cons c713 (.cons c716 (.cons c664 (.cons c729 (.cons c56 .nil)))))) rfl
  have c735 : Std.Sat.CNF.Clause.eval color [(7, true)] = true :=
    rupStep (.cons c734 (.cons c728 (.cons c190 .nil))) rfl
  have c736 : Std.Sat.CNF.Clause.eval color [(16, true)] = true :=
    rupStep (.cons c734 (.cons c712 (.cons c256 .nil))) rfl
  have c737 : Std.Sat.CNF.Clause.eval color [(4, true)] = true :=
    rupStep (.cons c734 (.cons c722 (.cons c155 .nil))) rfl
  have c738 : Std.Sat.CNF.Clause.eval color [(10, false)] = true :=
    rupStep (.cons c735 (.cons c685 (.cons c737 (.cons c702 (.cons c736 (.cons c25 .nil)))))) rfl
  have c739 : Std.Sat.CNF.Clause.eval color [(5, true)] = true :=
    rupStep (.cons c738 (.cons c712 (.cons c163 .nil))) rfl
  have c741 : Std.Sat.CNF.Clause.eval color [(3, false)] = true :=
    rupStep (.cons c739 (.cons c733 (.cons c685 (.cons c735 (.cons c729 (.cons c19 .nil)))))) rfl
  have c742 : Std.Sat.CNF.Clause.eval color [(8, false)] = true :=
    rupStep (.cons c739 (.cons c733 (.cons c723 (.cons c737 (.cons c735 (.cons c23 .nil)))))) rfl
  have c743 : Std.Sat.CNF.Clause.eval color [(25, true)] = true :=
    rupStep (.cons c741 (.cons c734 (.cons c142 .nil))) rfl
  have c744 : Std.Sat.CNF.Clause.eval color [(22, true)] = true :=
    rupStep (.cons c742 (.cons c712 (.cons c202 .nil))) rfl
  have c747 : Std.Sat.CNF.Clause.eval color [] = true :=
    rupStep (.cons c744 (.cons c743 (.cons c702 (.cons c685 (.cons c724 (.cons c736 (.cons c63 .nil))))))) rfl
  simp at c747

private lemma fourth_5 : w (5 + 1) (4 - 1) ≤ w 5 4 :=
  (certificate_upper (by decide) (by decide) (by decide) forces_32).trans
    (bit_certificate_lower (k := 5) (l := 4) (m := 31) (by decide) (by decide)
      (BitVec.ofNat 32 612071568) (by decide) (by decide))

/-- The fourth column after the certified initial comparisons. -/
def H1 : Prop := ∀ k : ℕ, 6 ≤ k → w (k + 1) 3 ≤ w k 4

/-- The columns with blue length at least five. -/
def H2 : Prop := ∀ k l : ℕ, 5 ≤ l → l ≤ k → w (k + 1) (l - 1) ≤ w k l

theorem main : H1 → H2 → OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.H2 := by
  intro h1 h2 k l hl hlk
  by_cases he : l = 4
  · subst l
    by_cases hk : 6 ≤ k
    · exact h1 k hk
    · interval_cases k
      · exact fourth_4
      · exact fourth_5
  · exact h2 k l (by omega) hlk

end OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R1
