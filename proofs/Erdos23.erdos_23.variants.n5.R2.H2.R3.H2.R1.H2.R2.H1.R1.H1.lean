import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace OMA.ProofH1

open Finset
open scoped Classical BigOperators

private lemma nat_smul (a b : ℕ) : a • b = a * b := by simp

private def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  match hi - lo with
  | 0 => if lo ≤ hi then f lo else true
  | k + 1 => allRangeAux lo (k + 1) f
where
  allRangeAux (cur : ℕ) : ℕ → (ℕ → Bool) → Bool
    | 0, f => f cur
    | k + 1, f => f cur && allRangeAux (cur + 1) k f

private lemma allRangeAux_spec (cur k : ℕ) (f : ℕ → Bool)
    (h : allRange.allRangeAux cur k f = true) :
    ∀ x, cur ≤ x → x ≤ cur + k → f x = true := by
  induction k generalizing cur with
  | zero =>
    intro x h1 h2
    have : x = cur := by omega
    subst this; exact h
  | succ k ih =>
    simp only [allRange.allRangeAux, Bool.and_eq_true] at h
    intro x h1 h2
    by_cases hx : x = cur
    · subst hx; exact h.1
    · exact ih (cur + 1) h.2 x (by omega) (by omega)

private lemma allRange_spec (lo hi : ℕ) (f : ℕ → Bool)
    (h : allRange lo hi f = true) :
    ∀ x, lo ≤ x → x ≤ hi → f x = true := by
  intro x h1 h2
  unfold allRange at h
  cases hd : hi - lo with
  | zero =>
    rw [hd] at h
    have hle : lo ≤ hi := by omega
    simp only [hle, ite_true] at h
    have : x = lo := by omega
    subst this; exact h
  | succ k =>
    rw [hd] at h
    exact allRangeAux_spec lo (k + 1) f h x h1 (by omega)

private def degOk (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ) : Bool :=
  (p4 == 0 || 4 + q0 ≥ 7) &&
  (p3 == 0 || 3 + q0 + q1 ≥ 7) &&
  (p2 == 0 || 2 + q0 + q1 + q2 ≥ 7) &&
  (p1 == 0 || 1 + q0 + q1 + q2 + q3 ≥ 7) &&
  (p0 == 0 || q0 + q1 + q2 + q3 + q4 ≥ 7) &&
  (q4 == 0 || 4 + p0 ≥ 7) &&
  (q3 == 0 || 3 + p0 + p1 ≥ 7) &&
  (q2 == 0 || 2 + p0 + p1 + p2 ≥ 7) &&
  (q1 == 0 || 1 + p0 + p1 + p2 + p3 ≥ 7) &&
  (q0 == 0 || p0 + p1 + p2 + p3 + p4 ≥ 7)

private def forcedDeg7 (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ) : ℕ :=
  (if 4 + q0 == 7 then p4 else 0) +
  (if 3 + q0 + q1 == 7 then p3 else 0) +
  (if 2 + q0 + q1 + q2 == 7 then p2 else 0) +
  (if 1 + q0 + q1 + q2 + q3 == 7 then p1 else 0) +
  (if q0 + q1 + q2 + q3 + q4 == 7 then p0 else 0) +
  (if 4 + p0 == 7 then q4 else 0) +
  (if 3 + p0 + p1 == 7 then q3 else 0) +
  (if 2 + p0 + p1 + p2 == 7 then q2 else 0) +
  (if 1 + p0 + p1 + p2 + p3 == 7 then q1 else 0) +
  (if p0 + p1 + p2 + p3 + p4 == 7 then q0 else 0)

private def pairSum (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 loP hiP loQ hiQ : ℕ) : ℕ :=
  (if loP ≤ 0 && 0 ≤ hiP then p0 * (
    (if loQ ≤ 0 && 0 ≤ hiQ then q0 else 0) + (if loQ ≤ 1 && 1 ≤ hiQ then q1 else 0) +
    (if loQ ≤ 2 && 2 ≤ hiQ then q2 else 0) + (if loQ ≤ 3 && 3 ≤ hiQ then q3 else 0) +
    (if loQ ≤ 4 && 4 ≤ hiQ then q4 else 0)) else 0) +
  (if loP ≤ 1 && 1 ≤ hiP then p1 * (
    (if loQ ≤ 0 && 0 ≤ hiQ then q0 else 0) + (if loQ ≤ 1 && 1 ≤ hiQ then q1 else 0) +
    (if loQ ≤ 2 && 2 ≤ hiQ then q2 else 0) + (if loQ ≤ 3 && 3 ≤ hiQ then q3 else 0)) else 0) +
  (if loP ≤ 2 && 2 ≤ hiP then p2 * (
    (if loQ ≤ 0 && 0 ≤ hiQ then q0 else 0) + (if loQ ≤ 1 && 1 ≤ hiQ then q1 else 0) +
    (if loQ ≤ 2 && 2 ≤ hiQ then q2 else 0)) else 0) +
  (if loP ≤ 3 && 3 ≤ hiP then p3 * (
    (if loQ ≤ 0 && 0 ≤ hiQ then q0 else 0) + (if loQ ≤ 1 && 1 ≤ hiQ then q1 else 0)) else 0) +
  (if loP ≤ 4 && 4 ≤ hiP then p4 * (
    (if loQ ≤ 0 && 0 ≤ hiQ then q0 else 0)) else 0)

private def threshBound (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ) (x0 : Bool) (kP kQ : ℕ) : ℕ :=
  let px0 := if x0 then
    (if 1 ≥ kP then p1 else 0) + (if 2 ≥ kP then p2 else 0) +
    (if 3 ≥ kP then p3 else 0) + (if 4 ≥ kP then p4 else 0) else 0
  let qx0 := if x0 then
    (if 1 ≥ kQ then q1 else 0) + (if 2 ≥ kQ then q2 else 0) +
    (if 3 ≥ kQ then q3 else 0) + (if 4 ≥ kQ then q4 else 0) else 0
  let px1 :=
    (if 1 < kP then p1 else 0) + (if 2 < kP then 2 * p2 else 0) +
    (if 3 < kP then 3 * p3 else 0) + (if 4 < kP then 4 * p4 else 0)
  let qx1 :=
    (if 1 < kQ then q1 else 0) + (if 2 < kQ then 2 * q2 else 0) +
    (if 3 < kQ then 3 * q3 else 0) + (if 4 < kQ then 4 * q4 else 0)
  px0 + qx0 + px1 + qx1 +
    (if kP ≤ 4 && kQ ≤ 4 then pairSum p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 kP 4 kQ 4 else 0) +
    (if 0 < kP && 0 < kQ then pairSum p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 0 (kP - 1) 0 (kQ - 1) else 0)

private def okCase (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ) : Bool :=
  let Pcard := p0 + p1 + p2 + p3 + p4
  let Qcard := q0 + q1 + q2 + q3 + q4
  let EP := p1 + 2 * p2 + 3 * p3 + 4 * p4
  let EQ := q1 + 2 * q2 + 3 * q3 + 4 * q4
  if EP + EQ ≤ 33 then true
  else if !(p3 + p4 + q3 + q4 ≥ 1) then true
  else if !degOk p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 then true
  else if forcedDeg7 p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 > 9 then true
  else
    let x0 := (p4 + q4 == 0)
    let hasThresh :=
      [3, 4, 0, 2, 5].any fun kP =>
        [3, 4, 0, 2, 5].any fun kQ =>
          threshBound p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 x0 kP kQ ≤ 16
    let hasMax4 := !x0 && (
      EP ≤ 16 || EQ ≤ 16 ||
      (q1 > 0 && (Pcard - 6) + (EQ - (q4 + 1)) ≤ 16) ||
      (q2 > 0 && 2 * (Pcard - 5) + (EQ - (2 * (q4 + 1) + q3)) ≤ 16) ||
      (p1 > 0 && (Qcard - 6) + (EP - (p4 + 1)) ≤ 16) ||
      (p2 > 0 && 2 * (Qcard - 5) + (EP - (2 * (p4 + 1) + p3)) ≤ 16))
    let hasP3 :=
      (p3 > 0 && q0 ≤ 3 &&
        ((Pcard - 6) + 3 * (Qcard - 4) ≤ 16 || (Pcard - 6) + (EQ - (4 - q0)) ≤ 16)) ||
      (q3 > 0 && p0 ≤ 3 &&
        ((Qcard - 6) + 3 * (Pcard - 4) ≤ 16 || (Qcard - 6) + (EP - (4 - p0)) ≤ 16))
    hasThresh || hasMax4 || hasP3

private def checkQ3Aux (Qcard p0 p1 p2 p3 p4 q0 q1 q2 q3 : ℕ) : Bool :=
  okCase p0 p1 p2 p3 p4 q0 q1 q2 q3 (Qcard - q0 - q1 - q2 - q3)

private def checkQ3 (Qcard p0 p1 p2 p3 p4 q0 q1 q2 : ℕ) : Bool :=
  let EP := p1 + 2 * p2 + 3 * p3 + 4 * p4
  if EP + q1 + 2 * q2 + 4 * (Qcard - q0 - q1 - q2) ≤ 33 then true
  else
    let q3min := if p1 > 0 then 6 - q0 - q1 - q2 else 0
    let q3lo := if p0 < 3 then Qcard - q0 - q1 - q2 else q3min
    allRange q3lo (Qcard - q0 - q1 - q2) (checkQ3Aux Qcard p0 p1 p2 p3 p4 q0 q1 q2)

private def checkQ2 (Qcard p0 p1 p2 p3 p4 q0 q1 : ℕ) : Bool :=
  let EP := p1 + 2 * p2 + 3 * p3 + 4 * p4
  if EP + q1 + 4 * (Qcard - q0 - q1) ≤ 33 then true
  else
    let q2min := if p2 > 0 then 5 - q0 - q1 else 0
    allRange q2min (Qcard - q0 - q1) (checkQ3 Qcard p0 p1 p2 p3 p4 q0 q1)

private def checkQ1 (Qcard p0 p1 p2 p3 p4 q0 : ℕ) : Bool :=
  let EP := p1 + 2 * p2 + 3 * p3 + 4 * p4
  if EP + 4 * (Qcard - q0) ≤ 33 then true
  else
    let q1min := if p3 > 0 then 4 - q0 else 0
    allRange q1min (Qcard - q0) (checkQ2 Qcard p0 p1 p2 p3 p4 q0)

private def checkQ0 (Qcard p0 p1 p2 p3 p4 : ℕ) : Bool :=
  let EP := p1 + 2 * p2 + 3 * p3 + 4 * p4
  let q0min := if p4 > 0 then 3 else 1
  if EP + 4 * (Qcard - q0min) ≤ 33 then true
  else allRange q0min Qcard (checkQ1 Qcard p0 p1 p2 p3 p4)

private def checkP3Aux (Pcard p0 p1 p2 p3 : ℕ) : Bool :=
  checkQ0 (18 - Pcard) p0 p1 p2 p3 (Pcard - p0 - p1 - p2 - p3)

private def checkP3 (Pcard p0 p1 p2 : ℕ) : Bool :=
  allRange 0 (Pcard - p0 - p1 - p2) (checkP3Aux Pcard p0 p1 p2)

private def checkP2 (Pcard p0 p1 : ℕ) : Bool :=
  allRange 0 (Pcard - p0 - p1) (checkP3 Pcard p0 p1)

private def checkP1 (Pcard p0 : ℕ) : Bool :=
  allRange 0 (Pcard - p0) (checkP2 Pcard p0)

private def checkP0 (Pcard : ℕ) : Bool :=
  allRange 1 Pcard (checkP1 Pcard)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checkP0_9 : checkP0 9 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checkP0_10 : checkP0 10 = true := by decide

private lemma okCase_of_valid (Pcard p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ)
    (hPcard : Pcard = 9 ∨ Pcard = 10)
    (hpSum : p0 + p1 + p2 + p3 + p4 = Pcard)
    (hqSum : q0 + q1 + q2 + q3 + q4 = 18 - Pcard)
    (hp0 : 1 ≤ p0) (hq0 : 1 ≤ q0)
    (hdeg : degOk p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 = true) :
    okCase p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 = true := by
  have hEP_or : p1 + 2 * p2 + 3 * p3 + 4 * p4 + (q1 + 2 * q2 + 3 * q3 + 4 * q4) ≤ 33 ∨
      34 ≤ p1 + 2 * p2 + 3 * p3 + 4 * p4 + (q1 + 2 * q2 + 3 * q3 + 4 * q4) := by omega
  rcases hEP_or with hsmall | hbig
  · unfold okCase
    simp only [hsmall, ite_true]
  · have hdeg' := hdeg
    simp only [degOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdeg'
    have hd_p4 : p4 = 0 ∨ 7 ≤ 4 + q0 := hdeg'.1.1.1.1.1.1.1.1.1
    have hd_p3 : p3 = 0 ∨ 7 ≤ 3 + q0 + q1 := hdeg'.1.1.1.1.1.1.1.1.2
    have hd_p2 : p2 = 0 ∨ 7 ≤ 2 + q0 + q1 + q2 := hdeg'.1.1.1.1.1.1.1.2
    have hd_p1 : p1 = 0 ∨ 7 ≤ 1 + q0 + q1 + q2 + q3 := hdeg'.1.1.1.1.1.1.2
    have hd_q4 : q4 = 0 ∨ 7 ≤ 4 + p0 := hdeg'.1.1.1.1.2
    clear hdeg'
    have hq0min : (if p4 > 0 then 3 else 1) ≤ q0 := by
      split_ifs with hp4pos
      · rcases hd_p4 with h0 | h7 <;> omega
      · exact hq0
    have hq1min : (if p3 > 0 then 4 - q0 else 0) ≤ q1 := by
      split_ifs with hp3pos
      · rcases hd_p3 with h0 | h7 <;> omega
      · exact Nat.zero_le _
    have hq2min : (if p2 > 0 then 5 - q0 - q1 else 0) ≤ q2 := by
      split_ifs with hp2pos
      · rcases hd_p2 with h0 | h7 <;> omega
      · exact Nat.zero_le _
    have hq3min : (if p1 > 0 then 6 - q0 - q1 - q2 else 0) ≤ q3 := by
      split_ifs with hp1pos
      · rcases hd_p1 with h0 | h7 <;> omega
      · exact Nat.zero_le _
    have hq3lo : (if p0 < 3 then 18 - Pcard - q0 - q1 - q2 else if p1 > 0 then 6 - q0 - q1 - q2 else 0) ≤ q3 := by
      by_cases hp0lt : p0 < 3
      · simp only [hp0lt, ite_true]
        have hq40 : q4 = 0 := by rcases hd_q4 with h0 | h7 <;> omega
        omega
      · simp only [hp0lt, ite_false]; exact hq3min
    clear hd_p4 hd_p3 hd_p2 hd_p1 hd_q4
    have h1 : checkP0 Pcard = true := by
      rcases hPcard with rfl | rfl
      · exact checkP0_9
      · exact checkP0_10
    unfold checkP0 at h1
    have h2 : checkP1 Pcard p0 = true :=
      allRange_spec 1 Pcard (checkP1 Pcard) h1 p0 hp0 (by omega)
    unfold checkP1 at h2
    have h3 : checkP2 Pcard p0 p1 = true :=
      allRange_spec 0 (Pcard - p0) (checkP2 Pcard p0) h2 p1 (Nat.zero_le _) (by omega)
    unfold checkP2 at h3
    have h4 : checkP3 Pcard p0 p1 p2 = true :=
      allRange_spec 0 (Pcard - p0 - p1) (checkP3 Pcard p0 p1) h3 p2 (Nat.zero_le _) (by omega)
    unfold checkP3 at h4
    have h5 : checkP3Aux Pcard p0 p1 p2 p3 = true :=
      allRange_spec 0 (Pcard - p0 - p1 - p2) (checkP3Aux Pcard p0 p1 p2) h4 p3 (Nat.zero_le _) (by omega)
    unfold checkP3Aux at h5
    have hp4_eq : Pcard - p0 - p1 - p2 - p3 = p4 := by omega
    rw [hp4_eq] at h5
    unfold checkQ0 at h5
    have hnot1 : ¬ (p1 + 2 * p2 + 3 * p3 + 4 * p4 + 4 * (18 - Pcard - (if p4 > 0 then 3 else 1)) ≤ 33) := by omega
    simp only [hnot1, ite_false] at h5
    have h6 : checkQ1 (18 - Pcard) p0 p1 p2 p3 p4 q0 = true :=
      allRange_spec (if p4 > 0 then 3 else 1) (18 - Pcard)
        (checkQ1 (18 - Pcard) p0 p1 p2 p3 p4) h5 q0 hq0min (by omega)
    unfold checkQ1 at h6
    have hnot2 : ¬ (p1 + 2 * p2 + 3 * p3 + 4 * p4 + 4 * (18 - Pcard - q0) ≤ 33) := by omega
    simp only [hnot2, ite_false] at h6
    have h7 : checkQ2 (18 - Pcard) p0 p1 p2 p3 p4 q0 q1 = true :=
      allRange_spec (if p3 > 0 then 4 - q0 else 0) (18 - Pcard - q0)
        (checkQ2 (18 - Pcard) p0 p1 p2 p3 p4 q0) h6 q1 hq1min (by omega)
    unfold checkQ2 at h7
    have hnot3 : ¬ (p1 + 2 * p2 + 3 * p3 + 4 * p4 + q1 + 4 * (18 - Pcard - q0 - q1) ≤ 33) := by omega
    simp only [hnot3, ite_false] at h7
    have h8 : checkQ3 (18 - Pcard) p0 p1 p2 p3 p4 q0 q1 q2 = true :=
      allRange_spec (if p2 > 0 then 5 - q0 - q1 else 0) (18 - Pcard - q0 - q1)
        (checkQ3 (18 - Pcard) p0 p1 p2 p3 p4 q0 q1) h7 q2 hq2min (by omega)
    unfold checkQ3 at h8
    have hnot4 : ¬ (p1 + 2 * p2 + 3 * p3 + 4 * p4 + q1 + 2 * q2 + 4 * (18 - Pcard - q0 - q1 - q2) ≤ 33) := by omega
    simp only [hnot4, ite_false] at h8
    have h9 : checkQ3Aux (18 - Pcard) p0 p1 p2 p3 p4 q0 q1 q2 q3 = true :=
      allRange_spec
        (if p0 < 3 then 18 - Pcard - q0 - q1 - q2 else if p1 > 0 then 6 - q0 - q1 - q2 else 0)
        (18 - Pcard - q0 - q1 - q2)
        (checkQ3Aux (18 - Pcard) p0 p1 p2 p3 p4 q0 q1 q2)
        h8 q3 hq3lo (by omega)
    unfold checkQ3Aux at h9
    have hq4_eq : 18 - Pcard - q0 - q1 - q2 - q3 = q4 := by omega
    rw [hq4_eq] at h9
    exact h9

private lemma indep_t {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htri : ∀ i j,
      (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      Disjoint (univ.filter (fun k => i ∈ t k ∨ k ∈ t i ∨ ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))))
               (univ.filter (fun k => j ∈ t k ∨ k ∈ t j ∨ ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k)))))
    (i : Fin 22) {x y : Fin 22} (hx : x ∈ t i) (hy : y ∈ t i) : y ∉ t x := by
  intro hxy
  have hd := htri x y (Or.inr (Or.inl hxy))
  have hi1 : i ∈ univ.filter (fun k => x ∈ t k ∨ k ∈ t x ∨ ((x ∈ P ∧ k ∈ Q ∨ x ∈ Q ∧ k ∈ P) ∧ Disjoint (t x) (t k))) := by
    simp [hx]
  have hi2 : i ∈ univ.filter (fun k => y ∈ t k ∨ k ∈ t y ∨ ((y ∈ P ∧ k ∈ Q ∨ y ∈ Q ∧ k ∈ P) ∧ Disjoint (t y) (t k))) := by
    simp [hy]
  exact Finset.disjoint_left.mp hd hi1 hi2

private lemma coloring_avg (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (htsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (f : Fin 22 → Bool)
    (hf : ∀ x ∈ (P ∪ Q)ᶜ, ∀ y ∈ (P ∪ Q)ᶜ, y ∈ t x → f x ≠ f y)
    (hbound : (∑ i ∈ P, (t i).card) + (∑ j ∈ Q, (t j).card) ≤ 33) :
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  intro A
  let X := (P ∪ Q)ᶜ
  let c0 (i : Fin 22) : Bool := if i ∈ P then false else if i ∈ Q then true else f i
  let c1 (i : Fin 22) : Bool := if i ∈ P then false else if i ∈ Q then true else !(f i)
  let S0 := ∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c0 i = c0 j then (1 : ℕ) else 0
  let S1 := ∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0
  have hpair : ∀ i j : Fin 22,
      (if A i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
      (if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) =
      (if i ∈ P ∧ j ∈ t i then 1 else 0) +
      (if j ∈ P ∧ i ∈ t j then 1 else 0) +
      (if i ∈ Q ∧ j ∈ t i then 1 else 0) +
      (if j ∈ Q ∧ i ∈ t j then 1 else 0) := by
    intro i j
    by_cases hiP : i ∈ P <;> by_cases hiQ : i ∈ Q
    · exact (Finset.disjoint_left.mp hdisj hiP hiQ).elim
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        cases hfj : f j <;> by_cases hjt : j ∈ t i <;>
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h1, hjt, hfj]
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        cases hfj : f j <;> by_cases hjt : j ∈ t i <;>
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h1, hjt, hfj]
    · have hiX : i ∈ X := by simp [X, hiP, hiQ]
      by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hjX : j ∉ X := by simp [X, hjP]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        cases hfi : f i <;> by_cases hit : i ∈ t j <;>
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h2, hit, hfi]
      · have hjX : j ∉ X := by simp [X, hjQ]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        cases hfi : f i <;> by_cases hit : i ∈ t j <;>
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, h2, hit, hfi]
      · have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have hsym' : i ∈ t j ↔ j ∈ t i := (htsym i hiX j hjX).symm
        by_cases hjt : j ∈ t i
        · have hne : f i ≠ f j := hf i hiX j hjX hjt
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hsym', hjt, hne]
        · simp [A, hiP, hiQ, hjP, hjQ, hsym', hjt]
  have hsum : S0 + S1 = 2 * (∑ i ∈ P, (t i).card) + 2 * (∑ j ∈ Q, (t j).card) := by
    have hadd : S0 + S1 =
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ t i then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ j ∈ t i then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0) := by
      simp only [S0, S1, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j
    have hside : ∀ S : Finset (Fin 22),
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ S ∧ j ∈ t i then (1 : ℕ) else 0) =
        ∑ i ∈ S, (t i).card := by
      intro S
      calc
        _ = ∑ i ∈ S, ∑ j : Fin 22, if j ∈ t i then (1 : ℕ) else 0 := by
          have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ S ∧ j ∈ t i then (1 : ℕ) else 0) =
              if i ∈ S then (∑ j : Fin 22, if j ∈ t i then 1 else 0) else 0 := by
            intro i; by_cases hi : i ∈ S <;> simp [hi]
          simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ i ∈ S, (t i).card := sum_congr rfl fun i _ => by simp
    rw [hadd, Finset.sum_comm (f := fun i j => if j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0),
        hside P, hside Q]
    omega
  by_cases h0 : S0 < 34
  · exact ⟨c0, h0⟩
  · exact ⟨c1, by omega⟩

private lemma coloring_PQ_subset (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (htsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (S : Finset (Fin 22))
    (hSind : ∀ x ∈ S, ∀ y ∈ S, y ∉ t x)
    (hCind : ∀ x ∈ (P ∪ Q)ᶜ \ S, ∀ y ∈ (P ∪ Q)ᶜ \ S, y ∉ t x)
    (hbound : (∑ i ∈ P, (t i ∩ S).card) + (∑ j ∈ Q, (t j ∩ ((P ∪ Q)ᶜ \ S)).card) ≤ 16) :
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  intro A
  let X := (P ∪ Q)ᶜ
  let c (i : Fin 22) : Bool := if i ∈ P then false else if i ∈ Q then true else decide (i ∉ S)
  refine ⟨c, ?_⟩
  have hpair : ∀ i j : Fin 22,
      (if A i j ∧ c i = c j then (1 : ℕ) else 0) =
      (if i ∈ P ∧ j ∈ t i ∩ S then 1 else 0) +
      (if j ∈ P ∧ i ∈ t j ∩ S then 1 else 0) +
      (if i ∈ Q ∧ j ∈ t i ∩ (X \ S) then 1 else 0) +
      (if j ∈ Q ∧ i ∈ t j ∩ (X \ S) then 1 else 0) := by
    intro i j
    by_cases hiP : i ∈ P <;> by_cases hiQ : i ∈ Q
    · exact (Finset.disjoint_left.mp hdisj hiP hiQ).elim
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        by_cases hjS : j ∈ S <;> by_cases hjt : j ∈ t i <;>
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, hjS, hjt]
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        by_cases hjS : j ∈ S <;> by_cases hjt : j ∈ t i <;>
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, hjS, hjt, hjX]
    · have hiX : i ∈ X := by simp [X, hiP, hiQ]
      by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hjX : j ∉ X := by simp [X, hjP]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hiS : i ∈ S <;> by_cases hit : i ∈ t j <;>
          simp [A, c, hiP, hiQ, hjP, hjQ, h2, hiS, hit]
      · have hjX : j ∉ X := by simp [X, hjQ]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hiS : i ∈ S <;> by_cases hit : i ∈ t j <;>
          simp [A, c, hiP, hiQ, hjP, hjQ, h2, hiS, hit, hiX]
      · have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have hsym' : i ∈ t j ↔ j ∈ t i := (htsym i hiX j hjX).symm
        by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
        · have hno : j ∉ t i := hSind i hiS j hjS
          simp [A, hiP, hiQ, hjP, hjQ, hsym', hno]
        · simp [A, c, hiP, hiQ, hjP, hjQ, hiS, hjS]
        · simp [A, c, hiP, hiQ, hjP, hjQ, hiS, hjS]
        · have hno : j ∉ t i := hCind i (mem_sdiff.mpr ⟨hiX, hiS⟩) j (mem_sdiff.mpr ⟨hjX, hjS⟩)
          simp [A, hiP, hiQ, hjP, hjQ, hsym', hno]
  have hside : ∀ (U T : Finset (Fin 22)),
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ U ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
      ∑ i ∈ U, (t i ∩ T).card := by
    intro U T
    calc
      _ = ∑ i ∈ U, ∑ j : Fin 22, if j ∈ t i ∩ T then (1 : ℕ) else 0 := by
        have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ U ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
            if i ∈ U then (∑ j : Fin 22, if j ∈ t i ∩ T then 1 else 0) else 0 := by
          intro i; by_cases hi : i ∈ U <;> simp [hi]
        simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ i ∈ U, (t i ∩ T).card := sum_congr rfl fun i _ => by
        rw [← Finset.card_filter, filter_mem_eq_inter, univ_inter]
  have htot : (∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c i = c j then (1 : ℕ) else 0) =
      2 * (∑ i ∈ P, (t i ∩ S).card) + 2 * (∑ j ∈ Q, (t j ∩ (X \ S)).card) := by
    calc
      _ = (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ t i ∩ S then (1 : ℕ) else 0) +
          (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ t j ∩ S then (1 : ℕ) else 0) +
          (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ j ∈ t i ∩ (X \ S) then (1 : ℕ) else 0) +
          (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ i ∈ t j ∩ (X \ S) then (1 : ℕ) else 0) := by
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j
      _ = _ := by
        rw [Finset.sum_comm (f := fun i j => if j ∈ P ∧ i ∈ t j ∩ S then (1 : ℕ) else 0),
            Finset.sum_comm (f := fun i j => if j ∈ Q ∧ i ∈ t j ∩ (X \ S) then (1 : ℕ) else 0),
            hside P S, hside Q (X \ S)]
        omega
  dsimp only [X] at htot
  omega

private lemma card_bucket_sum (U : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hle : ∀ i ∈ U, (t i).card ≤ 4) :
    (U.filter (fun i => (t i).card = 0)).card +
    (U.filter (fun i => (t i).card = 1)).card +
    (U.filter (fun i => (t i).card = 2)).card +
    (U.filter (fun i => (t i).card = 3)).card +
    (U.filter (fun i => (t i).card = 4)).card = U.card := by
  have h1 : ∀ i ∈ U, (if (t i).card = 0 then (1 : ℕ) else 0) +
      (if (t i).card = 1 then 1 else 0) + (if (t i).card = 2 then 1 else 0) +
      (if (t i).card = 3 then 1 else 0) + (if (t i).card = 4 then 1 else 0) = 1 := by
    intro i hi
    have := hle i hi
    interval_cases (t i).card <;> rfl
  have h2 := sum_congr rfl h1
  simp only [sum_add_distrib, sum_const, nat_smul, mul_one, ← Finset.card_filter] at h2
  exact h2

private lemma weight_bucket_sum (U : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hle : ∀ i ∈ U, (t i).card ≤ 4) :
    (U.filter (fun i => (t i).card = 1)).card +
    2 * (U.filter (fun i => (t i).card = 2)).card +
    3 * (U.filter (fun i => (t i).card = 3)).card +
    4 * (U.filter (fun i => (t i).card = 4)).card = ∑ i ∈ U, (t i).card := by
  have h1 : ∀ i ∈ U, (if (t i).card = 1 then (1 : ℕ) else 0) +
      (if (t i).card = 2 then 2 else 0) + (if (t i).card = 3 then 3 else 0) +
      (if (t i).card = 4 then 4 else 0) = (t i).card := by
    intro i hi
    have := hle i hi
    interval_cases (t i).card <;> rfl
  have h2 := sum_congr rfl h1
  simp only [sum_add_distrib] at h2
  have hc : ∀ (d k : ℕ), (∑ i ∈ U, if (t i).card = d then k else 0) =
      k * (U.filter (fun i => (t i).card = d)).card := by
    intro d k
    rw [← sum_filter, sum_const, nat_smul, mul_comm]
  rw [hc 1 1, hc 2 2, hc 3 3, hc 4 4, one_mul] at h2
  exact h2

private lemma filter_le_bucket_sum (U : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hle : ∀ i ∈ U, (t i).card ≤ 4) (m : ℕ) :
    (U.filter (fun i => (t i).card ≤ m)).card =
      (if 0 ≤ m then (U.filter (fun i => (t i).card = 0)).card else 0) +
      (if 1 ≤ m then (U.filter (fun i => (t i).card = 1)).card else 0) +
      (if 2 ≤ m then (U.filter (fun i => (t i).card = 2)).card else 0) +
      (if 3 ≤ m then (U.filter (fun i => (t i).card = 3)).card else 0) +
      (if 4 ≤ m then (U.filter (fun i => (t i).card = 4)).card else 0) := by
  have h1 : ∀ i ∈ U, (if (t i).card ≤ m then (1 : ℕ) else 0) =
      (if 0 ≤ m ∧ (t i).card = 0 then 1 else 0) +
      (if 1 ≤ m ∧ (t i).card = 1 then 1 else 0) +
      (if 2 ≤ m ∧ (t i).card = 2 then 1 else 0) +
      (if 3 ≤ m ∧ (t i).card = 3 then 1 else 0) +
      (if 4 ≤ m ∧ (t i).card = 4 then 1 else 0) := by
    intro i hi
    have := hle i hi
    interval_cases (t i).card
    · simp
    · by_cases hm : 1 ≤ m <;> simp [hm]
    · by_cases hm : 2 ≤ m <;> simp [hm]
    · by_cases hm : 3 ≤ m <;> simp [hm]
    · by_cases hm : 4 ≤ m <;> simp [hm]
  have h2 := sum_congr rfl h1
  simp only [sum_add_distrib] at h2
  have hc : ∀ d : ℕ, (∑ i ∈ U, if d ≤ m ∧ (t i).card = d then (1 : ℕ) else 0) =
      if d ≤ m then (U.filter (fun i => (t i).card = d)).card else 0 := by
    intro d
    by_cases hdm : d ≤ m
    · simp only [hdm, true_and, ite_true, ← Finset.card_filter]
    · simp [hdm]
  rw [← Finset.card_filter, hc 0, hc 1, hc 2, hc 3, hc 4] at h2
  exact h2

private lemma pair_disj_le_pairSum (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (hX : (P ∪ Q)ᶜ.card = 4)
    (loP hiP loQ hiQ : ℕ) :
    (∑ i ∈ P, ∑ j ∈ Q,
      if loP ≤ (t i).card ∧ (t i).card ≤ hiP ∧ loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧
        Disjoint (t i) (t j) then (1 : ℕ) else 0) ≤
    pairSum
      (P.filter (fun i => (t i).card = 0)).card (P.filter (fun i => (t i).card = 1)).card
      (P.filter (fun i => (t i).card = 2)).card (P.filter (fun i => (t i).card = 3)).card
      (P.filter (fun i => (t i).card = 4)).card
      (Q.filter (fun j => (t j).card = 0)).card (Q.filter (fun j => (t j).card = 1)).card
      (Q.filter (fun j => (t j).card = 2)).card (Q.filter (fun j => (t j).card = 3)).card
      (Q.filter (fun j => (t j).card = 4)).card
      loP hiP loQ hiQ := by
  have hle : ∀ i, (t i).card ≤ 4 := fun i => by rw [← hX]; exact card_le_card (htX i)
  have hstep : ∀ i ∈ P, ∀ j ∈ Q,
      (if loP ≤ (t i).card ∧ (t i).card ≤ hiP ∧ loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧
        Disjoint (t i) (t j) then (1 : ℕ) else 0) ≤
      (if loP ≤ (t i).card ∧ (t i).card ≤ hiP ∧ loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧
        (t i).card + (t j).card ≤ 4 then (1 : ℕ) else 0) := by
    intro i _ j _
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hu : (t i ∪ t j).card ≤ 4 := by rw [← hX]; exact card_le_card (union_subset (htX i) (htX j))
      rw [card_union_of_disjoint h1.2.2.2.2] at hu
      exact h2 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, hu⟩
    · exact Nat.zero_le _
    · exact le_rfl
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => hstep i hi j hj) ?_
  have hq_split : ∀ m : ℕ,
      (∑ j ∈ Q, if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ m then (1 : ℕ) else 0) =
      (if loQ ≤ 0 ∧ 0 ≤ hiQ ∧ 0 ≤ m then (Q.filter (fun j => (t j).card = 0)).card else 0) +
      (if loQ ≤ 1 ∧ 1 ≤ hiQ ∧ 1 ≤ m then (Q.filter (fun j => (t j).card = 1)).card else 0) +
      (if loQ ≤ 2 ∧ 2 ≤ hiQ ∧ 2 ≤ m then (Q.filter (fun j => (t j).card = 2)).card else 0) +
      (if loQ ≤ 3 ∧ 3 ≤ hiQ ∧ 3 ≤ m then (Q.filter (fun j => (t j).card = 3)).card else 0) +
      (if loQ ≤ 4 ∧ 4 ≤ hiQ ∧ 4 ≤ m then (Q.filter (fun j => (t j).card = 4)).card else 0) := by
    intro m
    have hj1 : ∀ j ∈ Q, (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ m then (1 : ℕ) else 0) =
        (if loQ ≤ 0 ∧ 0 ≤ hiQ ∧ 0 ≤ m ∧ (t j).card = 0 then 1 else 0) +
        (if loQ ≤ 1 ∧ 1 ≤ hiQ ∧ 1 ≤ m ∧ (t j).card = 1 then 1 else 0) +
        (if loQ ≤ 2 ∧ 2 ≤ hiQ ∧ 2 ≤ m ∧ (t j).card = 2 then 1 else 0) +
        (if loQ ≤ 3 ∧ 3 ≤ hiQ ∧ 3 ≤ m ∧ (t j).card = 3 then 1 else 0) +
        (if loQ ≤ 4 ∧ 4 ≤ hiQ ∧ 4 ≤ m ∧ (t j).card = 4 then 1 else 0) := by
      intro j _
      have := hle j
      interval_cases (t j).card
      · by_cases h1 : loQ ≤ 0 <;> by_cases h2 : 0 ≤ hiQ <;> by_cases h3 : 0 ≤ m <;> simp [h1, h2, h3]
      · by_cases h1 : loQ ≤ 1 <;> by_cases h2 : 1 ≤ hiQ <;> by_cases h3 : 1 ≤ m <;> simp [h1, h2, h3]
      · by_cases h1 : loQ ≤ 2 <;> by_cases h2 : 2 ≤ hiQ <;> by_cases h3 : 2 ≤ m <;> simp [h1, h2, h3]
      · by_cases h1 : loQ ≤ 3 <;> by_cases h2 : 3 ≤ hiQ <;> by_cases h3 : 3 ≤ m <;> simp [h1, h2, h3]
      · by_cases h1 : loQ ≤ 4 <;> by_cases h2 : 4 ≤ hiQ <;> by_cases h3 : 4 ≤ m <;> simp [h1, h2, h3]
    have hj2 := sum_congr rfl hj1
    simp only [sum_add_distrib] at hj2
    have hcf : ∀ d : ℕ, (∑ j ∈ Q, if loQ ≤ d ∧ d ≤ hiQ ∧ d ≤ m ∧ (t j).card = d then (1 : ℕ) else 0) =
        if loQ ≤ d ∧ d ≤ hiQ ∧ d ≤ m then (Q.filter (fun j => (t j).card = d)).card else 0 := by
      intro d
      by_cases h1 : loQ ≤ d <;> by_cases h2 : d ≤ hiQ <;> by_cases h3 : d ≤ m <;>
        simp only [h1, h2, h3, and_true, and_false, false_and, true_and, ite_true, ite_false,
          sum_const_zero, ← Finset.card_filter]
    rw [hcf 0, hcf 1, hcf 2, hcf 3, hcf 4] at hj2
    exact hj2
  have hinner : ∀ i ∈ P,
      (∑ j ∈ Q, if loP ≤ (t i).card ∧ (t i).card ≤ hiP ∧ loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧
        (t i).card + (t j).card ≤ 4 then (1 : ℕ) else 0) =
      (if loP ≤ 0 ∧ 0 ≤ hiP then (if (t i).card = 0 then (
        (if loQ ≤ 0 ∧ 0 ≤ hiQ then (Q.filter (fun j => (t j).card = 0)).card else 0) +
        (if loQ ≤ 1 ∧ 1 ≤ hiQ then (Q.filter (fun j => (t j).card = 1)).card else 0) +
        (if loQ ≤ 2 ∧ 2 ≤ hiQ then (Q.filter (fun j => (t j).card = 2)).card else 0) +
        (if loQ ≤ 3 ∧ 3 ≤ hiQ then (Q.filter (fun j => (t j).card = 3)).card else 0) +
        (if loQ ≤ 4 ∧ 4 ≤ hiQ then (Q.filter (fun j => (t j).card = 4)).card else 0)) else 0) else 0) +
      (if loP ≤ 1 ∧ 1 ≤ hiP then (if (t i).card = 1 then (
        (if loQ ≤ 0 ∧ 0 ≤ hiQ then (Q.filter (fun j => (t j).card = 0)).card else 0) +
        (if loQ ≤ 1 ∧ 1 ≤ hiQ then (Q.filter (fun j => (t j).card = 1)).card else 0) +
        (if loQ ≤ 2 ∧ 2 ≤ hiQ then (Q.filter (fun j => (t j).card = 2)).card else 0) +
        (if loQ ≤ 3 ∧ 3 ≤ hiQ then (Q.filter (fun j => (t j).card = 3)).card else 0)) else 0) else 0) +
      (if loP ≤ 2 ∧ 2 ≤ hiP then (if (t i).card = 2 then (
        (if loQ ≤ 0 ∧ 0 ≤ hiQ then (Q.filter (fun j => (t j).card = 0)).card else 0) +
        (if loQ ≤ 1 ∧ 1 ≤ hiQ then (Q.filter (fun j => (t j).card = 1)).card else 0) +
        (if loQ ≤ 2 ∧ 2 ≤ hiQ then (Q.filter (fun j => (t j).card = 2)).card else 0)) else 0) else 0) +
      (if loP ≤ 3 ∧ 3 ≤ hiP then (if (t i).card = 3 then (
        (if loQ ≤ 0 ∧ 0 ≤ hiQ then (Q.filter (fun j => (t j).card = 0)).card else 0) +
        (if loQ ≤ 1 ∧ 1 ≤ hiQ then (Q.filter (fun j => (t j).card = 1)).card else 0)) else 0) else 0) +
      (if loP ≤ 4 ∧ 4 ≤ hiP then (if (t i).card = 4 then (
        (if loQ ≤ 0 ∧ 0 ≤ hiQ then (Q.filter (fun j => (t j).card = 0)).card else 0)) else 0) else 0) := by
    intro i _
    have hi_le := hle i
    interval_cases hti : (t i).card
    · by_cases hp : loP ≤ 0 ∧ 0 ≤ hiP
      · simp only [hp.1, hp.2, true_and, ite_true, Nat.zero_add, Nat.reduceEqDiff, ite_false,
          ite_self, add_zero]
        have := hq_split 4
        simp only [Nat.reduceLeDiff, le_refl, and_true] at this
        exact this
      · simp only [hp, ite_false, Nat.reduceEqDiff, ite_self, add_zero]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2.1⟩
        · rfl
    · by_cases hp : loP ≤ 1 ∧ 1 ≤ hiP
      · simp only [hp.1, hp.2, true_and, ite_true, Nat.reduceEqDiff, ite_false, ite_self,
          zero_add, add_zero]
        have := hq_split 3
        simp only [Nat.reduceLeDiff, le_refl, and_true, and_false, ite_false, add_zero] at this
        have hEq : ∀ j ∈ Q, (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ 1 + (t j).card ≤ 4 then (1 : ℕ) else 0) =
            (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ 3 then (1 : ℕ) else 0) := by
          intro j _; congr 1; apply propext; omega
        rw [sum_congr rfl hEq]; exact this
      · simp only [hp, ite_false, Nat.reduceEqDiff, ite_self, add_zero]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2.1⟩
        · rfl
    · by_cases hp : loP ≤ 2 ∧ 2 ≤ hiP
      · simp only [hp.1, hp.2, true_and, ite_true, Nat.reduceEqDiff, ite_false, ite_self,
          zero_add, add_zero]
        have := hq_split 2
        simp only [Nat.reduceLeDiff, le_refl, and_true, and_false, ite_false, add_zero] at this
        have hEq : ∀ j ∈ Q, (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ 2 + (t j).card ≤ 4 then (1 : ℕ) else 0) =
            (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ 2 then (1 : ℕ) else 0) := by
          intro j _; congr 1; apply propext; omega
        rw [sum_congr rfl hEq]; exact this
      · simp only [hp, ite_false, Nat.reduceEqDiff, ite_self, add_zero]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2.1⟩
        · rfl
    · by_cases hp : loP ≤ 3 ∧ 3 ≤ hiP
      · simp only [hp.1, hp.2, true_and, ite_true, Nat.reduceEqDiff, ite_false, ite_self,
          zero_add, add_zero]
        have := hq_split 1
        simp only [Nat.reduceLeDiff, le_refl, and_true, and_false, ite_false, add_zero] at this
        have hEq : ∀ j ∈ Q, (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ 3 + (t j).card ≤ 4 then (1 : ℕ) else 0) =
            (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ 1 then (1 : ℕ) else 0) := by
          intro j _; congr 1; apply propext; omega
        rw [sum_congr rfl hEq]; exact this
      · simp only [hp, ite_false, Nat.reduceEqDiff, ite_self, add_zero]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2.1⟩
        · rfl
    · by_cases hp : loP ≤ 4 ∧ 4 ≤ hiP
      · simp only [hp.1, hp.2, true_and, ite_true, Nat.reduceEqDiff, ite_false, ite_self,
          zero_add, add_zero]
        have := hq_split 0
        simp only [Nat.reduceLeDiff, le_refl, and_true, and_false, ite_false, add_zero] at this
        have hEq : ∀ j ∈ Q, (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ 4 + (t j).card ≤ 4 then (1 : ℕ) else 0) =
            (if loQ ≤ (t j).card ∧ (t j).card ≤ hiQ ∧ (t j).card ≤ 0 then (1 : ℕ) else 0) := by
          intro j _; congr 1; apply propext; omega
        rw [sum_congr rfl hEq]; exact this
      · simp only [hp, ite_false, Nat.reduceEqDiff, ite_self, add_zero]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2.1⟩
        · rfl
  rw [sum_congr rfl hinner]
  simp only [sum_add_distrib]
  have hsum_ite : ∀ (prop : Prop) [Decidable prop] (d v : ℕ),
      (∑ i ∈ P, if prop then (if (t i).card = d then v else 0) else 0) =
      if prop then (P.filter (fun i => (t i).card = d)).card * v else 0 := by
    intro prop _ d v
    by_cases hp : prop
    · simp only [hp, ite_true, ← sum_filter, sum_const, nat_smul]
    · simp [hp]
  simp only [hsum_ite]
  unfold pairSum
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact le_rfl

private lemma side_ge_x0_bound (U : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hle : ∀ i ∈ U, (t i).card ≤ 4) (X0 : Finset (Fin 22)) (hX0 : X0.card ≤ 1)
    (x0 : Bool) (hx0 : x0 = false → X0 = ∅) (k : ℕ) :
    (∑ i ∈ U, if k ≤ (t i).card then (t i ∩ X0).card else 0) ≤
    if x0 then
      (if 1 ≥ k then (U.filter (fun i => (t i).card = 1)).card else 0) +
      (if 2 ≥ k then (U.filter (fun i => (t i).card = 2)).card else 0) +
      (if 3 ≥ k then (U.filter (fun i => (t i).card = 3)).card else 0) +
      (if 4 ≥ k then (U.filter (fun i => (t i).card = 4)).card else 0)
    else 0 := by
  cases x0 with
  | false =>
    have hempty := hx0 rfl
    simp [hempty]
  | true =>
    simp only [ite_true]
    have hpt : ∀ i ∈ U, (if k ≤ (t i).card then (t i ∩ X0).card else 0) ≤
        (if 1 ≥ k ∧ (t i).card = 1 then 1 else 0) +
        (if 2 ≥ k ∧ (t i).card = 2 then 1 else 0) +
        (if 3 ≥ k ∧ (t i).card = 3 then 1 else 0) +
        (if 4 ≥ k ∧ (t i).card = 4 then 1 else 0) := by
      intro i hi
      have hcard_inter : (t i ∩ X0).card ≤ 1 := le_trans (card_le_card inter_subset_right) hX0
      have hi4 := hle i hi
      interval_cases hti : (t i).card
      · have hte : t i = ∅ := card_eq_zero.mp hti
        simp [hte]
      · by_cases hk : k ≤ 1 <;> simp [hk, hcard_inter]
      · by_cases hk : k ≤ 2 <;> simp [hk, hcard_inter]
      · by_cases hk : k ≤ 3 <;> simp [hk, hcard_inter]
      · by_cases hk : k ≤ 4 <;> simp [hk, hcard_inter]
    refine le_trans (sum_le_sum hpt) ?_
    simp only [sum_add_distrib]
    have hc : ∀ d : ℕ, (∑ i ∈ U, if d ≥ k ∧ (t i).card = d then (1 : ℕ) else 0) =
        if d ≥ k then (U.filter (fun i => (t i).card = d)).card else 0 := by
      intro d
      by_cases hdk : d ≥ k
      · simp only [hdk, true_and, ite_true, ← Finset.card_filter]
      · simp [hdk]
    rw [hc 1, hc 2, hc 3, hc 4]

private lemma side_lt_x1_bound (U : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hle : ∀ i ∈ U, (t i).card ≤ 4) (X1 : Finset (Fin 22)) (k : ℕ) :
    (∑ i ∈ U, if (t i).card < k then (t i ∩ X1).card else 0) ≤
      (if 1 < k then (U.filter (fun i => (t i).card = 1)).card else 0) +
      (if 2 < k then 2 * (U.filter (fun i => (t i).card = 2)).card else 0) +
      (if 3 < k then 3 * (U.filter (fun i => (t i).card = 3)).card else 0) +
      (if 4 < k then 4 * (U.filter (fun i => (t i).card = 4)).card else 0) := by
  have hpt : ∀ i ∈ U, (if (t i).card < k then (t i ∩ X1).card else 0) ≤
      (if 1 < k ∧ (t i).card = 1 then 1 else 0) +
      (if 2 < k ∧ (t i).card = 2 then 2 else 0) +
      (if 3 < k ∧ (t i).card = 3 then 3 else 0) +
      (if 4 < k ∧ (t i).card = 4 then 4 else 0) := by
    intro i hi
    have hcard_inter : (t i ∩ X1).card ≤ (t i).card := card_le_card inter_subset_left
    have hi4 := hle i hi
    interval_cases hti : (t i).card
    · simp [card_eq_zero.mp hti]
    · by_cases hk : 1 < k <;> simp [hk]; omega
    · by_cases hk : 2 < k <;> simp [hk]; omega
    · by_cases hk : 3 < k <;> simp [hk]; omega
    · by_cases hk : 4 < k <;> simp [hk]; omega
  refine le_trans (sum_le_sum hpt) ?_
  simp only [sum_add_distrib]
  have hc : ∀ d : ℕ, (∑ i ∈ U, if d < k ∧ (t i).card = d then d else 0) =
      if d < k then d * (U.filter (fun i => (t i).card = d)).card else 0 := by
    intro d
    by_cases hdk : d < k
    · simp only [hdk, true_and, ite_true, ← sum_filter, sum_const, nat_smul, mul_comm]
    · simp [hdk]
  rw [hc 1, hc 2, hc 3, hc 4]
  simp only [one_mul, le_rfl]

set_option maxHeartbeats 2000000 in
private lemma coloring_threshold (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (htirrefl : ∀ i, i ∉ t i)
    (hX : (P ∪ Q)ᶜ.card = 4)
    (htsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (X1 : Finset (Fin 22))
    (hX1ind : ∀ x ∈ X1, ∀ y ∈ X1, y ∉ t x)
    (hX0card : ((P ∪ Q)ᶜ \ X1).card ≤ 1)
    (x0 : Bool) (hx0 : x0 = false → (P ∪ Q)ᶜ \ X1 = ∅)
    (kP kQ : ℕ)
    (hbound : threshBound
      (P.filter (fun i => (t i).card = 0)).card (P.filter (fun i => (t i).card = 1)).card
      (P.filter (fun i => (t i).card = 2)).card (P.filter (fun i => (t i).card = 3)).card
      (P.filter (fun i => (t i).card = 4)).card
      (Q.filter (fun j => (t j).card = 0)).card (Q.filter (fun j => (t j).card = 1)).card
      (Q.filter (fun j => (t j).card = 2)).card (Q.filter (fun j => (t j).card = 3)).card
      (Q.filter (fun j => (t j).card = 4)).card x0 kP kQ ≤ 16) :
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  intro A
  let X := (P ∪ Q)ᶜ
  let X0 := X \ X1
  let c (i : Fin 22) : Bool :=
    if i ∈ P then decide ((t i).card < kP)
    else if i ∈ Q then decide ((t i).card < kQ)
    else decide (i ∈ X1)
  refine ⟨c, ?_⟩
  have hle : ∀ i, (t i).card ≤ 4 := fun i => by rw [← hX]; exact card_le_card (htX i)
  have hX0ind : ∀ x ∈ X0, ∀ y ∈ X0, y ∉ t x := by
    intro x hx y hy hxy
    have hxy_eq : x = y := card_le_one.mp hX0card x hx y hy
    subst hxy_eq
    exact htirrefl x hxy
  have hpair : ∀ i j : Fin 22,
      (if A i j ∧ c i = c j then (1 : ℕ) else 0) =
      (if i ∈ P ∧ kP ≤ (t i).card ∧ j ∈ t i ∩ X0 then 1 else 0) +
      (if j ∈ P ∧ kP ≤ (t j).card ∧ i ∈ t j ∩ X0 then 1 else 0) +
      (if i ∈ Q ∧ kQ ≤ (t i).card ∧ j ∈ t i ∩ X0 then 1 else 0) +
      (if j ∈ Q ∧ kQ ≤ (t j).card ∧ i ∈ t j ∩ X0 then 1 else 0) +
      (if i ∈ P ∧ (t i).card < kP ∧ j ∈ t i ∩ X1 then 1 else 0) +
      (if j ∈ P ∧ (t j).card < kP ∧ i ∈ t j ∩ X1 then 1 else 0) +
      (if i ∈ Q ∧ (t i).card < kQ ∧ j ∈ t i ∩ X1 then 1 else 0) +
      (if j ∈ Q ∧ (t j).card < kQ ∧ i ∈ t j ∩ X1 then 1 else 0) +
      (if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then 1 else 0) +
      (if j ∈ P ∧ i ∈ Q ∧ kP ≤ (t j).card ∧ kQ ≤ (t i).card ∧ Disjoint (t j) (t i) then 1 else 0) +
      (if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then 1 else 0) +
      (if j ∈ P ∧ i ∈ Q ∧ (t j).card < kP ∧ (t i).card < kQ ∧ Disjoint (t j) (t i) then 1 else 0) := by
    intro i j
    by_cases hiP : i ∈ P <;> by_cases hiQ : i ∈ Q
    · exact (Finset.disjoint_left.mp hdisj hiP hiQ).elim
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hpi : (t i).card < kP <;> by_cases hqj : (t j).card < kQ <;> by_cases hdj : Disjoint (t i) (t j)
        · have h1' : ¬ kP ≤ (t i).card := by omega
          have h2' : ¬ kQ ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, h1', h2', hdj]
        · simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, hdj]
        · have h2' : kQ ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, h2', hdj]
        · simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, hdj]
        · have h1' : kP ≤ (t i).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, h1', hdj]
        · simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, hdj]
        · have h1' : kP ≤ (t i).card := by omega
          have h2' : kQ ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, h1', h2', hdj]
        · simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hpi, hqj, hdj]
      · have hiX : i ∉ X := by simp [X, hiP]
        have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        by_cases hpi : (t i).card < kP <;> by_cases hj1 : j ∈ X1 <;> by_cases hjt : j ∈ t i
        · have h1' : ¬ kP ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, hj1, hjt]
        · have h1' : ¬ kP ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, hj1, hjt]
        · have h1' : kP ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, hj1, hjt]
        · have h1' : kP ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, h1', hj1, hjt, hjX]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hpi, hj1, hjt]
    · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjP]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hqi : (t i).card < kQ <;> by_cases hpj : (t j).card < kP <;> by_cases hdj : Disjoint (t i) (t j)
        · have h1' : ¬ kQ ≤ (t i).card := by omega
          have h2' : ¬ kP ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, h1', h2', hdj, hdj.symm]
        · have hdj' : ¬ Disjoint (t j) (t i) := fun h => hdj h.symm
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, hdj, hdj']
        · have h2' : kP ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, h2', hdj, hdj.symm]
        · have hdj' : ¬ Disjoint (t j) (t i) := fun h => hdj h.symm
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, hdj, hdj']
        · have h1' : kQ ≤ (t i).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, h1', hdj, hdj.symm]
        · have hdj' : ¬ Disjoint (t j) (t i) := fun h => hdj h.symm
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, hdj, hdj']
        · have h1' : kQ ≤ (t i).card := by omega
          have h2' : kP ≤ (t j).card := by omega
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, h1', h2', hdj, hdj.symm]
        · have hdj' : ¬ Disjoint (t j) (t i) := fun h => hdj h.symm
          simp [A, c, hiP, hiQ, hjP, hjQ, h1, h2, hqi, hpj, hdj, hdj']
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∉ X := by simp [X, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        simp [A, hiP, hiQ, hjP, hjQ, h1, h2]
      · have hiX : i ∉ X := by simp [X, hiQ]
        have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have h1 : i ∉ t j := fun h => hiX (htX j h)
        by_cases hqi : (t i).card < kQ <;> by_cases hj1 : j ∈ X1 <;> by_cases hjt : j ∈ t i
        · have h1' : ¬ kQ ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, hj1, hjt]
        · have h1' : ¬ kQ ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, hj1, hjt]
        · have h1' : kQ ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, h1', hj1, hjt]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, hj1, hjt]
        · have h1' : kQ ≤ (t i).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, h1', hj1, hjt, hjX]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h1, hqi, hj1, hjt]
    · have hiX : i ∈ X := by simp [X, hiP, hiQ]
      by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
      · have hjX : j ∉ X := by simp [X, hjP]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hpj : (t j).card < kP <;> by_cases hi1 : i ∈ X1 <;> by_cases hit : i ∈ t j
        · have h1' : ¬ kP ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, hi1, hit]
        · have h1' : ¬ kP ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, hi1, hit]
        · have h1' : kP ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, hi1, hit]
        · have h1' : kP ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, h1', hi1, hit, hiX]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hpj, hi1, hit]
      · have hjX : j ∉ X := by simp [X, hjQ]
        have h2 : j ∉ t i := fun h => hjX (htX i h)
        by_cases hqj : (t j).card < kQ <;> by_cases hi1 : i ∈ X1 <;> by_cases hit : i ∈ t j
        · have h1' : ¬ kQ ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, hi1, hit]
        · have h1' : ¬ kQ ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, hi1, hit]
        · have h1' : kQ ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, h1', hi1, hit]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, hi1, hit]
        · have h1' : kQ ≤ (t j).card := by omega
          simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, h1', hi1, hit, hiX]
        · simp [A, c, X0, hiP, hiQ, hjP, hjQ, h2, hqj, hi1, hit]
      · have hjX : j ∈ X := by simp [X, hjP, hjQ]
        have hsym' : i ∈ t j ↔ j ∈ t i := (htsym i hiX j hjX).symm
        by_cases hi1 : i ∈ X1 <;> by_cases hj1 : j ∈ X1
        · have hno : j ∉ t i := hX1ind i hi1 j hj1
          simp [A, hiP, hiQ, hjP, hjQ, hsym', hno]
        · simp [A, c, hiP, hiQ, hjP, hjQ, hi1, hj1]
        · simp [A, c, hiP, hiQ, hjP, hjQ, hi1, hj1]
        · have hno : j ∉ t i := hX0ind i (mem_sdiff.mpr ⟨hiX, hi1⟩) j (mem_sdiff.mpr ⟨hjX, hj1⟩)
          simp [A, hiP, hiQ, hjP, hjQ, hsym', hno]
  have hside_ge : ∀ (U T : Finset (Fin 22)) (k : ℕ),
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ U ∧ k ≤ (t i).card ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
      ∑ i ∈ U, if k ≤ (t i).card then (t i ∩ T).card else 0 := by
    intro U T k
    calc
      _ = ∑ i ∈ U, ∑ j : Fin 22, if k ≤ (t i).card ∧ j ∈ t i ∩ T then (1 : ℕ) else 0 := by
        have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ U ∧ k ≤ (t i).card ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
            if i ∈ U then (∑ j : Fin 22, if k ≤ (t i).card ∧ j ∈ t i ∩ T then 1 else 0) else 0 := by
          intro i; by_cases hi : i ∈ U <;> simp [hi]
        simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ i ∈ U, if k ≤ (t i).card then (t i ∩ T).card else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hk : k ≤ (t i).card
        · simp only [hk, true_and, ite_true]
          rw [← Finset.card_filter, filter_mem_eq_inter, univ_inter]
        · simp [hk]
  have hside_lt : ∀ (U T : Finset (Fin 22)) (k : ℕ),
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ U ∧ (t i).card < k ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
      ∑ i ∈ U, if (t i).card < k then (t i ∩ T).card else 0 := by
    intro U T k
    calc
      _ = ∑ i ∈ U, ∑ j : Fin 22, if (t i).card < k ∧ j ∈ t i ∩ T then (1 : ℕ) else 0 := by
        have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ U ∧ (t i).card < k ∧ j ∈ t i ∩ T then (1 : ℕ) else 0) =
            if i ∈ U then (∑ j : Fin 22, if (t i).card < k ∧ j ∈ t i ∩ T then 1 else 0) else 0 := by
          intro i; by_cases hi : i ∈ U <;> simp [hi]
        simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ i ∈ U, if (t i).card < k then (t i ∩ T).card else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hk : (t i).card < k
        · simp only [hk, true_and, ite_true]
          rw [← Finset.card_filter, filter_mem_eq_inter, univ_inter]
        · simp [hk]
  have hpq_ge :
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) ≤
      if kP ≤ 4 && kQ ≤ 4 then pairSum
        (P.filter (fun i => (t i).card = 0)).card (P.filter (fun i => (t i).card = 1)).card
        (P.filter (fun i => (t i).card = 2)).card (P.filter (fun i => (t i).card = 3)).card
        (P.filter (fun i => (t i).card = 4)).card
        (Q.filter (fun j => (t j).card = 0)).card (Q.filter (fun j => (t j).card = 1)).card
        (Q.filter (fun j => (t j).card = 2)).card (Q.filter (fun j => (t j).card = 3)).card
        (Q.filter (fun j => (t j).card = 4)).card kP 4 kQ 4 else 0 := by
    by_cases hk : kP ≤ 4 ∧ kQ ≤ 4
    · have hkt : (decide (kP ≤ 4) && decide (kQ ≤ 4)) = true := by simp [hk]
      rw [hkt, if_pos rfl]
      have h1 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
          ∑ i ∈ P, ∑ j ∈ Q, if kP ≤ (t i).card ∧ (t i).card ≤ 4 ∧ kQ ≤ (t j).card ∧ (t j).card ≤ 4 ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0 := by
        have hA : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
            if i ∈ P then ∑ j ∈ Q, if kP ≤ (t i).card ∧ (t i).card ≤ 4 ∧ kQ ≤ (t j).card ∧ (t j).card ≤ 4 ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0 else 0 := by
          intro i
          by_cases hi : i ∈ P
          · simp only [hi, true_and, ite_true]
            have hB : ∀ j : Fin 22, (if j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
                if j ∈ Q then (if kP ≤ (t i).card ∧ (t i).card ≤ 4 ∧ kQ ≤ (t j).card ∧ (t j).card ≤ 4 ∧ Disjoint (t i) (t j) then 1 else 0) else 0 := by
              intro j; by_cases hj : j ∈ Q <;> simp [hj, hle i, hle j]
            simp_rw [hB, ← sum_filter, filter_mem_eq_inter, univ_inter]
          · simp [hi]
        simp_rw [hA, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [h1]
      exact pair_disj_le_pairSum P Q t htX hX kP 4 kQ 4
    · have hkf : (decide (kP ≤ 4) && decide (kQ ≤ 4)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact not_and_or.mp hk
      rw [hkf]; simp only [Bool.false_eq_true, ite_false, Nat.le_zero]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have hi := hle i; have hj := hle j
      split_ifs with h
      · exfalso; omega
      · rfl
  have hpq_lt :
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) ≤
      if 0 < kP && 0 < kQ then pairSum
        (P.filter (fun i => (t i).card = 0)).card (P.filter (fun i => (t i).card = 1)).card
        (P.filter (fun i => (t i).card = 2)).card (P.filter (fun i => (t i).card = 3)).card
        (P.filter (fun i => (t i).card = 4)).card
        (Q.filter (fun j => (t j).card = 0)).card (Q.filter (fun j => (t j).card = 1)).card
        (Q.filter (fun j => (t j).card = 2)).card (Q.filter (fun j => (t j).card = 3)).card
        (Q.filter (fun j => (t j).card = 4)).card 0 (kP - 1) 0 (kQ - 1) else 0 := by
    by_cases hk : 0 < kP ∧ 0 < kQ
    · obtain ⟨hkPpos, hkQpos⟩ := hk
      have hkt : (decide (0 < kP) && decide (0 < kQ)) = true := by simp [hkPpos, hkQpos]
      rw [hkt, if_pos rfl]
      have h1 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
          ∑ i ∈ P, ∑ j ∈ Q, if 0 ≤ (t i).card ∧ (t i).card ≤ kP - 1 ∧ 0 ≤ (t j).card ∧ (t j).card ≤ kQ - 1 ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0 := by
        have hA : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
            if i ∈ P then ∑ j ∈ Q, if 0 ≤ (t i).card ∧ (t i).card ≤ kP - 1 ∧ 0 ≤ (t j).card ∧ (t j).card ≤ kQ - 1 ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0 else 0 := by
          intro i
          by_cases hi : i ∈ P
          · simp only [hi, true_and, ite_true]
            have hB : ∀ j : Fin 22, (if j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) =
                if j ∈ Q then (if 0 ≤ (t i).card ∧ (t i).card ≤ kP - 1 ∧ 0 ≤ (t j).card ∧ (t j).card ≤ kQ - 1 ∧ Disjoint (t i) (t j) then 1 else 0) else 0 := by
              intro j; by_cases hj : j ∈ Q
              · simp only [hj, true_and, ite_true]
                have hiff : ((t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j)) ↔
                    (0 ≤ (t i).card ∧ (t i).card ≤ kP - 1 ∧ 0 ≤ (t j).card ∧ (t j).card ≤ kQ - 1 ∧ Disjoint (t i) (t j)) := by
                  constructor
                  · rintro ⟨h1, h2, h3⟩; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega, h3⟩
                  · rintro ⟨_, h1, _, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
                exact if_congr hiff rfl rfl
              · simp [hj]
            simp_rw [hB, ← sum_filter, filter_mem_eq_inter, univ_inter]
          · simp [hi]
        simp_rw [hA, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [h1]
      exact pair_disj_le_pairSum P Q t htX hX 0 (kP - 1) 0 (kQ - 1)
    · have hkf : (decide (0 < kP) && decide (0 < kQ)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact not_and_or.mp hk
      rw [hkf]; simp only [Bool.false_eq_true, ite_false, Nat.le_zero]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exfalso; omega
      · rfl
  have hsum_eq : (∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c i = c j then (1 : ℕ) else 0) =
      2 * (∑ i ∈ P, if kP ≤ (t i).card then (t i ∩ X0).card else 0) +
      2 * (∑ j ∈ Q, if kQ ≤ (t j).card then (t j ∩ X0).card else 0) +
      2 * (∑ i ∈ P, if (t i).card < kP then (t i ∩ X1).card else 0) +
      2 * (∑ j ∈ Q, if (t j).card < kQ then (t j ∩ X1).card else 0) +
      2 * (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) +
      2 * (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) := by
    have hsplit : (∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c i = c j then (1 : ℕ) else 0) =
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ kP ≤ (t i).card ∧ j ∈ t i ∩ X0 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ kP ≤ (t j).card ∧ i ∈ t j ∩ X0 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ kQ ≤ (t i).card ∧ j ∈ t i ∩ X0 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ kQ ≤ (t j).card ∧ i ∈ t j ∩ X0 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ (t i).card < kP ∧ j ∈ t i ∩ X1 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ (t j).card < kP ∧ i ∈ t j ∩ X1 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ (t i).card < kQ ∧ j ∈ t i ∩ X1 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ (t j).card < kQ ∧ i ∈ t j ∩ X1 then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ Q ∧ kP ≤ (t j).card ∧ kQ ≤ (t i).card ∧ Disjoint (t j) (t i) then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ Q ∧ (t j).card < kP ∧ (t i).card < kQ ∧ Disjoint (t j) (t i) then (1 : ℕ) else 0) := by
      have h12 : ∀ f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : Fin 22 → Fin 22 → ℕ,
          (∑ i : Fin 22, ∑ j : Fin 22,
            (f1 i j + f2 i j + f3 i j + f4 i j + f5 i j + f6 i j +
             f7 i j + f8 i j + f9 i j + f10 i j + f11 i j + f12 i j)) =
          (∑ i : Fin 22, ∑ j : Fin 22, f1 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f2 i j) +
          (∑ i : Fin 22, ∑ j : Fin 22, f3 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f4 i j) +
          (∑ i : Fin 22, ∑ j : Fin 22, f5 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f6 i j) +
          (∑ i : Fin 22, ∑ j : Fin 22, f7 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f8 i j) +
          (∑ i : Fin 22, ∑ j : Fin 22, f9 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f10 i j) +
          (∑ i : Fin 22, ∑ j : Fin 22, f11 i j) + (∑ i : Fin 22, ∑ j : Fin 22, f12 i j) := by
        intro f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
        simp only [Finset.sum_add_distrib]
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j]
      exact h12 _ _ _ _ _ _ _ _ _ _ _ _
    rw [hsplit,
        Finset.sum_comm (f := fun i j => if j ∈ P ∧ kP ≤ (t j).card ∧ i ∈ t j ∩ X0 then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ Q ∧ kQ ≤ (t j).card ∧ i ∈ t j ∩ X0 then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ P ∧ (t j).card < kP ∧ i ∈ t j ∩ X1 then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ Q ∧ (t j).card < kQ ∧ i ∈ t j ∩ X1 then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ P ∧ i ∈ Q ∧ kP ≤ (t j).card ∧ kQ ≤ (t i).card ∧ Disjoint (t j) (t i) then (1 : ℕ) else 0),
        Finset.sum_comm (f := fun i j => if j ∈ P ∧ i ∈ Q ∧ (t j).card < kP ∧ (t i).card < kQ ∧ Disjoint (t j) (t i) then (1 : ℕ) else 0),
        hside_ge P X0 kP, hside_ge Q X0 kQ, hside_lt P X1 kP, hside_lt Q X1 kQ]
    omega
  have hb1 := side_ge_x0_bound P t (fun i _ => hle i) X0 hX0card x0 hx0 kP
  have hb2 := side_ge_x0_bound Q t (fun j _ => hle j) X0 hX0card x0 hx0 kQ
  have hb3 := side_lt_x1_bound P t (fun i _ => hle i) X1 kP
  have hb4 := side_lt_x1_bound Q t (fun j _ => hle j) X1 kQ
  have hsum_le :
      (∑ i ∈ P, if kP ≤ (t i).card then (t i ∩ X0).card else 0) +
      (∑ j ∈ Q, if kQ ≤ (t j).card then (t j ∩ X0).card else 0) +
      (∑ i ∈ P, if (t i).card < kP then (t i ∩ X1).card else 0) +
      (∑ j ∈ Q, if (t j).card < kQ then (t j ∩ X1).card else 0) +
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ kP ≤ (t i).card ∧ kQ ≤ (t j).card ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) +
      (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ Q ∧ (t i).card < kP ∧ (t j).card < kQ ∧ Disjoint (t i) (t j) then (1 : ℕ) else 0) ≤
      threshBound
        (P.filter (fun i => (t i).card = 0)).card (P.filter (fun i => (t i).card = 1)).card
        (P.filter (fun i => (t i).card = 2)).card (P.filter (fun i => (t i).card = 3)).card
        (P.filter (fun i => (t i).card = 4)).card
        (Q.filter (fun j => (t j).card = 0)).card (Q.filter (fun j => (t j).card = 1)).card
        (Q.filter (fun j => (t j).card = 2)).card (Q.filter (fun j => (t j).card = 3)).card
        (Q.filter (fun j => (t j).card = 4)).card x0 kP kQ := by
    unfold threshBound
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb1 hb2) hb3) hb4) hpq_ge) hpq_lt
  linarith

private lemma deg_sub_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    {i : Fin 22} (hi : i ∈ P) :
    univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) ⊆
      t i ∪ Q.filter (fun j => Disjoint (t i) (t j)) := by
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj
  have hiX : i ∉ (P ∪ Q)ᶜ := by simp [hi]
  have hiQ : i ∉ Q := Finset.disjoint_left.mp hdisj hi
  have h1 : i ∉ t j := fun h => hiX (htX j h)
  rcases hj with h | h | ⟨⟨_, hjQ⟩ | ⟨h', _⟩, hdj⟩
  · exact (h1 h).elim
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨hjQ, hdj⟩)
  · exact (hiQ h').elim

private lemma deg_sub_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    {j : Fin 22} (hj : j ∈ Q) :
    univ.filter (fun i => j ∈ t i ∨ i ∈ t j ∨
      ((j ∈ P ∧ i ∈ Q ∨ j ∈ Q ∧ i ∈ P) ∧ Disjoint (t j) (t i))) ⊆
      t j ∪ P.filter (fun i => Disjoint (t j) (t i)) := by
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  have hjX : j ∉ (P ∪ Q)ᶜ := by simp [hj]
  have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hj
  have h1 : j ∉ t i := fun h => hjX (htX i h)
  rcases hi with h | h | ⟨⟨h', _⟩ | ⟨_, hiP⟩, hdj⟩
  · exact (h1 h).elim
  · exact mem_union_left _ h
  · exact (hjP h').elim
  · exact mem_union_right _ (mem_filter.mpr ⟨hiP, hdj⟩)

private lemma deg_le_card_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (hX : (P ∪ Q)ᶜ.card = 4)
    {i : Fin 22} (hi : i ∈ P) :
    (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card ≤
      (t i).card + (Q.filter (fun j => (t j).card ≤ 4 - (t i).card)).card := by
  have h1 := card_le_card (deg_sub_P hdisj htX hi)
  have h2 := card_union_le (t i) (Q.filter (fun j => Disjoint (t i) (t j)))
  have h3 : Q.filter (fun j => Disjoint (t i) (t j)) ⊆ Q.filter (fun j => (t j).card ≤ 4 - (t i).card) := by
    intro j hj
    simp only [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hu : (t i ∪ t j).card ≤ 4 := by rw [← hX]; exact card_le_card (union_subset (htX i) (htX j))
    rw [card_union_of_disjoint hj.2] at hu
    omega
  have h4 := card_le_card h3
  omega

private lemma deg_le_card_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (hX : (P ∪ Q)ᶜ.card = 4)
    {j : Fin 22} (hj : j ∈ Q) :
    (univ.filter (fun i => j ∈ t i ∨ i ∈ t j ∨
      ((j ∈ P ∧ i ∈ Q ∨ j ∈ Q ∧ i ∈ P) ∧ Disjoint (t j) (t i)))).card ≤
      (t j).card + (P.filter (fun i => (t i).card ≤ 4 - (t j).card)).card := by
  have h1 := card_le_card (deg_sub_Q hdisj htX hj)
  have h2 := card_union_le (t j) (P.filter (fun i => Disjoint (t j) (t i)))
  have h3 : P.filter (fun i => Disjoint (t j) (t i)) ⊆ P.filter (fun i => (t i).card ≤ 4 - (t j).card) := by
    intro i hi
    simp only [mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hu : (t j ∪ t i).card ≤ 4 := by rw [← hX]; exact card_le_card (union_subset (htX j) (htX i))
    rw [card_union_of_disjoint hi.2] at hu
    omega
  have h4 := card_le_card h3
  omega

private lemma sum_inter_compl {U X S : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htX : ∀ i, t i ⊆ X) :
    (∑ i ∈ U, (t i ∩ S).card) + (∑ i ∈ U, (t i ∩ (X \ S)).card) = ∑ i ∈ U, (t i).card := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hdj : Disjoint (t i ∩ S) (t i ∩ (X \ S)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
  rw [← card_union_of_disjoint hdj]
  congr 1
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · exact Or.inr ⟨hx, htX i hx, hxS⟩

set_option maxHeartbeats 2400000 in
lemma H1_ge (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hdisj : Disjoint P Q) (hP : 8 ≤ P.card) (hQ : 8 ≤ Q.card) (hQP : Q.card ≤ P.card)
    (hX : (P ∪ Q)ᶜ.card = 4)
    (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (htirrefl : ∀ i, i ∉ t i)
    (hp0_ex : ∃ i ∈ P, t i = ∅) (hq0_ex : ∃ i ∈ Q, t i = ∅)
    (htsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (htri : ∀ i j,
      (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      Disjoint (univ.filter (fun k => i ∈ t k ∨ k ∈ t i ∨ ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))))
               (univ.filter (fun k => j ∈ t k ∨ k ∈ t j ∨ ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k)))))
    (hdeg : ∀ i, 7 ≤ (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card)
    (hdeg7 : (univ.filter (fun i => (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card ≤ 7)).card ≤ 9)
    (hbip : ∃ f : Fin 22 → Bool, ∀ x ∈ (P ∪ Q)ᶜ, ∀ y ∈ (P ∪ Q)ᶜ, y ∈ t x → f x ≠ f y)
    (hbig : ∃ i ∈ P ∪ Q, 3 ≤ (t i).card) :
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  intro A
  let X := (P ∪ Q)ᶜ
  let N (i : Fin 22) := univ.filter (A i)
  have hle : ∀ i, (t i).card ≤ 4 := fun i => by rw [← hX]; exact card_le_card (htX i)
  have hPQ : P.card + Q.card = 18 := by
    have h1 : (P ∪ Q).card + (P ∪ Q)ᶜ.card = 22 := by
      simpa [Fintype.card_fin] using card_add_card_compl (P ∪ Q)
    rw [card_union_of_disjoint hdisj, hX] at h1
    omega
  let p0 := (P.filter (fun i => (t i).card = 0)).card
  let p1 := (P.filter (fun i => (t i).card = 1)).card
  let p2 := (P.filter (fun i => (t i).card = 2)).card
  let p3 := (P.filter (fun i => (t i).card = 3)).card
  let p4 := (P.filter (fun i => (t i).card = 4)).card
  let q0 := (Q.filter (fun j => (t j).card = 0)).card
  let q1 := (Q.filter (fun j => (t j).card = 1)).card
  let q2 := (Q.filter (fun j => (t j).card = 2)).card
  let q3 := (Q.filter (fun j => (t j).card = 3)).card
  let q4 := (Q.filter (fun j => (t j).card = 4)).card
  have hpSum : p0 + p1 + p2 + p3 + p4 = P.card := card_bucket_sum P t (fun i _ => hle i)
  have hqSum : q0 + q1 + q2 + q3 + q4 = Q.card := card_bucket_sum Q t (fun j _ => hle j)
  have hEP : p1 + 2 * p2 + 3 * p3 + 4 * p4 = ∑ i ∈ P, (t i).card := weight_bucket_sum P t (fun i _ => hle i)
  have hEQ : q1 + 2 * q2 + 3 * q3 + 4 * q4 = ∑ j ∈ Q, (t j).card := weight_bucket_sum Q t (fun j _ => hle j)
  have hp0_pos : 1 ≤ p0 := by
    obtain ⟨i, hiP, hie⟩ := hp0_ex
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hiP, by simp [hie]⟩⟩
  have hq0_pos : 1 ≤ q0 := by
    obtain ⟨j, hjQ, hje⟩ := hq0_ex
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hjQ, by simp [hje]⟩⟩
  have hdegP_d : ∀ d : ℕ, d ≤ 4 →
      (∀ i ∈ P, (t i).card = d → (N i).card ≤ d + (Q.filter (fun j => (t j).card ≤ 4 - d)).card) := by
    intro d _ i hiP hid
    have := deg_le_card_P hdisj htX hX hiP
    rw [hid] at this; exact this
  have hdegQ_d : ∀ d : ℕ, d ≤ 4 →
      (∀ j ∈ Q, (t j).card = d → (N j).card ≤ d + (P.filter (fun i => (t i).card ≤ 4 - d)).card) := by
    intro d _ j hjQ hjd
    have := deg_le_card_Q hdisj htX hX hjQ
    rw [hjd] at this; exact this
  have hqle0 : (Q.filter (fun j => (t j).card ≤ 0)).card = q0 := by
    have := filter_le_bucket_sum Q t (fun j _ => hle j) 0
    simp only [le_refl, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hqle1 : (Q.filter (fun j => (t j).card ≤ 1)).card = q0 + q1 := by
    have := filter_le_bucket_sum Q t (fun j _ => hle j) 1
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hqle2 : (Q.filter (fun j => (t j).card ≤ 2)).card = q0 + q1 + q2 := by
    have := filter_le_bucket_sum Q t (fun j _ => hle j) 2
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hqle3 : (Q.filter (fun j => (t j).card ≤ 3)).card = q0 + q1 + q2 + q3 := by
    have := filter_le_bucket_sum Q t (fun j _ => hle j) 3
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hqle4 : (Q.filter (fun j => (t j).card ≤ 4)).card = q0 + q1 + q2 + q3 + q4 := by
    have := filter_le_bucket_sum Q t (fun j _ => hle j) 4
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true] at this; exact this
  have hple0 : (P.filter (fun i => (t i).card ≤ 0)).card = p0 := by
    have := filter_le_bucket_sum P t (fun i _ => hle i) 0
    simp only [le_refl, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hple1 : (P.filter (fun i => (t i).card ≤ 1)).card = p0 + p1 := by
    have := filter_le_bucket_sum P t (fun i _ => hle i) 1
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hple2 : (P.filter (fun i => (t i).card ≤ 2)).card = p0 + p1 + p2 := by
    have := filter_le_bucket_sum P t (fun i _ => hle i) 2
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hple3 : (P.filter (fun i => (t i).card ≤ 3)).card = p0 + p1 + p2 + p3 := by
    have := filter_le_bucket_sum P t (fun i _ => hle i) 3
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true, ite_false, add_zero] at this; exact this
  have hple4 : (P.filter (fun i => (t i).card ≤ 4)).card = p0 + p1 + p2 + p3 + p4 := by
    have := filter_le_bucket_sum P t (fun i _ => hle i) 4
    simp only [le_refl, Nat.zero_le, Nat.reduceLeDiff, ite_true] at this; exact this
  have hdegOk : degOk p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 = true := by
    have hPchk : ∀ d m : ℕ, d ≤ 4 → (Q.filter (fun j => (t j).card ≤ 4 - d)).card = m →
        ((P.filter (fun i => (t i).card = d)).card = 0 ∨ 7 ≤ d + m) := by
      intro d m hd4 hm
      by_cases hc : (P.filter (fun i => (t i).card = d)).card = 0
      · exact Or.inl hc
      · right
        obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
        have h1 := hdegP_d d hd4 i (mem_filter.mp hi).1 (mem_filter.mp hi).2
        have h2 := hdeg i
        rw [hm] at h1
        dsimp only [N, A] at h1
        omega
    have hQchk : ∀ d m : ℕ, d ≤ 4 → (P.filter (fun i => (t i).card ≤ 4 - d)).card = m →
        ((Q.filter (fun j => (t j).card = d)).card = 0 ∨ 7 ≤ d + m) := by
      intro d m hd4 hm
      by_cases hc : (Q.filter (fun j => (t j).card = d)).card = 0
      · exact Or.inl hc
      · right
        obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
        have h1 := hdegQ_d d hd4 j (mem_filter.mp hj).1 (mem_filter.mp hj).2
        have h2 := hdeg j
        rw [hm] at h1
        dsimp only [N, A] at h1
        omega
    have c1 : p4 = 0 ∨ 7 ≤ 4 + q0 := hPchk 4 q0 (by omega) hqle0
    have c2 : p3 = 0 ∨ 7 ≤ 3 + q0 + q1 := by have := hPchk 3 (q0 + q1) (by omega) hqle1; omega
    have c3 : p2 = 0 ∨ 7 ≤ 2 + q0 + q1 + q2 := by have := hPchk 2 (q0 + q1 + q2) (by omega) hqle2; omega
    have c4 : p1 = 0 ∨ 7 ≤ 1 + q0 + q1 + q2 + q3 := by have := hPchk 1 (q0 + q1 + q2 + q3) (by omega) hqle3; omega
    have c5 : p0 = 0 ∨ 7 ≤ q0 + q1 + q2 + q3 + q4 := by have := hPchk 0 (q0 + q1 + q2 + q3 + q4) (by omega) hqle4; omega
    have c6 : q4 = 0 ∨ 7 ≤ 4 + p0 := hQchk 4 p0 (by omega) hple0
    have c7 : q3 = 0 ∨ 7 ≤ 3 + p0 + p1 := by have := hQchk 3 (p0 + p1) (by omega) hple1; omega
    have c8 : q2 = 0 ∨ 7 ≤ 2 + p0 + p1 + p2 := by have := hQchk 2 (p0 + p1 + p2) (by omega) hple2; omega
    have c9 : q1 = 0 ∨ 7 ≤ 1 + p0 + p1 + p2 + p3 := by have := hQchk 1 (p0 + p1 + p2 + p3) (by omega) hple3; omega
    have c10 : q0 = 0 ∨ 7 ≤ p0 + p1 + p2 + p3 + p4 := by have := hQchk 0 (p0 + p1 + p2 + p3 + p4) (by omega) hple4; omega
    simp only [degOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
  have hforced7 : forcedDeg7 p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 ≤ 9 := by
    have hpt : ∀ i : Fin 22,
        (if i ∈ P ∧ (t i).card = 4 ∧ 4 + q0 = 7 then (1 : ℕ) else 0) +
        (if i ∈ P ∧ (t i).card = 3 ∧ 3 + q0 + q1 = 7 then 1 else 0) +
        (if i ∈ P ∧ (t i).card = 2 ∧ 2 + q0 + q1 + q2 = 7 then 1 else 0) +
        (if i ∈ P ∧ (t i).card = 1 ∧ 1 + q0 + q1 + q2 + q3 = 7 then 1 else 0) +
        (if i ∈ P ∧ (t i).card = 0 ∧ q0 + q1 + q2 + q3 + q4 = 7 then 1 else 0) +
        (if i ∈ Q ∧ (t i).card = 4 ∧ 4 + p0 = 7 then 1 else 0) +
        (if i ∈ Q ∧ (t i).card = 3 ∧ 3 + p0 + p1 = 7 then 1 else 0) +
        (if i ∈ Q ∧ (t i).card = 2 ∧ 2 + p0 + p1 + p2 = 7 then 1 else 0) +
        (if i ∈ Q ∧ (t i).card = 1 ∧ 1 + p0 + p1 + p2 + p3 = 7 then 1 else 0) +
        (if i ∈ Q ∧ (t i).card = 0 ∧ p0 + p1 + p2 + p3 + p4 = 7 then 1 else 0) ≤
        if (N i).card ≤ 7 then 1 else 0 := by
      intro i
      by_cases hiP : i ∈ P
      · have hiQ : i ∉ Q := Finset.disjoint_left.mp hdisj hiP
        have hi4 := hle i
        interval_cases hti : (t i).card
        · by_cases h7 : q0 + q1 + q2 + q3 + q4 = 7
          · have hN := hdegP_d 0 (by omega) i hiP hti; rw [hqle4] at hN
            have hle7 : (N i).card ≤ 7 := by omega
            simp [hiP, hiQ, h7, hle7]
          · simp [hiP, hiQ, h7]
        · by_cases h7 : 1 + q0 + q1 + q2 + q3 = 7
          · have hN := hdegP_d 1 (by omega) i hiP hti; rw [hqle3] at hN
            have hle7 : (N i).card ≤ 7 := by omega
            simp [hiP, hiQ, h7, hle7]
          · simp [hiP, hiQ, h7]
        · by_cases h7 : 2 + q0 + q1 + q2 = 7
          · have hN := hdegP_d 2 (by omega) i hiP hti; rw [hqle2] at hN
            have hle7 : (N i).card ≤ 7 := by omega
            simp [hiP, hiQ, h7, hle7]
          · simp [hiP, hiQ, h7]
        · by_cases h7 : 3 + q0 + q1 = 7
          · have hN := hdegP_d 3 (by omega) i hiP hti; rw [hqle1] at hN
            have hle7 : (N i).card ≤ 7 := by omega
            simp [hiP, hiQ, h7, hle7]
          · simp [hiP, hiQ, h7]
        · by_cases h7 : 4 + q0 = 7
          · have hN := hdegP_d 4 (by omega) i hiP hti; rw [hqle0] at hN
            have hle7 : (N i).card ≤ 7 := by omega
            simp [hiP, hiQ, h7, hle7]
          · simp [hiP, hiQ, h7]
      · by_cases hiQ : i ∈ Q
        · have hi4 := hle i
          interval_cases hti : (t i).card
          · by_cases h7 : p0 + p1 + p2 + p3 + p4 = 7
            · have hN := hdegQ_d 0 (by omega) i hiQ hti; rw [hple4] at hN
              have hle7 : (N i).card ≤ 7 := by omega
              simp [hiP, hiQ, h7, hle7]
            · simp [hiP, hiQ, h7]
          · by_cases h7 : 1 + p0 + p1 + p2 + p3 = 7
            · have hN := hdegQ_d 1 (by omega) i hiQ hti; rw [hple3] at hN
              have hle7 : (N i).card ≤ 7 := by omega
              simp [hiP, hiQ, h7, hle7]
            · simp [hiP, hiQ, h7]
          · by_cases h7 : 2 + p0 + p1 + p2 = 7
            · have hN := hdegQ_d 2 (by omega) i hiQ hti; rw [hple2] at hN
              have hle7 : (N i).card ≤ 7 := by omega
              simp [hiP, hiQ, h7, hle7]
            · simp [hiP, hiQ, h7]
          · by_cases h7 : 3 + p0 + p1 = 7
            · have hN := hdegQ_d 3 (by omega) i hiQ hti; rw [hple1] at hN
              have hle7 : (N i).card ≤ 7 := by omega
              simp [hiP, hiQ, h7, hle7]
            · simp [hiP, hiQ, h7]
          · by_cases h7 : 4 + p0 = 7
            · have hN := hdegQ_d 4 (by omega) i hiQ hti; rw [hple0] at hN
              have hle7 : (N i).card ≤ 7 := by omega
              simp [hiP, hiQ, h7, hle7]
            · simp [hiP, hiQ, h7]
        · simp [hiP, hiQ]
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    simp only [sum_add_distrib] at hsum
    have hterm : ∀ (U : Finset (Fin 22)) (d : ℕ) (cond : Prop) [Decidable cond],
        (∑ i : Fin 22, if i ∈ U ∧ (t i).card = d ∧ cond then (1 : ℕ) else 0) =
        if cond then (U.filter (fun i => (t i).card = d)).card else 0 := by
      intro U d cond _
      by_cases hc : cond
      · simp only [hc, and_true, ite_true]
        calc
          _ = ∑ i ∈ U, if (t i).card = d then (1 : ℕ) else 0 := by
            have : ∀ i : Fin 22, (if i ∈ U ∧ (t i).card = d then (1 : ℕ) else 0) =
                if i ∈ U then (if (t i).card = d then 1 else 0) else 0 := by
              intro i; by_cases hi : i ∈ U <;> simp [hi]
            simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
          _ = (U.filter (fun i => (t i).card = d)).card := by rw [← Finset.card_filter]
      · simp [hc]
    simp only [hterm] at hsum
    have hrhs : (∑ i : Fin 22, if (N i).card ≤ 7 then (1 : ℕ) else 0) =
        (univ.filter (fun i => (N i).card ≤ 7)).card := by rw [← Finset.card_filter]
    rw [hrhs] at hsum
    unfold forcedDeg7
    simp only [beq_iff_eq]
    exact le_trans hsum hdeg7
  by_cases hEPQ : (∑ i ∈ P, (t i).card) + (∑ j ∈ Q, (t j).card) ≤ 33
  · obtain ⟨f, hf⟩ := hbip
    exact coloring_avg P Q t hdisj htX htsym f hf hEPQ
  · have hok := okCase_of_valid P.card p0 p1 p2 p3 p4 q0 q1 q2 q3 q4
      (by omega) hpSum (by omega) hp0_pos hq0_pos hdegOk
    have hbig_cnt : p3 + p4 + q3 + q4 ≥ 1 := by
      obtain ⟨i0, hi0PQ, hi03⟩ := hbig
      have hi04 := hle i0
      rcases mem_union.mp hi0PQ with hi0P | hi0Q
      · interval_cases hti : (t i0).card
        · have : 0 < p3 := card_pos.mpr ⟨i0, mem_filter.mpr ⟨hi0P, hti⟩⟩; omega
        · have : 0 < p4 := card_pos.mpr ⟨i0, mem_filter.mpr ⟨hi0P, hti⟩⟩; omega
      · interval_cases hti : (t i0).card
        · have : 0 < q3 := card_pos.mpr ⟨i0, mem_filter.mpr ⟨hi0Q, hti⟩⟩; omega
        · have : 0 < q4 := card_pos.mpr ⟨i0, mem_filter.mpr ⟨hi0Q, hti⟩⟩; omega
    unfold okCase at hok
    dsimp only at hok
    have hnotEPQ : ¬ (p1 + 2 * p2 + 3 * p3 + 4 * p4 + (q1 + 2 * q2 + 3 * q3 + 4 * q4) ≤ 33) := by omega
    have hbig_b : (!(decide (p3 + p4 + q3 + q4 ≥ 1))) = false := by simp [hbig_cnt]
    have hdeg_b : (!degOk p0 p1 p2 p3 p4 q0 q1 q2 q3 q4) = false := by simp [hdegOk]
    have hnotForced : ¬ (forcedDeg7 p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 > 9) := by omega
    simp only [hnotEPQ, hbig_b, hdeg_b, hnotForced, ite_false, Bool.false_eq_true] at hok
    simp only [Bool.or_eq_true] at hok
    have hXind_of_4 : p4 + q4 ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, y ∉ t x := by
      intro hne x hx y hy
      have hex4 : ∃ i : Fin 22, (t i).card = 4 := by
        by_cases hp4pos : 0 < p4
        · obtain ⟨i, hi⟩ := card_pos.mp hp4pos
          exact ⟨i, (mem_filter.mp hi).2⟩
        · have hq4pos : 0 < q4 := by omega
          obtain ⟨j, hj⟩ := card_pos.mp hq4pos
          exact ⟨j, (mem_filter.mp hj).2⟩
      obtain ⟨i, hi4⟩ := hex4
      have htiX : t i = X := eq_of_subset_of_card_le (htX i) (by rw [hi4, hX])
      exact indep_t htri i (htiX.symm ▸ hx) (htiX.symm ▸ hy)
    clear hdegOk hforced7 hnotEPQ hbig_b hdeg_b hnotForced hbig_cnt hdegP_d hdegQ_d hqle0 hqle1 hqle2 hqle3 hqle4 hple0 hple1 hple2 hple3 hple4
    rcases hok with (hthresh | hmax4) | hp3case
    · simp only [List.any_eq_true, decide_eq_true_eq] at hthresh
      obtain ⟨kP, _, kQ, _, htb⟩ := hthresh
      by_cases h4zero : p4 + q4 = 0
      · obtain ⟨i0, _, hi03⟩ := hbig
        have hX0le : ((P ∪ Q)ᶜ \ t i0).card ≤ 1 := by
          rw [card_sdiff_of_subset (htX i0), hX]; omega
        have hx0eq : (p4 + q4 == 0) = true := by simp [h4zero]
        rw [hx0eq] at htb
        exact coloring_threshold P Q t hdisj htX htirrefl hX htsym (t i0)
          (fun x hx y hy => indep_t htri i0 hx hy) hX0le true (by simp) kP kQ htb
      · have hx0eq : (p4 + q4 == 0) = false := beq_false_of_ne h4zero
        rw [hx0eq] at htb
        exact coloring_threshold P Q t hdisj htX htirrefl hX htsym X
          (hXind_of_4 h4zero) (by simp [X]) false (fun _ => by simp [X]) kP kQ htb
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true,
        decide_eq_true_eq] at hmax4
      obtain ⟨h4ne, hcases⟩ := hmax4
      have hXind : ∀ x ∈ X, ∀ y ∈ X, y ∉ t x := hXind_of_4 h4ne
      have hSind_any : ∀ S : Finset (Fin 22), S ⊆ X → ∀ x ∈ S, ∀ y ∈ S, y ∉ t x :=
        fun S hSX x hx y hy => hXind x (hSX hx) y (hSX hy)
      have hCind_any : ∀ S : Finset (Fin 22), ∀ x ∈ X \ S, ∀ y ∈ X \ S, y ∉ t x :=
        fun S x hx y hy => hXind x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
      rcases hcases with ((((hEP16 | hEQ16) | ⟨hq1pos, hq1b⟩) | ⟨hq2pos, hq2b⟩) | ⟨hp1pos, hp1b⟩) | ⟨hp2pos, hp2b⟩
      · refine coloring_PQ_subset P Q t hdisj htX htsym X (hSind_any X Subset.rfl) (hCind_any X) ?_
        have h1 : (∑ i ∈ P, (t i ∩ X).card) = ∑ i ∈ P, (t i).card :=
          sum_congr rfl fun i _ => by rw [inter_eq_left.mpr (htX i)]
        have h2 : (∑ j ∈ Q, (t j ∩ ((P ∪ Q)ᶜ \ X)).card) = 0 := by simp [X]
        rw [h1, h2]; omega
      · refine coloring_PQ_subset P Q t hdisj htX htsym ∅ (hSind_any ∅ (empty_subset _)) (hCind_any ∅) ?_
        have h1 : (∑ i ∈ P, (t i ∩ ∅).card) = 0 := by simp
        have h2 : (∑ j ∈ Q, (t j ∩ ((P ∪ Q)ᶜ \ ∅)).card) = ∑ j ∈ Q, (t j).card :=
          sum_congr rfl fun j _ => by rw [sdiff_empty, inter_eq_left.mpr (htX j)]
        rw [h1, h2]; omega
      · obtain ⟨q, hq⟩ := card_pos.mp hq1pos
        have hqQ : q ∈ Q := (mem_filter.mp hq).1
        have hq1 : (t q).card = 1 := (mem_filter.mp hq).2
        refine coloring_PQ_subset P Q t hdisj htX htsym (t q) (hSind_any (t q) (htX q)) (hCind_any (t q)) ?_
        have hN_q := deg_sub_Q hdisj htX hqQ
        have hPdisj_card : 6 ≤ (P.filter (fun i => Disjoint (t q) (t i))).card := by
          have h1 := card_le_card hN_q
          have h2 := card_union_le (t q) (P.filter (fun i => Disjoint (t q) (t i)))
          have h3 := hdeg q
          omega
        have hP_inter : ∑ i ∈ P, (t i ∩ t q).card ≤ P.card - 6 := by
          have hsplit := (sum_filter_add_sum_filter_not P (fun i => Disjoint (t q) (t i)) (fun i => (t i ∩ t q).card)).symm
          have hzero : ∑ i ∈ P.filter (fun i => Disjoint (t q) (t i)), (t i ∩ t q).card = 0 :=
            sum_eq_zero fun i hi => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm, card_empty]
          have hle1 : ∑ i ∈ P.filter (fun i => ¬ Disjoint (t q) (t i)), (t i ∩ t q).card ≤
              (P.filter (fun i => ¬ Disjoint (t q) (t i))).card := by
            calc _ ≤ ∑ _i ∈ P.filter (fun i => ¬ Disjoint (t q) (t i)), 1 :=
                  sum_le_sum fun i _ => by rw [← hq1]; exact card_le_card inter_subset_right
              _ = _ := by simp
          have hc := card_filter_add_card_filter_not (s := P) (p := fun i => Disjoint (t q) (t i))
          omega
        have hQ_inter : q4 + 1 ≤ ∑ j ∈ Q, (t j ∩ t q).card := by
          have hsub : insert q (Q.filter (fun j => (t j).card = 4)) ⊆ Q :=
            insert_subset hqQ (filter_subset _ _)
          have hqnot : q ∉ Q.filter (fun j => (t j).card = 4) := by simp [hq1]
          have hge := sum_le_sum_of_subset (f := fun j => (t j ∩ t q).card) hsub
          rw [sum_insert hqnot, inter_self, hq1] at hge
          have h4sum : ∑ j ∈ Q.filter (fun j => (t j).card = 4), (t j ∩ t q).card = q4 := by
            have : ∀ j ∈ Q.filter (fun j => (t j).card = 4), (t j ∩ t q).card = 1 := by
              intro j hj
              have htjX : t j = X := eq_of_subset_of_card_le (htX j) (by rw [(mem_filter.mp hj).2, hX])
              rw [htjX, inter_eq_right.mpr (htX q), hq1]
            rw [sum_congr rfl this, sum_const, nat_smul, mul_one]
          omega
        have hcompl := sum_inter_compl (U := Q) (X := X) (S := t q) htX
        dsimp only [X] at hcompl
        omega
      · obtain ⟨q, hq⟩ := card_pos.mp hq2pos
        have hqQ : q ∈ Q := (mem_filter.mp hq).1
        have hq2 : (t q).card = 2 := (mem_filter.mp hq).2
        refine coloring_PQ_subset P Q t hdisj htX htsym (t q) (hSind_any (t q) (htX q)) (hCind_any (t q)) ?_
        have hN_q := deg_sub_Q hdisj htX hqQ
        have hPdisj_card : 5 ≤ (P.filter (fun i => Disjoint (t q) (t i))).card := by
          have h1 := card_le_card hN_q
          have h2 := card_union_le (t q) (P.filter (fun i => Disjoint (t q) (t i)))
          have h3 := hdeg q
          omega
        have hP_inter : ∑ i ∈ P, (t i ∩ t q).card ≤ 2 * (P.card - 5) := by
          have hsplit := (sum_filter_add_sum_filter_not P (fun i => Disjoint (t q) (t i)) (fun i => (t i ∩ t q).card)).symm
          have hzero : ∑ i ∈ P.filter (fun i => Disjoint (t q) (t i)), (t i ∩ t q).card = 0 :=
            sum_eq_zero fun i hi => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm, card_empty]
          have hle2 : ∑ i ∈ P.filter (fun i => ¬ Disjoint (t q) (t i)), (t i ∩ t q).card ≤
              2 * (P.filter (fun i => ¬ Disjoint (t q) (t i))).card := by
            calc _ ≤ ∑ _i ∈ P.filter (fun i => ¬ Disjoint (t q) (t i)), 2 :=
                  sum_le_sum fun i _ => by rw [← hq2]; exact card_le_card inter_subset_right
              _ = _ := by simp [mul_comm]
          have hc := card_filter_add_card_filter_not (s := P) (p := fun i => Disjoint (t q) (t i))
          omega
        have hQ_inter : 2 * (q4 + 1) + q3 ≤ ∑ j ∈ Q, (t j ∩ t q).card := by
          let Q4 := Q.filter (fun j => (t j).card = 4)
          let Q3 := Q.filter (fun j => (t j).card = 3)
          have hsub : insert q (Q4 ∪ Q3) ⊆ Q :=
            insert_subset hqQ (union_subset (filter_subset _ _) (filter_subset _ _))
          have hqnot : q ∉ Q4 ∪ Q3 := by simp [Q4, Q3, hq2]
          have hdj34 : Disjoint Q4 Q3 := by
            rw [Finset.disjoint_left]; intro j hj4 hj3
            have h1 := (mem_filter.mp hj4).2; have h2 := (mem_filter.mp hj3).2; omega
          have hge := sum_le_sum_of_subset (f := fun j => (t j ∩ t q).card) hsub
          rw [sum_insert hqnot, sum_union hdj34, inter_self, hq2] at hge
          have h4sum : ∑ j ∈ Q4, (t j ∩ t q).card = 2 * q4 := by
            have : ∀ j ∈ Q4, (t j ∩ t q).card = 2 := by
              intro j hj
              have htjX : t j = X := eq_of_subset_of_card_le (htX j) (by rw [(mem_filter.mp hj).2, hX])
              rw [htjX, inter_eq_right.mpr (htX q), hq2]
            rw [sum_congr rfl this, sum_const, nat_smul, mul_comm]
          have h3sum : q3 ≤ ∑ j ∈ Q3, (t j ∩ t q).card := by
            calc q3 = ∑ _j ∈ Q3, 1 := by simp [Q3, q3]
              _ ≤ ∑ j ∈ Q3, (t j ∩ t q).card := sum_le_sum fun j hj => by
                have htj3 := (mem_filter.mp hj).2
                have hu : (t j ∪ t q).card ≤ 4 := by rw [← hX]; exact card_le_card (union_subset (htX j) (htX q))
                have hiu := card_union_add_card_inter (t j) (t q)
                omega
          omega
        have hcompl := sum_inter_compl (U := Q) (X := X) (S := t q) htX
        dsimp only [X] at hcompl
        omega
      · obtain ⟨p, hp⟩ := card_pos.mp hp1pos
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hp1 : (t p).card = 1 := (mem_filter.mp hp).2
        refine coloring_PQ_subset P Q t hdisj htX htsym (X \ t p) (hSind_any _ sdiff_subset) (hCind_any _) ?_
        have hN_p := deg_sub_P hdisj htX hpP
        have hQdisj_card : 6 ≤ (Q.filter (fun j => Disjoint (t p) (t j))).card := by
          have h1 := card_le_card hN_p
          have h2 := card_union_le (t p) (Q.filter (fun j => Disjoint (t p) (t j)))
          have h3 := hdeg p
          omega
        have hXss : (P ∪ Q)ᶜ \ (X \ t p) = t p := by
          dsimp only [X]; exact Finset.sdiff_sdiff_eq_self (htX p)
        rw [hXss]
        have hQ_inter : ∑ j ∈ Q, (t j ∩ t p).card ≤ Q.card - 6 := by
          have hsplit := (sum_filter_add_sum_filter_not Q (fun j => Disjoint (t p) (t j)) (fun j => (t j ∩ t p).card)).symm
          have hzero : ∑ j ∈ Q.filter (fun j => Disjoint (t p) (t j)), (t j ∩ t p).card = 0 :=
            sum_eq_zero fun j hj => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hj).2.symm, card_empty]
          have hle1 : ∑ j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), (t j ∩ t p).card ≤
              (Q.filter (fun j => ¬ Disjoint (t p) (t j))).card := by
            calc _ ≤ ∑ _j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), 1 :=
                  sum_le_sum fun j _ => by rw [← hp1]; exact card_le_card inter_subset_right
              _ = _ := by simp
          have hc := card_filter_add_card_filter_not (s := Q) (p := fun j => Disjoint (t p) (t j))
          omega
        have hP_inter : p4 + 1 ≤ ∑ i ∈ P, (t i ∩ t p).card := by
          have hsub : insert p (P.filter (fun i => (t i).card = 4)) ⊆ P :=
            insert_subset hpP (filter_subset _ _)
          have hpnot : p ∉ P.filter (fun i => (t i).card = 4) := by simp [hp1]
          have hge := sum_le_sum_of_subset (f := fun i => (t i ∩ t p).card) hsub
          rw [sum_insert hpnot, inter_self, hp1] at hge
          have h4sum : ∑ i ∈ P.filter (fun i => (t i).card = 4), (t i ∩ t p).card = p4 := by
            have : ∀ i ∈ P.filter (fun i => (t i).card = 4), (t i ∩ t p).card = 1 := by
              intro i hi
              have htiX : t i = X := eq_of_subset_of_card_le (htX i) (by rw [(mem_filter.mp hi).2, hX])
              rw [htiX, inter_eq_right.mpr (htX p), hp1]
            rw [sum_congr rfl this, sum_const, nat_smul, mul_one]
          omega
        have hcompl := sum_inter_compl (U := P) (X := X) (S := t p) htX
        omega
      · obtain ⟨p, hp⟩ := card_pos.mp hp2pos
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hp2 : (t p).card = 2 := (mem_filter.mp hp).2
        refine coloring_PQ_subset P Q t hdisj htX htsym (X \ t p) (hSind_any _ sdiff_subset) (hCind_any _) ?_
        have hN_p := deg_sub_P hdisj htX hpP
        have hQdisj_card : 5 ≤ (Q.filter (fun j => Disjoint (t p) (t j))).card := by
          have h1 := card_le_card hN_p
          have h2 := card_union_le (t p) (Q.filter (fun j => Disjoint (t p) (t j)))
          have h3 := hdeg p
          omega
        have hXss : (P ∪ Q)ᶜ \ (X \ t p) = t p := by
          dsimp only [X]; exact Finset.sdiff_sdiff_eq_self (htX p)
        rw [hXss]
        have hQ_inter : ∑ j ∈ Q, (t j ∩ t p).card ≤ 2 * (Q.card - 5) := by
          have hsplit := (sum_filter_add_sum_filter_not Q (fun j => Disjoint (t p) (t j)) (fun j => (t j ∩ t p).card)).symm
          have hzero : ∑ j ∈ Q.filter (fun j => Disjoint (t p) (t j)), (t j ∩ t p).card = 0 :=
            sum_eq_zero fun j hj => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hj).2.symm, card_empty]
          have hle2 : ∑ j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), (t j ∩ t p).card ≤
              2 * (Q.filter (fun j => ¬ Disjoint (t p) (t j))).card := by
            calc _ ≤ ∑ _j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), 2 :=
                  sum_le_sum fun j _ => by rw [← hp2]; exact card_le_card inter_subset_right
              _ = _ := by simp [mul_comm]
          have hc := card_filter_add_card_filter_not (s := Q) (p := fun j => Disjoint (t p) (t j))
          omega
        have hP_inter : 2 * (p4 + 1) + p3 ≤ ∑ i ∈ P, (t i ∩ t p).card := by
          let P4 := P.filter (fun i => (t i).card = 4)
          let P3 := P.filter (fun i => (t i).card = 3)
          have hsub : insert p (P4 ∪ P3) ⊆ P :=
            insert_subset hpP (union_subset (filter_subset _ _) (filter_subset _ _))
          have hpnot : p ∉ P4 ∪ P3 := by simp [P4, P3, hp2]
          have hdj34 : Disjoint P4 P3 := by
            rw [Finset.disjoint_left]; intro i hi4 hi3
            have h1 := (mem_filter.mp hi4).2; have h2 := (mem_filter.mp hi3).2; omega
          have hge := sum_le_sum_of_subset (f := fun i => (t i ∩ t p).card) hsub
          rw [sum_insert hpnot, sum_union hdj34, inter_self, hp2] at hge
          have h4sum : ∑ i ∈ P4, (t i ∩ t p).card = 2 * p4 := by
            have : ∀ i ∈ P4, (t i ∩ t p).card = 2 := by
              intro i hi
              have htiX : t i = X := eq_of_subset_of_card_le (htX i) (by rw [(mem_filter.mp hi).2, hX])
              rw [htiX, inter_eq_right.mpr (htX p), hp2]
            rw [sum_congr rfl this, sum_const, nat_smul, mul_comm]
          have h3sum : p3 ≤ ∑ i ∈ P3, (t i ∩ t p).card := by
            calc p3 = ∑ _i ∈ P3, 1 := by simp [P3, p3]
              _ ≤ ∑ i ∈ P3, (t i ∩ t p).card := sum_le_sum fun i hi => by
                have hti3 := (mem_filter.mp hi).2
                have hu : (t i ∪ t p).card ≤ 4 := by rw [← hX]; exact card_le_card (union_subset (htX i) (htX p))
                have hiu := card_union_add_card_inter (t i) (t p)
                omega
          linarith
        have hcompl := sum_inter_compl (U := P) (X := X) (S := t p) htX
        omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp3case
      rcases hp3case with ⟨⟨hp3pos, hq0le3⟩, hb⟩ | ⟨⟨hq3pos, hp0le3⟩, hb⟩
      · obtain ⟨p, hp⟩ := card_pos.mp hp3pos
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hp3 : (t p).card = 3 := (mem_filter.mp hp).2
        let S := X \ t p
        have hS1 : S.card = 1 := by rw [card_sdiff_of_subset (htX p), hX, hp3]
        have hSind : ∀ x ∈ S, ∀ y ∈ S, y ∉ t x := by
          intro x hx y hy hxy
          have := card_le_one.mp (by omega : S.card ≤ 1) x hx y hy
          subst this; exact htirrefl x hxy
        have hXss : (P ∪ Q)ᶜ \ S = t p := by dsimp only [S, X]; exact Finset.sdiff_sdiff_eq_self (htX p)
        have hCind : ∀ x ∈ (P ∪ Q)ᶜ \ S, ∀ y ∈ (P ∪ Q)ᶜ \ S, y ∉ t x := by
          rw [hXss]; exact fun x hx y hy => indep_t htri p hx hy
        refine coloring_PQ_subset P Q t hdisj htX htsym S hSind hCind ?_
        rw [hXss]
        have hN_p := deg_sub_P hdisj htX hpP
        have hQdisj_card : 4 ≤ (Q.filter (fun j => Disjoint (t p) (t j))).card := by
          have h1 := card_le_card hN_p
          have h2 := card_union_le (t p) (Q.filter (fun j => Disjoint (t p) (t j)))
          have h3 := hdeg p
          omega
        let Qnonempty := (Q.filter (fun j => Disjoint (t p) (t j))).filter (fun j => (t j).card ≠ 0)
        have hQne_card : 4 - q0 ≤ Qnonempty.card := by
          have hsplit := card_filter_add_card_filter_not (s := Q.filter (fun j => Disjoint (t p) (t j)))
            (p := fun j => (t j).card = 0)
          have hsub0 : (Q.filter (fun j => Disjoint (t p) (t j))).filter (fun j => (t j).card = 0) ⊆
              Q.filter (fun j => (t j).card = 0) := by
            intro j hj; simp only [mem_filter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
          have hc0 := card_le_card hsub0
          have heq : (Q.filter (fun j => Disjoint (t p) (t j))).filter (fun j => ¬ (t j).card = 0) = Qnonempty := rfl
          rw [heq] at hsplit; omega
        have htj_eq_S : ∀ j ∈ Qnonempty, t j = S := by
          intro j hj
          simp only [Qnonempty, mem_filter] at hj
          have hsubS : t j ⊆ S := by
            intro x hx
            exact mem_sdiff.mpr ⟨htX j hx, fun hxp => Finset.disjoint_left.mp hj.1.2 hxp hx⟩
          exact eq_of_subset_of_card_le hsubS (by rw [hS1]; have := hj.2; omega)
        obtain ⟨q1, hq1mem⟩ := card_pos.mp (by omega : 0 < Qnonempty.card)
        have hq1Q : q1 ∈ Q := (mem_filter.mp (mem_filter.mp hq1mem).1).1
        have hq1eq : t q1 = S := htj_eq_S q1 hq1mem
        have hN_q1 := deg_sub_Q hdisj htX hq1Q
        have hPdisj_card : 6 ≤ (P.filter (fun i => Disjoint S (t i))).card := by
          have h1 := card_le_card hN_q1
          have h2 := card_union_le (t q1) (P.filter (fun i => Disjoint (t q1) (t i)))
          have h3 := hdeg q1
          rw [hq1eq] at h1 h2 h3; rw [hS1] at h2
          omega
        have hP_inter : ∑ i ∈ P, (t i ∩ S).card ≤ P.card - 6 := by
          have hsplit := (sum_filter_add_sum_filter_not P (fun i => Disjoint S (t i)) (fun i => (t i ∩ S).card)).symm
          have hzero : ∑ i ∈ P.filter (fun i => Disjoint S (t i)), (t i ∩ S).card = 0 :=
            sum_eq_zero fun i hi => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm, card_empty]
          have hle1 : ∑ i ∈ P.filter (fun i => ¬ Disjoint S (t i)), (t i ∩ S).card ≤
              (P.filter (fun i => ¬ Disjoint S (t i))).card := by
            calc _ ≤ ∑ _i ∈ P.filter (fun i => ¬ Disjoint S (t i)), 1 :=
                  sum_le_sum fun i _ => by rw [← hS1]; exact card_le_card inter_subset_right
              _ = _ := by simp
          have hc := card_filter_add_card_filter_not (s := P) (p := fun i => Disjoint S (t i))
          omega
        rcases hb with hb1 | hb2
        · have hQ_inter : ∑ j ∈ Q, (t j ∩ t p).card ≤ 3 * (Q.card - 4) := by
            have hsplit := (sum_filter_add_sum_filter_not Q (fun j => Disjoint (t p) (t j)) (fun j => (t j ∩ t p).card)).symm
            have hzero : ∑ j ∈ Q.filter (fun j => Disjoint (t p) (t j)), (t j ∩ t p).card = 0 :=
              sum_eq_zero fun j hj => by
                rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hj).2.symm, card_empty]
            have hle3 : ∑ j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), (t j ∩ t p).card ≤
                3 * (Q.filter (fun j => ¬ Disjoint (t p) (t j))).card := by
              calc _ ≤ ∑ _j ∈ Q.filter (fun j => ¬ Disjoint (t p) (t j)), 3 :=
                    sum_le_sum fun j _ => by rw [← hp3]; exact card_le_card inter_subset_right
                _ = _ := by simp [mul_comm]
            have hc := card_filter_add_card_filter_not (s := Q) (p := fun j => Disjoint (t p) (t j))
            omega
          omega
        · have hQ_S : 4 - q0 ≤ ∑ j ∈ Q, (t j ∩ S).card := by
            have hsub : Qnonempty ⊆ Q := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
            have hge := sum_le_sum_of_subset (f := fun j => (t j ∩ S).card) hsub
            have hones : ∑ j ∈ Qnonempty, (t j ∩ S).card = Qnonempty.card := by
              calc _ = ∑ _j ∈ Qnonempty, 1 := sum_congr rfl fun j hj => by rw [htj_eq_S j hj, inter_self, hS1]
                _ = _ := by simp
            omega
          have hcompl := sum_inter_compl (U := Q) (X := X) (S := S) htX
          dsimp only [X] at hcompl
          rw [hXss] at hcompl
          omega
      · obtain ⟨q, hq⟩ := card_pos.mp hq3pos
        have hqQ : q ∈ Q := (mem_filter.mp hq).1
        have hq3 : (t q).card = 3 := (mem_filter.mp hq).2
        let S := t q
        let C := X \ t q
        have hC1 : C.card = 1 := by rw [card_sdiff_of_subset (htX q), hX, hq3]
        have hSind : ∀ x ∈ S, ∀ y ∈ S, y ∉ t x := fun x hx y hy => indep_t htri q hx hy
        have hCind : ∀ x ∈ (P ∪ Q)ᶜ \ S, ∀ y ∈ (P ∪ Q)ᶜ \ S, y ∉ t x := by
          intro x hx y hy hxy
          have := card_le_one.mp (by omega : C.card ≤ 1) x hx y hy
          subst this; exact htirrefl x hxy
        refine coloring_PQ_subset P Q t hdisj htX htsym S hSind hCind ?_
        have hN_q := deg_sub_Q hdisj htX hqQ
        have hPdisj_card : 4 ≤ (P.filter (fun i => Disjoint (t q) (t i))).card := by
          have h1 := card_le_card hN_q
          have h2 := card_union_le (t q) (P.filter (fun i => Disjoint (t q) (t i)))
          have h3 := hdeg q
          omega
        let Pnonempty := (P.filter (fun i => Disjoint (t q) (t i))).filter (fun i => (t i).card ≠ 0)
        have hPne_card : 4 - p0 ≤ Pnonempty.card := by
          have hsplit := card_filter_add_card_filter_not (s := P.filter (fun i => Disjoint (t q) (t i)))
            (p := fun i => (t i).card = 0)
          have hsub0 : (P.filter (fun i => Disjoint (t q) (t i))).filter (fun i => (t i).card = 0) ⊆
              P.filter (fun i => (t i).card = 0) := by
            intro i hi; simp only [mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
          have hc0 := card_le_card hsub0
          have heq : (P.filter (fun i => Disjoint (t q) (t i))).filter (fun i => ¬ (t i).card = 0) = Pnonempty := rfl
          rw [heq] at hsplit; omega
        have hti_eq_C : ∀ i ∈ Pnonempty, t i = C := by
          intro i hi
          simp only [Pnonempty, mem_filter] at hi
          have hsubC : t i ⊆ C := by
            intro x hx
            exact mem_sdiff.mpr ⟨htX i hx, fun hxq => Finset.disjoint_left.mp hi.1.2 hxq hx⟩
          exact eq_of_subset_of_card_le hsubC (by rw [hC1]; have := hi.2; omega)
        obtain ⟨p1v, hp1mem⟩ := card_pos.mp (by omega : 0 < Pnonempty.card)
        have hp1P : p1v ∈ P := (mem_filter.mp (mem_filter.mp hp1mem).1).1
        have hp1eq : t p1v = C := hti_eq_C p1v hp1mem
        have hN_p1 := deg_sub_P hdisj htX hp1P
        have hQdisj_card : 6 ≤ (Q.filter (fun j => Disjoint C (t j))).card := by
          have h1 := card_le_card hN_p1
          have h2 := card_union_le (t p1v) (Q.filter (fun j => Disjoint (t p1v) (t j)))
          have h3 := hdeg p1v
          rw [hp1eq] at h1 h2 h3; rw [hC1] at h2
          omega
        have hQ_inter : ∑ j ∈ Q, (t j ∩ ((P ∪ Q)ᶜ \ S)).card ≤ Q.card - 6 := by
          change ∑ j ∈ Q, (t j ∩ C).card ≤ Q.card - 6
          have hsplit := (sum_filter_add_sum_filter_not Q (fun j => Disjoint C (t j)) (fun j => (t j ∩ C).card)).symm
          have hzero : ∑ j ∈ Q.filter (fun j => Disjoint C (t j)), (t j ∩ C).card = 0 :=
            sum_eq_zero fun j hj => by
              rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hj).2.symm, card_empty]
          have hle1 : ∑ j ∈ Q.filter (fun j => ¬ Disjoint C (t j)), (t j ∩ C).card ≤
              (Q.filter (fun j => ¬ Disjoint C (t j))).card := by
            calc _ ≤ ∑ _j ∈ Q.filter (fun j => ¬ Disjoint C (t j)), 1 :=
                  sum_le_sum fun j _ => by rw [← hC1]; exact card_le_card inter_subset_right
              _ = _ := by simp
          have hc := card_filter_add_card_filter_not (s := Q) (p := fun j => Disjoint C (t j))
          omega
        rcases hb with hb1 | hb2
        · have hP_inter : ∑ i ∈ P, (t i ∩ S).card ≤ 3 * (P.card - 4) := by
            have hsplit := (sum_filter_add_sum_filter_not P (fun i => Disjoint S (t i)) (fun i => (t i ∩ S).card)).symm
            have hzero : ∑ i ∈ P.filter (fun i => Disjoint S (t i)), (t i ∩ S).card = 0 :=
              sum_eq_zero fun i hi => by
                rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm, card_empty]
            have hle3 : ∑ i ∈ P.filter (fun i => ¬ Disjoint S (t i)), (t i ∩ S).card ≤
                3 * (P.filter (fun i => ¬ Disjoint S (t i))).card := by
              calc _ ≤ ∑ _i ∈ P.filter (fun i => ¬ Disjoint S (t i)), 3 :=
                    sum_le_sum fun i _ => by rw [← hq3]; exact card_le_card inter_subset_right
                _ = _ := by simp [mul_comm]
            have hc := card_filter_add_card_filter_not (s := P) (p := fun i => Disjoint S (t i))
            omega
          omega
        · have hP_C : 4 - p0 ≤ ∑ i ∈ P, (t i ∩ C).card := by
            have hsub : Pnonempty ⊆ P := fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
            have hge := sum_le_sum_of_subset (f := fun i => (t i ∩ C).card) hsub
            have hones : ∑ i ∈ Pnonempty, (t i ∩ C).card = Pnonempty.card := by
              calc _ = ∑ _i ∈ Pnonempty, 1 := sum_congr rfl fun i hi => by rw [hti_eq_C i hi, inter_self, hC1]
                _ = _ := by simp
            omega
          have hcompl := sum_inter_compl (U := P) (X := X) (S := S) htX
          dsimp only [C, S, X] at hP_C hcompl hQ_inter ⊢
          omega

end OMA.ProofH1

open Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro P Q t X A N hdisj hP hQ hX htX htirrefl hp0 hq0 htsym htri _ hdeg hdeg7 _ hbip hbig
  by_cases hQP : Q.card ≤ P.card
  · exact OMA.ProofH1.H1_ge P Q t hdisj hP hQ hQP hX htX htirrefl hp0 hq0 htsym htri hdeg hdeg7 hbip hbig
  · have hPQ : P.card ≤ Q.card := by omega
    have hcomm : Q ∪ P = P ∪ Q := union_comm Q P
    have hAeq : ∀ i j : Fin 22,
        (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ Q ∧ j ∈ P ∨ i ∈ P ∧ j ∈ Q) ∧ Disjoint (t i) (t j))) ↔ A i j := by
      intro i j; dsimp only [A]; tauto
    have hNeq : ∀ i : Fin 22,
        univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨ ((i ∈ Q ∧ j ∈ P ∨ i ∈ P ∧ j ∈ Q) ∧ Disjoint (t i) (t j))) = N i := by
      intro i; ext j; simp only [mem_filter, mem_univ, true_and, N, hAeq]
    have hres := OMA.ProofH1.H1_ge Q P t hdisj.symm hQ hP hPQ
      (by rw [hcomm]; exact hX)
      (by rw [hcomm]; exact htX) htirrefl hq0 hp0
      (by rw [hcomm]; exact htsym)
      (fun i j hij => by rw [hNeq i, hNeq j]; exact htri i j ((hAeq i j).mp hij))
      (fun i => by rw [hNeq i]; exact hdeg i)
      (by simpa only [hNeq] using hdeg7)
      (by rw [hcomm]; exact hbip)
      (by rw [hcomm]; exact hbig)
    obtain ⟨c, hc⟩ := hres
    refine ⟨c, ?_⟩
    simpa only [hAeq] using hc
