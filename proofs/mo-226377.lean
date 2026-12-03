import OMAStatements.S_mo_226377
import Mathlib

namespace OMA.Aux226377

open OMA.S_mo_226377

variable {n : ℕ}

lemma mass_nonneg (rank : Order n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (out : Order n) :
    ∀ A : Tree n, 0 ≤ A.mass rank p out := by
  intro A
  induction A with
  | leaf result =>
    simp only [OMA.S_mo_226377.Tree.mass]
    split_ifs <;> norm_num
  | ask i j d yes no ih1 ih2 =>
    simp only [OMA.S_mo_226377.Tree.mass]
    have h1 : 0 ≤ 1 - p := by linarith
    split_ifs
    · exact add_nonneg (mul_nonneg h1 ih1) (mul_nonneg hp0 ih2)
    · exact add_nonneg (mul_nonneg hp0 ih1) (mul_nonneg h1 ih2)

lemma mass_trav (rank : Order n) (p : ℝ) (reward : Order n → ℝ) :
    ∀ A : Tree n, ∑ out, A.mass rank p out * reward out = A.traverse rank p reward := by
  intro A
  induction A with
  | leaf result =>
    simp only [OMA.S_mo_226377.Tree.mass, OMA.S_mo_226377.Tree.traverse]
    simp
  | ask i j d yes no ih1 ih2 =>
    simp only [OMA.S_mo_226377.Tree.mass, OMA.S_mo_226377.Tree.traverse]
    split_ifs
    · rw [← ih1, ← ih2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun out _ => by ring)
    · rw [← ih1, ← ih2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun out _ => by ring)

lemma trav_const (rank : Order n) (p : ℝ) :
    ∀ A : Tree n, A.traverse rank p (fun _ => 1) = 1 := by
  intro A
  induction A with
  | leaf result => rfl
  | ask i j d yes no ih1 ih2 =>
    simp only [OMA.S_mo_226377.Tree.traverse, ih1, ih2]
    split_ifs <;> ring

lemma mass_sum (rank : Order n) (p : ℝ) (A : Tree n) : ∑ out, A.mass rank p out = 1 := by
  have h := mass_trav rank p (fun _ => 1) A
  simp only [mul_one] at h
  rw [h, trav_const]

lemma trav_true {rank : Order n} {i j : Fin n} (d : i ≠ j) (y no : Tree n) (p : ℝ)
    (r : Order n → ℝ) (h : rank i < rank j) :
    (OMA.S_mo_226377.Tree.ask i j d y no).traverse rank p r =
      (1 - p) * y.traverse rank p r + p * no.traverse rank p r := by
  simp only [OMA.S_mo_226377.Tree.traverse]
  rw [if_pos h]

lemma trav_false {rank : Order n} {i j : Fin n} (d : i ≠ j) (y no : Tree n) (p : ℝ)
    (r : Order n → ℝ) (h : ¬ rank i < rank j) :
    (OMA.S_mo_226377.Tree.ask i j d y no).traverse rank p r =
      p * y.traverse rank p r + (1 - p) * no.traverse rank p r := by
  simp only [OMA.S_mo_226377.Tree.traverse]
  rw [if_neg h]

lemma trav_leaf (rank : Order n) (p : ℝ) (r : Order n → ℝ) (out : Order n) :
    (OMA.S_mo_226377.Tree.leaf out : OMA.S_mo_226377.Tree n).traverse rank p r = r out := rfl

def sw : Order 2 := Equiv.swap 0 1

def A : Tree 2 := .ask 0 1 (by decide) (.leaf 1) (.leaf sw)

def B : Tree 2 :=
  .ask 0 1 (by decide)
    (.ask 0 1 (by decide) (.leaf 1) (.ask 0 1 (by decide) (.leaf 1) (.leaf sw)))
    (.ask 0 1 (by decide) (.ask 0 1 (by decide) (.leaf 1) (.leaf sw)) (.leaf sw))

lemma A_correct : Correct A := by
  unfold Correct
  decide

lemma B_correct : Correct B := by
  unfold Correct
  decide

lemma univ2 : (Finset.univ : Finset (Order 2)) = {1, sw} := by decide

lemma ne2 : (1 : Order 2) ≠ sw := by decide

lemma card2 : Fintype.card (Order 2) = 2 := by decide

lemma lt1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide

lemma lt2 : ¬ (sw 0 < sw 1) := by decide

lemma o11 : overlap 1 (1 : Order 2) 1 = 1 := by decide

lemma o1s : overlap 1 (1 : Order 2) sw = 0 := by decide

lemma os1 : overlap 1 sw (1 : Order 2) = 0 := by decide

lemma oss : overlap 1 sw sw = 1 := by decide

lemma exp_eq (X : Tree 2) (p : ℝ) : expected X 1 p =
    (X.traverse 1 p (fun out => (overlap 1 1 out : ℝ)) +
      X.traverse sw p (fun out => (overlap 1 sw out : ℝ))) / 2 := by
  unfold expected
  have h : ∀ rank : Order 2, ∑ out, X.mass rank p out * (overlap 1 rank out : ℝ) =
      X.traverse rank p (fun out => (overlap 1 rank out : ℝ)) :=
    fun rank => mass_trav rank p _ X
  simp only [h]
  rw [univ2, Finset.sum_pair ne2, card2]
  norm_num

lemma expA (p : ℝ) : expected A 1 p = 1 - p := by
  rw [exp_eq]
  unfold A
  simp only [trav_true _ _ _ _ _ lt1, trav_false _ _ _ _ _ lt2, trav_leaf, o11, o1s, os1, oss]
  push_cast
  ring

lemma expB (p : ℝ) : expected B 1 p = 1 - 3 * p ^ 2 + 2 * p ^ 3 := by
  rw [exp_eq]
  unfold B
  simp only [trav_true _ _ _ _ _ lt1, trav_false _ _ _ _ _ lt2, trav_leaf, o11, o1s, os1, oss]
  push_cast
  ring

end OMA.Aux226377

open OMA.S_mo_226377 OMA.Aux226377 in
theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  constructor
  · intro n m hmn A hA p hp0 hp1
    refine ⟨fun rank => ⟨fun out => mass_nonneg rank p hp0 hp1 out A, mass_sum rank p A⟩, ?_⟩
    unfold expected
    congr 1
    apply Finset.sum_congr rfl
    intro rank _
    exact mass_trav rank p _ A
  · refine ⟨OMA.Aux226377.A, OMA.Aux226377.B, A_correct, B_correct, ?_⟩
    intro p hp hp2
    refine ⟨expA p, expB p, ?_⟩
    rw [expA, expB]
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < 1 - 2 * p := by linarith
    nlinarith [mul_pos (mul_pos hp h1) h2]
