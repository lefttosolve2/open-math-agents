import OMAStatements.S_mo_198082
import Mathlib

private lemma union_bound {X : Type} [DecidableEq X] (f : Finset X → ℝ)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (A : Finset X) (d : ℝ) (hd : 0 ≤ d)
    (hb : ∀ x, f (insert x A) - f A ≤ d) (T : Finset X) :
    f (T ∪ A) - f A ≤ T.card * d := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, Finset.insert_union]
    by_cases h : x ∈ T ∪ A
    · rw [Finset.insert_eq_of_mem h]
      linarith
    · have hh := (dr A (T ∪ A) Finset.subset_union_right x h).trans (hb x)
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X inst f mf dr S pick step best O k hk hc
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have kn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one kp).2 kn)
  have allSteps : ∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      let d := f (S (i+1)) - f (S i)
      have hd : 0 ≤ d := by
        dsimp [d]
        rw [step i]
        exact sub_nonneg.mpr (mf (Finset.subset_insert _ _))
      have hu := union_bound f dr (S i) d hd (best i) O
      have hm : f O ≤ f (O ∪ S i) := mf Finset.subset_union_left
      have hm' : (O.card : ℝ) * d ≤ k * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd
      have hdiv : (f O - f (S i)) / k ≤ d := (div_le_iff₀ kp).2 (by linarith)
      have hrec : f O - f (S (i+1)) ≤ (1 - 1/(k : ℝ)) * (f O - f (S i)) := by
        dsimp [d] at hdiv
        ring_nf at hdiv ⊢
        linarith
      rw [pow_succ]
      calc
        _ ≤ _ := hrec
        _ ≤ _ := mul_le_mul_of_nonneg_left ih hn
        _ = _ := by ring
  refine ⟨allSteps, ?_⟩
  intro hz
  have hh := allSteps k
  rw [hz, sub_zero] at hh
  linarith
