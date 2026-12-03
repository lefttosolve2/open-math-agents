import OMAStatements.S_mo_226377
import Mathlib.Tactic

namespace D8Noise
open OMA.S_mo_226377
lemma law {n : ℕ} (A : Tree n) (rank : Order n) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ out,0 ≤ A.mass rank p out) ∧ (∑ out,A.mass rank p out)=1 := by
  classical
  induction A with
  | leaf result =>
      constructor
      · intro out; simp [Tree.mass]; split_ifs <;> norm_num
      · simp [Tree.mass]
  | ask i j hd yes no hy hn =>
      constructor
      · intro out
        have hyes := hy.1 out
        have hno := hn.1 out
        simp only [Tree.mass]
        split_ifs <;> positivity
      · simp only [Tree.mass]
        split_ifs <;> simp [Finset.sum_add_distrib,← Finset.mul_sum,hy.2,hn.2] <;> ring
lemma traversal {n : ℕ} (A : Tree n) (rank : Order n) (p : ℝ) (reward : Order n → ℝ) :
    (∑ out,A.mass rank p out * reward out)=A.traverse rank p reward := by
  classical
  induction A with
  | leaf result => simp [Tree.mass,OMA.S_mo_226377.Tree.traverse]
  | ask i j hd yes no hy hn =>
      by_cases h : rank i < rank j <;>
        simp [Tree.mass,OMA.S_mo_226377.Tree.traverse,h,add_mul,mul_assoc,Finset.sum_add_distrib,
          ← Finset.mul_sum,hy,hn]
lemma formula {n : ℕ} (A : Tree n) (m : ℕ) (p : ℝ) :
    expected A m p = (∑ rank : Order n,A.traverse rank p (fun out => overlap m rank out)) /
      (Fintype.card (Order n) : ℝ) := by
  unfold expected
  congr 1
  apply Finset.sum_congr rfl
  intro rank hrank
  exact traversal A rank p _
abbrev swap : Order 2 := Equiv.swap 0 1
lemma id_ne_swap : (1 : Order 2) ≠ swap := by decide
def A : Tree 2 := .ask 0 1 (by decide) (.leaf 1) (.leaf swap)
def B : Tree 2 := .ask 0 1 (by decide)
  (.ask 0 1 (by decide) (.leaf 1) A)
  (.ask 0 1 (by decide) A (.leaf swap))
lemma correctA : Correct A := by unfold Correct; decide
lemma correctB : Correct B := by unfold Correct; decide
lemma univ_two : (Finset.univ : Finset (Order 2))={1,swap} := by decide
lemma sum_orders (f : Order 2 → ℝ) : (∑ out,f out)=f 1+f swap := by
  rw [univ_two]
  simp (disch := decide)
lemma card_orders : Fintype.card (Order 2)=2 := by decide
lemma overlap_values : overlap 1 (1 : Order 2) 1=1 ∧ overlap 1 (1 : Order 2) swap=0 ∧
    overlap 1 swap 1=0 ∧ overlap 1 swap swap=1 := by decide
lemma expectedA (p : ℝ) : expected A 1 p=1-p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := overlap_values
  unfold expected
  simp_rw [sum_orders]
  simp (disch := decide) [A,Tree.mass,h₁,h₂,h₃,h₄,card_orders,id_ne_swap,Ne.symm id_ne_swap] <;> ring
lemma expectedB (p : ℝ) : expected B 1 p=1-3*p^2+2*p^3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := overlap_values
  unfold expected
  simp_rw [sum_orders]
  simp (disch := decide) [A,B,Tree.mass,h₁,h₂,h₃,h₄,card_orders,id_ne_swap,Ne.symm id_ne_swap] <;> ring
lemma whole :
    (∀ (n m : ℕ),m ≤ n → ∀ (A : Tree n),Correct A → ∀ (p : ℝ),0 ≤ p → p ≤ 1 →
      (∀ rank,(∀ out,0 ≤ A.mass rank p out) ∧ (∑ out,A.mass rank p out)=1) ∧
      expected A m p = (∑ rank : Order n,A.traverse rank p (fun out => overlap m rank out)) /
        (Fintype.card (Order n) : ℝ)) ∧
    ∃ A B : Tree 2,Correct A ∧ Correct B ∧ ∀ (p : ℝ),0 < p → p < 1/2 →
      expected A 1 p=1-p ∧ expected B 1 p=1-3*p^2+2*p^3 ∧ expected A 1 p < expected B 1 p := by
  constructor
  · intro n m hm A hA p hp hp1
    exact ⟨fun rank => law A rank p hp hp1,formula A m p⟩
  · refine ⟨A,B,correctA,correctB,?_⟩
    intro p hp hp1
    refine ⟨expectedA p,expectedB p,?_⟩
    rw [expectedA,expectedB]
    have hh : 0 < p*(1-p)*(1-2*p) := mul_pos (mul_pos hp (by linarith)) (by linarith)
    nlinarith
end D8Noise

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := D8Noise.whole
