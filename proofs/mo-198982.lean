import OMAStatements.S_mo_198982
import Mathlib.Tactic

namespace D8Rule90
open OMA.S_mo_198982
lemma front (n : ℕ) : (rule90^[n] single) (n:ℤ)=true ∧
    ∀ i : ℤ,(n:ℤ) < i → (rule90^[n] single) i=false := by
  induction n with
  | zero =>
      constructor
      · rfl
      · intro i hi
        simp [single,show i ≠ 0 by omega]
  | succ n ih =>
      constructor
      · rw [Function.iterate_succ_apply']
        change xor ((rule90^[n] single) ((n.succ:ℤ)-1))
          ((rule90^[n] single) ((n.succ:ℤ)+1))=true
        have he : (n.succ:ℤ)-1=(n:ℤ) := by omega
        rw [he,ih.1,ih.2 _ (by omega)]
        rfl
      · intro i hi
        rw [Function.iterate_succ_apply']
        change xor ((rule90^[n] single) (i-1)) ((rule90^[n] single) (i+1))=false
        rw [ih.2 _ (by omega),ih.2 _ (by omega)]
        rfl
lemma whole : ∀ n : ℕ,1 ≤ n → rule90^[n] single ≠ single := by
  intro n hn he
  have hh := congrFun he (n:ℤ)
  rw [(front n).1] at hh
  have hs : single (n:ℤ)=false := by simp [single] <;> omega
  rw [hs] at hh
  contradiction
end D8Rule90

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := D8Rule90.whole
