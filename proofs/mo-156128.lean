import OMAStatements.S_mo_156128
import Mathlib
open OMA.S_mo_156128
private def scan (n f : ℕ) (b : ℤ) (i c : ℕ) : ℕ → Bool
| 0 => true
| k+1 => let d := c + (if Nat.Coprime (i+1) n then 1 else 0); decide ((n:ℤ)*d - ((i+1:ℕ):ℤ)*f ≤ b) && scan n f b (i+1) d k
private theorem step (n i : ℕ) : cnt n (i+1) = cnt n i + (if Nat.Coprime (i+1) n then 1 else 0) := by
  classical
  have h : Finset.Icc 1 (i+1) = insert (i+1) (Finset.Icc 1 i) := by ext x; simp; omega
  simp only [cnt,h,Finset.filter_insert]; split <;> simp_all
private theorem sound (n : ℕ) (b : ℤ) (k i : ℕ) (h : scan n n.totient b i (cnt n i) k = true) : ∀ x, i < x → x ≤ i+k → dev n x ≤ b := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [scan, ← step, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx hu
    by_cases he : x = i+1
    · subst x; exact h.1
    · exact ih (i+1) h.2 x (by omega) (by omega)
private def hit (n f : ℕ) (b : ℤ) (i c : ℕ) : ℕ → Bool
| 0 => false
| k+1 => let d := c + (if Nat.Coprime (i+1) n then 1 else 0); decide ((n:ℤ)*d - ((i+1:ℕ):ℤ)*f = b) || hit n f b (i+1) d k
private theorem found (n : ℕ) (b : ℤ) (k i : ℕ) (h : hit n n.totient b i (cnt n i) k = true) : ∃ x, i < x ∧ x ≤ i+k ∧ dev n x = b := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    simp only [hit, ← step, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨i+1,by omega,by omega,h⟩
    · obtain ⟨x,a,c,d⟩ := ih (i+1) h; exact ⟨x,by omega,by omega,d⟩
private theorem cert (n : ℕ) (b : ℤ) (h : hit n n.totient b 0 (cnt n 0) (n-1) = true) (s : scan n n.totient b 0 (cnt n 0) (n-1) = true) : (∃ x ∈ Finset.Icc 1 (n-1), dev n x = b) ∧ (∀ x ∈ Finset.Icc 1 (n-1), dev n x ≤ b) := by
  obtain ⟨x,a,c,d⟩ := found _ _ _ _ h
  exact ⟨⟨x,Finset.mem_Icc.mpr ⟨a,by simpa using c⟩,d⟩,fun x hx => sound _ _ _ _ s x (Finset.mem_Icc.mp hx).1 (by simpa using (Finset.mem_Icc.mp hx).2)⟩
theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> apply cert <;> decide +kernel