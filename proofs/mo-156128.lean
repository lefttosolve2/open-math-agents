import OMAStatements.S_mo_156128
import Mathlib
open OMA.S_mo_156128

namespace OMA.Sol
def chk (n ph M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, c =>
    let c' := c + if Nat.gcd (x+1) n = 1 then 1 else 0
    decide ((n:ℤ) * c' - (x+1) * ph ≤ M) && chk n ph M k (x+1) c'

lemma cnt_succ (n x : ℕ) : cnt n (x+1) = cnt n x + if Nat.gcd (x+1) n = 1 then 1 else 0 := by
  unfold cnt
  rw [show Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) by ext; simp; omega,
    Finset.filter_insert]
  by_cases h : Nat.Coprime (x+1) n
  · have h' : Nat.gcd (x+1) n = 1 := h
    rw [if_pos h, if_pos h']
    rw [Finset.card_insert_of_notMem (by simp)]
  · have h' : ¬ Nat.gcd (x+1) n = 1 := h
    rw [if_neg h, if_neg h']; rfl

lemma chk_sound (n ph M : ℕ) (hph : Nat.totient n = ph) : ∀ k x c, cnt n x = c →
    chk n ph M k x c = true → ∀ y, x < y → y ≤ x + k → dev n y ≤ M := by
  intro k
  induction k with
  | zero => intro x c _ _ y h1 h2; omega
  | succ k ih =>
    intro x c hc h y h1 h2
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc' : cnt n (x+1) = c + if Nat.gcd (x+1) n = 1 then 1 else 0 := by rw [cnt_succ, hc]
    by_cases hy : y = x + 1
    · subst hy
      unfold dev; rw [hc', hph]; push_cast at h ⊢; exact h.1
    · exact ih (x+1) _ hc' h.2 y (by omega) (by omega)
end OMA.Sol
open OMA.Sol

lemma allP (n ph M : ℕ) (hph : Nat.totient n = ph) (h : chk n ph M (n-1) 0 0 = true) :
    ∀ x ∈ Finset.Icc 1 (n-1), dev n x ≤ M := by
  intro x hx
  rw [Finset.mem_Icc] at hx
  exact chk_sound n ph M hph (n-1) 0 0 (by simp [cnt]) h x (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · have p : primorial 2 = 2 := by decide +kernel
    simp only [p]
    exact ⟨⟨1, by simp, by decide +kernel⟩, allP 2 1 1 (by decide +kernel) (by decide +kernel)⟩
  · have p : primorial 3 = 6 := by decide +kernel
    simp only [p]
    exact ⟨⟨1, by simp, by decide +kernel⟩, allP 6 2 4 (by decide +kernel) (by decide +kernel)⟩
  · have p : primorial 5 = 30 := by decide +kernel
    simp only [p]
    exact ⟨⟨19, by simp, by decide +kernel⟩, allP 30 8 28 (by decide +kernel) (by decide +kernel)⟩
  · have p : primorial 7 = 210 := by decide +kernel
    simp only [p]
    exact ⟨⟨199, by simp, by decide +kernel⟩, allP 210 48 318 (by decide +kernel) (by decide +kernel)⟩
  · have p : primorial 11 = 2310 := by decide +kernel
    simp only [p]
    exact ⟨⟨113, by simp, by decide +kernel⟩, allP 2310 480 5820 (by decide +kernel) (by decide +kernel)⟩
