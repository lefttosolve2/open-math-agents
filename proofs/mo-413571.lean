import OMAStatements.S_mo_413571
import Mathlib

open OMA.S_mo_413571

theorem OMA.solution : type_of% @OMA.S_mo_413571.main := by
  intro n p j hp hj
  have plateau (r : ℕ) : ways n p j r = n+1 ↔
      n < r*p+p ∧ r*p ≤ n+(p-j) := by
    unfold ways
    conv_lhs => rhs; rw [← Finset.card_range (n+1)]
    rw [Finset.card_filter_eq_iff]
    simp only [Finset.mem_range]
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have hn := h n (by omega)
      omega
    · intro h x hx
      omega
  have upper (r : ℕ) : ways n p j r ≤ n+1 := by
    simpa only [ways, Finset.card_range] using
      (Finset.card_filter_le (Finset.range (n+1))
        (fun x => x ≤ r*p+p-1 ∧ r*p+p-1 ≤ x+(n+p+(p-j)-1)))
  have divtest (a r : ℕ) : a/p = r ↔ r*p ≤ a ∧ a < r*p+p := by
    rw [Nat.div_eq_iff hp]
    omega
  have hmax : ways n p j (n/p) = n+1 := by
    apply (plateau _).2
    have h := (divtest n (n/p)).1 rfl
    omega
  intro r
  constructor
  · intro h
    have hpeak := h (n/p)
    rw [hmax] at hpeak
    obtain ⟨hl,hu⟩ := (plateau r).1 (le_antisymm (upper _) hpeak)
    refine ⟨r*p-n, by omega, (divtest _ _).2 ?_⟩
    omega
  · rintro ⟨i,hi,he⟩
    have hh := (divtest _ _).1 he
    have hpeak : ways n p j r = n+1 := (plateau r).2 (by omega)
    intro s
    rw [hpeak]
    exact upper s
