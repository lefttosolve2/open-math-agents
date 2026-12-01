import OMAStatements.S_mo_511838
import Mathlib

open OMA.S_mo_511838 

def stepAux (B g : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => stepAux B g b ||| (B <<< (b * g))

def reach : List ℕ → ℕ
  | [] => 1
  | i :: l => stepAux (reach l) (27720 / i) i

theorem step_sound (B g : ℕ) : ∀ b c s, c < b → B.testBit s = true →
    (stepAux B g b).testBit (s + c * g) = true := by
  intro b
  induction b with
  | zero => intro c s hc; omega
  | succ b ih =>
    intro c s hc hB
    simp only [stepAux, Nat.testBit_lor, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | h
    · left; exact ih c s h hB
    · right; subst h; rw [Nat.testBit_shiftLeft]; simp [hB]

theorem reach_sound (c : ℕ → ℕ) : ∀ l : List ℕ, (∀ i ∈ l, c i < i) →
    (reach l).testBit ((l.map fun i => c i * (27720 / i)).sum) = true := by
  intro l
  induction l with
  | nil => intro _; show (1 : ℕ).testBit 0 = true; decide
  | cons i l ih =>
    intro h
    simp only [reach, List.map_cons, List.sum_cons]
    rw [Nat.add_comm]
    exact step_sound _ _ _ _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem gapcheck : ∀ s < 6, (reach [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).testBit (27714 + s) = false := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  have hI : Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  have hexp : ∀ c : ℕ → ℕ, sumOf c 12 = (c 2 : ℚ) / 2 + (c 3 : ℚ) / 3 + (c 4 : ℚ) / 4 + (c 5 : ℚ) / 5 +
      (c 6 : ℚ) / 6 + (c 7 : ℚ) / 7 + (c 8 : ℚ) / 8 + (c 9 : ℚ) / 9 + (c 10 : ℚ) / 10 +
      (c 11 : ℚ) / 11 + (c 12 : ℚ) / 12 := by
    intro c
    rw [sumOf, hI]
    simp [Finset.sum_insert]
    ring
  refine ⟨?_, ?_⟩
  · rw [hexp]; simp [best]; norm_num
  · intro c hc
    rw [hexp] at hc ⊢
    have h0 : ∀ i, (0 : ℚ) ≤ (c i : ℚ) := fun i => Nat.cast_nonneg _
    have b2 : c 2 < 2 := by
      have : (c 2 : ℚ) < 2 := by linarith [h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b3 : c 3 < 3 := by
      have : (c 3 : ℚ) < 3 := by linarith [h0 2, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b4 : c 4 < 4 := by
      have : (c 4 : ℚ) < 4 := by linarith [h0 2, h0 3, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b5 : c 5 < 5 := by
      have : (c 5 : ℚ) < 5 := by linarith [h0 2, h0 3, h0 4, h0 6, h0 7, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b6 : c 6 < 6 := by
      have : (c 6 : ℚ) < 6 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 7, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b7 : c 7 < 7 := by
      have : (c 7 : ℚ) < 7 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 8, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b8 : c 8 < 8 := by
      have : (c 8 : ℚ) < 8 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 9, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b9 : c 9 < 9 := by
      have : (c 9 : ℚ) < 9 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 10, h0 11, h0 12]
      exact_mod_cast this
    have b10 : c 10 < 10 := by
      have : (c 10 : ℚ) < 10 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 11, h0 12]
      exact_mod_cast this
    have b11 : c 11 < 11 := by
      have : (c 11 : ℚ) < 11 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10, h0 12]
      exact_mod_cast this
    have b12 : c 12 < 12 := by
      have : (c 12 : ℚ) < 12 := by linarith [h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10, h0 11]
      exact_mod_cast this
    have hR := reach_sound c [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hR
    norm_num at hR
    set S := c 2 * 13860 + (c 3 * 9240 + (c 4 * 6930 + (c 5 * 5544 + (c 6 * 4620 + (c 7 * 3960 +
      (c 8 * 3465 + (c 9 * 3080 + (c 10 * 2772 + (c 11 * 2520 + c 12 * 2310))))))))) with hS
    have hSq : (S : ℚ) = 27720 * ((c 2 : ℚ) / 2 + (c 3 : ℚ) / 3 + (c 4 : ℚ) / 4 + (c 5 : ℚ) / 5 +
      (c 6 : ℚ) / 6 + (c 7 : ℚ) / 7 + (c 8 : ℚ) / 8 + (c 9 : ℚ) / 9 + (c 10 : ℚ) / 10 +
      (c 11 : ℚ) / 11 + (c 12 : ℚ) / 12) := by
      rw [hS]; push_cast; ring
    have hlt : S < 27720 := by
      have : (S : ℚ) < 27720 := by rw [hSq]; linarith
      exact_mod_cast this
    have hle : S ≤ 27713 := by
      by_contra hcon
      have := gapcheck (S - 27714) (by omega)
      rw [show 27714 + (S - 27714) = S by omega] at this
      rw [this] at hR
      exact absurd hR (by decide)
    have : (S : ℚ) ≤ 27713 := by exact_mod_cast hle
    rw [hSq] at this
    linarith
