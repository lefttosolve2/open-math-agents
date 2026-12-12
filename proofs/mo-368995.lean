import OMAStatements.S_mo_368995
import Mathlib

-- Problem: mo-368995
-- Upstream: https://mathoverflow.net/questions/368995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_368995

lemma bracket (a b c : ℕ) :
    ((b : ℚ) - a) * ((c : ℚ) - ((a + b - 1 : ℕ) : ℚ)) =
    ((b : ℚ) - a) * ((c : ℚ) - (a + (b : ℚ) - 1)) := by
  by_cases h : 1 ≤ a + b
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]

def g (i j k : ℕ) : ℚ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

lemma skew (i j k : ℕ) : g j i k = -g i j k ∧ g i k j = -g i j k := by
  rcases i with _|_|_|i <;> rcases j with _|_|_|j <;>
    rcases k with _|_|_|k <;> simp [g]

lemma vanish (i j k l : ℕ) (h : i + j + k + l ≠ 4) :
    ((j : ℚ) - i) * g (i + j - 1) k l = 0 := by
  by_cases e : i = j
  · simp [e]
  · apply mul_eq_zero_of_right
    unfold g
    split <;> first | rfl | omega

def d (i j k l : ℕ) : ℚ :=
  -(((j : ℚ) - i) * g (i + j - 1) k l) +
  (((k : ℚ) - i) * g (i + k - 1) j l) -
  (((l : ℚ) - i) * g (i + l - 1) j k) -
  (((k : ℚ) - j) * g (j + k - 1) i l) +
  (((l : ℚ) - j) * g (j + l - 1) i k) -
  (((l : ℚ) - k) * g (k + l - 1) i j)

lemma closed (i j k l : ℕ) : d i j k l = 0 := by
  by_cases h : i + j + k + l = 4
  · have small : ∀ a b c : Fin 5, (a : ℕ) + b + c ≤ 4 →
        d a b c (4 - (a + b + c : ℕ)) = 0 := by decide +kernel
    have hl : l = 4 - (i + j + k) := by omega
    rw [hl]
    exact small ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩
      (show i + j + k ≤ 4 by omega)
  · unfold d
    rw [vanish i j k l h, vanish i k j l (by omega), vanish i l j k (by omega),
      vanish j k i l (by omega), vanish j l i k (by omega), vanish k l i j (by omega)]
    norm_num

end OMA.Aux_mo_368995

open OMA.Aux_mo_368995

theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c
    rw [bracket, bracket b c, bracket c a]
    ring
  · intro ω h n
    simpa [show (n : ℚ) + 1 ≠ 0 by positivity] using h 0 (n + 1)
  · intro X Y hx hy _ a b
    constructor
    · simpa [show (a : ℚ) + 1 ≠ 0 by positivity] using hx 0 0 (a + 1) b
    · simpa [show (b : ℚ) + 1 ≠ 0 by positivity] using hy 0 0 a (b + 1)
  · intro ω skewω coc
    let α : ℕ → ℚ := fun n => ω 0 (n + 1) / (n + 1 : ℚ)
    refine ⟨α, ?_⟩
    have base (n : ℕ) : ω 0 (n + 1) = ((n : ℚ) + 1) * α n := by
      unfold α
      rw [mul_div_cancel₀ _ (by positivity)]
    intro m n
    induction n generalizing m with
    | zero =>
      rw [skewω]
      cases m with
      | zero => simp only [Nat.cast_zero, sub_self, zero_mul]; linarith [skewω 0 0]
      | succ m => simp only [Nat.add_zero, Nat.succ_sub_one, Nat.cast_zero, Nat.cast_succ, base]; ring
    | succ n ih =>
      have h := coc 0 (m + 1) (n + 1)
      rw [skewω (m + 1 + (n + 1) - 1) 0, skewω (n + 1 + 0 - 1) (m + 1)] at h
      rw [show m + 1 + (n + 1) - 1 = m + n + 1 by omega, base] at h
      simp only [Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, Nat.cast_zero, ih (m + 1), show m + 1 + n - 1 = m + n by omega] at h
      rw [show m + n.succ - 1 = m + n by omega, Nat.cast_succ]
      apply mul_left_cancel₀ (show (m : ℚ) + 1 ≠ 0 by positivity)
      linear_combination h
  · refine ⟨skew, closed, ?_⟩
    intro β h
    change _ ≠ (1 : ℚ)
    norm_num
    linarith [h 0 2, h 1 1]
  · intro q w hw hs i
    have h := Finset.single_le_sum (f := fun j => w j + 1)
      (fun j _ => by linarith [hw j]) (Finset.mem_univ i)
    simp [Finset.sum_add_distrib, hs] at h
    omega
