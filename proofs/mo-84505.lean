import OMAStatements.S_mo_84505
import Mathlib

open OMA.S_mo_84505

private theorem linearMinor {n k : ℕ} {a b c d : Fin k → Fin n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ region a b c d) (s : Fin k) :
    Real.log (-A (a s) (c s)) + Real.log (-A (b s) (d s)) <
    Real.log (-A (a s) (d s)) + Real.log (-A (b s) (c s)) := by
  have pos (i j) : 0 < -A i j := neg_pos.mpr (hA.1 i j)
  rw [← Real.log_mul (pos _ _).ne' (pos _ _).ne', ← Real.log_mul (pos _ _).ne' (pos _ _).ne']
  exact Real.strictMonoOn_log (mul_pos (pos _ _) (pos _ _)) (mul_pos (pos _ _) (pos _ _))
    (by simpa using hA.2 s)

theorem OMA.solution : type_of% @OMA.S_mo_84505.main := by
  intro n k a b c d nonempty
  obtain ⟨A,hA⟩ := nonempty
  refine ⟨A,hA,?_⟩
  intro B hB
  let L (t : unitInterval) (i j : Fin n) :=
    (1-(t:ℝ))*Real.log (-A i j) + (t:ℝ)*Real.log (-B i j)
  let f (t : unitInterval) : Matrix (Fin n) (Fin n) ℝ := fun i j => -Real.exp (L t i j)
  have start : f 0 = A := by
    ext i j
    simp [-Real.log_neg_eq_log, f,L,Real.exp_log (neg_pos.mpr (hA.1 i j))]
  have finish : f 1 = B := by
    ext i j
    simp [-Real.log_neg_eq_log, f,L,Real.exp_log (neg_pos.mpr (hB.1 i j))]
  refine ⟨⟨⟨f, ?_⟩, start, finish⟩, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    dsimp [f,L]
    fun_prop
  · intro t
    change f t ∈ region a b c d
    refine ⟨fun i j => neg_lt_zero.mpr (Real.exp_pos _), ?_⟩
    intro s
    dsimp [f]
    simp only [neg_mul_neg, ← Real.exp_add, Real.exp_lt_exp]
    have h1 := linearMinor hA s
    have h2 := linearMinor hB s
    have ht := t.2
    dsimp [L]
    by_cases hz : (t:ℝ) = 0
    · simpa [hz] using h1
    · nlinarith only [mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht.1 (Ne.symm hz)),
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht.2)]
