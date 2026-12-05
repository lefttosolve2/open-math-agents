import OMAReductions.R_oeis_a074482_R1

-- Step oeis-a074482.R1.H1: hypothesis H1 of reduction oeis-a074482.R1
-- Credit: @58trgrgy2s-oss
-- b n is computed iteratively (proved equal to the recursive definition); explicit witnesses j < 400.

namespace OMA.P_oeis_a074482_R1_H1

/-- `it n k = (b n k, b n (k + 1))`, computed iteratively (one recursive call per step). -/
def it (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => match it n k with
    | (_, c) => (c, c + c % (k + 1 + n))

theorem it_eq (n : ℕ) : ∀ k, it n k = (OMA.S_oeis_a074482.b n k, OMA.S_oeis_a074482.b n (k + 1))
  | 0 => rfl
  | k + 1 => by
    rw [it, it_eq n k]
    rfl

/-- Witness `j` for each `n ≤ 15`. -/
def J : List ℕ := [396, 395, 394, 3, 10, 9, 24, 23, 28, 13, 4, 25, 24, 9, 6, 15]

def ok (n j : ℕ) : Bool :=
  decide (j < 400) && ((it n (j + 1)).1 % (j + 1 + n) == (it n (j + 1)).1 / (j + 1 + n))

theorem table : ∀ n < 16, ok n (J.getD n 0) = true := by decide +kernel

end OMA.P_oeis_a074482_R1_H1

theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  have h := OMA.P_oeis_a074482_R1_H1.table n (by omega)
  simp only [OMA.P_oeis_a074482_R1_H1.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    OMA.P_oeis_a074482_R1_H1.it_eq] at h
  exact ⟨_, h.1, h.2⟩
