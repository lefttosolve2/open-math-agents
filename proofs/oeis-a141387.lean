import OMAStatements.S_oeis_a141387
import Mathlib.Tactic

open OMA.S_oeis_a141387
namespace D7Angular141387

lemma raising_square (n : ℕ) (i j : Fin (n+1)) :
    (raising n i j)^2 = if i.val = j.val+1 then
      (((n-j.val)*(j.val+1) : ℕ) : ℂ) else 0 := by
  unfold raising
  split_ifs
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  · norm_num

lemma raising_cross (n : ℕ) (i j : Fin (n+1)) :
    raising n i j * raising n j i = 0 := by
  by_cases hh : i.val = j.val+1
  · have hh' : j.val ≠ i.val+1 := by omega
    have hz : raising n j i = 0 := by unfold raising; rw [if_neg hh']
    rw [hz, mul_zero]
  · have hz : raising n i j = 0 := by unfold raising; rw [if_neg hh]
    rw [hz, zero_mul]

lemma row_squares (n : ℕ) (k : Fin (n+1)) :
    (∑ j, (raising n k j)^2) = ((k.val*(n+1-k.val) : ℕ) : ℂ) := by
  by_cases hk : 0 < k.val
  · let j : Fin (n+1) := ⟨k.val-1, by omega⟩
    rw [Finset.sum_eq_single j]
    · have hj : j.val + 1 = k.val := by dsimp [j]; omega
      have hn : n-j.val = n+1-k.val := by dsimp [j]; omega
      simp only [raising_square, ← hj, if_pos rfl, hn]
      push_cast
      ring
    · intro i hi hij
      have hi' : k.val ≠ i.val+1 := by
        intro he
        apply hij
        apply Fin.ext
        dsimp [j]
        omega
      simp [raising_square, hi']
    · simp
  · have hk' : k.val = 0 := by omega
    have hz : ∀ j : Fin (n+1), (raising n k j)^2 = 0 := by
      intro j
      have hh : k.val ≠ j.val+1 := by omega
      simp [raising_square, hh]
    simp [hz, hk']

lemma col_squares (n : ℕ) (k : Fin (n+1)) :
    (∑ j, (raising n j k)^2) = (((n-k.val)*(k.val+1) : ℕ) : ℂ) := by
  by_cases hk : k.val < n
  · let j : Fin (n+1) := ⟨k.val+1, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [raising_square, j]
    · intro i hi hij
      have hi' : i.val ≠ k.val+1 := by
        intro he
        apply hij
        apply Fin.ext
        exact he
      simp [raising_square, hi']
    · simp
  · have hk' : k.val = n := by omega
    have hz : ∀ j : Fin (n+1), (raising n j k)^2 = 0 := by
      intro j
      have hh : j.val ≠ k.val+1 := by omega
      simp [raising_square, hh]
    simp [hz, hk']

lemma entry_one (n : ℕ) (i j : Fin (n+1)) :
    J₁ n i j * J₁ n j i = ((raising n i j)^2+(raising n j i)^2)/4 := by
  simp only [J₁, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
  calc
    _ = ((raising n i j)^2 + (raising n j i)^2 +
      2*(raising n i j*raising n j i))/4 := by ring
    _ = _ := by rw [raising_cross]; ring

lemma entry_two (n : ℕ) (i j : Fin (n+1)) :
    J₂ n i j * J₂ n j i = ((raising n i j)^2+(raising n j i)^2)/4 := by
  simp only [J₂, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply]
  calc
    _ = -(Complex.I^2)/4 * ((raising n i j)^2 + (raising n j i)^2 -
      2*(raising n i j*raising n j i)) := by ring
    _ = _ := by rw [Complex.I_sq, raising_cross]; ring

lemma all_squares (n : ℕ) (k : Fin (n+1)) :
    (∑ j, ((raising n k j)^2+(raising n j k)^2)) = (triangle n k.val : ℂ) := by
  rw [Finset.sum_add_distrib, row_squares, col_squares, ← Nat.cast_add]
  congr 1
  have hk : k.val ≤ n := by omega
  have hn : n+1-k.val = n-k.val+1 := by omega
  dsimp [triangle]
  rw [hn]
  nlinarith [Nat.sub_add_cancel hk]

lemma root : ∀ (n : ℕ) (k : Fin (n + 1)),
    (J₁ n * J₁ n) k k = (triangle n k.val : ℂ) / 4 ∧
    (J₂ n * J₂ n) k k = (triangle n k.val : ℂ) / 4 := by
  intro n k
  constructor
  · rw [Matrix.mul_apply]
    simp_rw [entry_one]
    rw [← Finset.sum_div, all_squares]
  · rw [Matrix.mul_apply]
    simp_rw [entry_two]
    rw [← Finset.sum_div, all_squares]

end D7Angular141387

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := D7Angular141387.root
