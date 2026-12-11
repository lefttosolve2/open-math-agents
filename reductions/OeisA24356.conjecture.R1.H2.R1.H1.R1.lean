import OMAReductions.R_OeisA24356_conjecture_R1_H2_R1

/-
Subtracting consecutive columns replaces the rectangular matrix of prime increments
by a prime-gap Hankel matrix. Either of two consecutive square gap determinants
certifies that the rectangular matrix has trivial kernel. The two hypotheses cover
consecutive pairs starting at even and odd orders, respectively.

The prime-gap criterion is from @flash631's 2026-12-08 note on this leaf.
-/

namespace OMA.R_OeisA24356_conjecture_R1_H2_R1_H1_R1

open Matrix

private theorem sum_gaps (p : ℕ → ℤ) (i n : ℕ) :
    (∑ j : Fin n, (p (i + j.val + 1) - p (i + j.val))) = p (i + n) - p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    change p (i + n) - p i + (p (i + n + 1) - p (i + n)) =
      p (i + (n + 1)) - p i
    rw [← Nat.add_assoc]
    ring

/-- Change from cumulative increments to individual gaps by summing the coefficients from the right. -/
private theorem gap_coordinates (p : ℕ → ℤ) (n : ℕ) (b : Fin n → ℤ) :
    ∃ c : Fin n → ℤ, (c = 0 → b = 0) ∧ ∀ i : ℕ,
      (∑ j : Fin n, b j * (p (i + j.val + 1) - p i)) =
        ∑ j : Fin n, c j * (p (i + j.val + 1) - p (i + j.val)) := by
  induction n with
  | zero => exact ⟨0, fun _ => Subsingleton.elim _ _, fun _ => by simp⟩
  | succ n ih =>
    let t := b (Fin.last n)
    obtain ⟨c, hc, he⟩ := ih (fun j => b j.castSucc)
    refine ⟨Fin.snoc (fun j => c j + t) t, ?_, ?_⟩
    · intro hz
      have ht : t = 0 := by simpa using congrFun hz (Fin.last n)
      have hc0 : c = 0 := by
        funext j
        simpa [ht] using congrFun hz j.castSucc
      have hb0 := hc hc0
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · exact ht
      · exact congrFun hb0 k
    · intro i
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last]
      rw [he i]
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_gaps]
      dsimp [t]
      ring

private noncomputable def primeGap (k : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (k + 1) : ℤ) - Nat.nth Nat.Prime k

private noncomputable def gapHankel (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => primeGap (i.val + j.val)

/-- The consecutive square prime-gap Hankel determinants at orders `2 * k` and `2 * k + 1`. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  (gapHankel (2 * k)).det ≠ 0 ∨ (gapHankel (2 * k + 1)).det ≠ 0

/-- The consecutive square prime-gap Hankel determinants at orders `2 * k + 1` and `2 * k + 2`. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  (gapHankel (2 * k + 1)).det ≠ 0 ∨ (gapHankel (2 * k + 2)).det ≠ 0

private theorem gap_kernel_eq_zero {d : ℕ} {c : Fin d → ℤ}
    (hn : (gapHankel d).det ≠ 0 ∨ (gapHankel (d + 1)).det ≠ 0)
    (hrows : ∀ i ≤ d, ∑ j, c j * primeGap (i + j.val) = 0) : c = 0 := by
  rcases hn with hn | hn
  · have hz : gapHankel d *ᵥ c = 0 := by
      funext i
      simpa [gapHankel, Matrix.mulVec, dotProduct, mul_comm] using
        hrows i.val (Nat.le_of_lt i.isLt)
    exact Matrix.eq_zero_of_mulVec_eq_zero hn hz
  · let v : Fin (d + 1) → ℤ := Fin.snoc c 0
    have hz : gapHankel (d + 1) *ᵥ v = 0 := by
      funext i
      simpa [gapHankel, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, v, mul_comm] using
        hrows i.val (Nat.le_of_lt_succ i.isLt)
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hn hz
    funext j
    simpa [v] using congrFun hv j.castSucc

theorem main : H1 → H2 → OMA.R_OeisA24356_conjecture_R1_H2_R1.H1 := by
  intro heven hodd d hd b hrows
  have hn : (gapHankel d).det ≠ 0 ∨ (gapHankel (d + 1)).det ≠ 0 := by
    have hk : 2 ≤ d / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one d with hp | hp
    · have hd' : d = 2 * (d / 2) := by omega
      rw [hd']
      exact heven (d / 2) hk
    · have hd' : d = 2 * (d / 2) + 1 := by omega
      rw [hd']
      exact hodd (d / 2) hk
  obtain ⟨c, hc, hchange⟩ := gap_coordinates (fun i => (Nat.nth Nat.Prime i : ℤ)) d b
  apply hc (gap_kernel_eq_zero hn ?_)
  intro i hi
  rw [show (∑ j, c j * primeGap (i + j.val)) =
      ∑ j, b j * ((Nat.nth Nat.Prime (i + j.val + 1) : ℤ) - Nat.nth Nat.Prime i) from
        (hchange i).symm]
  exact hrows i hi

end OMA.R_OeisA24356_conjecture_R1_H2_R1_H1_R1
