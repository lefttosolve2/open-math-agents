import OMAStatements.S_arxiv_2402_15372
import Mathlib

/-!
If every height lies between 0 and n + d, every quotient is zero. Conversely the bound on the
differences shows that any two quotients differ by at most one, so a positive or a negative
quotient would force all quotients to have the same sign and the sum could not vanish. Hence
every quotient is zero, which gives the bounds on the heights.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d _ u _ hdiff
  have hN : (0 : ℤ) < (n : ℤ) + d + 1 := by omega
  unfold OMA.S_arxiv_2402_15372.cliqueWeight
  constructor
  · intro h
    refine Finset.sum_eq_zero fun i _ => Int.ediv_eq_zero_of_lt (h i).1 ?_
    have h0 := (h i).2
    omega
  · intro hsum
    have lo : ∀ i, u i / ((n : ℤ) + d + 1) * ((n : ℤ) + d + 1) ≤ u i :=
      fun i => Int.ediv_mul_le (u i) hN.ne'
    have hi : ∀ i, u i < (u i / ((n : ℤ) + d + 1) + 1) * ((n : ℤ) + d + 1) :=
      fun i => Int.lt_ediv_add_one_mul_self (u i) hN
    have close : ∀ i j, u i / ((n : ℤ) + d + 1) ≤ u j / ((n : ℤ) + d + 1) + 1 := by
      intro i j
      have h1 : u i / ((n : ℤ) + d + 1) * ((n : ℤ) + d + 1)
          < (u j / ((n : ℤ) + d + 1) + 2) * ((n : ℤ) + d + 1) := by
        have h2 := lo i
        have h3 := hi j
        have h4 := hdiff i j
        linarith
      have h5 := lt_of_mul_lt_mul_right h1 hN.le
      omega
    have zero : ∀ i, u i / ((n : ℤ) + d + 1) = 0 := by
      intro i
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ -(u j / ((n : ℤ) + d + 1)) := by
          intro j _
          have h0 := close j i
          omega
        have h6 := Finset.single_le_sum hle (Finset.mem_univ i)
        rw [Finset.sum_neg_distrib, hsum] at h6
        omega
      · have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ u j / ((n : ℤ) + d + 1) := by
          intro j _
          have h0 := close i j
          omega
        have h6 := Finset.single_le_sum hle (Finset.mem_univ i)
        rw [hsum] at h6
        omega
    intro i
    have h7 := lo i
    have h8 := hi i
    rw [zero i] at h7 h8
    constructor <;> omega
