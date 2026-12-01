import OMAReductions.R_oeis_a108069_R1
import Mathlib

open OMA.S_oeis_a108069

/-- Any solution of `i! * j! = 720` has `i, j ≤ 6`, because `7! = 5040 > 720`. -/
private lemma fact_bound {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) :
    i ≤ 6 ∧ j ≤ 6 := by
  have key : ∀ a b : ℕ, Nat.factorial a * Nat.factorial b = 720 → a ≤ 6 := by
    intro a b hab
    by_contra ha
    push_neg at ha
    have hfac : 5040 ≤ Nat.factorial a := by
      calc 5040 = Nat.factorial 7 := by norm_num
        _ ≤ Nat.factorial a := Nat.factorial_le ha
    have hb : 1 ≤ Nat.factorial b := Nat.factorial_pos b
    nlinarith [hfac, hb]
  refine ⟨key i j h, ?_⟩
  rw [Nat.mul_comm] at h
  exact key j i h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  unfold OMA.R_oeis_a108069_R1.H1
  simp only [Set.mem_range]
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108069.a
  have hset : (Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)
      = (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720) := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hp2, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp2
      obtain ⟨h1a, -⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2a, -⟩ := Finset.mem_Icc.mp h2
      obtain ⟨hi, hj⟩ := fact_bound heq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1a, hi⟩, Finset.mem_Icc.mpr ⟨h2a, hj⟩⟩,
          heq⟩
    · intro p hp
      obtain ⟨hp2, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp2
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1a, by omega⟩, Finset.mem_Icc.mpr ⟨h2a, by omega⟩⟩, heq⟩
  rw [hset]
  decide
