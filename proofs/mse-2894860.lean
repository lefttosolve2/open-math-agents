import OMAStatements.S_mse_2894860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2894860.main := by
  intro p hp h2
  haveI := Fact.mk hp
  have gauss : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
      ring
  have hdvd : p ∣ ∑ i ∈ Finset.Icc 1 p, i := by
    have h1 : p ∣ (∑ i ∈ Finset.Icc 1 p, i) * 2 := by
      rw [gauss]
      exact Dvd.intro _ rfl
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
    · exact h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  have hfp : ∀ i ∈ Finset.Icc 1 p, ((i : ZMod p)) ^ p = (i : ZMod p) := fun i _ => ZMod.pow_card _
  have hS : ((∑ i ∈ Finset.Icc 1 p, i ^ p : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [Finset.sum_congr rfl hfp, ← Nat.cast_sum]
    first
      | exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  first
    | exact (ZMod.natCast_eq_zero_iff _ _).1 hS
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 hS
