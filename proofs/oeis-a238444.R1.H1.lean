import OMAReductions.R_oeis_a238444_R1
import Mathlib.NumberTheory.Wilson

open OMA.S_oeis_a238444

theorem OMA.solution : OMA.R_oeis_a238444_R1.H1 := by
  intro p hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  have wilson := ZMod.wilsons_lemma p
  let valid (i : ℕ) : Prop := (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1
  let _ : DecidablePred valid := fun i => inferInstanceAs
    (Decidable ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1))
  have test (i : ℕ) (hi : i ≤ p - 2) :
      p ∣ i.factorial + (p - 1).factorial / i.factorial ↔ valid i := by
    let a : ZMod p := i.factorial
    let b : ZMod p := ((p - 1).factorial / i.factorial : ℕ)
    have hd := Nat.factorial_dvd_factorial (show i ≤ p - 1 by omega)
    have hab : a * b = -1 := by
      change (i.factorial : ZMod p) * (((p - 1).factorial / i.factorial : ℕ) : ZMod p) = -1
      rw [← Nat.cast_mul, Nat.mul_comm, Nat.div_mul_cancel hd, wilson]
    have ha : a ≠ 0 := by
      intro h
      simp [h] at hab
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    change a + b = 0 ↔ a = 1 ∨ a = -1
    rw [← sq_eq_one_iff]
    have hmul : a * (a + b) = a ^ 2 - 1 := by
      rw [mul_add, hab, pow_two, sub_eq_add_neg]
    constructor
    · intro h
      apply sub_eq_zero.mp
      rw [← hmul, h, mul_zero]
    · intro h
      have hz : a * (a + b) = 0 := by rw [hmul, h, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left ha
  have hfirst : valid 1 := Or.inl (by simp)
  have hlast : valid (p - 2) := by
    have hsucc : p - 2 + 1 = p - 1 := by omega
    have hcast : (((p - 1 : ℕ) : ZMod p)) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    have h := wilson
    rw [← hsucc, Nat.factorial_succ, Nat.cast_mul, hsucc, hcast, neg_one_mul] at h
    exact Or.inl (neg_inj.mp h)
  have hfilter :
      (Finset.Icc 1 (p - 2)).filter
        (fun i => p ∣ i.factorial + (p - 1).factorial / i.factorial) =
      (Finset.Icc 1 (p - 2)).filter valid :=
    Finset.filter_congr fun i hi => test i (Finset.mem_Icc.mp hi).2
  have hinterval : Finset.Icc 1 (p - 2) =
      insert 1 (insert (p - 2) (Finset.Icc 2 (p - 3))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotLast : p - 2 ∉ (Finset.Icc 2 (p - 3)).filter valid := by
    intro hi
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    omega
  have hnotFirst : 1 ∉ insert (p - 2) ((Finset.Icc 2 (p - 3)).filter valid) := by
    intro hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · omega
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      omega
  change count p = 2 + ((Finset.Icc 2 (p - 3)).filter valid).card
  rw [count, hfilter, hinterval, Finset.filter_insert, if_pos hfirst,
    Finset.filter_insert, if_pos hlast, Finset.card_insert_of_notMem hnotFirst,
    Finset.card_insert_of_notMem hnotLast]
  omega
