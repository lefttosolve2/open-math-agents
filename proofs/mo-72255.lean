import OMAStatements.S_mo_72255
import Mathlib

open Nat in
theorem OMA.mo72255_int (n : ℕ) :
    (∃ k : ℤ, ((n ! : ℕ) : ℤ) + 1 = (2 * k + 1) * ((n : ℤ) + 1)) ↔ (n + 1).Prime := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp at hk
      omega
    · have hdvd : (n + 1) ∣ n ! + 1 := by
        have : ((n + 1 : ℕ) : ℤ) ∣ ((n ! + 1 : ℕ) : ℤ) :=
          ⟨2 * k + 1, by push_cast; rw [hk]; ring⟩
        exact Int.natCast_dvd_natCast.mp this
      rw [Nat.prime_iff_fac_equiv_neg_one (by omega)]
      rw [Nat.add_sub_cancel]
      have h0 : ((n ! + 1 : ℕ) : ZMod (n + 1)) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod (n + 1)) (n + 1) _).mpr hdvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
  · intro hp
    have hw := (Nat.prime_iff_fac_equiv_neg_one (by have := hp.two_le; omega)).mp hp
    rw [Nat.add_sub_cancel] at hw
    have hdvd : (n + 1) ∣ n ! + 1 := by
      apply (CharP.cast_eq_zero_iff (ZMod (n + 1)) (n + 1) _).mp
      push_cast
      simp [hw]
    obtain ⟨q, hq⟩ := hdvd
    have hodd : Odd q := by
      rcases hp.eq_two_or_odd' with h2 | h2
      · have hn : n = 1 := by omega
        subst hn
        have hq' : q = 1 := by
          have h3 := hq
          norm_num [Nat.factorial] at h3
          omega
        rw [hq']
        exact odd_one
      · have hn2 : 2 ≤ n := by
          have := hp.two_le
          rcases h2 with ⟨j, hj⟩
          omega
        have hev : Even (n !) := (even_iff_two_dvd).mpr (Nat.dvd_factorial (by norm_num) hn2)
        have ho : Odd (n ! + 1) := hev.add_one
        rw [hq] at ho
        exact (Nat.odd_mul.mp ho).2
    obtain ⟨j, hj⟩ := hodd
    refine ⟨(j : ℤ), ?_⟩
    have : ((n ! + 1 : ℕ) : ℤ) = ((n + 1) * (2 * j + 1) : ℕ) := by rw [hq, hj]
    push_cast at this
    rw [this]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  unfold OMA.S_mo_72255.P
  have hG : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hG, Real.cos_eq_zero_iff, ← OMA.mo72255_int]
  have hB : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  apply exists_congr
  intro k
  constructor
  · intro h
    have h1 : ((n.factorial : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 2 * k + 1 :=
      mul_left_cancel₀ hpi (h.trans (by ring))
    rw [div_eq_iff hB] at h1
    push_cast at h1
    exact_mod_cast h1
  · intro h
    have h2 : ((n.factorial : ℝ) + 1) = (2 * k + 1) * ((n : ℝ) + 1) := by exact_mod_cast h
    rw [h2]
    push_cast
    field_simp
