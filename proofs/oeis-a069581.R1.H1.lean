import OMAReductions.R_oeis_a069581_R1
import Mathlib

-- Parity of the reduced numerator of A/B when B is odd.
theorem OMA.parity_div (A B : ℤ) (hB : Odd B) :
    Odd ((A : ℚ) / (B : ℚ)).den ∧ (Odd ((A : ℚ) / (B : ℚ)).num ↔ Odd A) := by
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hd : (((A : ℚ) / (B : ℚ)).den : ℤ) ∣ B := by
    have := Rat.den_dvd A B
    rwa [Rat.divInt_eq_div] at this
  have hden : Odd ((((A : ℚ) / (B : ℚ)).den : ℕ) : ℤ) := by
    obtain ⟨c, hc⟩ := hd
    rw [hc] at hB
    exact (Int.odd_mul.mp hB).1
  have heq : ((A : ℚ) / (B : ℚ)).num * B = A * (((A : ℚ) / (B : ℚ)).den : ℤ) := by
    have h := Rat.mul_den_eq_num ((A : ℚ) / (B : ℚ))
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB0
    have h2 : (A : ℚ) * (((A : ℚ) / (B : ℚ)).den : ℚ) = (((A : ℚ) / (B : ℚ)).num : ℚ) * B := by
      rw [← h]; field_simp
    exact_mod_cast h2.symm
  refine ⟨by exact_mod_cast hden, ?_⟩
  have h1 : Odd (((A : ℚ) / (B : ℚ)).num * B) ↔ Odd (A * (((A : ℚ) / (B : ℚ)).den : ℤ)) := by
    rw [heq]
  rw [Int.odd_mul, Int.odd_mul] at h1
  tauto

open OMA.S_oeis_a069581 in
-- One step flips the parity of the numerator and keeps the denominator odd.
theorem OMA.step_parity (q : ℚ) (hq : 0 < q) (hden : Odd q.den) :
    0 ≤ oddGreedyStep q ∧ Odd (oddGreedyStep q).den ∧
      (Odd (oddGreedyStep q).num ↔ ¬ Odd q.num) := by
  have hne : {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ q}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / q)
    refine ⟨2 * n + 1, ⟨n, rfl⟩, ?_⟩
    have hn0 : (0 : ℚ) < n := lt_trans (by positivity) hn
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq] at hn
    push_cast
    nlinarith
  have hx := Nat.sInf_mem hne
  set x := sInf {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ q} with hxdef
  obtain ⟨hxodd, hxle⟩ := hx
  have hstep : oddGreedyStep q = q - 1 / (x : ℚ) := by
    unfold oddGreedyStep
    rw [if_neg (not_le.mpr hq)]
  have hx0 : (0 : ℚ) < x := by exact_mod_cast hxodd.pos
  have hdq : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hform : q - 1 / (x : ℚ) = ((q.num * x - q.den : ℤ) : ℚ) / ((q.den * x : ℤ) : ℚ) := by
    have hq' : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    push_cast
    rw [eq_div_iff (by positivity)]
    nth_rewrite 1 [hq']
    field_simp
  have hBodd : Odd ((q.den : ℤ) * (x : ℤ)) := by
    rw [Int.odd_mul]; exact ⟨by exact_mod_cast hden, by exact_mod_cast hxodd⟩
  obtain ⟨h1, h2⟩ := OMA.parity_div (q.num * x - q.den) (q.den * x) hBodd
  rw [hstep, hform]
  refine ⟨?_, h1, ?_⟩
  · rw [← hform]; linarith
  · rw [h2, Int.odd_sub, Int.odd_mul]
    have hd' : Odd (q.den : ℤ) := by exact_mod_cast hden
    have hx' : Odd (x : ℤ) := by exact_mod_cast hxodd
    have hev : ¬ Even (q.den : ℤ) := by rw [Int.not_even_iff_odd]; exact hd'
    tauto

open OMA.S_oeis_a069581 in
theorem OMA.solution : OMA.R_oeis_a069581_R1.H1 := by
  intro m n k hn hm hmn hzero hnz
  have hn0 : n ≠ 0 := by omega
  have inv : ∀ j : ℕ, j ≤ k →
      0 ≤ Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) ∧
      Odd (Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ))).den ∧
      (Odd (Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ))).num ↔ (Odd m ↔ Even j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hnodd : Odd (n : ℤ) := by exact_mod_cast hn
      obtain ⟨h1, h2⟩ := OMA.parity_div (m : ℤ) (n : ℤ) hnodd
      have e : ((m : ℤ) : ℚ) / ((n : ℤ) : ℚ) = (m : ℚ) / (n : ℚ) := by push_cast; rfl
      rw [e] at h1 h2
      refine ⟨by simp only [Function.iterate_zero, id]; positivity, by simpa using h1, ?_⟩
      simp only [Function.iterate_zero, id]
      rw [h2]
      have : Odd (m : ℤ) ↔ Odd m := by exact_mod_cast Iff.rfl
      simp [this]
    | succ j ih =>
      intro hj
      obtain ⟨h0, hd, hp⟩ := ih (by omega)
      have hne := hnz j (by omega)
      have hpos : 0 < Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) := lt_of_le_of_ne h0 (Ne.symm hne)
      obtain ⟨s0, s1, s2⟩ := OMA.step_parity _ hpos hd
      rw [Function.iterate_succ_apply']
      refine ⟨s0, s1, ?_⟩
      rw [s2, hp, Nat.even_add_one]
      tauto
  obtain ⟨_, _, hp⟩ := inv k le_rfl
  rw [hzero] at hp
  have h0 : ¬ Odd ((0 : ℚ).num) := by simp
  rw [← Nat.not_even_iff_odd (n := k)]
  tauto
