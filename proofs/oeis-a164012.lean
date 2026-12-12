import OMAStatements.S_oeis_a164012

/- R. J. Mathar's conjecture for row 12 of A163280.
   Sources: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164012.lean
   and the counting and divisor arguments for A164010–A164012 (including
   PRs #9017, #14447, #46449 for row eleven).
   A competing divisor n+s must have 0<s<r. Put t=r-s-1. Reducing the
   product modulo n+s gives n+s ∣ s(t+1), hence 4n ≤ 4st ≤ (r-1)². -/

open OMA.S_oeis_a164012 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164012.main := by
  intro n hn
  have pos : 0 < n := by omega
  have key (r : ℕ) (hr : r ≤ 11) : lowerDiv (n * (n+r)) = n := by
    unfold lowerDiv
    refine le_antisymm (Finset.sup_le fun d hd => ?_)
      (le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
    simp at hd ⊢
    by_contra! h
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hs : s < r := by
      have := Nat.lt_of_mul_lt_mul_left
        ((Nat.mul_lt_mul_of_pos_right h (pos.trans h)).trans_le hd.2)
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hs
    have div := (Nat.dvd_add_right hd.1.1).mp
      (show n+s ∣ n * (n + (s+t+1)) + s*(t+1) from ⟨n+t+1, by ring⟩)
    have := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.succ_pos t)) div
    nlinarith [four_mul_le_sq_add s t, Nat.mul_self_le_mul_self (show s+t ≤ 10 by omega)]
  have count : (range (n*(n+11))).filter (lowerDiv · = n) = (Ico n (n+11)).image (n*·) := by
    ext j
    simp only [mem_filter, mem_range, mem_image, mem_Ico]
    constructor
    · rintro ⟨lt,hit⟩
      unfold lowerDiv at hit
      obtain ⟨d,hd,lo⟩ := (Finset.le_sup_iff (show ⊥ < n from pos)).mp hit.ge
      obtain rfl : d = n := le_antisymm ((Finset.le_sup (f := id) hd).trans hit.le) lo
      simp at hd
      obtain ⟨⟨⟨m,rfl⟩,_⟩,le⟩ := hd
      exact ⟨m, by simpa [pos] using And.intro le lt, rfl⟩
    · rintro ⟨m,⟨lo,hi⟩,rfl⟩
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact ⟨Nat.mul_lt_mul_of_pos_left hi pos, key r (by omega)⟩
  simpa [a,T,pos.ne',Nat.count_eq_card_filter_range,count,
    card_image_of_injective _ (mul_right_injective₀ pos.ne')] using
    Nat.nth_count (p := (lowerDiv · = n)) (key 11 le_rfl)
