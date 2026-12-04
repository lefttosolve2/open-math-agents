import OMAReductions.R_oeis_a063793_R1

-- Step oeis-a063793.R1.H1: hypothesis H1 of reduction oeis-a063793.R1
-- Credit: @walterreade

namespace OeisA063793R1H1

private def qTab : List ℕ :=
  [0, 0, 0, 7, 0, 23, 0, 89, 0, 0, 0, 199, 0, 113, 0, 0, 0, 523, 0, 887, 0, 0, 0, 1669, 0, 0, 0, 0, 0, 4297, 0, 5591, 0, 0, 0, 0, 0, 30593, 0, 0, 0, 16141, 0, 15683, 0, 0, 0, 28229, 0, 0, 0, 0, 0, 35617, 0, 0, 0, 0, 0, 43331, 0, 34061, 0, 0, 0, 0, 0, 134513, 0, 0, 0, 31397, 0, 404597, 0, 0, 0, 0, 0, 542603, 0, 0, 0, 461717, 0, 0, 0, 0, 0, 404851, 0, 0, 0, 0, 0, 0, 0, 604073, 0, 0, 0]

private def kTab : List ℕ :=
  [0, 0, 0, 3, 0, 4, 0, 6, 0, 0, 0, 8, 0, 7, 0, 0, 0, 13, 0, 16, 0, 0, 0, 22, 0, 0, 0, 0, 0, 34, 0, 38, 0, 0, 0, 0, 0, 89, 0, 0, 0, 65, 0, 64, 0, 0, 0, 85, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 105, 0, 93, 0, 0, 0, 0, 0, 184, 0, 0, 0, 90, 0, 319, 0, 0, 0, 0, 0, 369, 0, 0, 0, 341, 0, 0, 0, 0, 0, 319, 0, 0, 0, 0, 0, 0, 0, 390, 0, 0, 0]

private def noOddDiv (n : ℕ) : ℕ → Bool
  | 0 => n % 2 != 0
  | k + 1 => (decide (n ≤ 2 * k + 3) || n % (2 * k + 3) != 0) && noOddDiv n k

private lemma noOddDiv_two {n k : ℕ} (h : noOddDiv n k = true) : ¬ (2 ∣ n) := by
  induction k with
  | zero =>
    simp only [noOddDiv, bne_iff_ne, ne_eq] at h
    intro hd; exact h (Nat.mod_eq_zero_of_dvd hd)
  | succ k ih =>
    simp only [noOddDiv, Bool.and_eq_true] at h
    exact ih h.2

private lemma noOddDiv_odd {n k j : ℕ} (h : noOddDiv n k = true) (hj : j < k)
    (hlt : 2 * j + 3 < n) : ¬ (2 * j + 3 ∣ n) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [noOddDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
    · exact ih h.2 hlt'
    · rcases h.1 with hle | hmod
      · omega
      · intro hd; exact hmod (Nat.mod_eq_zero_of_dvd hd)

private lemma prime_of_noOddDiv {n k : ℕ} (hn : 3 ≤ n) (hsq : n < (2 * k + 3) ^ 2)
    (h : noOddDiv n k = true) : n.Prime := by
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 2 * k + 3 := by nlinarith
  have hm_lt_n : n.minFac < n := by have := hm_prime.two_le; nlinarith
  have hm_ne2 : n.minFac ≠ 2 := by
    intro h2; rw [h2] at hm_dvd; exact noOddDiv_two h hm_dvd
  have hm_ge3 : 3 ≤ n.minFac := by
    have := hm_prime.two_le; omega
  have hm_odd : n.minFac % 2 = 1 := by
    rcases hm_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hm_ne2
    · exact hodd
  have hj : (n.minFac - 3) / 2 < k := by omega
  have heq : 2 * ((n.minFac - 3) / 2) + 3 = n.minFac := by omega
  have hnd := noOddDiv_odd h hj (by omega)
  rw [heq] at hnd
  exact hnd hm_dvd

private def hasSmallDivFrom (r d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if d < r && r % d == 0 then true else hasSmallDivFrom r (d + 1) fuel

private lemma not_prime_of_hasSmallDivFrom {r d fuel : ℕ} (hd : 2 ≤ d)
    (h : hasSmallDivFrom r d fuel = true) : ¬ r.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasSmallDivFrom] at h
  | succ fuel ih =>
    simp only [hasSmallDivFrom] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hc.2) with h1 | h2 <;> omega
    · exact ih (by omega) h

private def checkInterior (q : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => hasSmallDivFrom (q + m + 1) 2 780 && checkInterior q m

private lemma checkInterior_spec {q len : ℕ} (h : checkInterior q len = true) :
    ∀ r, q < r → r < q + len + 1 → ¬ r.Prime := by
  induction len with
  | zero => intro r h1 h2; omega
  | succ m ih =>
    simp only [checkInterior, Bool.and_eq_true] at h
    intro r h1 h2
    by_cases hr : r = q + m + 1
    · subst hr; exact not_prime_of_hasSmallDivFrom (by omega) h.1
    · exact ih h.2 r h1 (by omega)

private def checkOne (p : ℕ) : Bool :=
  if decide p.Prime && p != 2 then
    let q := qTab.getD p 0
    let k := kTab.getD p 0
    (3 ≤ q) && (q < (2 * k + 3) ^ 2) && noOddDiv q k &&
    (q + p + 1 < (2 * k + 3) ^ 2) && noOddDiv (q + p + 1) k &&
    checkInterior q p
  else true

private lemma checkAll : (List.range 101).all checkOne = true := by
  decide +kernel

end OeisA063793R1H1

theorem OMA.solution : OMA.R_oeis_a063793_R1.H1 := by
  intro p hle hp hne2
  have h1 := List.all_eq_true.mp OeisA063793R1H1.checkAll p (List.mem_range.mpr (by omega))
  simp only [OeisA063793R1H1.checkOne, hp, decide_true, Bool.true_and, bne_iff_ne, ne_eq, hne2,
    not_false_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨⟨⟨hq3, hqsq⟩, hqno⟩, hqpsq⟩, hqpno⟩, hint⟩
  refine ⟨OeisA063793R1H1.qTab.getD p 0, ?_, ?_, ?_⟩
  · exact OeisA063793R1H1.prime_of_noOddDiv hq3 hqsq hqno
  · exact OeisA063793R1H1.prime_of_noOddDiv (by omega) hqpsq hqpno
  · exact OeisA063793R1H1.checkInterior_spec hint
