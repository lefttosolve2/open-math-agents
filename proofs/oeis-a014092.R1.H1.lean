import OMAReductions.R_oeis_a014092_R1

-- Step oeis-a014092.R1.H1
-- Credit: @walterreade

open OMA.S_oeis_a014092

namespace OeisA014092H1

private def isPrime400 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19].all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 23, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ) := by decide +kernel

private lemma isPrime400_sound (n : ℕ) (hn : n ≤ 400) (h : isPrime400 n = true) : n.Prime := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt23 : n.minFac < 23 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt23 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def witnesses : List ℕ :=
  [0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 13, 0, 3, 0, 5, 0, 7, 0, 23, 0, 11, 0, 13, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0, 11, 0, 13, 0, 31, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 29, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3]

private def checkAll : Bool :=
  (List.range 401).all (fun n =>
    if 2 < n && n % 2 == 0 then
      let p := witnesses.getD n 0
      p ≤ n && isPrime400 p && isPrime400 (n - p)
    else true)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA014092H1

theorem OMA.solution : OMA.R_oeis_a014092_R1.H1 := by
  intro n hle hgt hnot
  by_contra hnodd
  have heven : n % 2 = 0 := by
    rw [Nat.odd_iff] at hnodd; omega
  have h := List.all_eq_true.mp OeisA014092H1.checkAll_ok n (List.mem_range.mpr (by omega))
  have hcond : (decide (2 < n) && (n % 2 == 0)) = true := by simp [hgt, heven]
  dsimp only at h
  rw [hcond] at h
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpn, hp⟩, hq⟩
  set p := OeisA014092H1.witnesses.getD n 0
  have hp' : p.Prime := OeisA014092H1.isPrime400_sound p (by omega) hp
  have hq' : (n - p).Prime := OeisA014092H1.isPrime400_sound (n - p) (by omega) hq
  exact hnot p (n - p) hp' hq' (by omega)
