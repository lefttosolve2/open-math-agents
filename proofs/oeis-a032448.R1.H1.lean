import OMAReductions.R_oeis_a032448_R1

-- Step oeis-a032448.R1.H1
-- Credit: @walterreade

namespace OeisA032448H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def isPrime94000 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 307, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime94000_sound (n : ℕ) (hn : n ≤ 94000) (h : isPrime94000 n = true) : n.Prime := by
  simp only [isPrime94000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt307 : n.minFac < 307 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt307 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private def witnesses : List ℕ :=
  [0, 0, 3, 2, 0, 19, 0, 13, 0, 0, 0, 43, 0, 103, 0, 0, 0, 67, 0, 37, 0, 0, 0, 137, 0, 0, 0, 0, 0, 173, 0, 61, 0, 0, 0, 0, 0, 73, 0, 0, 0, 163, 0, 257, 0, 0, 0, 281, 0, 0, 0, 0, 0, 211, 0, 0, 0, 0, 0, 353, 0, 487, 0, 0, 0, 0, 0, 401, 0, 0, 0, 283, 0, 1021, 0, 0, 0, 0, 0, 157, 0, 0, 0, 331, 0, 0, 0, 0, 0, 1423, 0, 0, 0, 0, 0, 0, 0, 193, 0, 0, 0, 1009, 0, 617, 0, 0, 0, 641, 0, 653, 0, 0, 0, 677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 761, 0, 0, 0, 523, 0, 0, 0, 0, 0, 547, 0, 277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1489, 0, 1811, 0, 0, 0, 0, 0, 313, 0, 0, 0, 0, 0, 977, 0, 0, 0, 1669, 0, 0, 0, 0, 0, 691, 0, 0, 0, 0, 0, 1789, 0, 1447, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4201, 0, 1543, 0, 0, 0, 787, 0, 397, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1783, 0, 0, 0, 907, 0, 457, 0, 0, 0, 3727, 0, 0, 0, 0, 0, 1433, 0, 3373, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3011, 0, 0, 0, 0, 0, 3083, 0, 0, 0, 0, 0, 1051, 0, 0, 0, 0, 0, 1613, 0, 541, 0, 0, 0, 0, 0, 3323, 0, 0, 0, 1123, 0, 1697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1171, 0, 0, 0, 0, 0, 0, 0]

private def checkAll : Bool :=
  (List.range 301).all (fun p =>
    if smallPrimes.contains p then
      let q := witnesses.getD p 0
      q ≤ 94000 && isPrime94000 q && (q + 1) % p == 0 && q ≤ p ^ 2 - 1
    else true)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA032448H1

theorem OMA.solution : OMA.R_oeis_a032448_R1.H1 := by
  intro p hle hp
  have h := List.all_eq_true.mp OeisA032448H1.checkAll_ok p (List.mem_range.mpr (by omega))
  have hmem : OeisA032448H1.smallPrimes.contains p = true :=
    by rw [List.contains_eq_mem]; exact decide_eq_true (OeisA032448H1.smallPrimes_cover p (by omega) hp)
  dsimp only at h
  rw [hmem] at h
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hqb, hqp⟩, hmod⟩, hqle⟩
  exact ⟨OeisA032448H1.witnesses.getD p 0,
    OeisA032448H1.isPrime94000_sound _ hqb hqp,
    Nat.dvd_of_mod_eq_zero hmod, hqle⟩
