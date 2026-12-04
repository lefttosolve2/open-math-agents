import OMAReductions.R_oeis_a263977_R1

-- Step oeis-a263977.R1.H1
-- Credit: @walterreade

namespace OeisA263977H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private def isPrime100k (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 317, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime100k_sound (n : ℕ) (hn : n ≤ 100000) (h : isPrime100k n = true) : n.Prime := by
  simp only [isPrime100k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt317 : n.minFac < 317 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt317 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private def witnesses : List ℕ :=
  [0, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 7, 0, 11, 0, 5, 0, 5, 0, 3, 0, 5, 0, 5, 0, 5, 0, 5, 0, 11, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 5, 0, 19, 0, 5, 0, 13, 0, 7, 0, 3, 0, 11, 0, 11, 0, 3, 0, 13, 0, 3, 0, 11, 0, 29, 0, 5, 0, 3, 0, 5, 0, 5, 0, 5, 0, 7, 0, 7, 0, 3, 0, 11, 0, 11, 0, 3, 0, 11, 0, 7, 0, 5, 0, 5, 0, 3, 0, 3, 0, 5, 0, 11, 0, 5, 0, 5, 0, 3, 0, 3, 0, 59, 0, 11, 0, 3, 0, 7, 0, 13, 0, 5, 0, 5, 0, 7, 0, 11, 0, 5, 0, 5, 0, 5, 0, 5, 0, 3, 0, 3, 0, 11, 0, 5, 0, 5, 0, 7, 0, 23, 0, 5, 0, 19, 0, 5, 0, 3, 0, 7, 0, 5, 0, 5, 0, 13, 0, 3, 0, 7, 0, 19, 0, 19, 0, 17, 0, 13, 0, 5, 0, 19, 0, 29, 0, 3, 0, 3, 0, 7, 0, 19, 0, 59, 0, 5, 0, 3, 0, 3, 0, 5, 0, 5, 0, 7, 0, 11, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 7, 0, 31, 0, 11, 0, 5, 0, 13, 0, 5, 0, 11, 0, 5, 0, 13, 0, 7, 0, 3, 0, 5, 0, 11, 0, 7, 0, 7, 0, 17, 0, 19, 0, 11, 0, 13, 0, 19, 0, 5, 0, 29, 0, 11, 0, 5, 0, 7, 0, 37, 0, 19, 0, 19, 0, 17, 0, 13, 0, 5, 0, 5, 0, 31, 0, 17, 0, 11, 0, 7, 0, 5, 0, 5, 0, 3, 0, 11]

private def checkAll : Bool :=
  (List.range 301).all (fun k =>
    if 0 < k && k % 2 == 0 then
      let p := witnesses.getD k 0
      p ≤ 100000 && k ^ 2 + p ^ 2 ≤ 100000 && isPrime100k p && isPrime100k (k ^ 2 + p ^ 2)
    else true)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA263977H1

theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := by
  intro k hle hk0 hev
  have hmod : k % 2 = 0 := Nat.even_iff.mp hev
  have h := List.all_eq_true.mp OeisA263977H1.checkAll_ok k (List.mem_range.mpr (by omega))
  have hcond : (decide (0 < k) && (k % 2 == 0)) = true := by simp [hk0, hmod]
  dsimp only at h
  rw [hcond] at h
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hb1, hb2⟩, hp1⟩, hp2⟩
  set p := OeisA263977H1.witnesses.getD k 0
  exact ⟨p, OeisA263977H1.isPrime100k_sound _ hb1 hp1,
    OeisA263977H1.isPrime100k_sound _ hb2 hp2⟩
