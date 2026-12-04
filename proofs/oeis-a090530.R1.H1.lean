import OMAReductions.R_oeis_a090530_R1

-- Step oeis-a090530.R1.H1
-- Credit: @walterreade

namespace OeisA090530H1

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
  [0, 0, 4, 6, 0, 30, 0, 42, 0, 0, 0, 198, 0, 312, 0, 0, 0, 102, 0, 228, 0, 0, 0, 138, 0, 0, 0, 0, 0, 348, 0, 1302, 0, 0, 0, 0, 0, 1998, 0, 0, 0, 1230, 0, 1032, 0, 0, 0, 282, 0, 0, 0, 0, 0, 6360, 0, 0, 0, 0, 0, 1062, 0, 15738, 0, 0, 0, 0, 0, 1608, 0, 0, 0, 1278, 0, 6132, 0, 0, 0, 0, 0, 10428, 0, 0, 0, 4482, 0, 0, 0, 0, 0, 4272, 0, 0, 0, 0, 0, 0, 0, 11058, 0, 0, 0, 4242, 0, 618, 0, 0, 0, 642, 0, 5232, 0, 0, 0, 2712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18288, 0, 0, 0, 3930, 0, 0, 0, 0, 0, 822, 0, 1668, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1788, 0, 11778, 0, 0, 0, 0, 0, 3768, 0, 0, 0, 0, 0, 5868, 0, 0, 0, 5010, 0, 0, 0, 0, 0, 9342, 0, 0, 0, 0, 0, 23628, 0, 3258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17190, 0, 6948, 0, 0, 0, 13002, 0, 3582, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6690, 0, 0, 0, 27240, 0, 6870, 0, 0, 0, 8388, 0, 0, 0, 0, 0, 10038, 0, 4338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4518, 0, 0, 0, 0, 0, 13878, 0, 0, 0, 0, 0, 22092, 0, 0, 0, 0, 0, 16140, 0, 3252, 0, 0, 0, 0, 0, 58170, 0, 0, 0, 3372, 0, 1698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17580, 0, 0, 0, 0, 0, 0, 0]

private def checkAll : Bool :=
  (List.range 301).all (fun p =>
    if smallPrimes.contains p then
      let k := witnesses.getD p 0
      0 < k && k % p == 0 && k - 1 ≤ 100000 && k + 1 ≤ 100000 &&
      isPrime100k (k - 1) && isPrime100k (k + 1)
    else true)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA090530H1

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  intro p hle hp
  have h := List.all_eq_true.mp OeisA090530H1.checkAll_ok p (List.mem_range.mpr (by omega))
  have hmem : OeisA090530H1.smallPrimes.contains p = true := by
    rw [List.contains_eq_mem]; exact decide_eq_true (OeisA090530H1.smallPrimes_cover p (by omega) hp)
  dsimp only at h
  rw [hmem] at h
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hk0, hmod⟩, hb1⟩, hb2⟩, hp1⟩, hp2⟩
  set k := OeisA090530H1.witnesses.getD p 0
  exact ⟨k, hk0, Nat.dvd_of_mod_eq_zero hmod,
    OeisA090530H1.isPrime100k_sound _ hb1 hp1,
    OeisA090530H1.isPrime100k_sound _ hb2 hp2⟩
