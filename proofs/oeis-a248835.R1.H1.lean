import OMAReductions.R_oeis_a248835_R1

-- Step oeis-a248835.R1.H1: hypothesis H1 of reduction oeis-a248835.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a248835_R1_H1

open OMA.S_oeis_a248835

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 24, q.Prime → q ∈ smallPrimes := by
  decide

private lemma prime_of_isPrimeB {n : ℕ} (hn : n < 24 * 24) (h : isPrimeB n = true) :
    n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hqlt : n.minFac < 24 := by nlinarith
  have hmem := smallPrimes_cover n.minFac hqlt hq
  rcases hall n.minFac hmem with hgt | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def witnessP : List ℕ := [0, 0, 3, 5, 5, 7, 7, 11, 11, 11, 11, 13, 13, 17, 17, 17, 17, 19, 19, 23, 23, 23, 23, 29, 29, 29, 29, 29, 29, 31, 31, 37, 37, 37, 37, 37, 37, 41, 41, 41, 41, 43, 43, 47, 47, 47, 47, 53, 53, 53, 53, 53, 53, 59, 59, 59, 59, 59, 59, 61, 61, 67, 67, 67, 67, 67, 67, 71, 71, 71, 71, 73, 73, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 89, 89, 89, 89, 89, 89, 97, 97, 97, 97, 97, 97, 97, 97, 101, 101, 101, 101, 103, 103, 107, 107, 107, 107, 109, 109, 113, 113, 113, 113, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 131, 131, 131, 131, 137, 137, 137, 137, 137, 137, 139, 139, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 151, 151, 157, 157, 157, 157, 157, 157, 163, 163, 163, 163, 163, 163, 167, 167, 167, 167, 173, 173, 173, 173, 173, 173, 179, 179, 179, 179, 179, 179, 181, 181, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 193, 193, 197, 197, 197, 197, 199, 199, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 227, 227, 227, 227, 229, 229, 233, 233, 233, 233, 239, 239, 239, 239, 239, 239, 241, 241, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 257, 257, 257, 257, 257, 257, 263, 263, 263, 263, 263, 263, 269, 269, 269, 269, 269, 269, 271, 271, 277, 277, 277, 277, 277, 277, 281, 281, 281, 281, 283, 283, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 311, 311, 311, 311, 313, 313, 317, 317, 317, 317, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 337, 337, 337, 337, 337, 337, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 349, 349, 353, 353, 353, 353, 359, 359, 359, 359, 359, 359, 367, 367, 367, 367, 367, 367, 367, 367, 373, 373, 373, 373, 373, 373, 379, 379, 379, 379, 379, 379, 383, 383, 383, 383, 389, 389, 389, 389, 389, 389, 397, 397, 397, 397, 397, 397, 397, 397, 401, 401, 401, 401, 409, 409, 409, 409, 409, 409, 409, 409, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 421, 421, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 433, 433, 439, 439, 439, 439, 439, 439, 443, 443, 443, 443, 449, 449, 449, 449, 449, 449, 457, 457, 457, 457, 457, 457, 457, 457, 461, 461, 461, 461, 463, 463, 467, 467, 467, 467, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 487, 487, 487, 487, 487, 487, 487, 487, 491, 491, 491, 491, 499, 499, 499, 499, 499, 499, 499, 499, 503, 503]

private def checkOne (n : ℕ) : Bool :=
  let p := witnessP.getD n 0
  p < 24 * 24 && isPrimeB p && n < p &&
    (List.range (p - n + 1)).all (fun d => d == 0 || n % d != 0 || d * d < n)

private lemma checkAll : (List.range 499).all (fun i => checkOne (i + 2)) = true := by
  decide +kernel

theorem h1 : OMA.R_oeis_a248835_R1.H1 := by
  intro n hn1 hn500
  have hck : checkOne n = true := by
    have hall := List.all_eq_true.mp checkAll (n - 2) (List.mem_range.mpr (by omega))
    rwa [show n - 2 + 2 = n by omega] at hall
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hck
  obtain ⟨⟨⟨hplt, hpB⟩, hnp⟩, hnodiv⟩ := hck
  refine ⟨witnessP.getD n 0, prime_of_isPrimeB hplt hpB, hnp, ?_⟩
  unfold a A033677
  set S : Set ℕ := {d : ℕ | d ∣ n ∧ n ≤ d ^ 2}
  have hne : S.Nonempty := ⟨n, dvd_refl n, by nlinarith⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨hdvd, hsq⟩ := hmem
  have hgt : witnessP.getD n 0 - n < sInf S := by
    by_contra hle
    push Not at hle
    have hmemr : sInf S ∈ List.range (witnessP.getD n 0 - n + 1) :=
      List.mem_range.mpr (by omega)
    rcases hnodiv (sInf S) hmemr with (hz | hmod) | hlt
    · rw [hz] at hsq
      omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
    · rw [pow_two] at hsq
      omega
  omega

end OMA.P_oeis_a248835_R1_H1

theorem OMA.solution : OMA.R_oeis_a248835_R1.H1 :=
  OMA.P_oeis_a248835_R1_H1.h1
