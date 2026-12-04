import OMAReductions.R_oeis_a338489_R1

-- Step oeis-a338489.R1.H1: hypothesis H1 of reduction oeis-a338489.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a338489_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 32, q.Prime → q ∈ smallPrimes := by decide

private lemma prime_of_isPrimeB {n : ℕ} (hn : n < 32 * 32) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
  have hqlt : n.minFac < 32 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover n.minFac hqlt hq) with hgt | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def factMod : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => ((n + 1) * factMod n p) % p

private lemma factMod_eq (n p : ℕ) : factMod n p = n.factorial % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * a) % m else sq

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp
    · have hne : (e == 0) = false := beq_false_of_ne (by omega)
      rw [hne, if_neg (by decide)]
      have hdiv : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      dsimp only
      rw [powModFuel_eq fuel a (e / 2) m hdiv]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · rw [if_pos (by simp [hodd]), Nat.mod_mul_mod, ← pow_succ]; congr 2; omega
      · rw [if_neg (by simp [hodd])]; congr 2; omega

private def powMod (a e m : ℕ) : ℕ := powModFuel 12 a e m

private lemma not_isSquare_of_euler {m p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hplt : p < 32 * 32)
    (heuler : powMod (m % p) ((p - 1) / 2) p = p - 1) : ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2div : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hcast : ((r * r : ℕ) : ZMod p) ^ ((p - 1) / 2) = ((p - 1 : ℕ) : ZMod p) := by
    rw [powMod, powModFuel_eq 12 _ _ _ (by omega), ← Nat.pow_mod] at heuler
    have h1 : ((r * r) ^ ((p - 1) / 2)) % p = (p - 1) % p := by
      rw [heuler, Nat.mod_eq_of_lt (by omega)]
    have hz := (ZMod.natCast_eq_natCast_iff' ((r * r) ^ ((p - 1) / 2)) (p - 1) p).mpr h1
    simpa [Nat.cast_pow] using hz
  have hpow : ((r * r : ℕ) : ZMod p) ^ ((p - 1) / 2) = (r : ZMod p) ^ (p - 1) := by
    push_cast
    rw [← pow_two, ← pow_mul, h2div]
  rw [hpow] at hcast
  have hneg1 : ((p - 1 : ℕ) : ZMod p) ≠ 0 ∧ ((p - 1 : ℕ) : ZMod p) ≠ 1 := by
    constructor
    · intro h0
      have hd := (ZMod.natCast_eq_zero_iff (p - 1) p).mp h0
      have := Nat.le_of_dvd (by omega) hd
      omega
    · intro h1
      have hm := (ZMod.natCast_eq_natCast_iff' (p - 1) 1 p).mp (by simpa using h1)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      omega
  by_cases hr : (r : ZMod p) = 0
  · rw [hr, zero_pow (by omega)] at hcast
    exact hneg1.1 hcast.symm
  · have hflt : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr
    rw [hflt] at hcast
    exact hneg1.2 hcast.symm

private def witnessP : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 13, 19, 17, 19, 17, 23, 19, 23, 23, 29, 31, 29, 31, 29, 29, 31, 37, 37, 31, 37, 37, 41, 41, 41, 41, 47, 41, 61, 41, 47, 53, 53, 47, 53, 47, 59, 59, 53, 53, 59, 71, 61, 59, 71, 59, 61, 59, 89, 61, 73, 73, 73, 79, 73, 73, 71, 71, 73, 79, 103, 73, 79, 79, 83, 83, 83, 83, 103, 83, 89, 83, 89, 89, 97, 89, 101, 89, 101, 97, 97, 103, 97, 107, 101, 97, 109, 101, 103, 101, 107, 103, 107, 107, 131, 127, 127, 113, 113, 113, 131, 131, 149, 127, 127, 127, 137, 127, 127, 131, 137, 127, 131, 131, 139, 131, 137, 131, 151, 131, 151, 137, 137, 137, 139, 149, 149, 139, 149, 149, 149, 157, 149, 151, 149, 149, 163, 157, 157, 167, 157, 157, 157, 163, 167, 157, 173, 167, 167, 167, 167, 173, 191, 167, 179, 167, 179, 211, 179, 173, 179, 173, 181, 179, 179, 179, 181, 191, 197, 181, 193, 197, 193, 191, 211, 197, 191, 191, 211, 197, 199, 223, 197, 197, 199, 227, 211, 199, 229, 211, 239, 223, 229, 223, 211, 223, 239, 223, 223, 223, 223, 229, 241, 223, 227, 223, 227, 223, 223, 229, 227, 223, 233, 227, 229, 227, 257, 229, 233, 233, 239, 239, 251, 241, 239, 239, 241, 263, 251, 241, 263, 251, 263, 251, 263, 251, 263, 251, 269, 251, 271, 257, 263, 257, 271, 257, 263, 277, 263, 263, 271, 269, 269, 283, 271, 269, 271, 269, 277, 271, 277, 277, 283, 281, 281, 281, 281, 281, 283, 293, 293, 283, 307, 313, 313, 293, 311, 313, 311, 293, 307, 293, 307, 311, 311, 307, 307, 307, 347, 311, 311, 337, 307, 313, 313, 307, 313, 311, 313, 311, 331, 313, 317, 317, 331, 337, 331, 331, 337, 331, 331, 331, 331, 331, 331, 347, 347, 337, 337, 349, 337, 347, 379, 347, 347, 347, 353, 349, 347, 349, 347, 347, 347, 347, 349, 359, 359, 349, 359, 353, 359, 353, 379, 367, 359, 359, 367, 367, 367, 367, 373, 367, 367, 379, 389, 367, 373, 373, 383, 383, 379, 383, 379, 389, 383, 389, 383, 389, 389, 383, 397, 383, 389, 401, 389, 389, 397, 401, 397, 397, 397, 397, 397, 409, 401, 397, 401, 401, 419, 409, 421, 419, 461, 421, 409, 419, 421, 409, 419, 419, 439, 421, 433, 419, 433, 419, 443, 419, 431, 433, 431, 431, 431, 431, 457, 443, 431, 431, 433, 439, 439, 433, 439, 439, 439, 467, 443, 439, 443, 443, 449, 491, 449, 449, 449, 449, 487, 457, 457, 463, 457, 463, 461, 461, 461, 463, 467, 461, 487, 461, 467, 467, 479, 467, 479, 467, 479, 479, 479, 479, 479, 487, 499, 491, 499, 479, 491, 479, 491, 487, 499, 487, 491, 509, 509, 491, 491, 491, 499, 499, 557, 521, 499, 503, 503, 521, 503, 547, 521, 503, 521, 503, 509, 523, 521, 509, 521, 509, 521, 523, 523, 523, 521, 521, 521, 521, 557, 521, 523, 521, 563, 523, 547, 541, 541, 547, 541, 541, 541, 541, 541, 547, 557, 557, 563, 541, 547, 557, 547, 547, 557, 557, 571, 557, 557, 563, 569, 557, 563, 557, 607, 569, 557, 557, 577, 563, 563, 563, 571, 563, 569, 563, 569, 569, 569, 569, 577, 577, 599, 587, 577, 587, 577, 599, 593, 577, 593, 587, 587, 599, 587, 587, 593, 587, 601, 587, 601, 593, 601, 593, 599, 593, 601, 607, 599, 599, 601, 617, 613, 601, 613, 607, 607, 617, 613, 607, 613, 613, 617, 641, 631, 617, 617, 617, 619, 641, 631, 619, 647, 641, 643, 647, 643, 641, 631, 631, 647, 643, 659, 653, 641, 659, 643, 647, 641, 641, 641, 641, 643, 653, 647, 643, 653, 647, 653, 647, 659, 677, 653, 653, 677, 659, 661, 659, 659, 659, 661, 683, 683, 661, 673, 719, 701, 683, 673, 673, 673, 677, 677, 677, 691, 691, 683, 677, 683, 677, 683, 683, 683, 683, 691, 691, 691, 691, 691, 701, 691, 709, 709, 691, 701, 709, 709, 701, 701, 709, 701, 701, 739, 739, 709, 719, 733, 709, 739, 743, 733, 719, 727, 733, 727, 719, 739, 733, 727, 719, 739, 719, 727, 743, 739, 727, 727, 733, 739, 727, 733, 733, 733, 739, 769, 733, 739, 743, 751, 751, 743, 769, 743, 743, 757, 761, 751, 773, 751, 751, 757, 821, 757, 769, 757, 757, 769, 769, 761, 761, 769, 761, 769, 761, 773, 787, 773, 787, 769, 773, 787, 769, 797, 773, 787, 773, 787, 809, 829, 787, 797, 811, 787, 787, 797, 809, 787, 797, 797, 787, 811, 809, 797, 811, 809, 821, 809, 797, 809, 797, 809, 811, 809, 809, 811, 823, 809, 809, 809, 809, 811, 823, 827, 811, 821, 827, 823, 821, 821, 823, 821, 821, 839, 827, 827, 827, 827, 827, 829, 853, 853, 829, 839, 877, 857, 839, 853, 859, 919, 839, 853, 839, 853, 853, 853, 857, 853, 853, 853, 853, 853, 853, 853, 863, 877, 853, 859, 857, 859, 857, 863, 859, 863, 863, 881, 877, 877, 877, 887, 881, 877, 883, 877, 877, 877, 877, 881, 883, 881, 881, 911, 881, 937, 881, 887, 929, 911, 887, 907, 887, 907, 919, 937, 907, 907, 929, 907, 911, 907, 907, 907, 911, 907, 911, 911, 911, 911, 941, 919, 929, 911, 911, 941, 919, 953, 919, 919, 919, 937, 941, 929, 937, 929, 937, 929, 947, 929, 929, 941, 929, 937, 929, 947, 937, 937, 941, 937, 967, 941, 937, 947, 941, 953, 941, 947, 947, 947, 947, 977, 967, 967, 953, 953, 953, 971, 971, 967, 967, 967, 1021, 967, 967, 967, 971, 971, 967, 977, 971, 991, 971, 977, 971, 997, 971, 997, 977, 977, 977, 983, 983, 983, 991, 991, 983, 997, 983, 1009, 991, 991, 991, 1009, 997, 997, 1009, 997, 997, 997, 1013, 1013, 997, 1009, 1009, 1009, 1019]

private def checkOne (n : ℕ) : Bool :=
  let p := witnessP.getD n 0
  2 < p && p < 32 * 32 && isPrimeB p &&
    powMod ((8 * factMod n p + 1) % p) ((p - 1) / 2) p == p - 1

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkOne (lo + i))

private lemma checkChunk0 : checkRange 11 100 = true := by decide +kernel
private lemma checkChunk1 : checkRange 111 100 = true := by decide +kernel
private lemma checkChunk2 : checkRange 211 100 = true := by decide +kernel
private lemma checkChunk3 : checkRange 311 100 = true := by decide +kernel
private lemma checkChunk4 : checkRange 411 100 = true := by decide +kernel
private lemma checkChunk5 : checkRange 511 100 = true := by decide +kernel
private lemma checkChunk6 : checkRange 611 100 = true := by decide +kernel
private lemma checkChunk7 : checkRange 711 100 = true := by decide +kernel
private lemma checkChunk8 : checkRange 811 100 = true := by decide +kernel
private lemma checkChunk9 : checkRange 911 90 = true := by decide +kernel

private lemma checkOne_true (n : ℕ) (hn11 : 11 ≤ n) (hn1000 : n ≤ 1000) : checkOne n = true := by
  if h0 : n < 111 then
    have := List.all_eq_true.mp checkChunk0 (n - 11) (List.mem_range.mpr (by omega))
    rwa [show 11 + (n - 11) = n by omega] at this
  else if h1 : n < 211 then
    have := List.all_eq_true.mp checkChunk1 (n - 111) (List.mem_range.mpr (by omega))
    rwa [show 111 + (n - 111) = n by omega] at this
  else if h2 : n < 311 then
    have := List.all_eq_true.mp checkChunk2 (n - 211) (List.mem_range.mpr (by omega))
    rwa [show 211 + (n - 211) = n by omega] at this
  else if h3 : n < 411 then
    have := List.all_eq_true.mp checkChunk3 (n - 311) (List.mem_range.mpr (by omega))
    rwa [show 311 + (n - 311) = n by omega] at this
  else if h4 : n < 511 then
    have := List.all_eq_true.mp checkChunk4 (n - 411) (List.mem_range.mpr (by omega))
    rwa [show 411 + (n - 411) = n by omega] at this
  else if h5 : n < 611 then
    have := List.all_eq_true.mp checkChunk5 (n - 511) (List.mem_range.mpr (by omega))
    rwa [show 511 + (n - 511) = n by omega] at this
  else if h6 : n < 711 then
    have := List.all_eq_true.mp checkChunk6 (n - 611) (List.mem_range.mpr (by omega))
    rwa [show 611 + (n - 611) = n by omega] at this
  else if h7 : n < 811 then
    have := List.all_eq_true.mp checkChunk7 (n - 711) (List.mem_range.mpr (by omega))
    rwa [show 711 + (n - 711) = n by omega] at this
  else if h8 : n < 911 then
    have := List.all_eq_true.mp checkChunk8 (n - 811) (List.mem_range.mpr (by omega))
    rwa [show 811 + (n - 811) = n by omega] at this
  else
    have := List.all_eq_true.mp checkChunk9 (n - 911) (List.mem_range.mpr (by omega))
    rwa [show 911 + (n - 911) = n by omega] at this

theorem h1 : OMA.R_oeis_a338489_R1.H1 := by
  intro n hn11 hn1000
  have hck := checkOne_true n hn11 hn1000
  dsimp only [checkOne] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨⟨hp2, hplt⟩, hpB⟩, heuler⟩ := hck
  set p := witnessP.getD n 0
  have hmod : (8 * factMod n p + 1) % p = (8 * n.factorial + 1) % p := by
    rw [factMod_eq, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  rw [hmod] at heuler
  exact not_isSquare_of_euler (prime_of_isPrimeB hplt hpB) hp2 hplt heuler

end OMA.P_oeis_a338489_R1_H1

theorem OMA.solution : OMA.R_oeis_a338489_R1.H1 :=
  OMA.P_oeis_a338489_R1_H1.h1
