import OMAReductions.R_OeisA237720_conjecture_1_R2_H1_R1
import Mathlib

namespace A237720SmallGaps

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0)

private theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  have checked : 2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0 :=
    of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨checked.1, ?_⟩
  intro d hlo hhi hdvd
  rcases checked.2 ⟨d, Nat.lt_succ_of_le hhi⟩ with small | remainder
  · exact (Nat.not_lt_of_ge hlo) small
  · exact remainder (Nat.mod_eq_zero_of_dvd hdvd)

private def step (gap : ℕ) (state : Option ℕ) (p : ℕ) : Option ℕ :=
  match state with
  | none => none
  | some lo =>
      if trialPrime p = true ∧ p ≤ lo ∧ lo ≤ p + gap then some (p + gap + 1) else none

private theorem fold_none (gap : ℕ) (ps : List ℕ) : ps.foldl (step gap) none = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

private theorem chain_sound (gap : ℕ) (ps : List ℕ) (lo hi x : ℕ)
    (h : ps.foldl (step gap) (some lo) = some hi) (hlo : lo ≤ x) (hhi : x < hi) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + gap := by
  induction ps generalizing lo with
  | nil => simp at h; omega
  | cons p ps ih =>
      simp only [List.foldl_cons, step] at h
      split at h
      next valid =>
        obtain ⟨hp, hpl, _⟩ := valid
        by_cases hx : x ≤ p + gap
        · exact ⟨p, trialPrime_sound hp, hpl.trans hlo, hx⟩
        · exact ih _ h (by omega)
      next => simp [fold_none] at h

private def chunk1024_2 : List ℕ := [
  2, 23, 43, 61, 79, 97, 113, 131, 151, 167, 181, 199,
  211, 229, 241, 257, 277, 293, 313, 331, 349, 367, 383, 401,
  421, 439, 457, 467, 487, 503, 523, 541, 557, 577, 593, 613,
  631, 647, 661, 677]

private theorem check1024_2 :
    chunk1024_2.foldl (step 20) (some 2) = some 698 := by
  decide +kernel

private def chunk1024_698 : List ℕ := [
  691, 709, 727, 743, 761, 773, 787, 797, 811, 829, 839, 859,
  877, 887, 907, 919, 937, 953, 971, 991, 1009]

private theorem check1024_698 :
    chunk1024_698.foldl (step 20) (some 698) = some 1030 := by
  decide +kernel

private theorem cover1024 : ∀ x : ℕ, 2 ≤ x → x ≤ 1024 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 20 := by
  intro x hlo hhi
  rcases lt_or_ge x 698 with h | h
  · exact chain_sound 20 chunk1024_2 2 698 x check1024_2 (by omega) h
  exact chain_sound 20 chunk1024_698 698 1030 x check1024_698 (by omega) (by omega)

private def chunk10000_2 : List ℕ := [
  2, 43, 83, 113, 151, 191, 229, 269, 307, 347, 383, 421,
  461, 499, 523, 563, 601, 641, 677, 709, 743, 773, 811, 839,
  877, 911, 947, 983, 1021, 1061, 1097, 1129, 1163, 1201, 1237, 1277,
  1307, 1327, 1367, 1399]

private theorem check10000_2 :
    chunk10000_2.foldl (step 40) (some 2) = some 1440 := by
  decide +kernel

private def chunk10000_1440 : List ℕ := [
  1439, 1471, 1511, 1549, 1583, 1621, 1657, 1697, 1733, 1759, 1789, 1823,
  1861, 1901, 1933, 1973, 2011, 2039, 2069, 2099, 2137, 2161, 2179, 2213,
  2251, 2287, 2311, 2351, 2389, 2423, 2459, 2477, 2503, 2543, 2579, 2617,
  2657, 2693, 2731, 2767]

private theorem check10000_1440 :
    chunk10000_1440.foldl (step 40) (some 1440) = some 2808 := by
  decide +kernel

private def chunk10000_2808 : List ℕ := [
  2803, 2843, 2879, 2917, 2957, 2971, 3011, 3049, 3089, 3121, 3137, 3169,
  3209, 3229, 3259, 3299, 3331, 3371, 3407, 3433, 3469, 3499, 3539, 3571,
  3607, 3643, 3677, 3709, 3739, 3779, 3803, 3833, 3863, 3889, 3929, 3967,
  4007, 4027, 4057, 4093]

private theorem check10000_2808 :
    chunk10000_2808.foldl (step 40) (some 2808) = some 4134 := by
  decide +kernel

private def chunk10000_4134 : List ℕ := [
  4133, 4159, 4177, 4217, 4253, 4289, 4327, 4363, 4397, 4423, 4463, 4493,
  4523, 4561, 4597, 4637, 4673, 4703, 4733, 4759, 4799, 4831, 4871, 4909,
  4943, 4973, 5011, 5051, 5087, 5119, 5153, 5189, 5227, 5261, 5297, 5333,
  5351, 5387, 5419, 5449]

private theorem check10000_4134 :
    chunk10000_4134.foldl (step 40) (some 4134) = some 5490 := by
  decide +kernel

private def chunk10000_5490 : List ℕ := [
  5483, 5521, 5557, 5591, 5623, 5659, 5693, 5717, 5749, 5783, 5821, 5861,
  5897, 5927, 5953, 5987, 6011, 6047, 6079, 6113, 6151, 6173, 6211, 6247,
  6287, 6323, 6361, 6397, 6427, 6451, 6491, 6529, 6569, 6607, 6637, 6673,
  6709, 6737, 6763, 6803]

private theorem check10000_5490 :
    chunk10000_5490.foldl (step 40) (some 5490) = some 6844 := by
  decide +kernel

private def chunk10000_6844 : List ℕ := [
  6841, 6871, 6911, 6949, 6983, 7019, 7057, 7079, 7109, 7129, 7159, 7193,
  7229, 7253, 7283, 7321, 7351, 7369, 7393, 7433, 7459, 7499, 7537, 7577,
  7607, 7643, 7681, 7717, 7757, 7793, 7829, 7867, 7907, 7937, 7963, 7993,
  8017, 8053, 8093, 8123]

private theorem check10000_6844 :
    chunk10000_6844.foldl (step 40) (some 6844) = some 8164 := by
  decide +kernel

private def chunk10000_8164 : List ℕ := [
  8161, 8191, 8231, 8269, 8297, 8329, 8369, 8389, 8429, 8467, 8501, 8539,
  8573, 8609, 8647, 8681, 8719, 8753, 8783, 8821, 8861, 8893, 8933, 8971,
  9011, 9049, 9067, 9103, 9137, 9173, 9209, 9241, 9281, 9319, 9349, 9377,
  9413, 9439, 9479, 9511]

private theorem check10000_8164 :
    chunk10000_8164.foldl (step 40) (some 8164) = some 9552 := by
  decide +kernel

private def chunk10000_9552 : List ℕ := [
  9551, 9587, 9623, 9661, 9697, 9733, 9769, 9803, 9839, 9871, 9907, 9941,
  9973]

private theorem check10000_9552 :
    chunk10000_9552.foldl (step 40) (some 9552) = some 10014 := by
  decide +kernel

private theorem cover10000 : ∀ x : ℕ, 2 ≤ x → x ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 40 := by
  intro x hlo hhi
  rcases lt_or_ge x 1440 with h | h
  · exact chain_sound 40 chunk10000_2 2 1440 x check10000_2 (by omega) h
  rcases lt_or_ge x 2808 with h | h
  · exact chain_sound 40 chunk10000_1440 1440 2808 x check10000_1440 (by omega) h
  rcases lt_or_ge x 4134 with h | h
  · exact chain_sound 40 chunk10000_2808 2808 4134 x check10000_2808 (by omega) h
  rcases lt_or_ge x 5490 with h | h
  · exact chain_sound 40 chunk10000_4134 4134 5490 x check10000_4134 (by omega) h
  rcases lt_or_ge x 6844 with h | h
  · exact chain_sound 40 chunk10000_5490 5490 6844 x check10000_5490 (by omega) h
  rcases lt_or_ge x 8164 with h | h
  · exact chain_sound 40 chunk10000_6844 6844 8164 x check10000_6844 (by omega) h
  rcases lt_or_ge x 9552 with h | h
  · exact chain_sound 40 chunk10000_8164 8164 9552 x check10000_8164 (by omega) h
  exact chain_sound 40 chunk10000_9552 9552 10014 x check10000_9552 (by omega) (by omega)

end A237720SmallGaps

theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R2_H1_R1.H1 :=
  ⟨A237720SmallGaps.cover1024, A237720SmallGaps.cover10000⟩
