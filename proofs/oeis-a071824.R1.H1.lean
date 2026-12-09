import OMAReductions.R_oeis_a071824_R1
import Mathlib

-- Assembled by the team lead from teammate DONE notes on the desk (Left to Solve teamwork rules).
-- The lemmas in sections Start and End are @Ho2ru's (desk notes #1008769, #1008774, #1008776, Dec 2);
-- the chunked certificate, its generator and the removal of all set-option lines are new.
-- uses note #1008769
-- uses note #1008774
-- uses note #1008776

/-!
Finite range 1000 < n ≤ 10000 of A071824 (step R1.H1).

For every m in 1..10000 the certificate stores a marker: the greatest prime factor of m when it
is 3 mod 4, and 0 otherwise. rowCheck certifies each positive marker, so counting markers gives a
lower bound for bSeq; rangeCheck also checks the integer margin n < 2c and 4n < (2c - n)^2 at every
n > 1000. The markers come in 625 chunks of 16, each closed by its own small kernel check; the
chunks are joined with append_segments, 25 chunks per block. In total 5214 markers are positive;
the smallest margin (2c - n)^2 - 4n is 540, at n = 1234.
-/

namespace A071824

open OMA.S_oeis_a071824

section Start

private def trialFactorial : ℕ :=
  0x1b30964ec395dc24069528d54bbda40d16e966ef9a70eb21b5b2943a321cdf10391745570cca9420c6ecb3b72ed2ee8b02ea2735c61a000000000000000000000000

private theorem trialFactorial_eq : trialFactorial = Nat.factorial 100 := by
  decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime
  else decide (p ≤ 10000 ∧ Nat.gcd p trialFactorial = 1)

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  by_cases hs : p ≤ 100
  · simpa only [primeCheck, if_pos hs, decide_eq_true_eq] using h
  simp only [primeCheck, if_neg hs, decide_eq_true_eq] at h
  obtain ⟨hbound, hgcd⟩ := h
  by_contra hn
  have hpos : 0 < p := by omega
  have hsquare := Nat.minFac_sq_le_self hpos hn
  have hfac : p.minFac ≤ 100 := by
    by_contra! hb
    have hh := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
    norm_num at hh
    omega
  have hprime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : p.minFac ∣ trialFactorial := by
    rw [trialFactorial_eq]
    exact hprime.dvd_factorial.mpr hfac
  have hg := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hgcd] at hg
  exact hprime.ne_one (Nat.dvd_one.mp hg)

/-- A positive marker certifies that p is the greatest prime factor of m and is 3 mod 4. -/
private def rowCheck (m p : ℕ) : Bool :=
  if p = 0 then true
  else primeCheck p &&
    (decide (p % 4 = 3 ∧ p ∣ m) &&
      (if m / p ≤ p then true else decide (m / p ∣ (p.factorial) ^ 12)))

private theorem rowCheck_sound {m p : ℕ} (hm : 0 < m) (hp : p ≠ 0)
    (hok : rowCheck m p = true) : gpf m % 4 = 3 := by
  simp only [rowCheck, if_neg hp, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hprime, ⟨hres, hd⟩, hr⟩ := hok
  have hpp := primeCheck_sound hprime
  let r := m / p
  have hpr : p * r = m := Nat.mul_div_cancel' hd
  have hrBound : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ p := by
    intro q hq hqr
    by_cases hsmall : r ≤ p
    · have hrpos : 0 < r := by
        apply Nat.pos_of_ne_zero
        intro hr0
        rw [hr0, Nat.mul_zero] at hpr
        exact hm.ne' hpr.symm
      exact (Nat.le_of_dvd hrpos hqr).trans hsmall
    · have hdiv : r ∣ (p.factorial) ^ 12 := by
        change (if r ≤ p then true else decide (r ∣ p.factorial ^ 12)) = true at hr
        simpa only [if_neg hsmall, decide_eq_true_eq] using hr
      exact hq.dvd_factorial.mp (hq.dvd_of_dvd_pow (hqr.trans hdiv))
  have hle : gpf m ≤ p := by
    apply Finset.sup_le
    intro q hq
    obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hmul : q ∣ p * r := by rwa [hpr]
    rcases hqPrime.dvd_mul.mp hmul with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hqPrime hpp).mp h).le
    · exact hrBound q hqPrime h
  have hge : p ≤ gpf m :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hpp, hd, hm.ne'⟩)
  rw [le_antisymm hle hge]
  exact hres

private theorem bSeq_succ (n : ℕ) :
    bSeq (n + 1) = bSeq n + (if gpf (n + 1) % 4 = 3 then 1 else 0) := by
  have hrange : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) :=
    (Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1)).symm
  unfold bSeq
  rw [hrange, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hmem
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    omega
  · simp

private def bump (p : ℕ) : ℕ := if p = 0 then 0 else 1

private theorem lowerCount_succ {m count p : ℕ} (hcount : count ≤ bSeq m)
    (hrow : rowCheck (m + 1) p = true) : count + bump p ≤ bSeq (m + 1) := by
  rw [bSeq_succ]
  by_cases hp : p = 0
  · simp only [bump, if_pos hp, Nat.add_zero]
    exact hcount.trans (Nat.le_add_right _ _)
  · have hres := rowCheck_sound (Nat.succ_pos m) hp hrow
    simpa only [bump, if_neg hp, if_pos hres] using Nat.add_le_add_right hcount 1

/-- An integer margin sufficient for the strict square-root comparison. -/
def goodCount (n count : ℕ) : Prop :=
  n < 2 * count ∧ 4 * n < (2 * count - n) ^ 2

private theorem goodCount_mono {n a b : ℕ} (h : a ≤ b) (ha : goodCount n a) :
    goodCount n b := by
  obtain ⟨hpos, hsq⟩ := ha
  refine ⟨by omega, hsq.trans_le ?_⟩
  exact Nat.pow_le_pow_left (by omega : 2 * a - n ≤ 2 * b - n) 2

def markedCount : List ℕ → ℕ
  | [] => 0
  | p :: ps => bump p + markedCount ps

/-- A block starts after base and carries a certified lower count. -/
def rangeCheck (base count : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let n := base + 1
    let count' := count + bump p
    rowCheck n p &&
      ((decide (n ≤ 1000 ∨ (n < 2 * count' ∧ 4 * n < (2 * count' - n) ^ 2))) && rangeCheck n count' ps)

private theorem rangeCheck_sound {ps : List ℕ} {base count : ℕ}
    (hcount : count ≤ bSeq base) (hcheck : rangeCheck base count ps = true) :
    count + markedCount ps ≤ bSeq (base + ps.length) ∧
      ∀ n : ℕ, base < n → n ≤ base + ps.length → 1000 < n → goodCount n (bSeq n) := by
  induction ps generalizing base count with
  | nil =>
    refine ⟨by simpa [markedCount] using hcount, ?_⟩
    intro n hlo hhi _
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons p ps ih =>
    simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hrow, hmargin, htail⟩ := hcheck
    have hstep := lowerCount_succ hcount hrow
    obtain ⟨hfinish, hall⟩ := ih hstep htail
    constructor
    · simpa only [markedCount, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hfinish
    · intro n hlo hhi hn
      by_cases hfirst : n = base + 1
      · subst n
        exact goodCount_mono hstep (hmargin.resolve_left (not_le_of_gt hn))
      · exact hall n (by omega) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hhi) hn

/-- A verified block carries its lower count to the end and proves every margin inside it. -/
def Segment (base finish count result : ℕ) : Prop :=
  count ≤ bSeq base →
    result ≤ bSeq finish ∧
      ∀ n : ℕ, base < n → n ≤ finish → 1000 < n → goodCount n (bSeq n)

theorem segment_of_check {base finish count result : ℕ} (ps : List ℕ)
    (hfinish : base + ps.length = finish) (hresult : count + markedCount ps = result)
    (hcheck : rangeCheck base count ps = true) : Segment base finish count result := by
  intro hcount
  rw [← hfinish, ← hresult]
  exact rangeCheck_sound hcount hcheck

theorem append_segments {base mid finish count carry result : ℕ}
    (ha : Segment base mid count carry) (hb : Segment mid finish carry result) :
    Segment base finish count result := by
  intro hcount
  obtain ⟨hmid, ha⟩ := ha hcount
  obtain ⟨hfinish, hb⟩ := hb hmid
  refine ⟨hfinish, fun n hn hnf h1000 => ?_⟩
  by_cases hnm : n ≤ mid
  · exact ha n hn hnm h1000
  · exact hb n (lt_of_not_ge hnm) hnf h1000

end Start

section Certificate

def markerChunk000 : List ℕ :=
  [0, 0, 3, 0, 0, 3, 7, 0, 3, 0, 11, 3, 0, 7, 0, 0]

private theorem segment000 : Segment 0 16 0 7 :=
  segment_of_check markerChunk000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk001 : List ℕ :=
  [0, 3, 19, 0, 7, 11, 23, 3, 0, 0, 3, 7, 0, 0, 31, 0]

private theorem segment001 : Segment 16 32 7 16 :=
  segment_of_check markerChunk001 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk002 : List ℕ :=
  [11, 0, 7, 3, 0, 19, 0, 0, 0, 7, 43, 11, 0, 23, 47, 3]

private theorem segment002 : Segment 32 48 16 26 :=
  segment_of_check markerChunk002 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk003 : List ℕ :=
  [7, 0, 0, 0, 0, 3, 11, 7, 19, 0, 59, 0, 0, 31, 7, 0]

private theorem segment003 : Segment 48 64 26 34 :=
  segment_of_check markerChunk003 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk004 : List ℕ :=
  [0, 11, 67, 0, 23, 7, 71, 3, 0, 0, 0, 19, 11, 0, 79, 0]

private theorem segment004 : Segment 64 80 34 43 :=
  segment_of_check markerChunk004 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk005 : List ℕ :=
  [3, 0, 83, 7, 0, 43, 0, 11, 0, 0, 0, 23, 31, 47, 19, 3]

private theorem segment005 : Segment 80 96 43 53 :=
  segment_of_check markerChunk005 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk006 : List ℕ :=
  [0, 7, 11, 0, 0, 0, 103, 0, 7, 0, 107, 3, 0, 11, 0, 7]

private theorem segment006 : Segment 96 112 53 61 :=
  segment_of_check markerChunk006 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk007 : List ℕ :=
  [0, 19, 23, 0, 0, 59, 0, 0, 11, 0, 0, 31, 0, 7, 127, 0]

private theorem segment007 : Segment 112 128 61 68 :=
  segment_of_check markerChunk007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk008 : List ℕ :=
  [43, 0, 131, 11, 19, 67, 0, 0, 0, 23, 139, 7, 47, 71, 0, 3]

private theorem segment008 : Segment 128 144 68 79 :=
  segment_of_check markerChunk008 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk009 : List ℕ :=
  [0, 0, 7, 0, 0, 0, 151, 19, 0, 11, 31, 0, 0, 79, 0, 0]

private theorem segment009 : Segment 144 160 79 85 :=
  segment_of_check markerChunk009 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk010 : List ℕ :=
  [23, 3, 163, 0, 11, 83, 167, 7, 0, 0, 19, 43, 0, 0, 7, 11]

private theorem segment010 : Segment 160 176 85 96 :=
  segment_of_check markerChunk010 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk011 : List ℕ :=
  [59, 0, 179, 0, 0, 0, 0, 23, 0, 31, 0, 47, 7, 19, 191, 3]

private theorem segment011 : Segment 176 192 96 105 :=
  segment_of_check markerChunk011 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk012 : List ℕ :=
  [0, 0, 0, 7, 0, 11, 199, 0, 67, 0, 0, 0, 0, 103, 23, 0]

private theorem segment012 : Segment 192 208 105 111 :=
  segment_of_check markerChunk012 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk013 : List ℕ :=
  [19, 7, 211, 0, 71, 107, 43, 3, 31, 0, 0, 11, 0, 0, 223, 7]

private theorem segment013 : Segment 208 224 111 122 :=
  segment_of_check markerChunk013 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk014 : List ℕ :=
  [0, 0, 227, 19, 0, 23, 11, 0, 0, 0, 47, 59, 79, 0, 239, 0]

private theorem segment014 : Segment 224 240 122 130 :=
  segment_of_check markerChunk014 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk015 : List ℕ :=
  [0, 11, 3, 0, 7, 0, 19, 31, 83, 0, 251, 7, 23, 127, 0, 0]

private theorem segment015 : Segment 240 256 130 140 :=
  segment_of_check markerChunk015 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk016 : List ℕ :=
  [0, 43, 0, 0, 0, 131, 263, 11, 0, 19, 0, 67, 0, 0, 271, 0]

private theorem segment016 : Segment 256 272 140 147 :=
  segment_of_check markerChunk016 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk017 : List ℕ :=
  [0, 0, 11, 23, 0, 139, 31, 7, 0, 47, 283, 71, 19, 0, 0, 3]

private theorem segment017 : Segment 272 288 147 157 :=
  segment_of_check markerChunk017 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk018 : List ℕ :=
  [0, 0, 0, 0, 0, 7, 59, 0, 11, 0, 23, 0, 43, 151, 0, 19]

private theorem segment018 : Segment 288 304 157 164 :=
  segment_of_check markerChunk018 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk019 : List ℕ :=
  [0, 0, 307, 11, 103, 31, 311, 0, 0, 0, 7, 79, 0, 0, 0, 0]

private theorem segment019 : Segment 304 320 164 171 :=
  segment_of_check markerChunk019 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk020 : List ℕ :=
  [107, 23, 19, 3, 0, 163, 0, 0, 47, 11, 331, 83, 0, 167, 67, 7]

private theorem segment020 : Segment 320 336 171 183 :=
  segment_of_check markerChunk020 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk021 : List ℕ :=
  [0, 0, 0, 0, 31, 19, 7, 43, 23, 0, 347, 0, 0, 7, 0, 11]

private theorem segment021 : Segment 336 352 183 191 :=
  segment_of_check markerChunk021 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk022 : List ℕ :=
  [0, 59, 71, 0, 0, 179, 359, 0, 19, 0, 11, 0, 0, 0, 367, 23]

private theorem segment022 : Segment 352 368 191 199 :=
  segment_of_check markerChunk022 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk023 : List ℕ :=
  [0, 0, 0, 31, 0, 0, 0, 47, 0, 7, 379, 19, 127, 191, 383, 3]

private theorem segment023 : Segment 368 384 199 208 :=
  segment_of_check markerChunk023 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk024 : List ℕ :=
  [11, 0, 43, 0, 0, 0, 23, 7, 131, 0, 79, 11, 0, 199, 19, 0]

private theorem segment024 : Segment 384 400 208 217 :=
  segment_of_check markerChunk024 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk025 : List ℕ :=
  [0, 67, 31, 0, 0, 0, 0, 0, 0, 0, 0, 103, 59, 23, 83, 0]

private theorem segment025 : Segment 400 416 217 223 :=
  segment_of_check markerChunk025 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk026 : List ℕ :=
  [139, 19, 419, 7, 0, 211, 47, 0, 0, 71, 0, 107, 0, 43, 431, 3]

private theorem segment026 : Segment 416 432 223 234 :=
  segment_of_check markerChunk026 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk027 : List ℕ :=
  [0, 31, 0, 0, 23, 0, 439, 11, 7, 0, 443, 0, 0, 223, 0, 7]

private theorem segment027 : Segment 432 448 234 242 :=
  segment_of_check markerChunk027 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk028 : List ℕ :=
  [0, 0, 0, 0, 151, 227, 0, 19, 0, 0, 0, 23, 0, 11, 463, 0]

private theorem segment028 : Segment 448 464 242 248 :=
  segment_of_check markerChunk028 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk029 : List ℕ :=
  [31, 0, 467, 0, 67, 47, 0, 59, 43, 79, 19, 0, 0, 239, 479, 0]

private theorem segment029 : Segment 464 480 248 258 :=
  segment_of_check markerChunk029 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk030 : List ℕ :=
  [0, 0, 23, 11, 0, 3, 487, 0, 163, 7, 491, 0, 0, 19, 11, 31]

private theorem segment030 : Segment 480 496 258 268 :=
  segment_of_check markerChunk030 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk031 : List ℕ :=
  [71, 83, 499, 0, 167, 251, 503, 7, 0, 23, 0, 127, 0, 0, 0, 0]

private theorem segment031 : Segment 496 512 268 277 :=
  segment_of_check markerChunk031 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk032 : List ℕ :=
  [19, 0, 103, 43, 47, 0, 0, 0, 0, 0, 523, 131, 7, 263, 31, 11]

private theorem segment032 : Segment 512 528 277 287 :=
  segment_of_check markerChunk032 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk033 : List ℕ :=
  [23, 0, 59, 19, 0, 0, 107, 67, 179, 0, 11, 0, 0, 271, 0, 0]

private theorem segment033 : Segment 528 544 287 295 :=
  segment_of_check markerChunk033 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk034 : List ℕ :=
  [0, 0, 547, 0, 0, 11, 0, 23, 79, 0, 0, 139, 0, 31, 43, 7]

private theorem segment034 : Segment 544 560 295 303 :=
  segment_of_check markerChunk034 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk035 : List ℕ :=
  [0, 0, 563, 47, 0, 283, 7, 71, 0, 19, 571, 0, 191, 0, 23, 3]

private theorem segment035 : Segment 560 576 303 313 :=
  segment_of_check markerChunk035 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk036 : List ℕ :=
  [0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 587, 7, 31, 59, 0, 0]

private theorem segment036 : Segment 576 592 313 318 :=
  segment_of_check markerChunk036 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk037 : List ℕ :=
  [0, 11, 0, 0, 199, 23, 599, 0, 0, 43, 67, 151, 11, 0, 607, 19]

private theorem segment037 : Segment 592 608 318 328 :=
  segment_of_check markerChunk037 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk038 : List ℕ :=
  [0, 0, 47, 0, 0, 307, 0, 11, 0, 103, 619, 31, 23, 311, 0, 0]

private theorem segment038 : Segment 608 624 328 336 :=
  segment_of_check markerChunk038 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk039 : List ℕ :=
  [0, 0, 19, 0, 0, 7, 631, 79, 211, 0, 127, 0, 0, 0, 71, 0]

private theorem segment039 : Segment 624 640 336 343 :=
  segment_of_check markerChunk039 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk040 : List ℕ :=
  [0, 107, 643, 23, 43, 19, 647, 3, 59, 0, 31, 163, 0, 0, 131, 0]

private theorem segment040 : Segment 640 656 343 354 :=
  segment_of_check markerChunk040 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk041 : List ℕ :=
  [0, 47, 659, 11, 0, 331, 0, 83, 19, 0, 0, 167, 223, 67, 0, 7]

private theorem segment041 : Segment 656 672 354 364 :=
  segment_of_check markerChunk041 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk042 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 227, 31, 683, 19, 0, 7, 0, 43]

private theorem segment042 : Segment 672 688 364 370 :=
  segment_of_check markerChunk042 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk043 : List ℕ :=
  [0, 23, 691, 0, 11, 347, 139, 0, 0, 0, 0, 7, 0, 0, 0, 11]

private theorem segment043 : Segment 688 704 370 377 :=
  segment_of_check markerChunk043 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk044 : List ℕ :=
  [47, 0, 0, 59, 0, 71, 79, 0, 31, 0, 0, 179, 239, 359, 719, 0]

private theorem segment044 : Segment 704 720 377 386 :=
  segment_of_check markerChunk044 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk045 : List ℕ :=
  [103, 19, 0, 0, 0, 11, 727, 0, 3, 0, 43, 0, 0, 367, 7, 23]

private theorem segment045 : Segment 720 736 386 395 :=
  segment_of_check markerChunk045 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk046 : List ℕ :=
  [67, 0, 739, 0, 19, 0, 743, 31, 0, 0, 83, 0, 107, 0, 751, 47]

private theorem segment046 : Segment 736 752 395 404 :=
  segment_of_check markerChunk046 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk047 : List ℕ :=
  [251, 0, 151, 7, 0, 379, 23, 19, 0, 127, 0, 191, 0, 383, 59, 3]

private theorem segment047 : Segment 752 768 404 415 :=
  segment_of_check markerChunk047 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk048 : List ℕ :=
  [0, 11, 0, 0, 0, 43, 31, 0, 0, 0, 0, 0, 71, 23, 0, 7]

private theorem segment048 : Segment 768 784 415 421 :=
  segment_of_check markerChunk048 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk049 : List ℕ :=
  [0, 131, 787, 0, 263, 79, 0, 11, 0, 0, 0, 199, 0, 19, 47, 0]

private theorem segment049 : Segment 784 800 421 429 :=
  segment_of_check markerChunk049 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk050 : List ℕ :=
  [0, 0, 0, 67, 23, 31, 0, 0, 0, 0, 811, 0, 271, 0, 163, 0]

private theorem segment050 : Segment 800 816 429 435 :=
  segment_of_check markerChunk050 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk051 : List ℕ :=
  [43, 0, 0, 0, 0, 0, 823, 103, 11, 59, 827, 23, 0, 83, 0, 0]

private theorem segment051 : Segment 816 832 435 443 :=
  segment_of_check markerChunk051 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk052 : List ℕ :=
  [0, 139, 167, 19, 31, 419, 839, 7, 0, 0, 0, 211, 0, 47, 11, 0]

private theorem segment052 : Segment 832 848 443 453 :=
  segment_of_check markerChunk052 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk053 : List ℕ :=
  [283, 0, 0, 71, 0, 0, 19, 107, 0, 0, 859, 43, 0, 431, 863, 3]

private theorem segment053 : Segment 848 864 453 462 :=
  segment_of_check markerChunk053 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk054 : List ℕ :=
  [0, 0, 0, 31, 79, 0, 67, 0, 0, 23, 7, 0, 0, 439, 0, 11]

private theorem segment054 : Segment 864 880 462 469 :=
  segment_of_check markerChunk054 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk055 : List ℕ :=
  [0, 7, 883, 0, 59, 443, 887, 0, 127, 0, 11, 223, 47, 0, 179, 7]

private theorem segment055 : Segment 880 896 469 480 :=
  segment_of_check markerChunk055 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk056 : List ℕ :=
  [23, 0, 31, 0, 0, 0, 43, 0, 0, 151, 907, 227, 0, 0, 911, 19]

private theorem segment056 : Segment 896 912 480 488 :=
  segment_of_check markerChunk056 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk057 : List ℕ :=
  [83, 0, 0, 0, 131, 0, 919, 23, 307, 0, 71, 11, 0, 463, 103, 0]

private theorem segment057 : Segment 912 928 488 497 :=
  segment_of_check markerChunk057 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk058 : List ℕ :=
  [0, 31, 19, 0, 311, 467, 0, 0, 0, 67, 0, 47, 0, 0, 0, 59]

private theorem segment058 : Segment 928 944 497 504 :=
  segment_of_check markerChunk058 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk059 : List ℕ :=
  [7, 43, 947, 79, 0, 19, 0, 0, 0, 0, 191, 239, 0, 479, 0, 0]

private theorem segment059 : Segment 944 960 504 512 :=
  segment_of_check markerChunk059 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk060 : List ℕ :=
  [31, 0, 107, 0, 0, 23, 967, 11, 19, 0, 971, 3, 139, 487, 0, 0]

private theorem segment060 : Segment 960 976 512 522 :=
  segment_of_check markerChunk060 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk061 : List ℕ :=
  [0, 163, 0, 7, 0, 491, 983, 0, 0, 0, 47, 19, 43, 11, 991, 31]

private theorem segment061 : Segment 976 992 522 532 :=
  segment_of_check markerChunk061 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk062 : List ℕ :=
  [331, 71, 199, 83, 0, 499, 0, 0, 0, 167, 59, 251, 67, 503, 0, 7]

private theorem segment062 : Segment 992 1008 532 543 :=
  segment_of_check markerChunk062 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk063 : List ℕ :=
  [0, 0, 0, 23, 0, 0, 0, 127, 0, 0, 1019, 0, 0, 0, 31, 0]

private theorem segment063 : Segment 1008 1024 543 547 :=
  segment_of_check markerChunk063 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk064 : List ℕ :=
  [0, 19, 79, 0, 7, 103, 1031, 43, 0, 47, 23, 0, 0, 0, 1039, 0]

private theorem segment064 : Segment 1024 1040 547 556 :=
  segment_of_check markerChunk064 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk065 : List ℕ :=
  [347, 0, 0, 0, 19, 523, 0, 131, 0, 7, 1051, 263, 0, 31, 211, 11]

private theorem segment065 : Segment 1040 1056 556 566 :=
  segment_of_check markerChunk065 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk066 : List ℕ :=
  [151, 23, 0, 0, 0, 59, 1063, 19, 71, 0, 0, 0, 0, 107, 0, 67]

private theorem segment066 : Segment 1056 1072 566 574 :=
  segment_of_check markerChunk066 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk067 : List ℕ :=
  [0, 179, 43, 0, 359, 11, 83, 0, 47, 0, 19, 271, 31, 0, 1087, 0]

private theorem segment067 : Segment 1072 1088 574 584 :=
  segment_of_check markerChunk067 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk068 : List ℕ :=
  [11, 0, 1091, 0, 0, 547, 0, 0, 0, 0, 0, 11, 367, 0, 1103, 23]

private theorem segment068 : Segment 1088 1104 584 591 :=
  segment_of_check markerChunk068 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk069 : List ℕ :=
  [0, 79, 0, 0, 0, 0, 0, 139, 0, 0, 223, 31, 0, 43, 0, 7]

private theorem segment069 : Segment 1104 1120 591 597 :=
  segment_of_check markerChunk069 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk070 : List ℕ :=
  [59, 0, 1123, 0, 0, 563, 23, 47, 0, 0, 0, 283, 103, 7, 227, 71]

private theorem segment070 : Segment 1120 1136 597 607 :=
  segment_of_check markerChunk070 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk071 : List ℕ :=
  [379, 0, 67, 19, 163, 571, 127, 0, 0, 191, 0, 0, 383, 23, 1151, 3]

private theorem segment071 : Segment 1136 1152 607 618 :=
  segment_of_check markerChunk071 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk072 : List ℕ :=
  [0, 0, 11, 0, 0, 0, 0, 0, 43, 83, 1163, 0, 0, 0, 0, 0]

private theorem segment072 : Segment 1152 1168 618 622 :=
  segment_of_check markerChunk072 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk073 : List ℕ :=
  [167, 0, 1171, 0, 23, 587, 47, 7, 107, 31, 131, 59, 0, 0, 0, 0]

private theorem segment073 : Segment 1168 1184 622 632 :=
  segment_of_check markerChunk073 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk074 : List ℕ :=
  [79, 0, 1187, 11, 0, 0, 0, 0, 0, 199, 239, 23, 19, 599, 0, 0]

private theorem segment074 : Segment 1184 1200 632 640 :=
  segment_of_check markerChunk074 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk075 : List ℕ :=
  [0, 0, 0, 43, 0, 67, 71, 151, 31, 11, 0, 0, 0, 607, 0, 19]

private theorem segment075 : Segment 1200 1216 640 648 :=
  segment_of_check markerChunk075 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk076 : List ℕ :=
  [0, 0, 0, 0, 0, 47, 1223, 0, 7, 0, 0, 307, 0, 0, 1231, 11]

private theorem segment076 : Segment 1216 1232 648 654 :=
  segment_of_check markerChunk076 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk077 : List ℕ :=
  [0, 0, 19, 103, 0, 619, 59, 31, 0, 23, 0, 311, 83, 0, 43, 0]

private theorem segment077 : Segment 1232 1248 654 663 :=
  segment_of_check markerChunk077 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk078 : List ℕ :=
  [0, 0, 139, 0, 179, 19, 251, 0, 419, 0, 1259, 7, 0, 631, 0, 79]

private theorem segment078 : Segment 1248 1264 663 672 :=
  segment_of_check markerChunk078 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk079 : List ℕ :=
  [23, 211, 0, 0, 47, 127, 0, 0, 67, 0, 0, 0, 0, 71, 1279, 0]

private theorem segment079 : Segment 1264 1280 672 679 :=
  segment_of_check markerChunk079 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk080 : List ℕ :=
  [0, 0, 1283, 107, 0, 643, 0, 23, 0, 43, 1291, 19, 431, 647, 0, 3]

private theorem segment080 : Segment 1280 1296 679 689 :=
  segment_of_check markerChunk080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk081 : List ℕ :=
  [0, 59, 0, 0, 0, 31, 1303, 163, 0, 0, 1307, 0, 0, 131, 23, 0]

private theorem segment081 : Segment 1296 1312 689 696 :=
  segment_of_check markerChunk081 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk082 : List ℕ :=
  [0, 0, 263, 47, 439, 659, 1319, 11, 0, 0, 7, 331, 0, 0, 1327, 83]

private theorem segment082 : Segment 1312 1328 696 706 :=
  segment_of_check markerChunk082 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk083 : List ℕ :=
  [443, 19, 11, 0, 43, 0, 0, 167, 191, 223, 103, 67, 0, 0, 79, 7]

private theorem segment083 : Segment 1328 1344 706 717 :=
  segment_of_check markerChunk083 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk084 : List ℕ :=
  [0, 0, 0, 0, 71, 0, 0, 0, 0, 0, 271, 0, 59, 0, 151, 0]

private theorem segment084 : Segment 1344 1360 717 721 :=
  segment_of_check markerChunk084 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk085 : List ℕ :=
  [0, 227, 47, 31, 0, 683, 1367, 19, 0, 0, 0, 7, 0, 0, 11, 43]

private theorem segment085 : Segment 1360 1376 721 730 :=
  segment_of_check markerChunk085 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk086 : List ℕ :=
  [0, 0, 0, 23, 0, 691, 0, 0, 0, 11, 0, 347, 463, 139, 107, 0]

private theorem segment086 : Segment 1376 1392 730 737 :=
  segment_of_check markerChunk086 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk087 : List ℕ :=
  [199, 0, 31, 0, 127, 0, 1399, 7, 467, 0, 0, 0, 0, 0, 67, 11]

private theorem segment087 : Segment 1392 1408 737 745 :=
  segment_of_check markerChunk087 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk088 : List ℕ :=
  [0, 47, 83, 0, 0, 0, 283, 59, 0, 0, 43, 71, 0, 79, 1423, 0]

private theorem segment088 : Segment 1408 1424 745 753 :=
  segment_of_check markerChunk088 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk089 : List ℕ :=
  [19, 31, 1427, 0, 0, 0, 0, 179, 0, 239, 0, 359, 479, 719, 1439, 0]

private theorem segment089 : Segment 1424 1440 753 762 :=
  segment_of_check markerChunk089 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk090 : List ℕ :=
  [131, 103, 0, 19, 0, 0, 1447, 0, 23, 0, 1451, 11, 0, 727, 0, 0]

private theorem segment090 : Segment 1440 1456 762 770 :=
  segment_of_check markerChunk090 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk091 : List ℕ :=
  [47, 3, 1459, 0, 487, 43, 19, 0, 0, 0, 163, 367, 0, 7, 1471, 23]

private theorem segment091 : Segment 1456 1472 770 781 :=
  segment_of_check markerChunk091 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk092 : List ℕ :=
  [491, 67, 59, 0, 211, 739, 0, 0, 0, 19, 1483, 0, 11, 743, 1487, 31]

private theorem segment092 : Segment 1472 1488 781 792 :=
  segment_of_check markerChunk092 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk093 : List ℕ :=
  [0, 0, 71, 0, 0, 83, 23, 0, 499, 107, 1499, 0, 79, 751, 167, 47]

private theorem segment093 : Segment 1488 1504 792 802 :=
  segment_of_check markerChunk093 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk094 : List ℕ :=
  [43, 251, 0, 0, 503, 151, 1511, 7, 0, 0, 0, 379, 0, 23, 31, 19]

private theorem segment094 : Segment 1504 1520 802 812 :=
  segment_of_check markerChunk094 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk095 : List ℕ :=
  [0, 0, 1523, 127, 0, 0, 0, 191, 139, 0, 1531, 383, 0, 59, 307, 3]

private theorem segment095 : Segment 1520 1536 812 821 :=
  segment_of_check markerChunk095 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk096 : List ℕ :=
  [0, 0, 19, 11, 67, 0, 1543, 0, 103, 0, 0, 43, 0, 31, 47, 0]

private theorem segment096 : Segment 1536 1552 821 829 :=
  segment_of_check markerChunk096 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk097 : List ℕ :=
  [0, 0, 311, 0, 0, 0, 1559, 0, 223, 71, 0, 23, 0, 0, 1567, 7]

private theorem segment097 : Segment 1552 1568 829 836 :=
  segment_of_check markerChunk097 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk098 : List ℕ :=
  [523, 0, 1571, 131, 0, 787, 7, 0, 83, 263, 1579, 79, 31, 0, 1583, 11]

private theorem segment098 : Segment 1568 1584 836 848 :=
  segment_of_check markerChunk098 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk099 : List ℕ :=
  [0, 0, 23, 0, 227, 0, 43, 199, 59, 0, 0, 19, 0, 47, 0, 0]

private theorem segment099 : Segment 1584 1600 848 855 :=
  segment_of_check markerChunk099 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk100 : List ℕ :=
  [0, 0, 0, 0, 107, 0, 1607, 67, 0, 23, 179, 31, 0, 0, 19, 0]

private theorem segment100 : Segment 1600 1616 855 862 :=
  segment_of_check markerChunk100 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk101 : List ℕ :=
  [11, 0, 1619, 0, 0, 811, 0, 0, 0, 271, 1627, 0, 0, 163, 0, 0]

private theorem segment101 : Segment 1616 1632 862 868 :=
  segment_of_check markerChunk101 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk102 : List ℕ :=
  [71, 43, 0, 0, 0, 0, 0, 0, 547, 0, 0, 0, 47, 823, 0, 103]

private theorem segment102 : Segment 1632 1648 868 874 :=
  segment_of_check markerChunk102 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk103 : List ℕ :=
  [0, 11, 127, 59, 0, 827, 331, 23, 0, 0, 79, 83, 151, 0, 1663, 0]

private theorem segment103 : Segment 1648 1664 874 884 :=
  segment_of_check markerChunk103 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk104 : List ℕ :=
  [0, 0, 1667, 139, 0, 167, 0, 19, 239, 31, 67, 419, 43, 839, 0, 7]

private theorem segment104 : Segment 1664 1680 884 895 :=
  segment_of_check markerChunk104 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk105 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 211, 563, 0, 0, 47, 0, 11, 0, 0]

private theorem segment105 : Segment 1680 1696 895 899 :=
  segment_of_check markerChunk105 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk106 : List ℕ :=
  [0, 283, 1699, 0, 7, 0, 131, 71, 31, 0, 0, 0, 0, 19, 59, 107]

private theorem segment106 : Segment 1696 1712 899 908 :=
  segment_of_check markerChunk106 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk107 : List ℕ :=
  [571, 0, 7, 0, 0, 859, 191, 43, 0, 0, 1723, 431, 23, 863, 0, 3]

private theorem segment107 : Segment 1712 1728 908 918 :=
  segment_of_check markerChunk107 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk108 : List ℕ :=
  [19, 0, 0, 0, 0, 0, 347, 31, 0, 79, 47, 0, 0, 67, 83, 0]

private theorem segment108 : Segment 1728 1744 918 925 :=
  segment_of_check markerChunk108 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk109 : List ℕ :=
  [0, 0, 1747, 23, 0, 7, 103, 0, 0, 0, 0, 439, 251, 0, 1759, 11]

private theorem segment109 : Segment 1744 1760 925 933 :=
  segment_of_check markerChunk109 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk110 : List ℕ :=
  [587, 0, 43, 7, 0, 883, 31, 0, 0, 59, 23, 443, 0, 887, 71, 0]

private theorem segment110 : Segment 1760 1776 933 943 :=
  segment_of_check markerChunk110 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk111 : List ℕ :=
  [0, 127, 0, 0, 0, 11, 1783, 223, 0, 47, 1787, 0, 0, 179, 199, 7]

private theorem segment111 : Segment 1776 1792 943 952 :=
  segment_of_check markerChunk111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk112 : List ℕ :=
  [163, 23, 359, 0, 599, 31, 0, 0, 0, 0, 0, 0, 19, 43, 139, 0]

private theorem segment112 : Segment 1792 1808 952 960 :=
  segment_of_check markerChunk112 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk113 : List ℕ :=
  [67, 0, 1811, 151, 0, 907, 11, 227, 79, 0, 107, 0, 607, 911, 1823, 19]

private theorem segment113 : Segment 1808 1824 960 972 :=
  segment_of_check markerChunk113 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk114 : List ℕ :=
  [0, 83, 0, 0, 59, 0, 1831, 0, 47, 131, 367, 0, 167, 919, 0, 23]

private theorem segment114 : Segment 1824 1840 972 981 :=
  segment_of_check markerChunk114 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk115 : List ℕ :=
  [263, 307, 0, 0, 0, 71, 1847, 11, 43, 0, 0, 463, 0, 103, 0, 0]

private theorem segment115 : Segment 1840 1856 981 989 :=
  segment_of_check markerChunk115 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk116 : List ℕ :=
  [619, 0, 0, 31, 0, 19, 23, 0, 0, 311, 1867, 467, 0, 0, 1871, 0]

private theorem segment116 : Segment 1856 1872 989 997 :=
  segment_of_check markerChunk116 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk117 : List ℕ :=
  [0, 0, 0, 67, 0, 0, 1879, 47, 19, 0, 0, 0, 0, 0, 0, 59]

private theorem segment117 : Segment 1872 1888 997 1002 :=
  segment_of_check markerChunk117 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk118 : List ℕ :=
  [0, 7, 0, 43, 631, 947, 379, 79, 271, 0, 211, 19, 0, 0, 0, 0]

private theorem segment118 : Segment 1888 1904 1002 1011 :=
  segment_of_check markerChunk118 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk119 : List ℕ :=
  [127, 0, 1907, 0, 83, 191, 0, 239, 0, 0, 383, 479, 71, 0, 0, 0]

private theorem segment119 : Segment 1904 1920 1011 1019 :=
  segment_of_check markerChunk119 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk120 : List ℕ :=
  [0, 31, 0, 0, 11, 107, 47, 0, 643, 0, 1931, 23, 0, 967, 43, 11]

private theorem segment120 : Segment 1920 1936 1019 1029 :=
  segment_of_check markerChunk120 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk121 : List ℕ :=
  [0, 19, 0, 0, 647, 971, 67, 3, 0, 139, 59, 487, 0, 0, 1951, 0]

private theorem segment121 : Segment 1936 1952 1029 1038 :=
  segment_of_check markerChunk121 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk122 : List ℕ :=
  [31, 0, 23, 163, 103, 0, 0, 7, 0, 0, 151, 491, 131, 983, 0, 0]

private theorem segment122 : Segment 1952 1968 1038 1047 :=
  segment_of_check markerChunk122 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk123 : List ℕ :=
  [179, 0, 0, 0, 0, 47, 79, 19, 659, 43, 1979, 11, 283, 991, 0, 31]

private theorem segment123 : Segment 1968 1984 1047 1058 :=
  segment_of_check markerChunk123 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk124 : List ℕ :=
  [0, 331, 1987, 71, 0, 199, 0, 83, 0, 0, 19, 499, 0, 0, 1999, 0]

private theorem segment124 : Segment 1984 2000 1058 1066 :=
  segment_of_check markerChunk124 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk125 : List ℕ :=
  [0, 0, 2003, 167, 0, 59, 223, 251, 0, 67, 2011, 503, 0, 0, 31, 7]

private theorem segment125 : Segment 2000 2016 1066 1076 :=
  segment_of_check markerChunk125 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk126 : List ℕ :=
  [0, 0, 0, 0, 47, 0, 0, 23, 0, 0, 2027, 0, 0, 0, 0, 127]

private theorem segment126 : Segment 2016 2032 1076 1080 :=
  segment_of_check markerChunk126 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk127 : List ℕ :=
  [107, 0, 0, 0, 0, 1019, 2039, 0, 0, 0, 227, 0, 0, 31, 0, 0]

private theorem segment127 : Segment 2032 2048 1080 1085 :=
  segment_of_check markerChunk127 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk128 : List ℕ :=
  [683, 0, 0, 19, 0, 79, 0, 0, 0, 7, 71, 103, 0, 1031, 2063, 43]

private theorem segment128 : Segment 2048 2064 1085 1094 :=
  segment_of_check markerChunk128 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk129 : List ℕ :=
  [59, 0, 0, 47, 0, 23, 0, 0, 691, 0, 83, 0, 67, 1039, 11, 0]

private theorem segment129 : Segment 2064 2080 1094 1102 :=
  segment_of_check markerChunk129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk130 : List ℕ :=
  [0, 347, 2083, 0, 139, 0, 2087, 0, 0, 19, 0, 523, 23, 0, 419, 131]

private theorem segment130 : Segment 2080 2096 1102 1111 :=
  segment_of_check markerChunk130 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk131 : List ℕ :=
  [0, 0, 2099, 7, 191, 1051, 0, 263, 0, 0, 43, 31, 0, 211, 2111, 11]

private theorem segment131 : Segment 2096 2112 1111 1121 :=
  segment_of_check markerChunk131 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk132 : List ℕ :=
  [0, 151, 47, 23, 0, 0, 163, 0, 0, 0, 0, 59, 0, 1063, 0, 19]

private theorem segment132 : Segment 2112 2128 1121 1128 :=
  segment_of_check markerChunk132 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk133 : List ℕ :=
  [0, 71, 2131, 0, 79, 0, 0, 0, 0, 0, 31, 107, 0, 0, 2143, 67]

private theorem segment133 : Segment 2128 2144 1128 1135 :=
  segment_of_check markerChunk133 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk134 : List ℕ :=
  [0, 0, 0, 179, 307, 43, 239, 0, 0, 359, 431, 11, 719, 83, 127, 0]

private theorem segment134 : Segment 2144 2160 1135 1145 :=
  segment_of_check markerChunk134 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk135 : List ℕ :=
  [0, 47, 103, 0, 0, 19, 0, 271, 0, 31, 167, 0, 0, 1087, 0, 0]

private theorem segment135 : Segment 2160 2176 1145 1152 :=
  segment_of_check markerChunk135 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk136 : List ℕ :=
  [311, 11, 2179, 0, 727, 1091, 59, 0, 23, 0, 3, 547, 199, 0, 0, 0]

private theorem segment136 : Segment 2176 2192 1152 1162 :=
  segment_of_check markerChunk136 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk137 : List ℕ :=
  [43, 0, 439, 0, 0, 0, 0, 11, 71, 367, 2203, 0, 7, 1103, 2207, 23]

private theorem segment137 : Segment 2192 2208 1162 1172 :=
  segment_of_check markerChunk137 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk138 : List ℕ :=
  [47, 0, 67, 79, 0, 0, 443, 0, 739, 0, 0, 0, 0, 0, 19, 139]

private theorem segment138 : Segment 2208 2224 1172 1179 :=
  segment_of_check markerChunk138 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk139 : List ℕ :=
  [0, 0, 131, 0, 743, 223, 0, 31, 0, 0, 0, 43, 0, 0, 2239, 7]

private theorem segment139 : Segment 2224 2240 1179 1186 :=
  segment_of_check markerChunk139 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk140 : List ℕ :=
  [83, 59, 2243, 0, 0, 1123, 107, 0, 0, 0, 2251, 563, 751, 23, 0, 47]

private theorem segment140 : Segment 2240 2256 1186 1196 :=
  segment_of_check markerChunk140 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk141 : List ℕ :=
  [0, 0, 251, 0, 19, 0, 0, 283, 151, 103, 2267, 7, 0, 227, 0, 71]

private theorem segment141 : Segment 2256 2272 1196 1205 :=
  segment_of_check markerChunk141 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk142 : List ℕ :=
  [0, 379, 0, 0, 23, 67, 0, 19, 0, 163, 0, 571, 0, 127, 2287, 0]

private theorem segment142 : Segment 2272 2288 1205 1213 :=
  segment_of_check markerChunk142 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk143 : List ℕ :=
  [0, 0, 79, 191, 0, 0, 0, 0, 0, 383, 19, 23, 59, 1151, 47, 3]

private theorem segment143 : Segment 2288 2304 1213 1222 :=
  segment_of_check markerChunk143 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk144 : List ℕ :=
  [0, 0, 0, 0, 0, 11, 2311, 0, 0, 0, 463, 0, 331, 0, 0, 0]

private theorem segment144 : Segment 2304 2320 1222 1226 :=
  segment_of_check markerChunk144 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk145 : List ℕ :=
  [211, 43, 0, 83, 31, 1163, 179, 0, 0, 0, 0, 0, 0, 0, 467, 0]

private theorem segment145 : Segment 2320 2336 1226 1233 :=
  segment_of_check markerChunk145 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk146 : List ℕ :=
  [0, 167, 2339, 0, 0, 1171, 71, 0, 67, 23, 2347, 587, 0, 47, 2351, 7]

private theorem segment146 : Segment 2336 2352 1233 1244 :=
  segment_of_check markerChunk146 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk147 : List ℕ :=
  [0, 107, 0, 31, 0, 131, 0, 59, 787, 0, 139, 0, 43, 0, 263, 0]

private theorem segment147 : Segment 2352 2368 1244 1252 :=
  segment_of_check markerChunk147 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk148 : List ℕ :=
  [103, 79, 2371, 0, 0, 1187, 19, 11, 0, 0, 0, 0, 0, 0, 2383, 0]

private theorem segment148 : Segment 2368 2384 1252 1259 :=
  segment_of_check markerChunk148 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk149 : List ℕ :=
  [0, 0, 31, 199, 0, 239, 0, 23, 0, 19, 479, 599, 47, 0, 2399, 0]

private theorem segment149 : Segment 2384 2400 1259 1268 :=
  segment_of_check markerChunk149 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk150 : List ℕ :=
  [7, 0, 0, 0, 0, 0, 83, 43, 0, 0, 2411, 67, 127, 71, 23, 151]

private theorem segment150 : Segment 2400 2416 1268 1277 :=
  segment_of_check markerChunk150 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk151 : List ℕ :=
  [0, 31, 59, 11, 0, 0, 2423, 0, 0, 0, 0, 607, 347, 0, 0, 19]

private theorem segment151 : Segment 2416 2432 1277 1284 :=
  segment_of_check markerChunk151 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk152 : List ℕ :=
  [811, 0, 487, 0, 0, 0, 271, 0, 0, 0, 0, 47, 163, 1223, 2447, 0]

private theorem segment152 : Segment 2432 2448 1284 1291 :=
  segment_of_check markerChunk152 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk153 : List ℕ :=
  [79, 7, 43, 0, 223, 0, 491, 307, 0, 0, 2459, 0, 107, 1231, 0, 11]

private theorem segment153 : Segment 2448 2464 1291 1301 :=
  segment_of_check markerChunk153 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk154 : List ℕ :=
  [0, 0, 2467, 0, 823, 19, 0, 103, 0, 0, 11, 619, 0, 59, 67, 31]

private theorem segment154 : Segment 2464 2480 1301 1310 :=
  segment_of_check markerChunk154 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk155 : List ℕ :=
  [827, 0, 191, 23, 71, 0, 0, 311, 131, 83, 0, 0, 0, 43, 499, 0]

private theorem segment155 : Segment 2480 2496 1310 1319 :=
  segment_of_check markerChunk155 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk156 : List ℕ :=
  [227, 0, 0, 0, 0, 139, 2503, 0, 167, 179, 0, 19, 0, 251, 31, 0]

private theorem segment156 : Segment 2496 2512 1319 1327 :=
  segment_of_check markerChunk156 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk157 : List ℕ :=
  [359, 419, 503, 0, 839, 1259, 0, 7, 0, 0, 0, 631, 0, 0, 19, 79]

private theorem segment157 : Segment 2512 2528 1327 1336 :=
  segment_of_check markerChunk157 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk158 : List ℕ :=
  [0, 23, 2531, 211, 0, 0, 0, 0, 59, 47, 2539, 127, 11, 0, 2543, 0]

private theorem segment158 : Segment 2528 2544 1336 1345 :=
  segment_of_check markerChunk158 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk159 : List ℕ :=
  [0, 67, 283, 0, 0, 0, 2551, 0, 0, 0, 0, 71, 0, 1279, 0, 0]

private theorem segment159 : Segment 2544 2560 1345 1350 :=
  segment_of_check markerChunk159 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk160 : List ℕ :=
  [0, 0, 0, 0, 19, 1283, 151, 107, 367, 0, 0, 643, 83, 0, 103, 23]

private theorem segment160 : Segment 2560 2576 1350 1359 :=
  segment_of_check markerChunk160 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk161 : List ℕ :=
  [859, 0, 2579, 43, 0, 1291, 0, 19, 47, 431, 199, 647, 863, 0, 2591, 3]

private theorem segment161 : Segment 2576 2592 1359 1371 :=
  segment_of_check markerChunk161 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk162 : List ℕ :=
  [0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 31, 0, 1303, 79, 163]

private theorem segment162 : Segment 2592 2608 1371 1376 :=
  segment_of_check markerChunk162 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk163 : List ℕ :=
  [0, 0, 0, 0, 67, 1307, 523, 0, 0, 0, 0, 131, 0, 23, 0, 0]

private theorem segment163 : Segment 2608 2624 1376 1381 :=
  segment_of_check markerChunk163 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk164 : List ℕ :=
  [7, 0, 71, 0, 239, 263, 0, 47, 0, 439, 31, 659, 0, 1319, 0, 11]

private theorem segment164 : Segment 2624 2640 1381 1391 :=
  segment_of_check markerChunk164 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk165 : List ℕ :=
  [139, 0, 0, 0, 23, 7, 2647, 331, 883, 0, 0, 0, 379, 1327, 59, 83]

private theorem segment165 : Segment 2640 2656 1391 1401 :=
  segment_of_check markerChunk165 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk166 : List ℕ :=
  [0, 443, 2659, 19, 887, 11, 2663, 0, 0, 43, 127, 0, 0, 0, 2671, 167]

private theorem segment166 : Segment 2656 2672 1401 1411 :=
  segment_of_check markerChunk166 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk167 : List ℕ :=
  [11, 191, 107, 223, 0, 103, 47, 67, 383, 0, 2683, 0, 179, 79, 2687, 7]

private theorem segment167 : Segment 2672 2688 1411 1424 :=
  segment_of_check markerChunk167 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk168 : List ℕ :=
  [0, 0, 23, 0, 0, 0, 11, 0, 31, 71, 2699, 0, 0, 0, 0, 0]

private theorem segment168 : Segment 2688 2704 1424 1429 :=
  segment_of_check markerChunk168 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk169 : List ℕ :=
  [0, 0, 2707, 0, 43, 271, 2711, 0, 0, 59, 0, 0, 19, 151, 2719, 0]

private theorem segment169 : Segment 2704 2720 1429 1437 :=
  segment_of_check markerChunk169 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk170 : List ℕ :=
  [907, 0, 0, 227, 0, 47, 0, 31, 0, 0, 2731, 683, 911, 1367, 547, 19]

private theorem segment170 : Segment 2720 2736 1437 1447 :=
  segment_of_check markerChunk170 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk171 : List ℕ :=
  [23, 0, 83, 0, 0, 0, 211, 7, 0, 0, 67, 0, 0, 11, 131, 43]

private theorem segment171 : Segment 2736 2752 1447 1455 :=
  segment_of_check markerChunk171 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk172 : List ℕ :=
  [0, 0, 0, 0, 919, 0, 0, 23, 251, 0, 307, 691, 79, 0, 2767, 0]

private theorem segment172 : Segment 2752 2768 1455 1462 :=
  segment_of_check markerChunk172 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk173 : List ℕ :=
  [71, 0, 163, 11, 59, 0, 0, 347, 0, 463, 0, 139, 103, 107, 23, 0]

private theorem segment173 : Segment 2768 2784 1462 1472 :=
  segment_of_check markerChunk173 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk174 : List ℕ :=
  [0, 199, 0, 0, 0, 31, 2791, 0, 19, 127, 43, 0, 0, 1399, 311, 7]

private theorem segment174 : Segment 2784 2800 1472 1481 :=
  segment_of_check markerChunk174 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk175 : List ℕ :=
  [0, 467, 2803, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 563, 11]

private theorem segment175 : Segment 2800 2816 1481 1486 :=
  segment_of_check markerChunk175 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk176 : List ℕ :=
  [0, 0, 2819, 47, 31, 83, 0, 0, 0, 0, 0, 0, 0, 283, 0, 59]

private theorem segment176 : Segment 2816 2832 1486 1492 :=
  segment_of_check markerChunk176 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk177 : List ℕ :=
  [0, 0, 7, 0, 0, 43, 167, 71, 947, 0, 2843, 79, 0, 1423, 0, 0]

private theorem segment177 : Segment 2832 2848 1492 1500 :=
  segment_of_check markerChunk177 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk178 : List ℕ :=
  [0, 19, 2851, 31, 0, 1427, 571, 0, 0, 0, 0, 0, 0, 0, 0, 179]

private theorem segment178 : Segment 2848 2864 1500 1506 :=
  segment_of_check markerChunk178 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk179 : List ℕ :=
  [191, 0, 0, 239, 151, 0, 0, 359, 0, 479, 23, 719, 0, 1439, 2879, 0]

private theorem segment179 : Segment 2864 2880 1506 1515 :=
  segment_of_check markerChunk179 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk180 : List ℕ :=
  [67, 131, 31, 103, 0, 0, 2887, 19, 107, 0, 59, 0, 263, 1447, 0, 0]

private theorem segment180 : Segment 2880 2896 1515 1525 :=
  segment_of_check markerChunk180 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk181 : List ℕ :=
  [0, 23, 223, 0, 967, 1451, 2903, 11, 83, 0, 19, 727, 0, 0, 71, 0]

private theorem segment181 : Segment 2896 2912 1525 1535 :=
  segment_of_check markerChunk181 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk182 : List ℕ :=
  [971, 47, 0, 3, 0, 1459, 139, 0, 127, 487, 79, 43, 0, 19, 2927, 0]

private theorem segment182 : Segment 2912 2928 1535 1546 :=
  segment_of_check markerChunk182 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk183 : List ℕ :=
  [0, 0, 0, 0, 419, 163, 587, 367, 0, 0, 2939, 7, 0, 1471, 0, 23]

private theorem segment183 : Segment 2928 2944 1546 1554 :=
  segment_of_check markerChunk183 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk184 : List ℕ :=
  [31, 491, 0, 67, 983, 59, 227, 0, 0, 211, 0, 739, 0, 0, 0, 0]

private theorem segment184 : Segment 2944 2960 1554 1562 :=
  segment_of_check markerChunk184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk185 : List ℕ :=
  [47, 0, 2963, 19, 0, 1483, 43, 0, 0, 11, 2971, 743, 991, 1487, 0, 31]

private theorem segment185 : Segment 2960 2976 1562 1573 :=
  segment_of_check markerChunk185 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk186 : List ℕ :=
  [0, 0, 331, 0, 271, 71, 0, 0, 199, 0, 103, 83, 0, 23, 0, 0]

private theorem segment186 : Segment 2976 2992 1573 1580 :=
  segment_of_check markerChunk186 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk187 : List ℕ :=
  [0, 499, 599, 107, 0, 1499, 2999, 0, 0, 79, 0, 751, 0, 167, 0, 47]

private theorem segment187 : Segment 2992 3008 1580 1589 :=
  segment_of_check markerChunk187 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk188 : List ℕ :=
  [59, 43, 3011, 251, 131, 0, 67, 0, 431, 503, 3019, 151, 0, 1511, 3023, 7]

private theorem segment188 : Segment 3008 3024 1589 1602 :=
  segment_of_check markerChunk188 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk189 : List ℕ :=
  [11, 0, 0, 0, 0, 0, 0, 379, 0, 0, 607, 23, 0, 31, 0, 19]

private theorem segment189 : Segment 3024 3040 1602 1608 :=
  segment_of_check markerChunk189 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk190 : List ℕ :=
  [0, 0, 179, 0, 0, 1523, 0, 127, 0, 0, 0, 0, 71, 0, 47, 191]

private theorem segment190 : Segment 3040 3056 1608 1614 :=
  segment_of_check markerChunk190 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk191 : List ℕ :=
  [1019, 139, 23, 0, 0, 1531, 0, 383, 0, 0, 3067, 59, 31, 307, 83, 3]

private theorem segment191 : Segment 3056 3072 1614 1625 :=
  segment_of_check markerChunk191 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk192 : List ℕ :=
  [439, 0, 0, 0, 0, 19, 3079, 11, 79, 67, 3083, 0, 0, 1543, 7, 0]

private theorem segment192 : Segment 3072 3088 1625 1634 :=
  segment_of_check markerChunk192 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk193 : List ℕ :=
  [0, 103, 0, 0, 1031, 0, 619, 43, 163, 0, 0, 31, 443, 47, 107, 0]

private theorem segment193 : Segment 3088 3104 1634 1643 :=
  segment_of_check markerChunk193 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk194 : List ℕ :=
  [23, 0, 239, 0, 0, 311, 0, 0, 283, 0, 0, 0, 1039, 1559, 3119, 0]

private theorem segment194 : Segment 3104 3120 1643 1650 :=
  segment_of_check markerChunk194 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk195 : List ℕ :=
  [0, 223, 347, 71, 0, 0, 59, 23, 0, 0, 0, 0, 0, 1567, 19, 7]

private theorem segment195 : Segment 3120 3136 1650 1658 :=
  segment_of_check markerChunk195 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk196 : List ℕ :=
  [0, 523, 0, 0, 0, 1571, 0, 131, 0, 0, 0, 787, 67, 7, 0, 0]

private theorem segment196 : Segment 3136 3152 1658 1664 :=
  segment_of_check markerChunk196 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk197 : List ℕ :=
  [1051, 83, 631, 263, 0, 1579, 0, 79, 0, 31, 3163, 0, 211, 1583, 3167, 11]

private theorem segment197 : Segment 3152 3168 1664 1676 :=
  segment_of_check markerChunk197 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk198 : List ℕ :=
  [0, 0, 151, 0, 167, 23, 127, 0, 0, 227, 0, 0, 0, 43, 0, 199]

private theorem segment198 : Segment 3168 3184 1676 1683 :=
  segment_of_check markerChunk198 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk199 : List ℕ :=
  [0, 59, 3187, 0, 1063, 0, 3191, 19, 103, 0, 71, 47, 139, 0, 0, 0]

private theorem segment199 : Segment 3184 3200 1683 1692 :=
  segment_of_check markerChunk199 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk200 : List ℕ :=
  [0, 0, 3203, 0, 0, 0, 0, 0, 0, 107, 19, 0, 0, 1607, 643, 67]

private theorem segment200 : Segment 3200 3216 1692 1698 :=
  segment_of_check markerChunk200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk201 : List ℕ :=
  [0, 0, 0, 23, 0, 179, 0, 31, 43, 0, 0, 0, 0, 19, 359, 0]

private theorem segment201 : Segment 3216 3232 1698 1704 :=
  segment_of_check markerChunk201 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk202 : List ℕ :=
  [0, 11, 647, 0, 83, 1619, 79, 0, 463, 0, 47, 811, 59, 0, 191, 0]

private theorem segment202 : Segment 3232 3248 1704 1714 :=
  segment_of_check markerChunk202 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk203 : List ℕ :=
  [19, 0, 3251, 271, 0, 1627, 31, 0, 0, 0, 3259, 163, 1087, 0, 251, 0]

private theorem segment203 : Segment 3248 3264 1714 1723 :=
  segment_of_check markerChunk203 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk204 : List ℕ :=
  [0, 71, 11, 43, 467, 0, 3271, 0, 1091, 0, 131, 0, 0, 0, 0, 0]

private theorem segment204 : Segment 3264 3280 1723 1730 :=
  segment_of_check markerChunk204 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk205 : List ℕ :=
  [0, 547, 67, 0, 0, 0, 0, 0, 23, 47, 0, 823, 0, 0, 659, 103]

private theorem segment205 : Segment 3280 3296 1730 1737 :=
  segment_of_check markerChunk205 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk206 : List ℕ :=
  [0, 0, 3299, 11, 0, 127, 367, 59, 0, 0, 3307, 827, 1103, 331, 43, 23]

private theorem segment206 : Segment 3296 3312 1737 1748 :=
  segment_of_check markerChunk206 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk207 : List ℕ :=
  [0, 0, 0, 0, 107, 79, 3319, 83, 0, 151, 3323, 0, 19, 1663, 0, 0]

private theorem segment207 : Segment 3312 3328 1748 1756 :=
  segment_of_check markerChunk207 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk208 : List ℕ :=
  [0, 0, 3331, 0, 0, 1667, 0, 139, 71, 0, 0, 167, 0, 0, 3343, 19]

private theorem segment208 : Segment 3328 3344 1756 1763 :=
  segment_of_check markerChunk208 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk209 : List ℕ :=
  [223, 239, 3347, 31, 0, 67, 0, 419, 479, 43, 0, 839, 0, 0, 3359, 7]

private theorem segment209 : Segment 3344 3360 1763 1774 :=
  segment_of_check markerChunk209 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk210 : List ℕ :=
  [0, 0, 59, 0, 0, 0, 0, 0, 1123, 0, 3371, 0, 0, 0, 0, 211]

private theorem segment210 : Segment 3360 3376 1774 1778 :=
  segment_of_check markerChunk210 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk211 : List ℕ :=
  [307, 563, 0, 0, 23, 0, 199, 47, 0, 0, 0, 11, 0, 0, 3391, 0]

private theorem segment211 : Segment 3376 3392 1778 1785 :=
  segment_of_check markerChunk211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk212 : List ℕ :=
  [0, 0, 0, 283, 79, 1699, 103, 0, 179, 7, 83, 0, 227, 131, 3407, 71]

private theorem segment212 : Segment 3392 3408 1785 1796 :=
  segment_of_check markerChunk212 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk213 : List ℕ :=
  [487, 31, 379, 0, 0, 0, 683, 0, 67, 0, 263, 19, 311, 59, 163, 107]

private theorem segment213 : Segment 3408 3424 1796 1807 :=
  segment_of_check markerChunk213 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk214 : List ℕ :=
  [0, 571, 0, 0, 127, 7, 0, 0, 0, 0, 0, 859, 491, 191, 0, 43]

private theorem segment214 : Segment 3424 3440 1807 1814 :=
  segment_of_check markerChunk214 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk215 : List ℕ :=
  [0, 0, 0, 0, 0, 1723, 383, 431, 0, 23, 0, 863, 1151, 0, 691, 3]

private theorem segment215 : Segment 3440 3456 1814 1822 :=
  segment_of_check markerChunk215 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk216 : List ℕ :=
  [0, 19, 0, 0, 0, 0, 3463, 0, 11, 0, 3467, 0, 0, 347, 0, 31]

private theorem segment216 : Segment 3456 3472 1822 1828 :=
  segment_of_check markerChunk216 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk217 : List ℕ :=
  [151, 0, 139, 79, 0, 47, 71, 0, 59, 0, 43, 67, 0, 83, 0, 0]

private theorem segment217 : Segment 3472 3488 1828 1837 :=
  segment_of_check markerChunk217 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk218 : List ℕ :=
  [1163, 0, 3491, 0, 499, 1747, 0, 23, 0, 0, 3499, 7, 0, 103, 0, 0]

private theorem segment218 : Segment 3488 3504 1837 1845 :=
  segment_of_check markerChunk218 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk219 : List ℕ :=
  [0, 0, 167, 0, 0, 0, 3511, 439, 1171, 251, 0, 0, 0, 1759, 23, 11]

private theorem segment219 : Segment 3504 3520 1845 1853 :=
  segment_of_check markerChunk219 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk220 : List ℕ :=
  [503, 587, 271, 0, 47, 43, 3527, 7, 0, 0, 107, 883, 0, 31, 0, 0]

private theorem segment220 : Segment 3520 3536 1853 1863 :=
  segment_of_check markerChunk220 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk221 : List ℕ :=
  [131, 0, 3539, 59, 0, 23, 0, 443, 0, 0, 3547, 887, 0, 71, 67, 0]

private theorem segment221 : Segment 3536 3552 1863 1872 :=
  segment_of_check markerChunk221 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk222 : List ℕ :=
  [19, 0, 79, 127, 0, 0, 3559, 0, 1187, 0, 0, 11, 31, 1783, 0, 223]

private theorem segment222 : Segment 3552 3568 1872 1881 :=
  segment_of_check markerChunk222 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk223 : List ℕ :=
  [83, 0, 3571, 47, 0, 1787, 0, 0, 0, 0, 0, 179, 0, 199, 3583, 7]

private theorem segment223 : Segment 3568 3584 1881 1889 :=
  segment_of_check markerChunk223 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk224 : List ℕ :=
  [239, 163, 211, 23, 0, 359, 19, 0, 0, 599, 719, 31, 0, 0, 0, 0]

private theorem segment224 : Segment 3584 3600 1889 1898 :=
  segment_of_check markerChunk224 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk225 : List ℕ :=
  [0, 0, 0, 0, 103, 0, 3607, 0, 0, 19, 0, 43, 0, 139, 0, 0]

private theorem segment225 : Segment 3600 3616 1898 1903 :=
  segment_of_check markerChunk225 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk226 : List ℕ :=
  [0, 67, 47, 0, 71, 1811, 3623, 151, 0, 0, 31, 907, 191, 11, 3631, 227]

private theorem segment226 : Segment 3616 3632 1903 1915 :=
  segment_of_check markerChunk226 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk227 : List ℕ :=
  [0, 79, 727, 0, 0, 107, 0, 0, 331, 607, 3643, 911, 0, 1823, 0, 19]

private theorem segment227 : Segment 3632 3648 1915 1924 :=
  segment_of_check markerChunk227 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk228 : List ℕ :=
  [0, 0, 0, 83, 0, 0, 43, 0, 0, 59, 3659, 0, 523, 1831, 0, 0]

private theorem segment228 : Segment 3648 3664 1924 1930 :=
  segment_of_check markerChunk228 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk229 : List ℕ :=
  [0, 47, 0, 131, 1223, 367, 3671, 0, 0, 167, 7, 919, 0, 0, 283, 23]

private theorem segment229 : Segment 3664 3680 1930 1940 :=
  segment_of_check markerChunk229 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk230 : List ℕ :=
  [0, 263, 127, 307, 67, 0, 0, 0, 31, 0, 3691, 71, 1231, 1847, 739, 11]

private theorem segment230 : Segment 3680 3696 1940 1951 :=
  segment_of_check markerChunk230 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk231 : List ℕ :=
  [0, 43, 0, 0, 0, 0, 23, 463, 19, 0, 0, 103, 0, 0, 0, 0]

private theorem segment231 : Segment 3696 3712 1951 1956 :=
  segment_of_check markerChunk231 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk232 : List ℕ :=
  [79, 619, 743, 0, 59, 0, 3719, 31, 0, 0, 0, 19, 0, 23, 3727, 0]

private theorem segment232 : Segment 3712 3728 1956 1965 :=
  segment_of_check markerChunk232 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk233 : List ℕ :=
  [0, 0, 0, 311, 0, 1867, 83, 467, 0, 0, 3739, 0, 43, 1871, 0, 0]

private theorem segment233 : Segment 3728 3744 1965 1972 :=
  segment_of_check markerChunk233 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk234 : List ℕ :=
  [107, 0, 0, 0, 163, 0, 31, 67, 139, 0, 751, 0, 0, 1879, 179, 47]

private theorem segment234 : Segment 3744 3760 1972 1981 :=
  segment_of_check markerChunk234 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk235 : List ℕ :=
  [0, 19, 71, 0, 251, 0, 3767, 0, 0, 0, 419, 0, 11, 0, 151, 59]

private theorem segment235 : Segment 3760 3776 1981 1989 :=
  segment_of_check markerChunk235 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk236 : List ℕ :=
  [1259, 0, 3779, 7, 199, 0, 0, 43, 0, 631, 0, 947, 0, 379, 223, 79]

private theorem segment236 : Segment 3776 3792 1989 1999 :=
  segment_of_check markerChunk236 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk237 : List ℕ :=
  [0, 271, 23, 0, 0, 211, 131, 19, 0, 0, 3803, 0, 0, 0, 47, 0]

private theorem segment237 : Segment 3792 3808 1999 2006 :=
  segment_of_check markerChunk237 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk238 : List ℕ :=
  [0, 127, 103, 0, 0, 1907, 0, 0, 347, 83, 67, 191, 0, 0, 3823, 239]

private theorem segment238 : Segment 3808 3824 2006 2015 :=
  segment_of_check markerChunk238 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk239 : List ℕ :=
  [0, 0, 0, 0, 547, 383, 0, 479, 0, 71, 59, 0, 1279, 0, 0, 0]

private theorem segment239 : Segment 3824 3840 2015 2021 :=
  segment_of_check markerChunk239 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk240 : List ℕ :=
  [167, 0, 0, 31, 0, 0, 3847, 0, 1283, 11, 3851, 107, 0, 47, 0, 0]

private theorem segment240 : Segment 3840 3856 2021 2029 :=
  segment_of_check markerChunk240 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk241 : List ℕ :=
  [0, 643, 227, 0, 0, 1931, 3863, 23, 0, 0, 0, 967, 0, 43, 79, 11]

private theorem segment241 : Segment 3856 3872 2029 2038 :=
  segment_of_check markerChunk241 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk242 : List ℕ :=
  [1291, 0, 31, 19, 0, 0, 431, 0, 0, 647, 0, 971, 0, 67, 23, 3]

private theorem segment242 : Segment 3872 3888 2038 2047 :=
  segment_of_check markerChunk242 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk243 : List ℕ :=
  [0, 0, 0, 139, 0, 59, 0, 487, 0, 0, 0, 0, 83, 1951, 0, 0]

private theorem segment243 : Segment 3888 3904 2047 2052 :=
  segment_of_check markerChunk243 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk244 : List ℕ :=
  [71, 31, 3907, 0, 1303, 23, 3911, 163, 43, 103, 0, 0, 0, 0, 3919, 7]

private theorem segment244 : Segment 3904 3920 2052 2063 :=
  segment_of_check markerChunk244 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk245 : List ℕ :=
  [1307, 0, 3923, 0, 0, 151, 0, 491, 0, 131, 3931, 983, 23, 0, 787, 0]

private theorem segment245 : Segment 3920 3936 2063 2072 :=
  segment_of_check markerChunk245 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk246 : List ℕ :=
  [127, 179, 0, 0, 563, 0, 3943, 0, 263, 0, 3947, 47, 359, 79, 439, 19]

private theorem segment246 : Segment 3936 3952 2072 2083 :=
  segment_of_check markerChunk246 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk247 : List ℕ :=
  [67, 659, 0, 43, 1319, 1979, 107, 11, 0, 283, 0, 991, 0, 0, 3967, 31]

private theorem segment247 : Segment 3952 3968 2083 2094 :=
  segment_of_check markerChunk247 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk248 : List ℕ :=
  [7, 0, 19, 331, 0, 1987, 0, 71, 0, 0, 0, 199, 1327, 0, 0, 83]

private theorem segment248 : Segment 3968 3984 2094 2102 :=
  segment_of_check markerChunk248 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk249 : List ℕ :=
  [0, 0, 443, 0, 0, 19, 307, 499, 11, 0, 47, 0, 571, 1999, 43, 0]

private theorem segment249 : Segment 3984 4000 2102 2111 :=
  segment_of_check markerChunk249 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk250 : List ℕ :=
  [0, 0, 4003, 0, 0, 2003, 4007, 167, 211, 0, 191, 59, 0, 223, 0, 251]

private theorem segment250 : Segment 4000 4016 2111 2120 :=
  segment_of_check markerChunk250 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk251 : List ℕ :=
  [103, 0, 4019, 67, 0, 2011, 0, 503, 23, 0, 4027, 0, 79, 31, 139, 7]

private theorem segment251 : Segment 4016 4032 2120 2131 :=
  segment_of_check markerChunk251 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk252 : List ℕ :=
  [0, 0, 0, 0, 367, 0, 0, 0, 0, 47, 311, 0, 0, 0, 71, 23]

private theorem segment252 : Segment 4032 4048 2131 2136 :=
  segment_of_check markerChunk252 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk253 : List ℕ :=
  [0, 0, 4051, 0, 0, 2027, 811, 0, 0, 0, 0, 0, 131, 0, 239, 127]

private theorem segment253 : Segment 4048 4064 2136 2142 :=
  segment_of_check markerChunk253 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk254 : List ℕ :=
  [271, 107, 83, 0, 0, 0, 59, 0, 0, 0, 163, 1019, 151, 2039, 4079, 0]

private theorem segment254 : Segment 4064 4080 2142 2151 :=
  segment_of_check markerChunk254 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk255 : List ℕ :=
  [0, 0, 0, 0, 43, 227, 67, 0, 47, 0, 4091, 31, 0, 0, 0, 0]

private theorem segment255 : Segment 4080 4096 2151 2157 :=
  segment_of_check markerChunk255 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk256 : List ℕ :=
  [0, 683, 4099, 0, 1367, 0, 0, 19, 0, 0, 0, 79, 587, 0, 4111, 0]

private theorem segment256 : Segment 4096 4112 2157 2164 :=
  segment_of_check markerChunk256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk257 : List ℕ :=
  [0, 0, 823, 7, 179, 71, 0, 103, 0, 0, 31, 1031, 11, 2063, 4127, 43]

private theorem segment257 : Segment 4112 4128 2164 2175 :=
  segment_of_check markerChunk257 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk258 : List ℕ :=
  [0, 59, 0, 0, 0, 0, 827, 47, 0, 0, 4139, 23, 0, 0, 0, 0]

private theorem segment258 : Segment 4128 4144 2175 2180 :=
  segment_of_check markerChunk258 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk259 : List ℕ :=
  [0, 691, 0, 0, 0, 83, 0, 0, 0, 67, 0, 1039, 0, 11, 4159, 0]

private theorem segment259 : Segment 4144 4160 2180 2186 :=
  segment_of_check markerChunk259 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk260 : List ℕ :=
  [0, 0, 0, 347, 0, 2083, 463, 0, 379, 139, 0, 0, 107, 2087, 167, 0]

private theorem segment260 : Segment 4160 4176 2186 2194 :=
  segment_of_check markerChunk260 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk261 : List ℕ :=
  [0, 0, 199, 19, 0, 0, 0, 523, 31, 23, 79, 0, 71, 419, 127, 131]

private theorem segment261 : Segment 4176 4192 2194 2204 :=
  segment_of_check markerChunk261 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk262 : List ℕ :=
  [599, 0, 839, 0, 1399, 2099, 19, 7, 0, 191, 467, 1051, 0, 0, 0, 263]

private theorem segment262 : Segment 4192 4208 2204 2214 :=
  segment_of_check markerChunk262 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk263 : List ℕ :=
  [0, 0, 4211, 0, 383, 43, 0, 31, 0, 0, 4219, 211, 67, 2111, 103, 11]

private theorem segment263 : Segment 4208 4224 2214 2224 :=
  segment_of_check markerChunk263 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk264 : List ℕ :=
  [0, 0, 0, 151, 0, 47, 4231, 23, 83, 0, 11, 0, 223, 163, 0, 0]

private theorem segment264 : Segment 4224 4240 2224 2232 :=
  segment_of_check markerChunk264 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk265 : List ℕ :=
  [0, 0, 4243, 0, 283, 0, 0, 59, 607, 0, 0, 1063, 0, 0, 0, 19]

private theorem segment265 : Segment 4240 4256 2232 2238 :=
  segment_of_check markerChunk265 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk266 : List ℕ :=
  [43, 0, 4259, 71, 0, 2131, 0, 0, 0, 79, 251, 0, 1423, 0, 4271, 0]

private theorem segment266 : Segment 4256 4272 2238 2246 :=
  segment_of_check markerChunk266 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk267 : List ℕ :=
  [0, 0, 19, 0, 47, 31, 0, 107, 1427, 0, 4283, 0, 0, 2143, 0, 67]

private theorem segment267 : Segment 4272 4288 2246 2254 :=
  segment_of_check markerChunk267 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk268 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 859, 179, 0, 307, 0, 43, 23, 239, 331, 0]

private theorem segment268 : Segment 4288 4304 2254 2261 :=
  segment_of_check markerChunk268 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk269 : List ℕ :=
  [0, 0, 0, 359, 139, 431, 479, 11, 227, 719, 863, 83, 1439, 127, 0, 0]

private theorem segment269 : Segment 4304 4320 2261 2272 :=
  segment_of_check markerChunk269 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk270 : List ℕ :=
  [0, 0, 131, 47, 0, 103, 4327, 0, 0, 0, 71, 19, 619, 0, 0, 271]

private theorem segment270 : Segment 4320 4336 2272 2280 :=
  segment_of_check markerChunk270 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk271 : List ℕ :=
  [0, 0, 4339, 31, 1447, 167, 0, 0, 79, 0, 23, 1087, 0, 0, 0, 0]

private theorem segment271 : Segment 4336 4352 2280 2287 :=
  segment_of_check markerChunk271 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk272 : List ℕ :=
  [1451, 311, 67, 11, 0, 2179, 0, 0, 0, 727, 4363, 1091, 0, 59, 0, 0]

private theorem segment272 : Segment 4352 4368 2287 2296 :=
  segment_of_check markerChunk272 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk273 : List ℕ :=
  [0, 23, 47, 0, 0, 3, 7, 547, 1459, 199, 151, 0, 0, 0, 487, 0]

private theorem segment273 : Segment 4368 4384 2296 2305 :=
  segment_of_check markerChunk273 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk274 : List ℕ :=
  [0, 43, 107, 0, 19, 439, 4391, 0, 191, 0, 0, 0, 0, 0, 83, 11]

private theorem segment274 : Segment 4384 4400 2305 2313 :=
  segment_of_check markerChunk274 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk275 : List ℕ :=
  [163, 71, 0, 367, 0, 2203, 0, 0, 0, 7, 0, 1103, 1471, 2207, 883, 23]

private theorem segment275 : Segment 4400 4416 2313 2323 :=
  segment_of_check markerChunk275 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk276 : List ℕ :=
  [631, 47, 491, 0, 0, 67, 4423, 79, 59, 0, 0, 0, 103, 443, 211, 0]

private theorem segment276 : Segment 4416 4432 2323 2333 :=
  segment_of_check markerChunk276 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk277 : List ℕ :=
  [31, 739, 887, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 19, 4447, 139]

private theorem segment277 : Segment 4432 4448 2333 2340 :=
  segment_of_check markerChunk277 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk278 : List ℕ :=
  [1483, 0, 4451, 0, 0, 131, 11, 0, 0, 743, 0, 223, 1487, 0, 4463, 31]

private theorem segment278 : Segment 4448 4464 2340 2349 :=
  segment_of_check markerChunk278 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk279 : List ℕ :=
  [47, 0, 0, 0, 0, 0, 263, 43, 71, 0, 179, 0, 0, 2239, 0, 7]

private theorem segment279 : Segment 4464 4480 2349 2356 :=
  segment_of_check markerChunk279 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk280 : List ℕ :=
  [0, 83, 4483, 59, 23, 2243, 0, 0, 67, 0, 499, 1123, 0, 107, 31, 0]

private theorem segment280 : Segment 4480 4496 2356 2366 :=
  segment_of_check markerChunk280 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk281 : List ℕ :=
  [1499, 0, 0, 0, 643, 2251, 79, 563, 0, 751, 4507, 23, 167, 0, 347, 47]

private theorem segment281 : Segment 4496 4512 2366 2377 :=
  segment_of_check markerChunk281 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk282 : List ℕ :=
  [0, 0, 43, 0, 0, 251, 4519, 0, 0, 19, 4523, 0, 0, 0, 503, 283]

private theorem segment282 : Segment 4512 4528 2377 2384 :=
  segment_of_check markerChunk282 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk283 : List ℕ :=
  [647, 151, 0, 103, 1511, 2267, 907, 7, 0, 0, 0, 227, 239, 0, 59, 71]

private theorem segment283 : Segment 4528 4544 2384 2395 :=
  segment_of_check markerChunk283 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk284 : List ℕ :=
  [0, 0, 4547, 379, 0, 0, 0, 0, 0, 23, 911, 67, 31, 0, 0, 19]

private theorem segment284 : Segment 4544 4560 2395 2402 :=
  segment_of_check markerChunk284 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk285 : List ℕ :=
  [0, 0, 0, 163, 83, 0, 4567, 571, 1523, 0, 0, 127, 0, 2287, 0, 0]

private theorem segment285 : Segment 4560 4576 2402 2409 :=
  segment_of_check markerChunk285 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk286 : List ℕ :=
  [199, 0, 0, 0, 0, 79, 4583, 191, 131, 0, 139, 0, 0, 0, 4591, 0]

private theorem segment286 : Segment 4576 4592 2409 2416 :=
  segment_of_check markerChunk286 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk287 : List ℕ :=
  [1531, 0, 919, 383, 0, 19, 0, 23, 107, 59, 4603, 1151, 307, 47, 271, 3]

private theorem segment287 : Segment 4592 4608 2416 2429 :=
  segment_of_check markerChunk287 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk288 : List ℕ :=
  [419, 0, 0, 0, 659, 0, 71, 0, 19, 0, 0, 11, 0, 2311, 67, 0]

private theorem segment288 : Segment 4608 4624 2429 2436 :=
  segment_of_check markerChunk288 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk289 : List ℕ :=
  [0, 0, 0, 0, 1543, 463, 0, 0, 0, 331, 103, 0, 0, 0, 4639, 0]

private theorem segment289 : Segment 4624 4640 2436 2441 :=
  segment_of_check markerChunk289 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk290 : List ℕ :=
  [0, 211, 4643, 43, 0, 0, 0, 83, 0, 31, 4651, 1163, 47, 179, 19, 0]

private theorem segment290 : Segment 4640 4656 2441 2451 :=
  segment_of_check markerChunk290 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk291 : List ℕ :=
  [0, 0, 0, 0, 79, 0, 4663, 0, 311, 0, 359, 0, 0, 467, 0, 0]

private theorem segment291 : Segment 4656 4672 2451 2456 :=
  segment_of_check markerChunk291 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk292 : List ℕ :=
  [0, 0, 0, 167, 1559, 2339, 4679, 0, 151, 0, 223, 1171, 0, 71, 0, 0]

private theorem segment292 : Segment 4672 4688 2456 2464 :=
  segment_of_check markerChunk292 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk293 : List ℕ :=
  [0, 67, 4691, 23, 19, 2347, 0, 587, 0, 0, 127, 47, 1567, 2351, 4703, 7]

private theorem segment293 : Segment 4688 4704 2464 2476 :=
  segment_of_check markerChunk293 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk294 : List ℕ :=
  [0, 0, 523, 107, 0, 0, 0, 31, 1571, 0, 0, 131, 0, 0, 0, 59]

private theorem segment294 : Segment 4704 4720 2476 2482 :=
  segment_of_check markerChunk294 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk295 : List ℕ :=
  [0, 787, 4723, 0, 7, 139, 163, 0, 0, 43, 83, 0, 0, 263, 947, 0]

private theorem segment295 : Segment 4720 4736 2482 2491 :=
  segment_of_check markerChunk295 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk296 : List ℕ :=
  [1579, 103, 0, 79, 431, 2371, 31, 0, 0, 0, 0, 1187, 1583, 19, 4751, 11]

private theorem segment296 : Segment 4736 4752 2491 2502 :=
  segment_of_check markerChunk296 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk297 : List ℕ :=
  [0, 0, 0, 0, 71, 0, 4759, 0, 23, 0, 0, 0, 0, 2383, 227, 0]

private theorem segment297 : Segment 4752 4768 2502 2507 :=
  segment_of_check markerChunk297 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk298 : List ℕ :=
  [251, 0, 367, 0, 43, 31, 191, 199, 0, 0, 59, 239, 683, 0, 4783, 23]

private theorem segment298 : Segment 4768 4784 2507 2518 :=
  segment_of_check markerChunk298 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk299 : List ℕ :=
  [0, 0, 4787, 19, 0, 479, 0, 599, 0, 47, 0, 0, 0, 2399, 4799, 0]

private theorem segment299 : Segment 4784 4800 2518 2525 :=
  segment_of_check markerChunk299 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk300 : List ℕ :=
  [0, 7, 0, 0, 31, 0, 23, 0, 0, 0, 283, 0, 0, 83, 107, 43]

private theorem segment300 : Segment 4800 4816 2525 2532 :=
  segment_of_check markerChunk300 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk301 : List ℕ :=
  [0, 0, 79, 0, 1607, 2411, 0, 67, 0, 127, 0, 71, 439, 23, 4831, 151]

private theorem segment301 : Segment 4816 4832 2532 2542 :=
  segment_of_check markerChunk301 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk302 : List ℕ :=
  [179, 0, 967, 31, 691, 59, 0, 11, 103, 0, 167, 0, 19, 2423, 131, 0]

private theorem segment302 : Segment 4832 4848 2542 2553 :=
  segment_of_check markerChunk302 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk303 : List ℕ :=
  [0, 0, 11, 0, 211, 0, 971, 607, 1619, 347, 0, 0, 0, 0, 0, 19]

private theorem segment303 : Segment 4848 4864 2553 2560 :=
  segment_of_check markerChunk303 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk304 : List ℕ :=
  [139, 811, 0, 0, 0, 487, 4871, 0, 443, 0, 0, 0, 0, 271, 0, 0]

private theorem segment304 : Segment 4864 4880 2560 2566 :=
  segment_of_check markerChunk304 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk305 : List ℕ :=
  [1627, 0, 0, 0, 0, 0, 0, 47, 0, 163, 0, 1223, 0, 2447, 0, 0]

private theorem segment305 : Segment 4880 4896 2566 2571 :=
  segment_of_check markerChunk305 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk306 : List ℕ :=
  [83, 79, 71, 7, 0, 43, 4903, 0, 0, 223, 0, 0, 0, 491, 0, 307]

private theorem segment306 : Segment 4896 4912 2571 2580 :=
  segment_of_check markerChunk306 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk307 : List ℕ :=
  [0, 0, 983, 0, 0, 2459, 4919, 0, 0, 107, 547, 1231, 0, 0, 379, 11]

private theorem segment307 : Segment 4912 4928 2580 2588 :=
  segment_of_check markerChunk307 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk308 : List ℕ :=
  [0, 0, 4931, 0, 0, 2467, 47, 0, 0, 823, 0, 19, 0, 0, 4943, 103]

private theorem segment308 : Segment 4928 4944 2588 2595 :=
  segment_of_check markerChunk308 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk309 : List ℕ :=
  [43, 0, 0, 0, 0, 11, 4951, 619, 127, 0, 991, 59, 0, 67, 0, 31]

private theorem segment309 : Segment 4944 4960 2595 2604 :=
  segment_of_check markerChunk309 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk310 : List ℕ :=
  [0, 827, 0, 0, 331, 191, 4967, 23, 0, 71, 0, 0, 0, 0, 199, 311]

private theorem segment310 : Segment 4960 4976 2604 2612 :=
  segment_of_check markerChunk310 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk311 : List ℕ :=
  [79, 131, 383, 83, 0, 0, 151, 0, 0, 0, 4987, 43, 1663, 499, 31, 0]

private theorem segment311 : Segment 4976 4992 2612 2622 :=
  segment_of_check markerChunk311 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk312 : List ℕ :=
  [0, 227, 0, 0, 263, 0, 4999, 0, 1667, 0, 5003, 139, 0, 2503, 0, 0]

private theorem segment312 : Segment 4992 5008 2622 2629 :=
  segment_of_check markerChunk312 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk313 : List ℕ :=
  [0, 167, 5011, 179, 0, 0, 59, 19, 0, 0, 239, 251, 0, 31, 5023, 0]

private theorem segment313 : Segment 5008 5024 2629 2638 :=
  segment_of_check markerChunk313 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk314 : List ℕ :=
  [67, 359, 0, 419, 107, 503, 43, 0, 719, 839, 0, 1259, 0, 0, 5039, 7]

private theorem segment314 : Segment 5024 5040 2638 2649 :=
  segment_of_check markerChunk314 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk315 : List ℕ :=
  [71, 0, 0, 0, 0, 0, 103, 631, 0, 0, 5051, 0, 163, 19, 0, 79]

private theorem segment315 : Segment 5040 5056 2649 2656 :=
  segment_of_check markerChunk315 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk316 : List ℕ :=
  [0, 0, 5059, 23, 0, 2531, 83, 211, 0, 0, 563, 0, 0, 0, 0, 0]

private theorem segment316 : Segment 5056 5072 2656 2662 :=
  segment_of_check markerChunk316 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk317 : List ℕ :=
  [0, 59, 0, 47, 0, 2539, 0, 127, 0, 11, 23, 0, 0, 2543, 5087, 0]

private theorem segment317 : Segment 5072 5088 2662 2670 :=
  segment_of_check markerChunk317 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk318 : List ℕ :=
  [727, 0, 0, 67, 463, 283, 1019, 0, 1699, 0, 5099, 0, 0, 2551, 7, 0]

private theorem segment318 : Segment 5088 5104 2670 2679 :=
  segment_of_check markerChunk318 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk319 : List ℕ :=
  [0, 0, 5107, 0, 131, 0, 0, 71, 0, 0, 31, 1279, 43, 0, 5119, 0]

private theorem segment319 : Segment 5104 5120 2679 2686 :=
  segment_of_check markerChunk319 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk320 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 223, 19, 0, 1283, 59, 151, 79, 107]

private theorem segment320 : Segment 5120 5136 2686 2693 :=
  segment_of_check markerChunk320 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk321 : List ℕ :=
  [467, 367, 571, 0, 0, 0, 139, 643, 7, 83, 5147, 0, 271, 103, 0, 23]

private theorem segment321 : Segment 5136 5152 2693 2704 :=
  segment_of_check markerChunk321 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk322 : List ℕ :=
  [0, 859, 1031, 0, 191, 2579, 67, 43, 0, 0, 0, 1291, 0, 0, 5167, 19]

private theorem segment322 : Segment 5152 5168 2704 2713 :=
  segment_of_check markerChunk322 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk323 : List ℕ :=
  [1723, 47, 5171, 431, 739, 199, 23, 647, 167, 863, 5179, 0, 0, 2591, 0, 3]

private theorem segment323 : Segment 5168 5184 2713 2726 :=
  segment_of_check markerChunk323 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk324 : List ℕ :=
  [0, 0, 19, 0, 0, 0, 179, 59, 0, 0, 1039, 0, 0, 0, 0, 0]

private theorem segment324 : Segment 5184 5200 2726 2730 :=
  segment_of_check markerChunk324 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk325 : List ℕ :=
  [743, 0, 43, 0, 347, 0, 127, 31, 0, 0, 0, 1303, 0, 79, 0, 163]

private theorem segment325 : Segment 5200 5216 2730 2738 :=
  segment_of_check markerChunk325 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk326 : List ℕ :=
  [47, 0, 307, 0, 227, 0, 0, 0, 19, 67, 5227, 1307, 83, 523, 5231, 0]

private theorem segment326 : Segment 5216 5232 2738 2748 :=
  segment_of_check markerChunk326 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk327 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 31, 131, 1747, 0, 107, 23, 0, 0, 0, 0]

private theorem segment327 : Segment 5232 5248 2748 2753 :=
  segment_of_check markerChunk327 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk328 : List ℕ :=
  [0, 7, 0, 0, 103, 71, 1051, 0, 751, 239, 0, 263, 0, 0, 0, 47]

private theorem segment328 : Segment 5248 5264 2753 2761 :=
  segment_of_check markerChunk328 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk329 : List ℕ :=
  [0, 0, 0, 439, 479, 31, 251, 659, 0, 0, 211, 1319, 1759, 0, 5279, 11]

private theorem segment329 : Segment 5264 5280 2761 2771 :=
  segment_of_check markerChunk329 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk330 : List ℕ :=
  [0, 139, 587, 0, 151, 0, 311, 0, 43, 23, 0, 7, 79, 2647, 0, 331]

private theorem segment330 : Segment 5280 5296 2771 2781 :=
  segment_of_check markerChunk330 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk331 : List ℕ :=
  [0, 883, 0, 0, 31, 0, 5303, 0, 0, 379, 0, 1327, 0, 59, 0, 83]

private theorem segment331 : Segment 5296 5312 2781 2788 :=
  segment_of_check markerChunk331 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk332 : List ℕ :=
  [23, 0, 1063, 443, 0, 2659, 0, 19, 0, 887, 5323, 11, 71, 2663, 0, 0]

private theorem segment332 : Segment 5312 5328 2788 2798 :=
  segment_of_check markerChunk332 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk333 : List ℕ :=
  [0, 0, 0, 43, 0, 127, 0, 0, 0, 0, 0, 0, 0, 2671, 0, 167]

private theorem segment333 : Segment 5328 5344 2798 2802 :=
  segment_of_check markerChunk333 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk334 : List ℕ :=
  [0, 11, 5347, 191, 1783, 107, 5351, 223, 0, 0, 0, 103, 487, 47, 0, 67]

private theorem segment334 : Segment 5344 5360 2802 2813 :=
  segment_of_check markerChunk334 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk335 : List ℕ :=
  [1787, 383, 0, 0, 0, 2683, 0, 0, 59, 179, 131, 79, 199, 2687, 43, 7]

private theorem segment335 : Segment 5360 5376 2813 2824 :=
  segment_of_check markerChunk335 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk336 : List ℕ :=
  [283, 0, 163, 0, 0, 23, 0, 0, 359, 0, 5387, 0, 0, 11, 599, 0]

private theorem segment336 : Segment 5376 5392 2824 2831 :=
  segment_of_check markerChunk336 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk337 : List ℕ :=
  [0, 31, 83, 71, 0, 2699, 5399, 0, 491, 0, 0, 0, 47, 0, 5407, 0]

private theorem segment337 : Segment 5392 5408 2831 2839 :=
  segment_of_check markerChunk337 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk338 : List ℕ :=
  [0, 0, 0, 0, 0, 2707, 19, 0, 0, 43, 5419, 271, 139, 2711, 0, 0]

private theorem segment338 : Segment 5408 5424 2839 2846 :=
  segment_of_check markerChunk338 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk339 : List ℕ :=
  [31, 0, 67, 59, 0, 0, 5431, 0, 1811, 19, 1087, 151, 0, 2719, 0, 0]

private theorem segment339 : Segment 5424 5440 2846 2855 :=
  segment_of_check markerChunk339 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk340 : List ℕ :=
  [0, 907, 5443, 0, 11, 0, 419, 227, 0, 0, 79, 47, 0, 0, 1091, 31]

private theorem segment340 : Segment 5440 5456 2855 2864 :=
  segment_of_check markerChunk340 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk341 : List ℕ :=
  [107, 0, 103, 0, 127, 2731, 607, 683, 0, 911, 71, 1367, 1823, 547, 5471, 19]

private theorem segment341 : Segment 5456 5472 2864 2877 :=
  segment_of_check markerChunk341 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk342 : List ℕ :=
  [0, 23, 0, 0, 0, 83, 5479, 0, 0, 0, 5483, 0, 0, 211, 59, 7]

private theorem segment342 : Segment 5472 5488 2877 2884 :=
  segment_of_check markerChunk342 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk343 : List ℕ :=
  [499, 0, 19, 0, 1831, 67, 0, 0, 239, 0, 47, 11, 0, 131, 5503, 43]

private theorem segment343 : Segment 5488 5504 2884 2894 :=
  segment_of_check markerChunk343 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk344 : List ℕ :=
  [367, 0, 5507, 0, 787, 0, 167, 0, 0, 919, 1103, 0, 0, 0, 5519, 23]

private theorem segment344 : Segment 5504 5520 2894 2902 :=
  segment_of_check markerChunk344 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk345 : List ℕ :=
  [0, 251, 263, 0, 0, 307, 5527, 691, 0, 79, 5531, 0, 503, 2767, 0, 0]

private theorem segment345 : Segment 5520 5536 2902 2911 :=
  segment_of_check markerChunk345 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk346 : List ℕ :=
  [0, 71, 191, 0, 1847, 163, 0, 11, 0, 59, 43, 0, 179, 0, 0, 347]

private theorem segment346 : Segment 5536 5552 2911 2920 :=
  segment_of_check markerChunk346 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk347 : List ℕ :=
  [0, 0, 0, 463, 0, 0, 0, 139, 83, 103, 5563, 107, 0, 23, 0, 0]

private theorem segment347 : Segment 5552 5568 2920 2927 :=
  segment_of_check markerChunk347 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk348 : List ℕ :=
  [0, 0, 619, 199, 0, 0, 223, 0, 0, 0, 0, 31, 0, 2791, 0, 0]

private theorem segment348 : Segment 5568 5584 2927 2932 :=
  segment_of_check markerChunk348 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk349 : List ℕ :=
  [0, 19, 151, 127, 23, 43, 5591, 0, 47, 0, 0, 1399, 0, 311, 0, 7]

private theorem segment349 : Segment 5584 5600 2932 2942 :=
  segment_of_check markerChunk349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk350 : List ℕ :=
  [1867, 0, 431, 467, 59, 2803, 0, 0, 79, 0, 0, 0, 1871, 0, 1123, 0]

private theorem segment350 : Segment 5600 5616 2942 2950 :=
  segment_of_check markerChunk350 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk351 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 5623, 0, 0, 0, 331, 67, 0, 563, 0, 11]

private theorem segment351 : Segment 5616 5632 2950 2955 :=
  segment_of_check markerChunk351 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk352 : List ℕ :=
  [131, 0, 23, 0, 1879, 2819, 5639, 47, 0, 31, 19, 83, 0, 0, 5647, 0]

private theorem segment352 : Segment 5632 5648 2955 2965 :=
  segment_of_check markerChunk352 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk353 : List ℕ :=
  [0, 0, 5651, 0, 0, 0, 0, 0, 0, 0, 5659, 283, 0, 0, 0, 59]

private theorem segment353 : Segment 5648 5664 2965 2969 :=
  segment_of_check markerChunk353 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk354 : List ℕ :=
  [103, 0, 0, 0, 0, 7, 107, 0, 0, 0, 227, 43, 811, 167, 631, 71]

private theorem segment354 : Segment 5664 5680 2969 2978 :=
  segment_of_check markerChunk354 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk355 : List ℕ :=
  [23, 947, 5683, 0, 379, 2843, 47, 79, 0, 0, 271, 1423, 0, 0, 67, 0]

private theorem segment355 : Segment 5680 5696 2978 2988 :=
  segment_of_check markerChunk355 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk356 : List ℕ :=
  [211, 0, 139, 19, 0, 2851, 0, 31, 163, 0, 439, 1427, 0, 571, 5711, 0]

private theorem segment356 : Segment 5696 5712 2988 2998 :=
  segment_of_check markerChunk356 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk357 : List ℕ :=
  [0, 0, 127, 0, 0, 0, 43, 0, 1907, 0, 0, 0, 0, 0, 83, 179]

private theorem segment357 : Segment 5712 5728 2998 3003 :=
  segment_of_check markerChunk357 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk358 : List ℕ :=
  [0, 191, 0, 0, 0, 0, 0, 239, 0, 151, 0, 0, 0, 0, 5743, 359]

private theorem segment358 : Segment 5728 5744 3003 3008 :=
  segment_of_check markerChunk358 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk359 : List ℕ :=
  [383, 0, 0, 479, 0, 23, 71, 719, 523, 0, 1151, 1439, 0, 2879, 443, 0]

private theorem segment359 : Segment 5744 5760 3008 3018 :=
  segment_of_check markerChunk359 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk360 : List ℕ :=
  [823, 67, 0, 131, 0, 31, 79, 103, 0, 0, 199, 0, 251, 2887, 11, 19]

private theorem segment360 : Segment 5760 5776 3018 3029 :=
  segment_of_check markerChunk360 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk361 : List ℕ :=
  [0, 107, 5779, 0, 47, 59, 5783, 0, 0, 263, 643, 1447, 827, 0, 5791, 0]

private theorem segment361 : Segment 5776 5792 3029 3039 :=
  segment_of_check markerChunk361 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk362 : List ℕ :=
  [1931, 0, 0, 23, 31, 223, 0, 0, 0, 967, 0, 1451, 43, 2903, 5807, 11]

private theorem segment362 : Segment 5792 5808 3039 3049 :=
  segment_of_check markerChunk362 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk363 : List ℕ :=
  [0, 83, 0, 0, 0, 19, 1163, 727, 0, 0, 23, 0, 0, 71, 647, 0]

private theorem segment363 : Segment 5808 5824 3049 3056 :=
  segment_of_check markerChunk363 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk364 : List ℕ :=
  [0, 971, 5827, 47, 67, 0, 0, 3, 307, 0, 0, 1459, 0, 139, 5839, 0]

private theorem segment364 : Segment 5824 5840 3056 3065 :=
  segment_of_check markerChunk364 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk365 : List ℕ :=
  [59, 127, 5843, 487, 167, 79, 0, 43, 0, 0, 5851, 19, 1951, 2927, 1171, 0]

private theorem segment365 : Segment 5840 5856 3065 3077 :=
  segment_of_check markerChunk365 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk366 : List ℕ :=
  [0, 0, 31, 0, 0, 0, 0, 0, 23, 419, 5867, 163, 0, 587, 103, 367]

private theorem segment366 : Segment 5856 5872 3077 3085 :=
  segment_of_check markerChunk366 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk367 : List ℕ :=
  [839, 0, 47, 0, 0, 2939, 5879, 7, 0, 0, 0, 1471, 107, 0, 0, 23]

private theorem segment367 : Segment 5872 5888 3085 3093 :=
  segment_of_check markerChunk367 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk368 : List ℕ :=
  [151, 31, 0, 491, 83, 0, 131, 67, 0, 983, 347, 59, 0, 227, 5903, 0]

private theorem segment368 : Segment 5888 5904 3093 3104 :=
  segment_of_check markerChunk368 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk369 : List ℕ :=
  [0, 0, 179, 211, 311, 0, 0, 739, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem segment369 : Segment 5904 5920 3104 3108 :=
  segment_of_check markerChunk369 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk370 : List ℕ :=
  [191, 47, 5923, 0, 79, 2963, 5927, 19, 11, 0, 659, 1483, 0, 43, 1187, 0]

private theorem segment370 : Segment 5920 5936 3108 3120 :=
  segment_of_check markerChunk370 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk371 : List ℕ :=
  [1979, 0, 5939, 11, 0, 2971, 283, 743, 0, 991, 0, 1487, 0, 0, 0, 31]

private theorem segment371 : Segment 5936 5952 3120 3129 :=
  segment_of_check markerChunk371 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk372 : List ℕ :=
  [0, 0, 0, 0, 0, 331, 0, 0, 1987, 271, 0, 71, 0, 0, 0, 0]

private theorem segment372 : Segment 5952 5968 3129 3133 :=
  segment_of_check markerChunk372 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk373 : List ℕ :=
  [127, 199, 0, 0, 0, 103, 239, 83, 139, 0, 0, 23, 0, 0, 0, 0]

private theorem segment373 : Segment 5968 5984 3133 3140 :=
  segment_of_check markerChunk373 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk374 : List ℕ :=
  [19, 0, 5987, 499, 0, 599, 0, 107, 0, 0, 0, 1499, 1999, 2999, 0, 0]

private theorem segment374 : Segment 5984 6000 3140 3148 :=
  segment_of_check markerChunk374 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk375 : List ℕ :=
  [0, 0, 0, 79, 0, 0, 6007, 751, 2003, 0, 6011, 167, 859, 0, 0, 47]

private theorem segment375 : Segment 6000 6016 3148 3156 :=
  segment_of_check markerChunk375 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk376 : List ℕ :=
  [547, 59, 463, 43, 223, 3011, 0, 251, 0, 131, 0, 0, 0, 67, 163, 0]

private theorem segment376 : Segment 6016 6032 3156 3166 :=
  segment_of_check markerChunk376 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk377 : List ℕ :=
  [2011, 431, 71, 503, 0, 3019, 0, 151, 863, 0, 6043, 1511, 31, 3023, 6047, 7]

private theorem segment377 : Segment 6032 6048 3166 3179 :=
  segment_of_check markerChunk377 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk378 : List ℕ :=
  [263, 11, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 47, 379]

private theorem segment378 : Segment 6048 6064 3179 3184 :=
  segment_of_check markerChunk378 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk379 : List ℕ :=
  [0, 0, 6067, 0, 0, 607, 467, 23, 0, 0, 0, 31, 103, 0, 6079, 19]

private theorem segment379 : Segment 6064 6080 3184 3192 :=
  segment_of_check markerChunk379 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk380 : List ℕ :=
  [2027, 0, 79, 0, 0, 179, 0, 0, 0, 0, 6091, 1523, 0, 0, 0, 127]

private theorem segment380 : Segment 6080 6096 3192 3198 :=
  segment_of_check markerChunk380 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk381 : List ℕ :=
  [67, 0, 107, 0, 0, 0, 359, 0, 0, 71, 0, 0, 0, 47, 0, 191]

private theorem segment381 : Segment 6096 6112 3198 3204 :=
  segment_of_check markerChunk381 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk382 : List ℕ :=
  [0, 1019, 1223, 139, 2039, 23, 211, 0, 0, 0, 0, 1531, 7, 0, 0, 383]

private theorem segment382 : Segment 6112 6128 3204 3213 :=
  segment_of_check markerChunk382 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk383 : List ℕ :=
  [227, 0, 6131, 0, 0, 3067, 0, 59, 19, 31, 0, 307, 0, 83, 6143, 3]

private theorem segment383 : Segment 6128 6144 3213 3223 :=
  segment_of_check markerChunk383 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk384 : List ℕ :=
  [0, 439, 683, 0, 43, 0, 6151, 0, 0, 0, 1231, 19, 131, 3079, 0, 11]

private theorem segment384 : Segment 6144 6160 3223 3232 :=
  segment_of_check markerChunk384 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk385 : List ℕ :=
  [0, 79, 6163, 67, 0, 3083, 0, 0, 199, 0, 0, 1543, 0, 7, 19, 0]

private theorem segment385 : Segment 6160 6176 3232 3240 :=
  segment_of_check markerChunk385 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk386 : List ℕ :=
  [71, 0, 167, 103, 883, 0, 0, 0, 0, 1031, 0, 0, 2063, 619, 151, 43]

private theorem segment386 : Segment 6176 6192 3240 3249 :=
  segment_of_check markerChunk386 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk387 : List ℕ :=
  [563, 163, 59, 0, 0, 0, 6199, 31, 0, 443, 6203, 47, 0, 107, 0, 0]

private theorem segment387 : Segment 6192 6208 3249 3258 :=
  segment_of_check markerChunk387 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk388 : List ℕ :=
  [887, 23, 6211, 0, 0, 239, 0, 0, 0, 0, 691, 311, 0, 0, 127, 0]

private theorem segment388 : Segment 6208 6224 3258 3265 :=
  segment_of_check markerChunk388 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk389 : List ℕ :=
  [83, 283, 479, 0, 0, 0, 67, 0, 271, 1039, 43, 1559, 11, 3119, 367, 0]

private theorem segment389 : Segment 6224 6240 3265 3276 :=
  segment_of_check markerChunk389 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk390 : List ℕ :=
  [79, 0, 0, 223, 0, 347, 6247, 71, 2083, 0, 47, 0, 0, 59, 139, 23]

private theorem segment390 : Segment 6240 6256 3276 3286 :=
  segment_of_check markerChunk390 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk391 : List ℕ :=
  [0, 0, 0, 0, 2087, 0, 6263, 0, 179, 0, 0, 1567, 0, 19, 6271, 7]

private theorem segment391 : Segment 6256 6272 3286 3293 :=
  segment_of_check markerChunk391 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk392 : List ℕ :=
  [0, 0, 251, 523, 0, 0, 23, 0, 571, 0, 103, 1571, 419, 0, 6287, 131]

private theorem segment392 : Segment 6272 6288 3293 3302 :=
  segment_of_check markerChunk392 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk393 : List ℕ :=
  [331, 0, 0, 0, 31, 0, 1259, 787, 2099, 67, 6299, 7, 0, 0, 191, 0]

private theorem segment393 : Segment 6288 6304 3302 3311 :=
  segment_of_check markerChunk393 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk394 : List ℕ :=
  [0, 1051, 0, 83, 0, 631, 6311, 263, 107, 0, 0, 1579, 0, 0, 0, 79]

private theorem segment394 : Segment 6304 6320 3311 3319 :=
  segment_of_check markerChunk394 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk395 : List ℕ :=
  [43, 0, 6323, 31, 23, 3163, 0, 0, 0, 211, 487, 1583, 2111, 3167, 0, 11]

private theorem segment395 : Segment 6320 6336 3319 3330 :=
  segment_of_check markerChunk395 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk396 : List ℕ :=
  [0, 0, 0, 0, 0, 151, 6343, 0, 47, 167, 0, 23, 907, 127, 0, 0]

private theorem segment396 : Segment 6336 6352 3330 3337 :=
  segment_of_check markerChunk396 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk397 : List ℕ :=
  [0, 0, 0, 227, 163, 0, 6359, 0, 0, 0, 0, 43, 67, 0, 6367, 199]

private theorem segment397 : Segment 6352 6368 3337 3344 :=
  segment_of_check markerChunk397 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk398 : List ℕ :=
  [0, 0, 0, 59, 0, 3187, 0, 0, 911, 1063, 6379, 0, 0, 3191, 491, 19]

private theorem segment398 : Segment 6368 6384 3344 3352 :=
  segment_of_check markerChunk398 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk399 : List ℕ :=
  [0, 103, 0, 0, 0, 71, 83, 47, 2131, 139, 1279, 0, 0, 0, 79, 0]

private theorem segment399 : Segment 6384 6400 3352 3360 :=
  segment_of_check markerChunk399 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk400 : List ℕ :=
  [0, 0, 0, 0, 0, 3203, 0, 0, 0, 0, 0, 0, 0, 0, 1283, 0]

private theorem segment400 : Segment 6400 6416 3360 3362 :=
  segment_of_check markerChunk400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk401 : List ℕ :=
  [31, 0, 131, 107, 0, 19, 0, 0, 0, 0, 6427, 1607, 2143, 643, 0, 67]

private theorem segment401 : Segment 6416 6432 3362 3371 :=
  segment_of_check markerChunk401 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk402 : List ℕ :=
  [919, 0, 0, 0, 0, 0, 0, 23, 0, 0, 379, 179, 0, 0, 307, 31]

private theorem segment402 : Segment 6432 6448 3371 3377 :=
  segment_of_check markerChunk402 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk403 : List ℕ :=
  [0, 43, 6451, 0, 239, 0, 1291, 0, 587, 0, 0, 19, 71, 359, 0, 0]

private theorem segment403 : Segment 6448 6464 3377 3385 :=
  segment_of_check markerChunk403 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk404 : List ℕ :=
  [431, 0, 223, 11, 0, 647, 719, 0, 0, 83, 0, 1619, 127, 79, 31, 0]

private theorem segment404 : Segment 6464 6480 3385 3395 :=
  segment_of_check markerChunk404 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk405 : List ℕ :=
  [0, 463, 0, 0, 0, 47, 499, 811, 103, 59, 6491, 0, 151, 191, 0, 0]

private theorem segment405 : Segment 6480 6496 3395 3404 :=
  segment_of_check markerChunk405 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk406 : List ℕ :=
  [0, 19, 0, 0, 0, 3251, 0, 271, 0, 0, 0, 1627, 283, 31, 383, 0]

private theorem segment406 : Segment 6496 6512 3404 3411 :=
  segment_of_check markerChunk406 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk407 : List ℕ :=
  [167, 0, 1303, 0, 19, 3259, 0, 163, 0, 1087, 0, 0, 0, 251, 107, 0]

private theorem segment407 : Segment 6512 6528 3411 3419 :=
  segment_of_check markerChunk407 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk408 : List ℕ :=
  [0, 0, 311, 71, 139, 11, 1307, 43, 2179, 467, 503, 0, 211, 3271, 727, 0]

private theorem segment408 : Segment 6528 6544 3419 3431 :=
  segment_of_check markerChunk408 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk409 : List ℕ :=
  [0, 1091, 6547, 0, 59, 131, 6551, 0, 0, 0, 23, 0, 83, 0, 0, 0]

private theorem segment409 : Segment 6544 6560 3431 3438 :=
  segment_of_check markerChunk409 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk410 : List ℕ :=
  [3, 0, 6563, 547, 0, 67, 199, 0, 0, 0, 6571, 0, 0, 0, 263, 0]

private theorem segment410 : Segment 6560 6576 3438 3445 :=
  segment_of_check markerChunk410 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk411 : List ℕ :=
  [0, 23, 43, 47, 0, 0, 227, 823, 439, 0, 0, 0, 599, 659, 0, 103]

private theorem segment411 : Segment 6576 6592 3445 3454 :=
  segment_of_check markerChunk411 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk412 : List ℕ :=
  [347, 0, 1319, 0, 0, 3299, 6599, 11, 0, 0, 71, 127, 0, 367, 6607, 59]

private theorem segment412 : Segment 6592 6608 3454 3464 :=
  segment_of_check markerChunk412 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk413 : List ℕ :=
  [2203, 0, 0, 0, 0, 3307, 7, 827, 0, 1103, 6619, 331, 2207, 43, 179, 23]

private theorem segment413 : Segment 6608 6624 3464 3475 :=
  segment_of_check markerChunk413 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk414 : List ℕ :=
  [0, 0, 47, 0, 947, 0, 0, 0, 67, 107, 1327, 79, 0, 3319, 0, 83]

private theorem segment414 : Segment 6624 6640 3475 3483 :=
  segment_of_check markerChunk414 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk415 : List ℕ :=
  [0, 0, 0, 151, 443, 3323, 23, 0, 0, 19, 739, 1663, 0, 0, 11, 0]

private theorem segment415 : Segment 6640 6656 3483 3491 :=
  segment_of_check markerChunk415 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk416 : List ℕ :=
  [0, 0, 6659, 0, 0, 3331, 0, 0, 43, 0, 0, 1667, 19, 0, 0, 139]

private theorem segment416 : Segment 6656 6672 3491 3497 :=
  segment_of_check markerChunk416 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk417 : List ℕ :=
  [0, 71, 0, 0, 607, 0, 6679, 167, 131, 0, 163, 0, 191, 3343, 743, 19]

private theorem segment417 : Segment 6672 6688 3497 3507 :=
  segment_of_check markerChunk417 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk418 : List ℕ :=
  [0, 223, 6691, 239, 0, 3347, 103, 31, 0, 0, 0, 67, 0, 0, 6703, 419]

private theorem segment418 : Segment 6688 6704 3507 3516 :=
  segment_of_check markerChunk418 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk419 : List ℕ :=
  [0, 479, 0, 43, 0, 0, 0, 839, 0, 0, 79, 0, 2239, 3359, 6719, 7]

private theorem segment419 : Segment 6704 6720 3516 3524 :=
  segment_of_check markerChunk419 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk420 : List ℕ :=
  [47, 0, 83, 0, 0, 59, 31, 0, 2243, 0, 127, 0, 0, 0, 0, 0]

private theorem segment420 : Segment 6720 6736 3524 3530 :=
  segment_of_check markerChunk420 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk421 : List ℕ :=
  [0, 1123, 0, 0, 107, 3371, 0, 0, 71, 0, 0, 0, 0, 0, 0, 211]

private theorem segment421 : Segment 6736 6752 3530 3535 :=
  segment_of_check markerChunk421 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk422 : List ℕ :=
  [2251, 307, 0, 563, 0, 0, 751, 0, 0, 23, 6763, 0, 0, 199, 0, 47]

private theorem segment422 : Segment 6752 6768 3535 3543 :=
  segment_of_check markerChunk422 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk423 : List ℕ :=
  [967, 0, 0, 0, 0, 0, 271, 11, 251, 0, 6779, 0, 0, 3391, 19, 0]

private theorem segment423 : Segment 6768 6784 3543 3550 :=
  segment_of_check markerChunk423 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk424 : List ℕ :=
  [59, 0, 0, 0, 0, 0, 6791, 283, 0, 79, 151, 1699, 971, 103, 523, 0]

private theorem segment424 : Segment 6784 6800 3550 3559 :=
  segment_of_check markerChunk424 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk425 : List ℕ :=
  [2267, 179, 6803, 7, 0, 83, 0, 0, 619, 227, 139, 131, 0, 3407, 47, 71]

private theorem segment425 : Segment 6800 6816 3559 3571 :=
  segment_of_check markerChunk425 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk426 : List ℕ :=
  [0, 487, 0, 31, 359, 379, 6823, 0, 0, 0, 6827, 0, 0, 683, 23, 0]

private theorem segment426 : Segment 6816 6832 3571 3579 :=
  segment_of_check markerChunk426 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk427 : List ℕ :=
  [0, 67, 1367, 0, 0, 263, 0, 19, 0, 311, 0, 59, 0, 163, 167, 107]

private theorem segment427 : Segment 6832 6848 3579 3588 :=
  segment_of_check markerChunk427 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk428 : List ℕ :=
  [0, 0, 31, 571, 0, 0, 0, 0, 0, 127, 19, 7, 2287, 0, 6863, 0]

private theorem segment428 : Segment 6848 6864 3588 3595 :=
  segment_of_check markerChunk428 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk429 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 6871, 859, 79, 491, 11, 191, 23, 0, 0, 43]

private theorem segment429 : Segment 6864 6880 3595 3603 :=
  segment_of_check markerChunk429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk430 : List ℕ :=
  [983, 0, 6883, 0, 0, 0, 0, 0, 83, 0, 0, 1723, 0, 383, 0, 431]

private theorem segment430 : Segment 6880 6896 3603 3609 :=
  segment_of_check markerChunk430 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk431 : List ℕ :=
  [19, 0, 6899, 23, 103, 0, 59, 863, 0, 1151, 6907, 0, 47, 691, 6911, 3]

private theorem segment431 : Segment 6896 6912 3609 3621 :=
  segment_of_check markerChunk431 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk432 : List ℕ :=
  [223, 0, 0, 19, 0, 0, 0, 0, 0, 0, 43, 0, 0, 3463, 0, 0]

private theorem segment432 : Segment 6912 6928 3621 3625 :=
  segment_of_check markerChunk432 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk433 : List ℕ :=
  [0, 11, 239, 0, 2311, 3467, 0, 0, 991, 0, 0, 347, 631, 0, 131, 31]

private theorem segment433 : Segment 6928 6944 3625 3634 :=
  segment_of_check markerChunk433 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk434 : List ℕ :=
  [463, 151, 6947, 0, 0, 139, 331, 79, 0, 0, 107, 47, 0, 71, 6959, 0]

private theorem segment434 : Segment 6944 6960 3634 3644 :=
  segment_of_check markerChunk434 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk435 : List ℕ :=
  [0, 59, 211, 0, 199, 43, 6967, 67, 0, 0, 6971, 83, 367, 0, 31, 0]

private theorem segment435 : Segment 6960 6976 3644 3654 :=
  segment_of_check markerChunk435 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk436 : List ℕ :=
  [0, 1163, 0, 0, 179, 3491, 6983, 0, 127, 499, 0, 1747, 0, 0, 6991, 23]

private theorem segment436 : Segment 6976 6992 3654 3663 :=
  segment_of_check markerChunk436 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk437 : List ℕ :=
  [0, 0, 1399, 0, 0, 3499, 0, 7, 0, 0, 0, 103, 467, 0, 0, 0]

private theorem segment437 : Segment 6992 7008 3663 3668 :=
  segment_of_check markerChunk437 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk438 : List ℕ :=
  [163, 0, 0, 0, 0, 167, 0, 0, 2339, 0, 7019, 0, 59, 3511, 0, 439]

private theorem segment438 : Segment 7008 7024 3668 3675 :=
  segment_of_check markerChunk438 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk439 : List ℕ :=
  [0, 1171, 7027, 251, 71, 0, 0, 0, 0, 0, 67, 1759, 227, 23, 7039, 11]

private theorem segment439 : Segment 7024 7040 3675 3685 :=
  segment_of_check markerChunk439 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk440 : List ℕ :=
  [2347, 503, 7043, 587, 0, 271, 0, 0, 0, 47, 0, 43, 2351, 3527, 83, 7]

private theorem segment440 : Segment 7040 7056 3685 3696 :=
  segment_of_check markerChunk440 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk441 : List ℕ :=
  [0, 0, 0, 0, 307, 107, 0, 883, 0, 0, 191, 31, 0, 0, 0, 0]

private theorem segment441 : Segment 7056 7072 3696 3701 :=
  segment_of_check markerChunk441 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk442 : List ℕ :=
  [643, 131, 283, 0, 0, 3539, 7079, 59, 0, 0, 787, 23, 0, 0, 0, 443]

private theorem segment442 : Segment 7072 7088 3701 3710 :=
  segment_of_check markerChunk442 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk443 : List ℕ :=
  [139, 0, 0, 0, 0, 3547, 43, 887, 151, 0, 0, 71, 263, 67, 7103, 0]

private theorem segment443 : Segment 7088 7104 3710 3719 :=
  segment_of_check markerChunk443 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk444 : List ℕ :=
  [0, 19, 103, 0, 0, 79, 547, 127, 2371, 0, 1423, 0, 647, 3559, 0, 0]

private theorem segment444 : Segment 7104 7120 3719 3728 :=
  segment_of_check markerChunk444 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk445 : List ℕ :=
  [0, 1187, 419, 0, 19, 0, 7127, 11, 0, 31, 0, 1783, 1019, 0, 1427, 223]

private theorem segment445 : Segment 7120 7136 3728 3738 :=
  segment_of_check markerChunk445 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk446 : List ℕ :=
  [0, 83, 59, 0, 0, 3571, 0, 47, 0, 0, 0, 1787, 2383, 0, 7151, 0]

private theorem segment446 : Segment 7136 7152 3738 3745 :=
  segment_of_check markerChunk446 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk447 : List ℕ :=
  [311, 0, 0, 0, 0, 0, 7159, 179, 31, 0, 0, 199, 0, 3583, 0, 7]

private theorem segment447 : Segment 7152 7168 3745 3752 :=
  segment_of_check markerChunk447 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk448 : List ℕ :=
  [107, 239, 0, 163, 0, 211, 0, 23, 0, 0, 0, 359, 167, 19, 0, 0]

private theorem segment448 : Segment 7168 7184 3752 3760 :=
  segment_of_check markerChunk448 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk449 : List ℕ :=
  [479, 0, 7187, 599, 79, 719, 47, 31, 0, 0, 1439, 0, 2399, 0, 0, 0]

private theorem segment449 : Segment 7184 7200 3760 3769 :=
  segment_of_check markerChunk449 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk450 : List ℕ :=
  [379, 0, 7, 0, 131, 0, 7207, 0, 0, 103, 7211, 0, 0, 3607, 0, 0]

private theorem segment450 : Segment 7200 7216 3769 3776 :=
  segment_of_check markerChunk450 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk451 : List ℕ :=
  [1031, 0, 7219, 19, 83, 0, 0, 43, 0, 0, 0, 139, 0, 0, 0, 0]

private theorem segment451 : Segment 7216 7232 3776 3782 :=
  segment_of_check markerChunk451 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk452 : List ℕ :=
  [2411, 0, 1447, 67, 0, 47, 127, 0, 0, 71, 7243, 1811, 23, 3623, 7247, 151]

private theorem segment452 : Segment 7232 7248 3782 3794 :=
  segment_of_check markerChunk452 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk453 : List ℕ :=
  [659, 0, 0, 0, 0, 31, 1451, 907, 59, 191, 0, 11, 0, 3631, 0, 227]

private theorem segment453 : Segment 7248 7264 3794 3803 :=
  segment_of_check markerChunk453 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk454 : List ℕ :=
  [0, 0, 43, 79, 2423, 727, 0, 0, 1039, 0, 0, 107, 383, 0, 251, 0]

private theorem segment454 : Segment 7264 7280 3803 3811 :=
  segment_of_check markerChunk454 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk455 : List ℕ :=
  [0, 331, 7283, 607, 47, 3643, 347, 911, 0, 0, 0, 1823, 0, 0, 1459, 19]

private theorem segment455 : Segment 7280 7296 3811 3821 :=
  segment_of_check markerChunk455 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk456 : List ℕ :=
  [0, 0, 811, 0, 0, 0, 0, 83, 487, 0, 7307, 0, 0, 43, 0, 0]

private theorem segment456 : Segment 7296 7312 3821 3826 :=
  segment_of_check markerChunk456 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk457 : List ℕ :=
  [103, 0, 19, 59, 271, 3659, 563, 0, 0, 523, 0, 1831, 0, 0, 431, 0]

private theorem segment457 : Segment 7312 7328 3826 3835 :=
  segment_of_check markerChunk457 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk458 : List ℕ :=
  [0, 0, 7331, 47, 0, 0, 163, 131, 0, 1223, 179, 367, 2447, 3671, 0, 0]

private theorem segment458 : Segment 7328 7344 3835 3844 :=
  segment_of_check markerChunk458 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk459 : List ℕ :=
  [0, 0, 79, 167, 0, 7, 7351, 919, 43, 0, 1471, 0, 1051, 283, 223, 23]

private theorem segment459 : Segment 7344 7360 3844 3855 :=
  segment_of_check markerChunk459 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk460 : List ℕ :=
  [0, 0, 199, 263, 491, 127, 139, 307, 0, 67, 0, 0, 0, 0, 59, 0]

private theorem segment460 : Segment 7360 7376 3855 3863 :=
  segment_of_check markerChunk460 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk461 : List ℕ :=
  [2459, 31, 0, 0, 0, 3691, 107, 71, 211, 1231, 0, 1847, 0, 739, 0, 11]

private theorem segment461 : Segment 7376 7392 3863 3873 :=
  segment_of_check markerChunk461 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk462 : List ℕ :=
  [0, 0, 0, 43, 0, 0, 151, 0, 2467, 0, 0, 0, 0, 23, 823, 463]

private theorem segment462 : Segment 7392 7408 3873 3879 :=
  segment_of_check markerChunk462 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk463 : List ℕ :=
  [239, 19, 7411, 0, 0, 0, 1483, 103, 0, 0, 0, 0, 0, 0, 571, 0]

private theorem segment463 : Segment 7408 7424 3879 3885 :=
  segment_of_check markerChunk463 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk464 : List ℕ :=
  [11, 79, 0, 619, 23, 743, 0, 0, 0, 59, 1487, 0, 67, 3719, 0, 31]

private theorem segment464 : Segment 7424 7440 3885 3895 :=
  segment_of_check markerChunk464 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk465 : List ℕ :=
  [1063, 0, 827, 0, 0, 0, 0, 19, 191, 0, 7451, 23, 0, 3727, 71, 0]

private theorem segment465 : Segment 7440 7456 3895 3903 :=
  segment_of_check markerChunk465 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk466 : List ℕ :=
  [0, 0, 7459, 0, 0, 0, 439, 311, 0, 0, 131, 1867, 0, 83, 0, 467]

private theorem segment466 : Segment 7456 7472 3903 3910 :=
  segment_of_check markerChunk466 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk467 : List ℕ :=
  [0, 0, 23, 0, 0, 3739, 0, 0, 0, 43, 0, 1871, 499, 0, 7487, 0]

private theorem segment467 : Segment 7472 7488 3910 3916 :=
  segment_of_check markerChunk467 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk468 : List ℕ :=
  [0, 107, 227, 0, 127, 0, 1499, 0, 0, 163, 7499, 0, 0, 31, 0, 67]

private theorem segment468 : Segment 7488 7504 3916 3924 :=
  segment_of_check markerChunk468 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk469 : List ℕ :=
  [79, 139, 7507, 0, 2503, 751, 0, 0, 683, 0, 167, 1879, 0, 179, 103, 47]

private theorem segment469 : Segment 7504 7520 3924 3935 :=
  segment_of_check markerChunk469 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk470 : List ℕ :=
  [0, 0, 7523, 19, 43, 71, 0, 0, 0, 251, 443, 0, 31, 3767, 0, 0]

private theorem segment470 : Segment 7520 7536 3935 3943 :=
  segment_of_check markerChunk470 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk471 : List ℕ :=
  [0, 0, 359, 0, 0, 419, 0, 0, 503, 11, 7547, 0, 0, 151, 839, 59]

private theorem segment471 : Segment 7536 7552 3943 3951 :=
  segment_of_check markerChunk471 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk472 : List ℕ :=
  [83, 1259, 1511, 0, 0, 3779, 7559, 7, 0, 199, 0, 0, 0, 0, 47, 43]

private theorem segment472 : Segment 7552 7568 3951 3960 :=
  segment_of_check markerChunk472 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk473 : List ℕ :=
  [0, 0, 0, 631, 0, 0, 0, 947, 0, 0, 0, 379, 19, 223, 7583, 79]

private theorem segment473 : Segment 7568 7584 3960 3967 :=
  segment_of_check markerChunk473 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk474 : List ℕ :=
  [0, 0, 0, 271, 0, 23, 7591, 0, 2531, 0, 31, 211, 107, 131, 0, 19]

private theorem segment474 : Segment 7584 7600 3967 3976 :=
  segment_of_check markerChunk474 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk475 : List ℕ :=
  [691, 0, 7603, 0, 0, 3803, 7607, 0, 1087, 0, 59, 0, 331, 47, 1523, 0]

private theorem segment475 : Segment 7600 7616 3976 3985 :=
  segment_of_check markerChunk475 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk476 : List ℕ :=
  [2539, 0, 0, 127, 0, 103, 11, 0, 0, 0, 263, 1907, 2543, 0, 587, 0]

private theorem segment476 : Segment 7616 7632 3985 3993 :=
  segment_of_check markerChunk476 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk477 : List ℕ :=
  [0, 347, 0, 83, 1091, 67, 7639, 191, 283, 0, 7643, 0, 139, 3823, 0, 239]

private theorem segment477 : Segment 7632 7648 3993 4004 :=
  segment_of_check markerChunk477 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk478 : List ℕ :=
  [0, 0, 0, 0, 2551, 0, 1531, 0, 31, 547, 0, 383, 163, 0, 0, 479]

private theorem segment478 : Segment 7648 7664 4004 4011 :=
  segment_of_check markerChunk478 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk479 : List ℕ :=
  [0, 0, 0, 71, 0, 59, 0, 0, 0, 1279, 307, 0, 0, 0, 0, 0]

private theorem segment479 : Segment 7664 7680 4011 4015 :=
  segment_of_check markerChunk479 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk480 : List ℕ :=
  [0, 167, 0, 0, 0, 0, 7687, 31, 0, 0, 7691, 0, 0, 3847, 19, 0]

private theorem segment480 : Segment 7680 7696 4015 4021 :=
  segment_of_check markerChunk480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk481 : List ℕ :=
  [179, 1283, 7699, 11, 151, 3851, 7703, 107, 67, 0, 367, 47, 0, 0, 0, 0]

private theorem segment481 : Segment 7696 7712 4021 4032 :=
  segment_of_check markerChunk481 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk482 : List ℕ :=
  [0, 0, 1543, 643, 0, 227, 83, 0, 1103, 0, 7723, 1931, 103, 3863, 7727, 23]

private theorem segment482 : Segment 7712 7728 4032 4043 :=
  segment_of_check markerChunk482 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk483 : List ℕ :=
  [131, 0, 859, 0, 0, 0, 0, 967, 2579, 0, 0, 43, 0, 79, 0, 11]

private theorem segment483 : Segment 7728 7744 4043 4050 :=
  segment_of_check markerChunk483 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk484 : List ℕ :=
  [0, 1291, 127, 0, 0, 31, 0, 19, 0, 0, 47, 0, 0, 431, 7759, 0]

private theorem segment484 : Segment 7744 7760 4050 4057 :=
  segment_of_check markerChunk484 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk485 : List ℕ :=
  [199, 0, 0, 647, 0, 0, 863, 971, 0, 0, 0, 67, 2591, 23, 311, 3]

private theorem segment485 : Segment 7760 7776 4057 4066 :=
  segment_of_check markerChunk485 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk486 : List ℕ :=
  [0, 0, 0, 0, 251, 0, 0, 139, 0, 0, 599, 59, 0, 0, 0, 487]

private theorem segment486 : Segment 7776 7792 4066 4071 :=
  segment_of_check markerChunk486 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk487 : List ℕ :=
  [0, 0, 1559, 0, 0, 0, 0, 0, 0, 83, 0, 1951, 223, 0, 211, 0]

private theorem segment487 : Segment 7792 7808 4071 4076 :=
  segment_of_check markerChunk487 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk488 : List ℕ :=
  [0, 71, 107, 31, 0, 3907, 0, 0, 0, 1303, 0, 23, 79, 3911, 7823, 163]

private theorem segment488 : Segment 7808 7824 4076 4086 :=
  segment_of_check markerChunk488 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk489 : List ℕ :=
  [0, 43, 0, 103, 0, 0, 191, 0, 0, 0, 1567, 0, 0, 3919, 67, 7]

private theorem segment489 : Segment 7824 7840 4086 4093 :=
  segment_of_check markerChunk489 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk490 : List ℕ :=
  [0, 1307, 31, 0, 523, 3923, 59, 0, 167, 0, 0, 151, 0, 0, 1571, 491]

private theorem segment490 : Segment 7840 7856 4093 4102 :=
  segment_of_check markerChunk490 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk491 : List ℕ :=
  [0, 0, 271, 131, 1123, 3931, 0, 983, 0, 23, 7867, 0, 0, 787, 463, 0]

private theorem segment491 : Segment 7856 7872 4102 4111 :=
  segment_of_check markerChunk491 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk492 : List ℕ :=
  [0, 127, 7, 179, 0, 0, 7879, 0, 71, 563, 7883, 0, 83, 3943, 239, 0]

private theorem segment492 : Segment 7872 7888 4111 4121 :=
  segment_of_check markerChunk492 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk493 : List ℕ :=
  [23, 263, 607, 0, 0, 3947, 1579, 47, 0, 359, 0, 79, 0, 439, 0, 19]

private theorem segment493 : Segment 7888 7904 4121 4131 :=
  segment_of_check markerChunk493 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk494 : List ℕ :=
  [31, 67, 7907, 659, 719, 0, 0, 43, 0, 1319, 1583, 1979, 0, 107, 7919, 11]

private theorem segment494 : Segment 7904 7920 4131 4143 :=
  segment_of_check markerChunk494 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk495 : List ℕ :=
  [0, 0, 139, 283, 0, 0, 7927, 991, 0, 0, 103, 0, 0, 3967, 23, 31]

private theorem segment495 : Segment 7920 7936 4143 4151 :=
  segment_of_check markerChunk495 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk496 : List ℕ :=
  [0, 7, 467, 0, 2647, 19, 47, 331, 227, 0, 883, 1987, 0, 0, 7951, 71]

private theorem segment496 : Segment 7936 7952 4151 4162 :=
  segment_of_check markerChunk496 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk497 : List ℕ :=
  [0, 0, 43, 0, 0, 0, 379, 199, 419, 1327, 7963, 0, 59, 0, 0, 83]

private theorem segment497 : Segment 7952 7968 4162 4170 :=
  segment_of_check markerChunk497 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk498 : List ℕ :=
  [0, 0, 0, 0, 67, 443, 0, 0, 2659, 0, 0, 19, 347, 307, 887, 499]

private theorem segment498 : Segment 7968 7984 4170 4178 :=
  segment_of_check markerChunk498 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk499 : List ℕ :=
  [0, 11, 163, 0, 2663, 47, 131, 0, 0, 571, 0, 1999, 727, 43, 0, 0]

private theorem segment499 : Segment 7984 8000 4178 4187 :=
  segment_of_check markerChunk499 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk500 : List ℕ :=
  [127, 0, 151, 0, 0, 4003, 0, 0, 0, 0, 8011, 2003, 2671, 4007, 0, 167]

private theorem segment500 : Segment 8000 8016 4187 4195 :=
  segment_of_check markerChunk500 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk501 : List ℕ :=
  [0, 211, 11, 0, 0, 191, 0, 59, 107, 0, 0, 223, 0, 0, 0, 251]

private theorem segment501 : Segment 8016 8032 4195 4202 :=
  segment_of_check markerChunk501 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk502 : List ℕ :=
  [0, 103, 1607, 0, 47, 4019, 8039, 67, 43, 0, 383, 2011, 0, 0, 619, 503]

private theorem segment502 : Segment 8032 8048 4202 4213 :=
  segment_of_check markerChunk502 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk503 : List ℕ :=
  [2683, 23, 0, 0, 0, 4027, 179, 0, 1151, 79, 8059, 31, 2687, 139, 0, 7]

private theorem segment503 : Segment 8048 8064 4213 4224 :=
  segment_of_check markerChunk503 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk504 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 23, 367, 19, 0, 0, 0, 0, 0]

private theorem segment504 : Segment 8064 8080 4224 4227 :=
  segment_of_check markerChunk504 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk505 : List ℕ :=
  [0, 0, 0, 47, 11, 311, 8087, 0, 0, 0, 31, 0, 0, 71, 1619, 23]

private theorem segment505 : Segment 8080 8096 4227 4235 :=
  segment_of_check markerChunk505 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk506 : List ℕ :=
  [2699, 0, 0, 0, 0, 4051, 0, 0, 0, 0, 67, 2027, 0, 811, 8111, 0]

private theorem segment506 : Segment 8096 8112 4235 4241 :=
  segment_of_check markerChunk506 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk507 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 2707, 131, 8123, 0, 0, 239, 43, 127]

private theorem segment507 : Segment 8112 8128 4241 4247 :=
  segment_of_check markerChunk507 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk508 : List ℕ :=
  [739, 271, 0, 107, 2711, 83, 1627, 0, 103, 0, 0, 0, 1163, 59, 479, 0]

private theorem segment508 : Segment 8128 8144 4247 4257 :=
  segment_of_check markerChunk508 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk509 : List ℕ :=
  [0, 0, 8147, 0, 0, 163, 19, 1019, 263, 151, 0, 2039, 2719, 4079, 199, 0]

private theorem segment509 : Segment 8144 8160 4257 4267 :=
  segment_of_check markerChunk509 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk510 : List ℕ :=
  [0, 0, 907, 0, 71, 0, 8167, 0, 0, 43, 8171, 227, 743, 67, 0, 0]

private theorem segment510 : Segment 8160 8176 4267 4275 :=
  segment_of_check markerChunk510 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk511 : List ℕ :=
  [0, 47, 8179, 0, 0, 4091, 167, 31, 0, 0, 0, 0, 431, 0, 8191, 0]

private theorem segment511 : Segment 8176 8192 4275 4282 :=
  segment_of_check markerChunk511 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk512 : List ℕ :=
  [2731, 0, 0, 683, 1171, 4099, 911, 0, 139, 1367, 631, 0, 547, 0, 283, 19]

private theorem segment512 : Segment 8192 8208 4282 4293 :=
  segment_of_check markerChunk512 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk513 : List ℕ :=
  [0, 0, 23, 0, 191, 0, 0, 79, 83, 587, 8219, 0, 0, 4111, 0, 0]

private theorem segment513 : Segment 8208 8224 4293 4300 :=
  segment_of_check markerChunk513 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk514 : List ℕ :=
  [47, 0, 0, 0, 211, 823, 8231, 7, 0, 179, 0, 71, 0, 0, 107, 103]

private theorem segment514 : Segment 8224 8240 4300 4309 :=
  segment_of_check markerChunk514 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk515 : List ℕ :=
  [67, 0, 8243, 0, 0, 31, 0, 1031, 0, 11, 223, 2063, 131, 4127, 127, 43]

private theorem segment515 : Segment 8240 8256 4309 4320 :=
  segment_of_check markerChunk515 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk516 : List ℕ :=
  [359, 0, 0, 59, 751, 0, 8263, 0, 0, 0, 0, 0, 0, 827, 919, 47]

private theorem segment516 : Segment 8256 8272 4320 4327 :=
  segment_of_check markerChunk516 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk517 : List ℕ :=
  [0, 0, 331, 0, 0, 4139, 487, 23, 0, 0, 251, 0, 0, 0, 8287, 0]

private theorem segment517 : Segment 8272 8288 4327 4333 :=
  segment_of_check markerChunk517 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk518 : List ℕ :=
  [307, 0, 8291, 691, 0, 0, 79, 0, 0, 0, 0, 83, 2767, 0, 23, 0]

private theorem segment518 : Segment 8288 8304 4333 4340 :=
  segment_of_check markerChunk518 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk519 : List ℕ :=
  [151, 0, 71, 67, 1187, 0, 8311, 1039, 163, 0, 1663, 11, 0, 4159, 59, 0]

private theorem segment519 : Segment 8304 8320 4340 4351 :=
  segment_of_check markerChunk519 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk520 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 347, 0, 0, 0, 2083, 0, 463, 1667, 0]

private theorem segment520 : Segment 8320 8336 4351 4355 :=
  segment_of_check markerChunk520 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk521 : List ℕ :=
  [0, 379, 0, 139, 439, 0, 103, 0, 0, 107, 491, 2087, 23, 167, 0, 0]

private theorem segment521 : Segment 8336 8352 4355 4364 :=
  segment_of_check markerChunk521 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk522 : List ℕ :=
  [0, 0, 0, 0, 0, 199, 643, 19, 0, 0, 8363, 0, 239, 0, 0, 523]

private theorem segment522 : Segment 8352 8368 4364 4370 :=
  segment_of_check markerChunk522 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk523 : List ℕ :=
  [0, 31, 0, 23, 2791, 79, 67, 0, 0, 71, 19, 419, 0, 127, 0, 131]

private theorem segment523 : Segment 8368 8384 4370 4380 :=
  segment_of_check markerChunk523 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk524 : List ℕ :=
  [43, 599, 8387, 0, 0, 839, 0, 0, 0, 1399, 0, 2099, 311, 19, 227, 7]

private theorem segment524 : Segment 8384 8400 4380 4390 :=
  segment_of_check markerChunk524 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk525 : List ℕ :=
  [271, 0, 0, 191, 0, 467, 0, 1051, 2803, 0, 647, 0, 179, 0, 0, 263]

private theorem segment525 : Segment 8400 8416 4390 4398 :=
  segment_of_check markerChunk525 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk526 : List ℕ :=
  [443, 0, 8419, 0, 0, 4211, 8423, 0, 0, 383, 0, 43, 0, 0, 8431, 31]

private theorem segment526 : Segment 8416 8432 4398 4406 :=
  segment_of_check markerChunk526 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk527 : List ℕ :=
  [0, 0, 0, 0, 59, 4219, 0, 211, 367, 67, 8443, 2111, 563, 103, 8447, 11]

private theorem segment527 : Segment 8432 8448 4406 4417 :=
  segment_of_check markerChunk527 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk528 : List ℕ :=
  [71, 0, 0, 0, 107, 0, 0, 151, 2819, 0, 0, 47, 0, 4231, 31, 23]

private theorem segment528 : Segment 8448 8464 4417 4425 :=
  segment_of_check markerChunk528 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk529 : List ℕ :=
  [0, 83, 8467, 0, 0, 11, 0, 0, 0, 223, 0, 163, 0, 0, 139, 0]

private theorem segment529 : Segment 8464 8480 4425 4431 :=
  segment_of_check markerChunk529 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk530 : List ℕ :=
  [0, 0, 499, 0, 0, 4243, 0, 0, 0, 283, 0, 0, 0, 0, 1699, 59]

private theorem segment530 : Segment 8480 8496 4431 4436 :=
  segment_of_check markerChunk530 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk531 : List ℕ :=
  [0, 607, 0, 0, 0, 0, 0, 1063, 7, 0, 0, 0, 127, 0, 0, 19]

private theorem segment531 : Segment 8496 8512 4436 4441 :=
  segment_of_check markerChunk531 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk532 : List ℕ :=
  [0, 43, 131, 0, 167, 4259, 0, 71, 0, 0, 947, 2131, 31, 0, 8527, 0]

private theorem segment532 : Segment 8512 8528 4441 4450 :=
  segment_of_check markerChunk532 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk533 : List ℕ :=
  [2843, 0, 0, 79, 0, 251, 0, 0, 0, 1423, 8539, 0, 0, 4271, 8543, 0]

private theorem segment533 : Segment 8528 8544 4450 4457 :=
  segment_of_check markerChunk533 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk534 : List ℕ :=
  [0, 0, 0, 0, 103, 19, 503, 0, 2851, 47, 59, 31, 199, 0, 0, 107]

private theorem segment534 : Segment 8544 8560 4457 4466 :=
  segment_of_check markerChunk534 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk535 : List ℕ :=
  [1223, 1427, 8563, 0, 571, 4283, 659, 0, 0, 0, 0, 2143, 0, 0, 7, 67]

private theorem segment535 : Segment 8560 8576 4466 4475 :=
  segment_of_check markerChunk535 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk536 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 859, 71, 179]

private theorem segment536 : Segment 8576 8592 4475 4478 :=
  segment_of_check markerChunk536 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk537 : List ℕ :=
  [0, 0, 191, 307, 0, 0, 8599, 43, 0, 23, 0, 239, 0, 331, 151, 0]

private theorem segment537 : Segment 8592 8608 4478 4486 :=
  segment_of_check markerChunk537 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk538 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 1723, 359, 1231, 139, 0, 431, 0, 479, 8623, 11]

private theorem segment538 : Segment 8608 8624 4486 4494 :=
  segment_of_check markerChunk538 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk539 : List ℕ :=
  [23, 227, 8627, 719, 0, 863, 0, 83, 0, 1439, 0, 127, 2879, 0, 163, 0]

private theorem segment539 : Segment 8624 8640 4494 4504 :=
  segment_of_check markerChunk539 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk540 : List ℕ :=
  [0, 0, 67, 0, 19, 131, 8647, 47, 31, 0, 211, 103, 0, 4327, 0, 0]

private theorem segment540 : Segment 8640 8656 4504 4513 :=
  segment_of_check markerChunk540 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk541 : List ℕ :=
  [787, 0, 0, 0, 2887, 71, 8663, 19, 0, 619, 107, 0, 0, 0, 0, 271]

private theorem segment541 : Segment 8656 8672 4513 4521 :=
  segment_of_check markerChunk541 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk542 : List ℕ :=
  [59, 0, 347, 0, 0, 4339, 263, 31, 0, 1447, 0, 167, 0, 0, 0, 0]

private theorem segment542 : Segment 8672 8688 4521 4528 :=
  segment_of_check markerChunk542 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk543 : List ℕ :=
  [0, 79, 0, 0, 0, 23, 47, 1087, 223, 0, 8699, 0, 0, 0, 967, 0]

private theorem segment543 : Segment 8688 8704 4528 4535 :=
  segment_of_check markerChunk543 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk544 : List ℕ :=
  [0, 1451, 8707, 311, 2903, 67, 0, 11, 0, 0, 83, 2179, 379, 0, 8719, 0]

private theorem segment544 : Segment 8704 8720 4535 4545 :=
  segment_of_check markerChunk544 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk545 : List ℕ :=
  [19, 0, 0, 727, 0, 4363, 0, 1091, 43, 0, 8731, 59, 71, 0, 1747, 0]

private theorem segment545 : Segment 8720 8736 4545 4554 :=
  segment_of_check markerChunk545 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk546 : List ℕ :=
  [0, 0, 971, 23, 0, 47, 0, 0, 0, 0, 8747, 3, 0, 7, 0, 547]

private theorem segment546 : Segment 8736 8752 4554 4561 :=
  segment_of_check markerChunk546 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk547 : List ℕ :=
  [0, 1459, 103, 199, 139, 151, 0, 0, 0, 0, 127, 0, 0, 487, 0, 0]

private theorem segment547 : Segment 8752 8768 4561 4568 :=
  segment_of_check markerChunk547 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk548 : List ℕ :=
  [79, 0, 179, 43, 283, 107, 0, 0, 131, 19, 8779, 439, 2927, 4391, 8783, 0]

private theorem segment548 : Segment 8768 8784 4568 4580 :=
  segment_of_check markerChunk548 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk549 : List ℕ :=
  [251, 191, 0, 0, 47, 0, 0, 0, 0, 0, 1759, 0, 463, 83, 419, 11]

private theorem segment549 : Segment 8784 8800 4580 4588 :=
  segment_of_check markerChunk549 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk550 : List ℕ :=
  [0, 163, 8803, 71, 587, 0, 8807, 367, 383, 0, 0, 2203, 1259, 0, 43, 0]

private theorem segment550 : Segment 8800 8816 4588 4598 :=
  segment_of_check markerChunk550 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk551 : List ℕ :=
  [2939, 0, 8819, 7, 0, 0, 0, 1103, 0, 1471, 0, 2207, 0, 883, 8831, 23]

private theorem segment551 : Segment 8816 8832 4598 4607 :=
  segment_of_check markerChunk551 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk552 : List ℕ :=
  [0, 631, 31, 47, 0, 491, 8839, 0, 0, 0, 239, 67, 0, 4423, 983, 79]

private theorem segment552 : Segment 8832 8848 4607 4617 :=
  segment_of_check markerChunk552 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk553 : List ℕ :=
  [0, 59, 167, 0, 227, 0, 23, 0, 0, 103, 0, 443, 0, 211, 8863, 0]

private theorem segment553 : Segment 8848 8864 4617 4625 :=
  segment_of_check markerChunk553 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk554 : List ℕ :=
  [0, 31, 8867, 739, 0, 887, 0, 0, 467, 0, 71, 0, 0, 0, 683, 0]

private theorem segment554 : Segment 8864 8880 4625 4632 :=
  segment_of_check markerChunk554 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk555 : List ℕ :=
  [107, 0, 47, 0, 0, 0, 8887, 0, 2963, 127, 523, 19, 0, 4447, 0, 139]

private theorem segment555 : Segment 8880 8896 4632 4641 :=
  segment_of_check markerChunk555 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk556 : List ℕ :=
  [0, 1483, 0, 0, 43, 4451, 307, 0, 0, 0, 0, 131, 151, 11, 67, 0]

private theorem segment556 : Segment 8896 8912 4641 4649 :=
  segment_of_check markerChunk556 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk557 : List ℕ :=
  [2971, 0, 1783, 743, 0, 0, 991, 223, 811, 1487, 8923, 0, 0, 4463, 0, 31]

private theorem segment557 : Segment 8912 8928 4649 4659 :=
  segment_of_check markerChunk557 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk558 : List ℕ :=
  [0, 47, 0, 0, 0, 0, 1787, 0, 331, 0, 0, 0, 0, 263, 271, 43]

private theorem segment558 : Segment 8928 8944 4659 4665 :=
  segment_of_check markerChunk558 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk559 : List ℕ :=
  [0, 71, 0, 0, 0, 179, 8951, 0, 1279, 0, 199, 2239, 0, 0, 31, 7]

private theorem segment559 : Segment 8944 8960 4665 4673 :=
  segment_of_check markerChunk559 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk560 : List ℕ :=
  [103, 0, 8963, 83, 163, 4483, 0, 59, 0, 23, 8971, 2243, 0, 0, 359, 0]

private theorem segment560 : Segment 8960 8976 4673 4683 :=
  segment_of_check markerChunk560 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk561 : List ℕ :=
  [191, 67, 0, 0, 1283, 499, 691, 1123, 599, 0, 43, 107, 0, 31, 0, 0]

private theorem segment561 : Segment 8976 8992 4683 4693 :=
  segment_of_check markerChunk561 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk562 : List ℕ :=
  [23, 1499, 0, 0, 2999, 0, 8999, 0, 0, 643, 0, 2251, 0, 79, 9007, 563]

private theorem segment562 : Segment 8992 9008 4693 4702 :=
  segment_of_check markerChunk562 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk563 : List ℕ :=
  [0, 0, 9011, 751, 0, 4507, 0, 23, 127, 167, 311, 0, 0, 347, 0, 47]

private theorem segment563 : Segment 9008 9024 4702 4711 :=
  segment_of_check markerChunk563 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk564 : List ℕ :=
  [19, 0, 59, 0, 0, 43, 0, 0, 3011, 0, 139, 251, 1291, 4519, 131, 0]

private theorem segment564 : Segment 9024 9040 4711 4720 :=
  segment_of_check markerChunk564 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk565 : List ℕ :=
  [0, 0, 9043, 19, 67, 4523, 0, 0, 0, 0, 431, 0, 823, 503, 1811, 283]

private theorem segment565 : Segment 9040 9056 4720 4729 :=
  segment_of_check markerChunk565 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk566 : List ℕ :=
  [3019, 647, 9059, 151, 0, 0, 0, 103, 0, 1511, 9067, 2267, 3023, 907, 0, 7]

private theorem segment566 : Segment 9056 9072 4729 4740 :=
  segment_of_check markerChunk566 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk567 : List ℕ :=
  [211, 0, 11, 0, 0, 0, 0, 227, 0, 239, 0, 0, 79, 59, 0, 71]

private theorem segment567 : Segment 9072 9088 4740 4747 :=
  segment_of_check markerChunk567 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk568 : List ℕ :=
  [0, 0, 9091, 0, 0, 4547, 107, 379, 827, 0, 0, 0, 479, 0, 9103, 0]

private theorem segment568 : Segment 9088 9104 4747 4754 :=
  segment_of_check markerChunk568 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk569 : List ℕ :=
  [607, 0, 0, 23, 0, 911, 0, 67, 0, 31, 1823, 0, 0, 0, 0, 19]

private theorem segment569 : Segment 9104 9120 4754 4761 :=
  segment_of_check markerChunk569 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk570 : List ℕ :=
  [1303, 0, 0, 0, 0, 0, 9127, 163, 179, 83, 0, 0, 0, 4567, 0, 571]

private theorem segment570 : Segment 9120 9136 4761 4768 :=
  segment_of_check markerChunk570 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk571 : List ℕ :=
  [0, 1523, 0, 0, 0, 0, 223, 127, 59, 0, 0, 2287, 1307, 0, 9151, 0]

private theorem segment571 : Segment 9136 9152 4768 4775 :=
  segment_of_check markerChunk571 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk572 : List ℕ :=
  [0, 199, 1831, 0, 0, 0, 71, 0, 0, 0, 0, 79, 47, 4583, 103, 191]

private theorem segment572 : Segment 9152 9168 4775 4783 :=
  segment_of_check markerChunk572 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk573 : List ℕ :=
  [0, 131, 1019, 0, 0, 139, 367, 0, 23, 0, 0, 0, 0, 4591, 0, 0]

private theorem segment573 : Segment 9168 9184 4783 4789 :=
  segment_of_check markerChunk573 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk574 : List ℕ :=
  [167, 1531, 9187, 0, 0, 919, 0, 383, 0, 0, 0, 19, 0, 0, 9199, 23]

private theorem segment574 : Segment 9184 9200 4789 4797 :=
  segment_of_check markerChunk574 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk575 : List ℕ :=
  [3067, 107, 9203, 59, 263, 4603, 31, 1151, 0, 307, 151, 47, 83, 271, 0, 3]

private theorem segment575 : Segment 9200 9216 4797 4811 :=
  segment_of_check markerChunk575 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk576 : List ℕ :=
  [0, 419, 439, 0, 0, 0, 0, 0, 0, 659, 9227, 0, 839, 71, 0, 0]

private theorem segment576 : Segment 9216 9232 4811 4817 :=
  segment_of_check markerChunk576 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk577 : List ℕ :=
  [1319, 19, 1847, 0, 3079, 0, 9239, 11, 0, 0, 79, 2311, 43, 67, 0, 0]

private theorem segment577 : Segment 9232 9248 4817 4827 :=
  segment_of_check markerChunk577 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk578 : List ℕ :=
  [3083, 0, 0, 0, 487, 0, 0, 0, 0, 1543, 0, 463, 7, 0, 0, 0]

private theorem segment578 : Segment 9248 9264 4827 4832 :=
  segment_of_check markerChunk578 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk579 : List ℕ :=
  [0, 0, 0, 331, 31, 103, 127, 0, 0, 0, 0, 0, 0, 4639, 1031, 0]

private theorem segment579 : Segment 9264 9280 4832 4838 :=
  segment_of_check markerChunk579 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk580 : List ℕ :=
  [0, 0, 9283, 211, 619, 4643, 251, 43, 1327, 0, 163, 0, 0, 0, 0, 83]

private theorem segment580 : Segment 9280 9296 4838 4847 :=
  segment_of_check markerChunk580 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk581 : List ℕ :=
  [0, 0, 547, 31, 131, 4651, 443, 1163, 0, 47, 227, 179, 107, 19, 9311, 0]

private theorem segment581 : Segment 9296 9312 4847 4859 :=
  segment_of_check markerChunk581 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk582 : List ℕ :=
  [139, 0, 23, 0, 11, 0, 9319, 0, 239, 79, 9323, 0, 0, 4663, 0, 0]

private theorem segment582 : Segment 9312 9328 4859 4867 :=
  segment_of_check markerChunk582 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk583 : List ℕ :=
  [491, 311, 43, 0, 0, 359, 1867, 0, 0, 0, 283, 467, 0, 0, 9343, 0]

private theorem segment583 : Segment 9328 9344 4867 4875 :=
  segment_of_check markerChunk583 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk584 : List ℕ :=
  [0, 0, 719, 0, 0, 0, 1039, 167, 199, 1559, 1871, 2339, 3119, 4679, 191, 0]

private theorem segment584 : Segment 9344 9360 4875 4885 :=
  segment_of_check markerChunk584 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk585 : List ℕ :=
  [0, 151, 0, 0, 0, 223, 0, 1171, 347, 0, 9371, 71, 103, 0, 0, 0]

private theorem segment585 : Segment 9360 9376 4885 4892 :=
  segment_of_check markerChunk585 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk586 : List ℕ :=
  [0, 0, 0, 67, 59, 4691, 0, 23, 0, 19, 0, 2347, 0, 0, 9391, 587]

private theorem segment586 : Segment 9376 9392 4892 4900 :=
  segment_of_check markerChunk586 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk587 : List ℕ :=
  [0, 0, 1879, 0, 0, 127, 0, 47, 79, 1567, 9403, 2351, 19, 4703, 0, 7]

private theorem segment587 : Segment 9392 9408 4900 4910 :=
  segment_of_check markerChunk587 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk588 : List ℕ :=
  [0, 0, 0, 0, 0, 523, 0, 107, 0, 0, 9419, 0, 0, 0, 0, 31]

private theorem segment588 : Segment 9408 9424 4910 4914 :=
  segment_of_check markerChunk588 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk589 : List ℕ :=
  [0, 1571, 0, 0, 0, 0, 9431, 131, 0, 0, 0, 0, 0, 0, 9439, 59]

private theorem segment589 : Segment 9424 9440 4914 4919 :=
  segment_of_check markerChunk589 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk590 : List ℕ :=
  [0, 0, 71, 787, 0, 4723, 67, 0, 859, 7, 727, 139, 0, 163, 0, 0]

private theorem segment590 : Segment 9440 9456 4919 4928 :=
  segment_of_check markerChunk590 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk591 : List ℕ :=
  [0, 0, 1051, 43, 0, 83, 9463, 0, 631, 0, 9467, 263, 0, 947, 0, 0]

private theorem segment591 : Segment 9456 9472 4928 4936 :=
  segment_of_check markerChunk591 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk592 : List ℕ :=
  [0, 1579, 379, 103, 0, 0, 9479, 79, 499, 431, 0, 2371, 271, 31, 179, 0]

private theorem segment592 : Segment 9472 9488 4936 4947 :=
  segment_of_check markerChunk592 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk593 : List ℕ :=
  [3163, 0, 9491, 0, 863, 0, 211, 1187, 0, 1583, 59, 19, 3167, 4751, 43, 11]

private theorem segment593 : Segment 9488 9504 4947 4959 :=
  segment_of_check markerChunk593 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk594 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 9511, 0, 151, 71, 0, 0, 307, 4759, 167, 0]

private theorem segment594 : Segment 9504 9520 4959 4965 :=
  segment_of_check markerChunk594 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk595 : List ℕ :=
  [0, 23, 107, 0, 127, 0, 0, 0, 0, 0, 0, 2383, 0, 227, 1907, 0]

private theorem segment595 : Segment 9520 9536 4965 4971 :=
  segment_of_check markerChunk595 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk596 : List ℕ :=
  [0, 251, 9539, 0, 47, 367, 0, 0, 83, 43, 9547, 31, 0, 191, 9551, 199]

private theorem segment596 : Segment 9536 9552 4971 4982 :=
  segment_of_check markerChunk596 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk597 : List ℕ :=
  [0, 0, 0, 0, 503, 59, 79, 239, 3187, 683, 131, 0, 0, 4783, 1063, 23]

private theorem segment597 : Segment 9552 9568 4982 4992 :=
  segment_of_check markerChunk597 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk598 : List ℕ :=
  [1367, 0, 563, 0, 3191, 4787, 383, 19, 0, 0, 103, 479, 67, 0, 0, 599]

private theorem segment598 : Segment 9568 9584 4992 5002 :=
  segment_of_check markerChunk598 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk599 : List ℕ :=
  [71, 0, 9587, 47, 223, 0, 139, 0, 0, 0, 0, 2399, 0, 4799, 331, 0]

private theorem segment599 : Segment 9584 9600 5002 5010 :=
  segment_of_check markerChunk599 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk600 : List ℕ :=
  [0, 0, 0, 7, 0, 0, 739, 0, 3203, 31, 0, 0, 0, 23, 0, 0]

private theorem segment600 : Segment 9600 9616 5010 5015 :=
  segment_of_check markerChunk600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk601 : List ℕ :=
  [163, 0, 9619, 0, 0, 283, 9623, 0, 11, 0, 0, 83, 0, 107, 9631, 43]

private theorem segment601 : Segment 9616 9632 5015 5024 :=
  segment_of_check markerChunk601 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk602 : List ℕ :=
  [19, 0, 47, 0, 419, 79, 0, 0, 311, 1607, 9643, 2411, 643, 0, 0, 67]

private theorem segment602 : Segment 9632 9648 5024 5034 :=
  segment_of_check markerChunk602 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk603 : List ℕ :=
  [0, 0, 0, 127, 0, 0, 1931, 71, 0, 439, 743, 23, 0, 4831, 0, 151]

private theorem segment603 : Segment 9648 9664 5034 5042 :=
  segment_of_check markerChunk603 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk604 : List ℕ :=
  [0, 179, 0, 0, 0, 967, 0, 31, 0, 691, 43, 59, 0, 0, 9679, 11]

private theorem segment604 : Segment 9664 9680 5042 5050 :=
  segment_of_check markerChunk604 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk605 : List ℕ :=
  [0, 103, 0, 0, 0, 167, 0, 0, 0, 19, 0, 2423, 359, 131, 0, 0]

private theorem segment605 : Segment 9680 9696 5050 5056 :=
  segment_of_check markerChunk605 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk606 : List ℕ :=
  [0, 0, 0, 0, 0, 11, 0, 0, 647, 211, 571, 0, 0, 971, 83, 607]

private theorem segment606 : Segment 9696 9712 5056 5063 :=
  segment_of_check markerChunk606 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk607 : List ℕ :=
  [883, 1619, 67, 347, 79, 0, 9719, 0, 0, 0, 463, 0, 0, 0, 0, 19]

private theorem segment607 : Segment 9712 9728 5063 5071 :=
  segment_of_check markerChunk607 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk608 : List ℕ :=
  [47, 139, 263, 811, 0, 0, 59, 0, 107, 0, 9739, 487, 191, 4871, 9743, 0]

private theorem segment608 : Segment 9728 9744 5071 5082 :=
  segment_of_check markerChunk608 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk609 : List ℕ :=
  [0, 443, 19, 0, 0, 0, 199, 0, 3251, 0, 1951, 271, 887, 0, 0, 0]

private theorem segment609 : Segment 9744 9760 5082 5089 :=
  segment_of_check markerChunk609 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk610 : List ℕ :=
  [227, 1627, 751, 0, 31, 0, 9767, 0, 0, 0, 0, 0, 0, 0, 23, 47]

private theorem segment610 : Segment 9760 9776 5089 5096 :=
  segment_of_check markerChunk610 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk611 : List ℕ :=
  [3259, 0, 127, 163, 0, 0, 1087, 1223, 103, 0, 9787, 2447, 251, 0, 9791, 0]

private theorem segment611 : Segment 9776 9792 5096 5106 :=
  segment_of_check markerChunk611 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk612 : List ℕ :=
  [1399, 83, 0, 79, 0, 71, 239, 7, 11, 0, 9803, 43, 0, 4903, 467, 0]

private theorem segment612 : Segment 9792 9808 5106 5117 :=
  segment_of_check markerChunk612 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk613 : List ℕ :=
  [0, 0, 9811, 223, 3271, 0, 151, 0, 0, 0, 1091, 491, 0, 0, 47, 307]

private theorem segment613 : Segment 9808 9824 5117 5125 :=
  segment_of_check markerChunk613 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk614 : List ℕ :=
  [131, 0, 0, 0, 0, 983, 0, 0, 0, 0, 0, 2459, 0, 4919, 9839, 0]

private theorem segment614 : Segment 9824 9840 5125 5130 :=
  segment_of_check markerChunk614 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk615 : List ℕ :=
  [0, 0, 0, 107, 179, 547, 0, 1231, 67, 0, 9851, 0, 167, 379, 0, 11]

private theorem segment615 : Segment 9840 9856 5130 5139 :=
  segment_of_check markerChunk615 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk616 : List ℕ :=
  [0, 0, 9859, 0, 0, 4931, 0, 0, 0, 0, 23, 2467, 139, 47, 9871, 0]

private theorem segment616 : Segment 9856 9872 5139 5146 :=
  segment_of_check markerChunk616 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk617 : List ℕ :=
  [0, 0, 79, 823, 83, 0, 0, 19, 0, 0, 9883, 0, 659, 4943, 9887, 103]

private theorem segment617 : Segment 9872 9888 5146 5155 :=
  segment_of_check markerChunk617 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk618 : List ℕ :=
  [31, 43, 0, 0, 0, 0, 1979, 0, 3299, 0, 0, 11, 0, 4951, 0, 619]

private theorem segment618 : Segment 9888 9904 5155 5162 :=
  segment_of_check markerChunk618 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk619 : List ℕ :=
  [283, 127, 9907, 0, 367, 991, 0, 59, 431, 0, 0, 67, 211, 0, 0, 31]

private theorem segment619 : Segment 9904 9920 5162 5172 :=
  segment_of_check markerChunk619 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk620 : List ℕ :=
  [3307, 0, 9923, 827, 0, 0, 1103, 0, 0, 331, 9931, 191, 43, 4967, 1987, 23]

private theorem segment620 : Segment 9920 9936 5172 5183 :=
  segment_of_check markerChunk620 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk621 : List ℕ :=
  [523, 0, 0, 71, 0, 0, 163, 0, 0, 0, 0, 0, 0, 199, 107, 311]

private theorem segment621 : Segment 9936 9952 5183 5189 :=
  segment_of_check markerChunk621 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk622 : List ℕ :=
  [0, 79, 0, 131, 3319, 383, 0, 83, 1423, 0, 0, 0, 0, 151, 9967, 0]

private theorem segment622 : Segment 9952 9968 5189 5197 :=
  segment_of_check markerChunk622 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk623 : List ℕ :=
  [3323, 0, 59, 0, 0, 4987, 19, 43, 907, 1663, 587, 499, 0, 31, 0, 0]

private theorem segment623 : Segment 9968 9984 5197 5207 :=
  segment_of_check markerChunk623 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markerChunk624 : List ℕ :=
  [0, 0, 0, 227, 1427, 0, 103, 0, 3331, 263, 1999, 0, 0, 4999, 0, 0]

private theorem segment624 : Segment 9984 10000 5207 5214 :=
  segment_of_check markerChunk624 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem block00 : Segment 0 400 0 217 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment000
          (append_segments
            segment001
            segment002))
        (append_segments
          segment003
          (append_segments
            segment004
            segment005)))
      (append_segments
        (append_segments
          segment006
          (append_segments
            segment007
            segment008))
        (append_segments
          segment009
          (append_segments
            segment010
            segment011))))
    (append_segments
      (append_segments
        (append_segments
          segment012
          (append_segments
            segment013
            segment014))
        (append_segments
          segment015
          (append_segments
            segment016
            segment017)))
      (append_segments
        (append_segments
          segment018
          (append_segments
            segment019
            segment020))
        (append_segments
          (append_segments
            segment021
            segment022)
          (append_segments
            segment023
            segment024)))))

private theorem block01 : Segment 400 800 217 429 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment025
          (append_segments
            segment026
            segment027))
        (append_segments
          segment028
          (append_segments
            segment029
            segment030)))
      (append_segments
        (append_segments
          segment031
          (append_segments
            segment032
            segment033))
        (append_segments
          segment034
          (append_segments
            segment035
            segment036))))
    (append_segments
      (append_segments
        (append_segments
          segment037
          (append_segments
            segment038
            segment039))
        (append_segments
          segment040
          (append_segments
            segment041
            segment042)))
      (append_segments
        (append_segments
          segment043
          (append_segments
            segment044
            segment045))
        (append_segments
          (append_segments
            segment046
            segment047)
          (append_segments
            segment048
            segment049)))))

private theorem block02 : Segment 800 1200 429 640 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment050
          (append_segments
            segment051
            segment052))
        (append_segments
          segment053
          (append_segments
            segment054
            segment055)))
      (append_segments
        (append_segments
          segment056
          (append_segments
            segment057
            segment058))
        (append_segments
          segment059
          (append_segments
            segment060
            segment061))))
    (append_segments
      (append_segments
        (append_segments
          segment062
          (append_segments
            segment063
            segment064))
        (append_segments
          segment065
          (append_segments
            segment066
            segment067)))
      (append_segments
        (append_segments
          segment068
          (append_segments
            segment069
            segment070))
        (append_segments
          (append_segments
            segment071
            segment072)
          (append_segments
            segment073
            segment074)))))

private theorem block03 : Segment 1200 1600 640 855 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment075
          (append_segments
            segment076
            segment077))
        (append_segments
          segment078
          (append_segments
            segment079
            segment080)))
      (append_segments
        (append_segments
          segment081
          (append_segments
            segment082
            segment083))
        (append_segments
          segment084
          (append_segments
            segment085
            segment086))))
    (append_segments
      (append_segments
        (append_segments
          segment087
          (append_segments
            segment088
            segment089))
        (append_segments
          segment090
          (append_segments
            segment091
            segment092)))
      (append_segments
        (append_segments
          segment093
          (append_segments
            segment094
            segment095))
        (append_segments
          (append_segments
            segment096
            segment097)
          (append_segments
            segment098
            segment099)))))

private theorem block04 : Segment 1600 2000 855 1066 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment100
          (append_segments
            segment101
            segment102))
        (append_segments
          segment103
          (append_segments
            segment104
            segment105)))
      (append_segments
        (append_segments
          segment106
          (append_segments
            segment107
            segment108))
        (append_segments
          segment109
          (append_segments
            segment110
            segment111))))
    (append_segments
      (append_segments
        (append_segments
          segment112
          (append_segments
            segment113
            segment114))
        (append_segments
          segment115
          (append_segments
            segment116
            segment117)))
      (append_segments
        (append_segments
          segment118
          (append_segments
            segment119
            segment120))
        (append_segments
          (append_segments
            segment121
            segment122)
          (append_segments
            segment123
            segment124)))))

private theorem block05 : Segment 2000 2400 1066 1268 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment125
          (append_segments
            segment126
            segment127))
        (append_segments
          segment128
          (append_segments
            segment129
            segment130)))
      (append_segments
        (append_segments
          segment131
          (append_segments
            segment132
            segment133))
        (append_segments
          segment134
          (append_segments
            segment135
            segment136))))
    (append_segments
      (append_segments
        (append_segments
          segment137
          (append_segments
            segment138
            segment139))
        (append_segments
          segment140
          (append_segments
            segment141
            segment142)))
      (append_segments
        (append_segments
          segment143
          (append_segments
            segment144
            segment145))
        (append_segments
          (append_segments
            segment146
            segment147)
          (append_segments
            segment148
            segment149)))))

private theorem block06 : Segment 2400 2800 1268 1481 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment150
          (append_segments
            segment151
            segment152))
        (append_segments
          segment153
          (append_segments
            segment154
            segment155)))
      (append_segments
        (append_segments
          segment156
          (append_segments
            segment157
            segment158))
        (append_segments
          segment159
          (append_segments
            segment160
            segment161))))
    (append_segments
      (append_segments
        (append_segments
          segment162
          (append_segments
            segment163
            segment164))
        (append_segments
          segment165
          (append_segments
            segment166
            segment167)))
      (append_segments
        (append_segments
          segment168
          (append_segments
            segment169
            segment170))
        (append_segments
          (append_segments
            segment171
            segment172)
          (append_segments
            segment173
            segment174)))))

private theorem block07 : Segment 2800 3200 1481 1692 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment175
          (append_segments
            segment176
            segment177))
        (append_segments
          segment178
          (append_segments
            segment179
            segment180)))
      (append_segments
        (append_segments
          segment181
          (append_segments
            segment182
            segment183))
        (append_segments
          segment184
          (append_segments
            segment185
            segment186))))
    (append_segments
      (append_segments
        (append_segments
          segment187
          (append_segments
            segment188
            segment189))
        (append_segments
          segment190
          (append_segments
            segment191
            segment192)))
      (append_segments
        (append_segments
          segment193
          (append_segments
            segment194
            segment195))
        (append_segments
          (append_segments
            segment196
            segment197)
          (append_segments
            segment198
            segment199)))))

private theorem block08 : Segment 3200 3600 1692 1898 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment200
          (append_segments
            segment201
            segment202))
        (append_segments
          segment203
          (append_segments
            segment204
            segment205)))
      (append_segments
        (append_segments
          segment206
          (append_segments
            segment207
            segment208))
        (append_segments
          segment209
          (append_segments
            segment210
            segment211))))
    (append_segments
      (append_segments
        (append_segments
          segment212
          (append_segments
            segment213
            segment214))
        (append_segments
          segment215
          (append_segments
            segment216
            segment217)))
      (append_segments
        (append_segments
          segment218
          (append_segments
            segment219
            segment220))
        (append_segments
          (append_segments
            segment221
            segment222)
          (append_segments
            segment223
            segment224)))))

private theorem block09 : Segment 3600 4000 1898 2111 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment225
          (append_segments
            segment226
            segment227))
        (append_segments
          segment228
          (append_segments
            segment229
            segment230)))
      (append_segments
        (append_segments
          segment231
          (append_segments
            segment232
            segment233))
        (append_segments
          segment234
          (append_segments
            segment235
            segment236))))
    (append_segments
      (append_segments
        (append_segments
          segment237
          (append_segments
            segment238
            segment239))
        (append_segments
          segment240
          (append_segments
            segment241
            segment242)))
      (append_segments
        (append_segments
          segment243
          (append_segments
            segment244
            segment245))
        (append_segments
          (append_segments
            segment246
            segment247)
          (append_segments
            segment248
            segment249)))))

private theorem block10 : Segment 4000 4400 2111 2313 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment250
          (append_segments
            segment251
            segment252))
        (append_segments
          segment253
          (append_segments
            segment254
            segment255)))
      (append_segments
        (append_segments
          segment256
          (append_segments
            segment257
            segment258))
        (append_segments
          segment259
          (append_segments
            segment260
            segment261))))
    (append_segments
      (append_segments
        (append_segments
          segment262
          (append_segments
            segment263
            segment264))
        (append_segments
          segment265
          (append_segments
            segment266
            segment267)))
      (append_segments
        (append_segments
          segment268
          (append_segments
            segment269
            segment270))
        (append_segments
          (append_segments
            segment271
            segment272)
          (append_segments
            segment273
            segment274)))))

private theorem block11 : Segment 4400 4800 2313 2525 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment275
          (append_segments
            segment276
            segment277))
        (append_segments
          segment278
          (append_segments
            segment279
            segment280)))
      (append_segments
        (append_segments
          segment281
          (append_segments
            segment282
            segment283))
        (append_segments
          segment284
          (append_segments
            segment285
            segment286))))
    (append_segments
      (append_segments
        (append_segments
          segment287
          (append_segments
            segment288
            segment289))
        (append_segments
          segment290
          (append_segments
            segment291
            segment292)))
      (append_segments
        (append_segments
          segment293
          (append_segments
            segment294
            segment295))
        (append_segments
          (append_segments
            segment296
            segment297)
          (append_segments
            segment298
            segment299)))))

private theorem block12 : Segment 4800 5200 2525 2730 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment300
          (append_segments
            segment301
            segment302))
        (append_segments
          segment303
          (append_segments
            segment304
            segment305)))
      (append_segments
        (append_segments
          segment306
          (append_segments
            segment307
            segment308))
        (append_segments
          segment309
          (append_segments
            segment310
            segment311))))
    (append_segments
      (append_segments
        (append_segments
          segment312
          (append_segments
            segment313
            segment314))
        (append_segments
          segment315
          (append_segments
            segment316
            segment317)))
      (append_segments
        (append_segments
          segment318
          (append_segments
            segment319
            segment320))
        (append_segments
          (append_segments
            segment321
            segment322)
          (append_segments
            segment323
            segment324)))))

private theorem block13 : Segment 5200 5600 2730 2942 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment325
          (append_segments
            segment326
            segment327))
        (append_segments
          segment328
          (append_segments
            segment329
            segment330)))
      (append_segments
        (append_segments
          segment331
          (append_segments
            segment332
            segment333))
        (append_segments
          segment334
          (append_segments
            segment335
            segment336))))
    (append_segments
      (append_segments
        (append_segments
          segment337
          (append_segments
            segment338
            segment339))
        (append_segments
          segment340
          (append_segments
            segment341
            segment342)))
      (append_segments
        (append_segments
          segment343
          (append_segments
            segment344
            segment345))
        (append_segments
          (append_segments
            segment346
            segment347)
          (append_segments
            segment348
            segment349)))))

private theorem block14 : Segment 5600 6000 2942 3148 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment350
          (append_segments
            segment351
            segment352))
        (append_segments
          segment353
          (append_segments
            segment354
            segment355)))
      (append_segments
        (append_segments
          segment356
          (append_segments
            segment357
            segment358))
        (append_segments
          segment359
          (append_segments
            segment360
            segment361))))
    (append_segments
      (append_segments
        (append_segments
          segment362
          (append_segments
            segment363
            segment364))
        (append_segments
          segment365
          (append_segments
            segment366
            segment367)))
      (append_segments
        (append_segments
          segment368
          (append_segments
            segment369
            segment370))
        (append_segments
          (append_segments
            segment371
            segment372)
          (append_segments
            segment373
            segment374)))))

private theorem block15 : Segment 6000 6400 3148 3360 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment375
          (append_segments
            segment376
            segment377))
        (append_segments
          segment378
          (append_segments
            segment379
            segment380)))
      (append_segments
        (append_segments
          segment381
          (append_segments
            segment382
            segment383))
        (append_segments
          segment384
          (append_segments
            segment385
            segment386))))
    (append_segments
      (append_segments
        (append_segments
          segment387
          (append_segments
            segment388
            segment389))
        (append_segments
          segment390
          (append_segments
            segment391
            segment392)))
      (append_segments
        (append_segments
          segment393
          (append_segments
            segment394
            segment395))
        (append_segments
          (append_segments
            segment396
            segment397)
          (append_segments
            segment398
            segment399)))))

private theorem block16 : Segment 6400 6800 3360 3559 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment400
          (append_segments
            segment401
            segment402))
        (append_segments
          segment403
          (append_segments
            segment404
            segment405)))
      (append_segments
        (append_segments
          segment406
          (append_segments
            segment407
            segment408))
        (append_segments
          segment409
          (append_segments
            segment410
            segment411))))
    (append_segments
      (append_segments
        (append_segments
          segment412
          (append_segments
            segment413
            segment414))
        (append_segments
          segment415
          (append_segments
            segment416
            segment417)))
      (append_segments
        (append_segments
          segment418
          (append_segments
            segment419
            segment420))
        (append_segments
          (append_segments
            segment421
            segment422)
          (append_segments
            segment423
            segment424)))))

private theorem block17 : Segment 6800 7200 3559 3769 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment425
          (append_segments
            segment426
            segment427))
        (append_segments
          segment428
          (append_segments
            segment429
            segment430)))
      (append_segments
        (append_segments
          segment431
          (append_segments
            segment432
            segment433))
        (append_segments
          segment434
          (append_segments
            segment435
            segment436))))
    (append_segments
      (append_segments
        (append_segments
          segment437
          (append_segments
            segment438
            segment439))
        (append_segments
          segment440
          (append_segments
            segment441
            segment442)))
      (append_segments
        (append_segments
          segment443
          (append_segments
            segment444
            segment445))
        (append_segments
          (append_segments
            segment446
            segment447)
          (append_segments
            segment448
            segment449)))))

private theorem block18 : Segment 7200 7600 3769 3976 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment450
          (append_segments
            segment451
            segment452))
        (append_segments
          segment453
          (append_segments
            segment454
            segment455)))
      (append_segments
        (append_segments
          segment456
          (append_segments
            segment457
            segment458))
        (append_segments
          segment459
          (append_segments
            segment460
            segment461))))
    (append_segments
      (append_segments
        (append_segments
          segment462
          (append_segments
            segment463
            segment464))
        (append_segments
          segment465
          (append_segments
            segment466
            segment467)))
      (append_segments
        (append_segments
          segment468
          (append_segments
            segment469
            segment470))
        (append_segments
          (append_segments
            segment471
            segment472)
          (append_segments
            segment473
            segment474)))))

private theorem block19 : Segment 7600 8000 3976 4187 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment475
          (append_segments
            segment476
            segment477))
        (append_segments
          segment478
          (append_segments
            segment479
            segment480)))
      (append_segments
        (append_segments
          segment481
          (append_segments
            segment482
            segment483))
        (append_segments
          segment484
          (append_segments
            segment485
            segment486))))
    (append_segments
      (append_segments
        (append_segments
          segment487
          (append_segments
            segment488
            segment489))
        (append_segments
          segment490
          (append_segments
            segment491
            segment492)))
      (append_segments
        (append_segments
          segment493
          (append_segments
            segment494
            segment495))
        (append_segments
          (append_segments
            segment496
            segment497)
          (append_segments
            segment498
            segment499)))))

private theorem block20 : Segment 8000 8400 4187 4390 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment500
          (append_segments
            segment501
            segment502))
        (append_segments
          segment503
          (append_segments
            segment504
            segment505)))
      (append_segments
        (append_segments
          segment506
          (append_segments
            segment507
            segment508))
        (append_segments
          segment509
          (append_segments
            segment510
            segment511))))
    (append_segments
      (append_segments
        (append_segments
          segment512
          (append_segments
            segment513
            segment514))
        (append_segments
          segment515
          (append_segments
            segment516
            segment517)))
      (append_segments
        (append_segments
          segment518
          (append_segments
            segment519
            segment520))
        (append_segments
          (append_segments
            segment521
            segment522)
          (append_segments
            segment523
            segment524)))))

private theorem block21 : Segment 8400 8800 4390 4588 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment525
          (append_segments
            segment526
            segment527))
        (append_segments
          segment528
          (append_segments
            segment529
            segment530)))
      (append_segments
        (append_segments
          segment531
          (append_segments
            segment532
            segment533))
        (append_segments
          segment534
          (append_segments
            segment535
            segment536))))
    (append_segments
      (append_segments
        (append_segments
          segment537
          (append_segments
            segment538
            segment539))
        (append_segments
          segment540
          (append_segments
            segment541
            segment542)))
      (append_segments
        (append_segments
          segment543
          (append_segments
            segment544
            segment545))
        (append_segments
          (append_segments
            segment546
            segment547)
          (append_segments
            segment548
            segment549)))))

private theorem block22 : Segment 8800 9200 4588 4797 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment550
          (append_segments
            segment551
            segment552))
        (append_segments
          segment553
          (append_segments
            segment554
            segment555)))
      (append_segments
        (append_segments
          segment556
          (append_segments
            segment557
            segment558))
        (append_segments
          segment559
          (append_segments
            segment560
            segment561))))
    (append_segments
      (append_segments
        (append_segments
          segment562
          (append_segments
            segment563
            segment564))
        (append_segments
          segment565
          (append_segments
            segment566
            segment567)))
      (append_segments
        (append_segments
          segment568
          (append_segments
            segment569
            segment570))
        (append_segments
          (append_segments
            segment571
            segment572)
          (append_segments
            segment573
            segment574)))))

private theorem block23 : Segment 9200 9600 4797 5010 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment575
          (append_segments
            segment576
            segment577))
        (append_segments
          segment578
          (append_segments
            segment579
            segment580)))
      (append_segments
        (append_segments
          segment581
          (append_segments
            segment582
            segment583))
        (append_segments
          segment584
          (append_segments
            segment585
            segment586))))
    (append_segments
      (append_segments
        (append_segments
          segment587
          (append_segments
            segment588
            segment589))
        (append_segments
          segment590
          (append_segments
            segment591
            segment592)))
      (append_segments
        (append_segments
          segment593
          (append_segments
            segment594
            segment595))
        (append_segments
          (append_segments
            segment596
            segment597)
          (append_segments
            segment598
            segment599)))))

private theorem block24 : Segment 9600 10000 5010 5214 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          segment600
          (append_segments
            segment601
            segment602))
        (append_segments
          segment603
          (append_segments
            segment604
            segment605)))
      (append_segments
        (append_segments
          segment606
          (append_segments
            segment607
            segment608))
        (append_segments
          segment609
          (append_segments
            segment610
            segment611))))
    (append_segments
      (append_segments
        (append_segments
          segment612
          (append_segments
            segment613
            segment614))
        (append_segments
          segment615
          (append_segments
            segment616
            segment617)))
      (append_segments
        (append_segments
          segment618
          (append_segments
            segment619
            segment620))
        (append_segments
          (append_segments
            segment621
            segment622)
          (append_segments
            segment623
            segment624)))))

private theorem entireSegment : Segment 0 10000 0 5214 :=
  (append_segments
    (append_segments
      (append_segments
        (append_segments
          block00
          (append_segments
            block01
            block02))
        (append_segments
          block03
          (append_segments
            block04
            block05)))
      (append_segments
        (append_segments
          block06
          (append_segments
            block07
            block08))
        (append_segments
          block09
          (append_segments
            block10
            block11))))
    (append_segments
      (append_segments
        (append_segments
          block12
          (append_segments
            block13
            block14))
        (append_segments
          block15
          (append_segments
            block16
            block17)))
      (append_segments
        (append_segments
          block18
          (append_segments
            block19
            block20))
        (append_segments
          (append_segments
            block21
            block22)
          (append_segments
            block23
            block24)))))

end Certificate

/-- The count of largest prime factors congruent to 3 has the required strict margin. -/
theorem good_bSeq (n : ℕ) (hlo : 1000 < n) (hhi : n ≤ 10000) :
    goodCount n (bSeq n) :=
  (entireSegment (Nat.zero_le _)).2 n (by omega) hhi hlo

section End

private theorem residue_counts_le (n : ℕ) : aSeq n + bSeq n ≤ n := by
  let a := (Finset.Icc 1 n).filter fun m => gpf m % 4 = 1
  let b := (Finset.Icc 1 n).filter fun m => gpf m % 4 = 3
  have hdisjoint : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro m hma hmb
    have ha : gpf m % 4 = 1 := (Finset.mem_filter.mp hma).2
    have hb : gpf m % 4 = 3 := (Finset.mem_filter.mp hmb).2
    omega
  have hsubset : a ∪ b ⊆ Finset.Icc 1 n := by
    intro m hm
    rcases Finset.mem_union.mp hm with ha | hb
    · exact (Finset.mem_filter.mp ha).1
    · exact (Finset.mem_filter.mp hb).1
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, Nat.card_Icc] at hcard
  change aSeq n + bSeq n ≤ n + 1 - 1 at hcard
  omega

/-- The lower bound for the count in residue class three implies both inequalities. -/
theorem inequalities_of_goodCount {n : ℕ}
    (hgood : n < 2 * bSeq n ∧ 4 * n < (2 * bSeq n - n) ^ 2) :
    (aSeq n : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧
      (bSeq n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ) := by
  obtain ⟨hpos, hgap⟩ := hgood
  have hsum : (aSeq n : ℝ) + (bSeq n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast residue_counts_le n
  have hposReal : (n : ℝ) < 2 * (bSeq n : ℝ) := by exact_mod_cast hpos
  have hcast : 4 * (n : ℝ) < (↑(2 * bSeq n - n) : ℝ) ^ 2 := by exact_mod_cast hgap
  have hgapReal : 4 * (n : ℝ) < (2 * (bSeq n : ℝ) - (n : ℝ)) ^ 2 := by
    simpa only [Nat.cast_sub hpos.le, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 < (2 * (bSeq n : ℝ) - (n : ℝ)) ^ 2 := by
    calc
      (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = 4 * (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ < (2 * (bSeq n : ℝ) - (n : ℝ)) ^ 2 := hgapReal
  have hlt := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))
    (sub_nonneg.mpr hposReal.le)).mp hsq
  constructor
  · linarith only [hsum, hlt]
  · linarith only [hlt]

end End

end A071824

theorem OMA.solution : OMA.R_oeis_a071824_R1.H1 := by
  intro n hlo hhi
  exact A071824.inequalities_of_goodCount (A071824.good_bSeq n hlo hhi)
