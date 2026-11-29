import OMAReductions.R_oeis_a052999_R1
import Mathlib

namespace A052999H1
open OMA.S_oeis_a052999

theorem prime_from_factors (p g : ℕ) (F : List ℕ) (hp : F.prod = p - 1)
    (hf : ∀ q ∈ F, Nat.Prime q)
    (h1 : npowBinRec (p - 1) (g : ZMod p) = 1)
    (h2 : F.all (fun q => decide (npowBinRec ((p - 1) / q) (g : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  have bin (n : ℕ) : npowBinRec n (g : ZMod p) = (g : ZMod p) ^ n := by
    induction n with
    | zero => simp [npowBinRec_zero]
    | succ n ih => rw [npowBinRec_succ, ih, pow_succ]
  apply lucas_primality p (g : ZMod p) ((bin _).symm.trans h1)
  intro q hq hd
  rw [← hp] at hd
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun t ht => Nat.prime_iff.mp (hf t ht)) hd
  simpa only [bin, decide_eq_true_eq] using List.all_eq_true.mp h2 q mem

theorem pr_413571622949 : Nat.Prime 413571622949 := by
  apply prime_from_factors 413571622949 2 [2, 2, 11, 49081, 191507] (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  simp [(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 49081), (by norm_num : Nat.Prime 191507)]

theorem pr_827143245899 : Nat.Prime 827143245899 := by
  apply prime_from_factors 827143245899 2 [2, 413571622949] (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  simp [(by norm_num : Nat.Prime 2), pr_413571622949]

theorem pr_80000000000000000000000000000003 : Nat.Prime 80000000000000000000000000000003 := by
  apply prime_from_factors 80000000000000000000000000000003 2 [2, 41, 659, 1613, 752459, 1474663, 827143245899] (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  simp [(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 41), (by norm_num : Nat.Prime 659), (by norm_num : Nat.Prime 1613), (by norm_num : Nat.Prime 752459), (by norm_num : Nat.Prime 1474663), pr_827143245899]

def nd (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => (n % d != 0) && nd n (d + 1) f

def isP (n : ℕ) : Bool := 2 ≤ n && nd n 2 (n - 2)

theorem nd_iff (n : ℕ) : ∀ d f, nd n d f = true ↔ ∀ m, d ≤ m → m < d + f → ¬ m ∣ n := by
  intro d f
  induction f generalizing d with
  | zero => simp [nd]; intro m h1 h2; omega
  | succ f ih =>
    simp only [nd, Bool.and_eq_true, bne_iff_ne, ne_eq, ih, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩ m hm1 hm2
      rcases Nat.eq_or_lt_of_le hm1 with h | h
      · exact h ▸ h1
      · exact h2 m h (by omega)
    · intro h
      exact ⟨h d le_rfl (by omega), fun m hm1 hm2 => h m (by omega) (by omega)⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_lt', isP, Bool.and_eq_true, nd_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun m a b => h2 m a (by omega)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun m a b => h2 m a (by omega)⟩

def isQ (n : ℕ) : Bool := 2 ≤ n && n < 576 && nd n 2 (min 22 (n - 2))

theorem isQ_prime (n : ℕ) (h : isQ n = true) : Nat.Prime n := by
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, nd_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h1, fun m hm hs => h3 m hm ?_⟩
  have := Nat.le_sqrt.mp hs
  have : m < 24 := by nlinarith
  have : m < n := by nlinarith
  omega

def comp (a : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => !isP (a + f) && comp a f

theorem comp_spec (a : ℕ) : ∀ f, comp a f = true → Nat.count (fun k => Nat.Prime (a + k)) f = 0 := by
  intro f
  induction f with
  | zero => intro _; simp
  | succ f ih =>
    intro h
    simp only [comp, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [Nat.count_succ, ih h.2, if_neg (fun hp => by simp [(isP_iff _).mpr hp] at h)]

def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n, n ≤ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n h; obtain rfl : n = 0 := by omega
            simp [dg]
  | succ f ih =>
    intro n h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dg]
    · rw [dg, if_neg (by omega), Nat.digits_def' (by norm_num) hn, ih _ (by omega)]

theorem sm (p q : ℕ)
    (h : ((dg p p).filter (fun d => d ≠ 0)).isPerm ((dg q q).filter (fun d => d ≠ 0)) = true) :
    sameNonzeroDigits p q := by
  unfold sameNonzeroDigits nonzeroDigits
  rw [← dg_eq p p le_rfl, ← dg_eq q q le_rfl]
  exact List.isPerm_iff.mp h


def tbl : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p :: l => (a < p) && comp (a + 1) (p - a - 1) && isQ p && chain p l

theorem chain_spec : ∀ (l : List ℕ) (a k : ℕ), chain a l = true → Nat.count Nat.Prime a = k →
    Nat.Prime a →
    ∀ i < l.length, Nat.count Nat.Prime (l.getD i 0) = k + 1 + i ∧ Nat.Prime (l.getD i 0) := by
  intro l
  induction l with
  | nil => intro a k _ _ _ i hi; simp at hi
  | cons p l ih =>
    intro a k hc ha hpa i hi
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hap, hs⟩, hp⟩, hl⟩ := hc
    have hp' := isQ_prime p hp
    have hk : Nat.count Nat.Prime p = k + 1 := by
      rw [show p = (a + 1) + (p - a - 1) by omega, Nat.count_add, comp_spec _ _ hs,
        Nat.count_succ, ha, if_pos hpa]
    cases i with
    | zero => exact ⟨by simpa using hk, by simpa using hp'⟩
    | succ j =>
      have := ih p (k + 1) hl hk hp' j (by simp at hi; omega)
      simp only [List.getD_cons_succ]
      exact ⟨by rw [this.1]; omega, this.2⟩

theorem hP (i : ℕ) (hi : i < 99) : prime (i + 2) = tbl.getD i 0 := by
  have h := chain_spec tbl 2 0 (by decide +kernel) (by decide) Nat.prime_two i hi
  have e := Nat.nth_count h.2
  rw [h.1, show 0 + 1 + i = i + 2 - 1 by omega] at e
  exact e

end A052999H1

open OMA.S_oeis_a052999 in
theorem OMA.solution : OMA.R_oeis_a052999_R1.H1 := by
  intro n h1 h2
  have e : prime n = A052999H1.tbl.getD (n - 2) 0 := by
    have := A052999H1.hP (n - 2) (by omega)
    rwa [show n - 2 + 2 = n by omega] at this
  rw [e]
  interval_cases n
  · exact ⟨101, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨31, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨71, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨109, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2003, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨200009, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨13, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨73, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨401, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4003, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4007, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨503, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨509, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨601, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨607, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨17, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨37, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨97, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨80000000000000000000000000000003, A052999H1.pr_80000000000000000000000000000003, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨809, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨79, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨11, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨13, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨17, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨19, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨131, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨271, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨113, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨173, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨193, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨419, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨1051, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨571, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨613, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨617, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨137, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨197, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨811, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨911, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨139, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨179, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨919, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨1021, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2203, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2027, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2029, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨3023, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨293, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨421, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨521, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨20507, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2063, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2069, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨127, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨727, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨821, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨823, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨239, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨37, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨113, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨331, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨137, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨313, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨373, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨743, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨439, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨5303, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨593, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨673, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨337, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨397, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨3083, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨839, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨379, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨41, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨40009, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨149, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨241, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨3041, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨30403, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨349, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4000043, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4049, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨547, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨641, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨643, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨647, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨947, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨40087, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨149, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4099, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨53, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨59, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨251, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨2053, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
  · exact ⟨4051, by norm_num, by decide +kernel, A052999H1.sm _ _ (by decide +kernel)⟩
