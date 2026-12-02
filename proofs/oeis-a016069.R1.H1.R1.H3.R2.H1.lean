import OMAReductions.R_oeis_a016069_R1_H1_R1_H3_R2
import Mathlib

/-!
# Even roots of squares with two decimal digits, through 10^15

This certificate classifies even roots with nonzero units digit through 10^15.
Only squares ending in 4 or 6 can occur, leaving seventeen unordered digit pairs.
For each length 1 through 30, a decimal prefix gives an interval for the root.
The residue of the root restricts the low ten digits. All elements in the
intersection are either listed roots or fail the digit condition.

Existing numerical results extend beyond this bound. See OEIS A018884 and
Geißer, Körner, Kurz and Zahn, arXiv:2112.00444. The parent reduction by
@RoaringRagnar separates the even roots from other cases. PR 183097 by
@mushfique-dgist includes a bounded proof below 10^6 and a six-digit sieve.
Prepared with AI assistance using Codex for @thesky1231.
-/


namespace EvenSquareDigits

def AllDigits (a b x : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 x, d = a ∨ d = b

/-- The unordered digit pairs which can contain the final digit of the square. -/
def pairs : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun a =>
    ((List.range 10).filter fun b =>
      decide (a < b ∧ (a = 4 ∨ b = 4 ∨ a = 6 ∨ b = 6))).map fun b => (a,b)

theorem pairs_explicit : pairs =
    [(0,4),(0,6),(1,4),(1,6),(2,4),(2,6),(3,4),(3,6),(4,5),
     (4,6),(4,7),(4,8),(4,9),(5,6),(6,7),(6,8),(6,9)] := by decide

theorem mem_pairs_iff (a b : ℕ) : (a,b) ∈ pairs ↔
    a < b ∧ b < 10 ∧ (a = 4 ∨ b = 4 ∨ a = 6 ∨ b = 6) := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨hb,hab,h46⟩,rfl,rfl⟩
    exact ⟨hab,hb,h46⟩
  · rintro ⟨hab,hb,h46⟩
    exact ⟨a,lt_trans hab hb,b,⟨hb,hab,h46⟩,rfl,rfl⟩

theorem last_digit {a b x : ℕ} (hd : AllDigits a b x) (hx : x ≠ 0) :
    x % 10 = a ∨ x % 10 = b := by
  apply hd
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
  exact List.mem_cons_self

theorem digits_div_ten {a b x : ℕ} (hd : AllDigits a b x) : AllDigits a b (x / 10) := by
  by_cases e : x = 0
  · simp [AllDigits, e]
  intro d h
  apply hd
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) e]
  exact List.mem_cons_of_mem _ h

theorem digits_div_pow {a b x : ℕ} (hd : AllDigits a b x) (i : ℕ) :
    AllDigits a b (x / 10^i) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    simpa only [pow_succ, Nat.div_div_eq_div_mul] using digits_div_ten ih

theorem digit_at {a b x : ℕ} (hd : AllDigits a b x) {i : ℕ} (hx : 10^i ≤ x) :
    x / 10^i % 10 = a ∨ x / 10^i % 10 = b :=
  last_digit (digits_div_pow hd i) (Nat.ne_of_gt (Nat.div_pos hx (by positivity)))

theorem square_last_four_or_six {k : ℕ} (he : k % 2 = 0) (hn : k % 10 ≠ 0) :
    k^2 % 10 = 4 ∨ k^2 % 10 = 6 := by
  have he' : k % 10 % 2 = 0 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)]
  have h : k%10 = 2 ∨ k%10 = 4 ∨ k%10 = 6 ∨ k%10 = 8 := by omega
  have modSq : k^2 % 10 = (k%10)^2 % 10 := ((Nat.mod_modEq k 10).pow 2).symm
  rcases h with h|h|h|h <;> simp [modSq,h]

theorem exists_pair_of_P {k : ℕ} (hk : OMA.S_oeis_a016069.P k)
    (he : k % 2 = 0) (hn : k % 10 ≠ 0) :
    ∃ a b, (a,b) ∈ pairs ∧ AllDigits a b (k^2) := by
  obtain ⟨u,v,huv,eq⟩ := Finset.card_eq_two.mp hk
  have digit_mem (z : ℕ) : z ∈ Nat.digits 10 (k^2) ↔ z = u ∨ z = v := by
    rw [← List.mem_toFinset, eq]
    simp
  have hu : u < 10 := Nat.digits_lt_base (by decide) ((digit_mem u).mpr (Or.inl rfl))
  have hv : v < 10 := Nat.digits_lt_base (by decide) ((digit_mem v).mpr (Or.inr rfl))
  have hd : AllDigits u v (k^2) := fun z hz => (digit_mem z).mp hz
  have hk0 : k ≠ 0 := by rintro rfl; exact hn rfl
  have hl := last_digit hd (pow_ne_zero _ hk0)
  have h46 := square_last_four_or_six he hn
  rcases lt_or_gt_of_ne huv with h|h
  · exact ⟨u,v,(mem_pairs_iff _ _).mpr (by omega),hd⟩
  · exact ⟨v,u,(mem_pairs_iff _ _).mpr (by omega),fun z hz => (hd z hz).symm⟩

/-- Each of the low `m` digit positions, including zero-padding in this test. -/
def goodLow (a b m k : ℕ) : Prop :=
  ∀ i < m, k^2 / 10^i % 10 = a ∨ k^2 / 10^i % 10 = b

theorem goodLow_of_digits {a b m k : ℕ} (hd : AllDigits a b (k^2))
    (hm : 10^(m-1) ≤ k^2) : goodLow a b m k := by
  intro i hi
  exact digit_at hd (le_trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ m-1)) hm)

/-- Enumerate every suffix of length `h` extending the upper decimal word `p`. -/
def branches (a b : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, p => check p
  | h+1, p => branches a b check h (10*p+a) && branches a b check h (10*p+b)

theorem branches_prefix_sound {a b x : ℕ} (hd : AllDigits a b x)
    (check : ℕ → Bool) (shift h : ℕ) (hpos : 0 < x / 10^(shift+h))
    (valid : branches a b check h (x/10^(shift+h)) = true) :
    check (x/10^shift) = true := by
  induction h with
  | zero => simpa [branches] using valid
  | succ h ih =>
    let y := x / 10^(shift+h)
    have q : x / 10^(shift+(h+1)) = y/10 := by
      simp only [y,Nat.add_succ,pow_succ,Nat.div_div_eq_div_mul]
    rw [q] at hpos valid
    have yp : 0 < y := by omega
    have dg := last_digit (digits_div_pow hd (shift+h)) (by exact Nat.ne_of_gt yp)
    change y % 10 = a ∨ y % 10 = b at dg
    have recover : 10*(y/10)+y%10=y := by omega
    simp only [branches,Bool.and_eq_true] at valid
    apply ih yp
    rcases dg with e|e
    · rw [e] at recover
      simpa only [recover] using valid.1
    · rw [e] at recover
      simpa only [recover] using valid.2

/-- Starting at the empty prefix enumerates the actual top `h+1` digits. -/
theorem branches_word_sound {a b x : ℕ} (hd : AllDigits a b x)
    (check : ℕ → Bool) (shift h : ℕ) (lo : 10^(shift+h) ≤ x)
    (hi : x < 10^(shift+(h+1))) (valid : branches a b check (h+1) 0 = true) :
    check (x / 10^shift) = true := by
  let y := x / 10^(shift+h)
  have ypos : 0 < y := Nat.div_pos lo (by positivity)
  have ylt : y < 10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^(shift+h))).mpr
    rw [show shift + (h+1) = shift+h+1 by omega, pow_succ] at hi
    exact (Nat.mul_comm _ 10) ▸ hi
  have digit := digit_at hd lo
  change y % 10 = a ∨ y % 10 = b at digit
  rw [Nat.mod_eq_of_lt ylt] at digit
  simp only [branches,Nat.mul_zero,Nat.zero_add,Bool.and_eq_true] at valid
  apply branches_prefix_sound hd check shift h ypos
  change branches a b check h y = true
  rcases digit with e|e
  · simpa only [e] using valid.1
  · simpa only [e] using valid.2

/-- Check the actual decimal digits that remain after removing a suffix. -/
def tailDigits (a b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, x => x == 0 || ((x%10 == a || x%10 == b) && tailDigits a b fuel (x/10))

theorem tailDigits_true {a b x : ℕ} (hd : AllDigits a b x) (fuel : ℕ) :
    tailDigits a b fuel x = true := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : x = 0
    · simp [tailDigits,hz]
    · simp only [tailDigits,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true]
      exact Or.inr ⟨last_digit hd hz,ih (digits_div_ten hd)⟩

theorem tailDigits_div_true {a b x : ℕ} (hd : AllDigits a b x) (m fuel : ℕ) :
    tailDigits a b fuel (x / 10^m) = true :=
  tailDigits_true (digits_div_pow hd m) fuel

end EvenSquareDigits

namespace TwoDigitEven

/-- Index zero represents four square digits. Four congruent even root classes
share their square modulo (10^4), and the same holds at later levels. -/
def modulus (d : ℕ) : ℕ := 2500 * 10^d

theorem four_mul_modulus (d : ℕ) : 4 * modulus d = 10^(d+4) := by
  simp [modulus, pow_add]
  ring

private theorem mod_succ (d : ℕ) : modulus (d+1) = modulus d * 10 := by
  simp [modulus, pow_succ, Nat.mul_assoc]

theorem modulus_pos (d : ℕ) : 0 < modulus d := by unfold modulus; positivity

theorem four_dvd_modulus (d : ℕ) : 4 ∣ modulus d :=
  dvd_mul_of_dvd_left (by decide : 4 ∣ 2500) _

theorem two_dvd_modulus (d : ℕ) : 2 ∣ modulus d :=
  (by decide : 2 ∣ 4).trans (four_dvd_modulus d)

theorem five_dvd_modulus (d : ℕ) : 5 ∣ modulus d :=
  dvd_mul_of_dvd_left (by decide : 5 ∣ 2500) _

def goodLow (a b m k : ℕ) : Prop :=
  ∀ i < m, k^2 / 10^i % 10 = a ∨ k^2 / 10^i % 10 = b

def allowedDigit (a b i k : ℕ) : Bool :=
  let digit := k^2 / 10^i % 10
  digit == a || digit == b

private theorem allowedDigit_iff (a b i k : ℕ) : allowedDigit a b i k = true ↔
    k^2 / 10^i % 10 = a ∨ k^2 / 10^i % 10 = b := by
  simp [allowedDigit]

theorem goodLow_succ (a b m k : ℕ) : goodLow a b (m+1) k ↔
    goodLow a b m k ∧ allowedDigit a b m k = true := by
  rw [allowedDigit_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h m (by omega)⟩
  · rintro ⟨h, last⟩ i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with h'|rfl
    · exact h i h'
    · exact last

theorem sq_modEq_shift (d r t : ℕ) (hr : r % 2 = 0) :
    (modulus d * t + r)^2 ≡ r^2 [MOD 10^(d+4)] := by
  obtain ⟨s, hs⟩ := four_dvd_modulus d
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hr
  rw [← four_mul_modulus d]
  have e : (modulus d * t + r)^2 =
      (4 * modulus d) * (s * t^2 + u*t) + r^2 := by
    rw [hs, hu]
    ring
  rw [e]
  exact Nat.ModEq.modulus_mul_add

theorem goodLow_of_sq_modEq {a b m k l : ℕ}
    (h : k^2 ≡ l^2 [MOD 10^m]) : goodLow a b m k ↔ goodLow a b m l := by
  have eq (i : ℕ) (hi : i < m) : k^2 / 10^i % 10 = l^2 / 10^i % 10 := by
    have div : 10^(i+1) ∣ (10:ℕ)^m := pow_dvd_pow 10 hi
    have e : k^2 % 10^(i+1) = l^2 % 10^(i+1) := h.of_dvd div
    rw [pow_succ (10:ℕ) i] at e
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, e]
  constructor
  · intro g i hi
    rw [← eq i hi]
    exact g i hi
  · intro g i hi
    rw [eq i hi]
    exact g i hi

theorem goodLow_mod {a b d k : ℕ} (hk : k % 2 = 0) :
    goodLow a b (d+4) (k % modulus d) ↔ goodLow a b (d+4) k := by
  have hr : (k % modulus d) % 2 = 0 :=
    Eq.trans ((Nat.mod_modEq k (modulus d)).of_dvd (two_dvd_modulus d)) hk
  have eq : modulus d * (k / modulus d) + k % modulus d = k := by
    simpa [Nat.add_comm] using Nat.mod_add_div k (modulus d)
  have h := sq_modEq_shift d (k % modulus d) (k / modulus d) hr
  rw [eq] at h
  exact (goodLow_of_sq_modEq h).symm

private def seed (a b : ℕ) : List ℕ :=
  (List.range 2500).filter fun r =>
    (r % 2 == 0 && r % 5 != 0) &&
    (List.range 4).all (fun i => allowedDigit a b i r)

/-- One increasing block for each next decimal digit of the compressed residue. -/
def liftBlock (a b d t : ℕ) (rs : List ℕ) : List ℕ :=
  (rs.map fun r => modulus d * t + r).filter (allowedDigit a b (d+4))

/-- Compressed even root residues after filtering their lowest `d+4` square digits. -/
def residues (a b : ℕ) : ℕ → List ℕ
  | 0 => seed a b
  | d+1 =>
    let rs := residues a b d
    (List.range 10).flatMap fun t => liftBlock a b d t rs

theorem mem_liftBlock {a b d t k : ℕ} {rs : List ℕ} :
    k ∈ liftBlock a b d t rs ↔
      (∃ r ∈ rs, modulus d*t+r=k) ∧ allowedDigit a b (d+4) k = true := by
  simp [liftBlock, List.mem_filter, List.mem_map]

theorem mem_residues_iff (a b d k : ℕ) :
    k ∈ residues a b d ↔
      k < modulus d ∧ k % 2 = 0 ∧ k % 5 ≠ 0 ∧ goodLow a b (d+4) k := by
  induction d generalizing k with
  | zero =>
    simp [residues, seed, modulus, List.mem_filter, List.all_eq_true, allowedDigit_iff,
      goodLow, and_assoc]
  | succ d ih =>
    have dd : d+1+4 = (d+4)+1 := by omega
    rw [residues, List.mem_flatMap, dd, goodLow_succ, mod_succ]
    constructor
    · rintro ⟨t, ht, hk⟩
      obtain ⟨⟨r, hr, eq⟩, allowed⟩ := mem_liftBlock.mp hk
      obtain ⟨rl,r2,r5,rg⟩ := (ih r).mp hr
      have tl := List.mem_range.mp ht
      have bound := Nat.mul_le_mul_left (modulus d) (show t+1 ≤ 10 by omega)
      rw [Nat.mul_succ] at bound
      have cong : k ≡ r [MOD modulus d] := eq ▸ Nat.ModEq.modulus_mul_add
      have sqcong := sq_modEq_shift d r t r2
      rw [eq] at sqcong
      exact ⟨by omega, Eq.trans (cong.of_dvd (two_dvd_modulus d)) r2,
        fun z => r5 (Eq.trans (cong.of_dvd (five_dvd_modulus d)).symm z),
        (goodLow_of_sq_modEq sqcong).mpr rg, allowed⟩
    · rintro ⟨bound, k2, k5, lower, allowed⟩
      have congru := Nat.mod_modEq k (modulus d)
      refine ⟨k / modulus d, List.mem_range.mpr ?_, mem_liftBlock.mpr ⟨?_, allowed⟩⟩
      · exact (Nat.div_lt_iff_lt_mul (modulus_pos _)).mpr (by simpa [Nat.mul_comm] using bound)
      · refine ⟨k % modulus d, (ih _).mpr ⟨Nat.mod_lt _ (modulus_pos _),
          Eq.trans (congru.of_dvd (two_dvd_modulus d)) k2,
          fun z => k5 (Eq.trans (congru.of_dvd (five_dvd_modulus d)).symm z),
          (goodLow_mod k2).mpr lower⟩, ?_⟩
        simpa [Nat.add_comm] using Nat.mod_add_div k (modulus d)

theorem mem_residues_mod {a b d k : ℕ} (hk : k % 2 = 0) (h5 : k % 5 ≠ 0)
    (ok : goodLow a b (d+4) k) : k % modulus d ∈ residues a b d := by
  have h := Nat.mod_modEq k (modulus d)
  exact (mem_residues_iff a b d _).mpr ⟨Nat.mod_lt _ (modulus_pos _),
    Eq.trans (h.of_dvd (two_dvd_modulus d)) hk,
    fun z => h5 (Eq.trans (h.of_dvd (five_dvd_modulus d)).symm z),
    (goodLow_mod hk).mpr ok⟩

theorem residues_sorted (a b d : ℕ) : (residues a b d).Pairwise (· < ·) := by
  induction d with
  | zero =>
    exact List.Pairwise.filter _ List.pairwise_lt_range
  | succ d ih =>
    rw [residues, List.pairwise_flatMap]
    constructor
    · intro t _
      apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact ih.imp (fun h => Nat.add_lt_add_left h _)
    · apply List.pairwise_lt_range.imp
      intro t u htu k hk l hl
      obtain ⟨⟨r, hr, er⟩, _⟩ := mem_liftBlock.mp hk
      obtain ⟨⟨s, _, es⟩, _⟩ := mem_liftBlock.mp hl
      have hsmall := ((mem_residues_iff a b d r).mp hr).1
      have hmul := Nat.mul_le_mul_left (modulus d) htu
      rw [Nat.mul_succ] at hmul
      omega

def residueArray (a b d : ℕ) : Array ℕ := (residues a b d).toArray

@[simp] theorem mem_residueArray {a b d k : ℕ} :
    k ∈ residueArray a b d ↔ k ∈ residues a b d := by
  simp [residueArray]

theorem pairwise_residueArray (a b d : ℕ) :
    (residueArray a b d).toList.Pairwise (· < ·) := by
  simpa [residueArray] using residues_sorted a b d


end TwoDigitEven

namespace EvenSquareSearch

/-- Test a sorted subarray at every index whose value is in the closed interval. -/
def scan (xs : Array ℕ) (low high : ℕ) (check : ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (b ≤ a)
  | fuel + 1, a, b =>
    if b ≤ a then true else
    let mid := (a+b)/2
    let v := xs[mid]!
    if high < v then scan xs low high check fuel a mid
    else if v < low then scan xs low high check fuel (mid+1) b
    else check v && scan xs low high check fuel a mid &&
      scan xs low high check fuel (mid+1) b

def SortedValues (xs : Array ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < xs.size → xs[i]! ≤ xs[j]!

theorem scan_sound (xs : Array ℕ) (sorted : SortedValues xs)
    (low high : ℕ) (check : ℕ → Bool) (fuel a b i : ℕ)
    (hab : a ≤ i) (hib : i < b) (hb : b ≤ xs.size)
    (hl : low ≤ xs[i]!) (hh : xs[i]! ≤ high)
    (valid : scan xs low high check fuel a b = true) : check xs[i]! = true := by
  induction fuel generalizing a b with
  | zero =>
    simp only [scan, decide_eq_true_eq] at valid
    omega
  | succ fuel ih =>
    simp only [scan, if_neg (by omega : ¬ b ≤ a)] at valid
    let mid := (a+b)/2
    have hm : a ≤ mid ∧ mid < b := by dsimp [mid]; omega
    change (if high < xs[mid]! then _ else _) = true at valid
    split at valid
    · rename_i hit
      have hi : i < mid := by
        by_contra! h
        have hle := sorted mid i h (by omega)
        omega
      exact ih a mid hab hi (by omega) valid
    · split at valid
      · rename_i hit
        change xs[mid]! < low at hit
        have hi : mid < i := by
          by_contra! h
          have hle := sorted i mid h (by omega)
          omega
        exact ih (mid+1) b (by omega) hib hb valid
      · simp only [Bool.and_eq_true] at valid
        rcases lt_trichotomy i mid with h | h | h
        · exact ih a mid hab h (by omega) valid.1.2
        · simpa only [h] using valid.1.1
        · exact ih (mid+1) b (by omega) hib hb valid.2

/-- Examine each of count consecutive arguments without allocating a list. -/
def span (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n+1 => check a && span check (a+1) n

theorem span_sound (check : ℕ → Bool) (a n i : ℕ)
    (hl : a ≤ i) (hh : i < a+n) (h : span check a n = true) : check i = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    rcases (show a = i ∨ a < i by omega) with e | e
    · simpa only [e] using h.1
    · exact ih (a+1) (by omega) (by omega) h.2

/-- Newton iteration with explicit fuel. The certificate verifies its output bounds separately. -/
def estimate (value : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x =>
    let y := (x + value/x)/2
    if y < x then estimate value t y else x

def rootEstimate (value : ℕ) : ℕ :=
  estimate value 10 (1 <<< (value.log2/2+1))

def interval (check : ℕ → Bool) (xs : Array ℕ) (modulus scale word : ℕ) : Bool :=
  let low := rootEstimate (word*scale-1)+1
  let high := rootEstimate ((word+1)*scale-1)
  decide ((low-1)^2 < word*scale ∧ (word+1)*scale ≤ (high+1)^2) &&
  (if high < low then true else
  span (fun b =>
    let off := b*modulus
    scan xs (low-off) (high-off) (fun r => check (off+r))
      22 0 xs.size) (low/modulus) (high/modulus+1-low/modulus))

theorem interval_sound (check : ℕ → Bool) (xs : Array ℕ) (sorted : SortedValues xs)
    (modulus scale word k i : ℕ) (_hp : 0 < word*scale)
    (hlo : word*scale ≤ k^2) (hhi : k^2 < (word+1)*scale)
    (hi : i < xs.size) (hr : xs[i]! = k%modulus)
    (valid : interval check xs modulus scale word = true) :
    check k = true := by
  let low := rootEstimate (word*scale-1)+1
  let high := rootEstimate ((word+1)*scale-1)
  change (decide ((low-1)^2 < word*scale ∧ (word+1)*scale ≤ (high+1)^2) && _) = true at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨bounds, valid⟩ := valid
  obtain ⟨left,right⟩ := bounds
  have kl : low ≤ k := by
    by_contra! h
    have hf := Nat.pow_le_pow_left (show k ≤ low-1 by omega) 2
    omega
  have kh : k ≤ high := by
    by_contra! h
    have hf := Nat.pow_le_pow_left (show high+1 ≤ k by omega) 2
    omega
  change (if high < low then _ else _) = true at valid
  rw [if_neg (by omega : ¬ high < low)] at valid
  have bl : low/modulus ≤ k/modulus := Nat.div_le_div_right kl
  have bh : k/modulus ≤ high/modulus := Nat.div_le_div_right kh
  have hindex : k/modulus < low/modulus + (high/modulus+1-low/modulus) := by omega
  have ok := span_sound _ (low/modulus) (high/modulus+1-low/modulus) (k/modulus) bl hindex valid
  let off := k/modulus*modulus
  have recover : off+k%modulus=k := by simpa [off,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k modulus
  have lo : low-off ≤ xs[i]! := by rw [hr]; omega
  have hi' : xs[i]! ≤ high-off := by rw [hr]; omega
  have ck := scan_sound xs sorted _ _ _ _ _ _ i (by omega) hi (by omega) lo hi' ok
  change check (off+xs[i]!) = true at ck
  rwa [hr,recover] at ck
/-- All eleven known even roots are explicit. Roots below four are permitted for
the intermediate alphabet test, which allows a square with only one digit. -/
def listed (k : ℕ) : Bool :=
  [4,6,8,12,22,26,38,88,212,264,3114].contains k

def digitsOK (a b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, v => v == 0 || ((v%10 == a || v%10 == b) && digitsOK a b t (v/10))

def acceptsRoot (a b amount k : ℕ) : Bool :=
  k % 2 != 0 || k % 5 == 0 || k ≤ 3 || listed k || !digitsOK a b 54 (k^2/amount)

def eachWord (a b : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => check w
  | h+1, w => eachWord a b check h (10*w+a) && eachWord a b check h (10*w+b)

def layer (a b length width suffix : ℕ) (xs : Array ℕ) (period : ℕ) : Bool :=
  let test := interval (acceptsRoot a b (10^suffix)) xs period (10^(length-width))
  eachWord a b (fun w => w == 0 || (w < 10^(width-1)) || test w) width 0

end EvenSquareSearch

namespace EvenSquareBridge

open EvenSquareDigits EvenSquareSearch

private theorem eachWord_eq (a b : ℕ) (ck : ℕ → Bool) (h p : ℕ) :
    eachWord a b ck h p = branches a b ck h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [eachWord,branches,ih]

private theorem digitsOK_eq (a b f x : ℕ) : digitsOK a b f x = tailDigits a b f x := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih => simp only [digitsOK,tailDigits,ih]

theorem layer_listed {a b k L width suffix period : ℕ} {xs : Array ℕ}
    (hd : AllDigits a b (k^2)) (he : k%2 = 0) (h5 : k%5 ≠ 0) (hk : 3 < k)
    (hw : 0 < width) (hwL : width ≤ L)
    (lower : 10^(L-1) ≤ k^2) (upper : k^2 < 10^L)
    (sorted : SortedValues xs)
    (has : ∃ i, i < xs.size ∧ xs[i]! = k%period)
    (valid : layer a b L width suffix xs period = true) : listed k = true := by
  let shift := L-width
  let word := k^2 / 10^shift
  let test := interval (acceptsRoot a b (10^suffix)) xs period (10^shift)
  let ck := fun w : ℕ => w == 0 || (w < 10^(width-1)) || test w
  have hL : shift + (width-1) = L-1 := by dsimp [shift]; omega
  have hL' : shift + (width-1+1) = L := by dsimp [shift]; omega
  have valid' : branches a b ck (width-1+1) 0 = true := by
    rw [show width-1+1 = width by omega, ← eachWord_eq]
    exact valid
  have result := branches_word_sound hd ck shift (width-1) (hL ▸ lower) (hL' ▸ upper) valid'
  have base : 0 < (10:ℕ)^shift := by positivity
  have leading : 10^(width-1) ≤ word := by
    apply (Nat.le_div_iff_mul_le base).mpr
    rw [← pow_add, Nat.add_comm, hL]
    exact lower
  have wp : 0 < word := lt_of_lt_of_le (by positivity) leading
  change (word == 0 || (word < 10^(width-1)) || test word) = true at result
  have checked : test word = true := by
    simpa only [show (word == 0) = false from by simp [Nat.ne_of_gt wp],
      decide_eq_false (not_lt_of_ge leading),Bool.false_or] using result
  obtain ⟨i,hi,hr⟩ := has
  have wb : word * 10^shift ≤ k^2 := Nat.div_mul_le_self _ _
  have wu : k^2 < (word+1)*10^shift := by
    apply (Nat.div_lt_iff_lt_mul base).mp
    exact Nat.lt_succ_self _
  have accepted := interval_sound _ xs sorted period (10^shift) word k i
    (Nat.mul_pos wp base) wb wu hi hr checked
  have dt := tailDigits_div_true hd suffix 54
  simpa only [acceptsRoot,he,show ((0:ℕ) != 0) = false from rfl,beq_eq_false_iff_ne.mpr h5,
    decide_eq_false (by omega : ¬ k ≤ 3),Bool.false_or,digitsOK_eq,dt,
    Bool.not_true,Bool.or_false] using accepted

theorem residueArray_sorted (a b d : ℕ) : SortedValues (TwoDigitEven.residueArray a b d) := by
  let xs := TwoDigitEven.residueArray a b d
  have hs : xs.toList.Pairwise (· < ·) := TwoDigitEven.pairwise_residueArray a b d
  intro i j hij hj
  have ij := lt_or_eq_of_le hij
  rcases ij with h | rfl
  · have hil : i < xs.toList.length := by simpa [xs] using (lt_trans h hj)
    have hjl : j < xs.toList.length := by simpa [xs] using hj
    have hh := List.pairwise_iff_getElem.mp hs i j hil hjl h
    have hi' : i < xs.size := lt_trans h hj
    change xs[i]! ≤ xs[j]!
    simpa [getElem!_pos, hi', show j < xs.size from hj] using le_of_lt hh
  · exact le_rfl

def certifiedLayer (a b L widthHint suffixHint : ℕ) : Bool :=
  let width := min L (max 1 widthHint)
  let suffix := min L suffixHint
  if 4 ≤ suffix then
    layer a b L width suffix (TwoDigitEven.residueArray a b (suffix-4))
      (TwoDigitEven.modulus (suffix-4))
  else layer a b L width 0 #[0] 1

theorem certifiedLayer_listed {a b k L w s : ℕ} (hd : AllDigits a b (k^2))
    (he : k%2 = 0) (h5 : k%5 ≠ 0) (hk : 3 < k) (hL : 0 < L)
    (lower : 10^(L-1) ≤ k^2) (upper : k^2 < 10^L)
    (valid : certifiedLayer a b L w s = true) : listed k = true := by
  let width := min L (max 1 w)
  let suffix := min L s
  have hw : 0 < width := lt_min hL (lt_of_lt_of_le (by decide) (le_max_left 1 w))
  have hwL : width ≤ L := min_le_left _ _
  by_cases hs : 4 ≤ suffix
  · let d := suffix - 4
    have ed : d+4 = suffix := by dsimp [d]; omega
    have lo : 10^(suffix-1) ≤ k^2 :=
      le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [suffix]; omega)) lower
    have low : TwoDigitEven.goodLow a b (d+4) k := by
      rw [ed]
      exact goodLow_of_digits hd lo
    have member : k % TwoDigitEven.modulus d ∈ TwoDigitEven.residueArray a b d :=
      TwoDigitEven.mem_residueArray.mpr (TwoDigitEven.mem_residues_mod he h5 low)
    obtain ⟨i,hi,hm⟩ := Array.getElem_of_mem member
    apply layer_listed hd he h5 hk hw hwL lower upper (residueArray_sorted a b d)
      (period := TwoDigitEven.modulus d) (suffix := suffix)
      ⟨i,hi,by simpa [hi] using hm⟩
    simpa only [certifiedLayer,if_pos hs,width,suffix,d] using valid
  · have sorted : SortedValues (#[0] : Array ℕ) := by
      intro i j hij hj
      simp at hj
      have : i = 0 ∧ j = 0 := by omega
      rcases this with ⟨rfl,rfl⟩
      exact le_rfl
    apply layer_listed hd he h5 hk hw hwL lower upper sorted (period := 1) (suffix := 0)
      ⟨0,by decide,by change 0 = k % 1; exact (Nat.mod_one k).symm⟩
    simpa only [certifiedLayer,if_neg hs,width,suffix] using valid

abbrev RootList (k : ℕ) : Prop := k ∈ ([4,6,8,12,22,26,38,88,212,264,3114] : List ℕ)

theorem bounded_powTen (E : ℕ) (hE : 0 < E) (width suffix : ℕ → ℕ → ℕ → ℕ)
    (tables : ∀ a b, (a,b) ∈ pairs → ∀ L, 0 < L → L ≤ 2*E →
      certifiedLayer a b L (width a b L) (suffix a b L) = true)
    (k : ℕ) (bound : k ≤ 10^E) (h10 : k%10 ≠ 0) (he : k%2 = 0)
    (hp : OMA.S_oeis_a016069.P k) : RootList k := by
  have small : 3 < k := by
    by_contra! h
    interval_cases k <;> revert hp <;> unfold OMA.S_oeis_a016069.P <;> decide
  have h5 : k%5 ≠ 0 := by omega
  have klt : k < 10^E := by
    rcases lt_or_eq_of_le bound with h|e
    · exact h
    · exact False.elim (h10 (e ▸ Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 (Nat.ne_of_gt hE))))
  obtain ⟨a,b,hm,hd⟩ := exists_pair_of_P hp he h10
  let L := Nat.log 10 (k^2) + 1
  have kpos : k^2 ≠ 0 := pow_ne_zero _ (by omega)
  have lower : 10^(L-1) ≤ k^2 := by simpa [L] using Nat.pow_log_le_self 10 kpos
  have upper : k^2 < 10^L := Nat.lt_pow_succ_log_self (by decide) _
  have range : L ≤ 2*E := by
    have kl := Nat.pow_lt_pow_left klt (by decide : 2 ≠ 0)
    rw [← pow_mul, Nat.mul_comm E 2] at kl
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) kpos).mpr kl
    dsimp [L]
    omega
  have h := certifiedLayer_listed hd he h5 small (Nat.zero_lt_succ _) lower upper
    (tables a b hm L (Nat.zero_lt_succ _) range)
  simpa [listed,RootList] using h

theorem bounded_of_le_powTen (B E : ℕ) (hBE : B ≤ 10^E) (hE : 0 < E)
    (width suffix : ℕ → ℕ → ℕ → ℕ) (tables : ∀ a b, (a,b) ∈ pairs →
      ∀ L, 0 < L → L ≤ 2*E → certifiedLayer a b L (width a b L) (suffix a b L) = true)
    (k : ℕ) (bound : k ≤ B) (h10 : k%10 ≠ 0) (he : k%2 = 0)
    (hp : OMA.S_oeis_a016069.P k) : RootList k :=
  bounded_powTen E hE width suffix tables k (bound.trans hBE) h10 he hp

/-- Batch form of the finite premises; it can be replaced by separate per-layer proofs. -/
def allLayers (E : ℕ) (width suffix : ℕ → ℕ → ℕ → ℕ) : Bool :=
  pairs.all fun p => (List.range (2*E)).all fun t =>
    let L := t+1
    certifiedLayer p.1 p.2 L (width p.1 p.2 L) (suffix p.1 p.2 L)

theorem bounded_of_allLayers (E : ℕ) (hE : 0 < E) (width suffix : ℕ → ℕ → ℕ → ℕ)
    (tables : allLayers E width suffix = true) (k : ℕ) (bound : k ≤ 10^E)
    (h10 : k%10 ≠ 0) (he : k%2 = 0) (hp : OMA.S_oeis_a016069.P k) : RootList k := by
  apply bounded_powTen E hE width suffix _ k bound h10 he hp
  intro a b pair L hL hLE
  have pairChecks := List.all_eq_true.mp tables (a,b) pair
  have single := List.all_eq_true.mp pairChecks (L-1) (List.mem_range.mpr (by omega))
  simpa only [show L-1+1 = L by omega] using single

end EvenSquareBridge

namespace EvenSquareFacts

def piece (a b L width suffix : Nat) (xs : Array Nat) (period depth w : Nat) : Bool :=
  let t := EvenSquareSearch.interval (EvenSquareSearch.acceptsRoot a b (10^suffix)) xs period (10^(L-width))
  EvenSquareSearch.eachWord a b (fun k => k == 0 || (k < 10^(width-1)) || t k) depth w

theorem joinPiece {a b L width suffix period depth w : Nat} {xs : Array Nat}
    (u : piece a b L width suffix xs period depth (10*w+a) = true)
    (v : piece a b L width suffix xs period depth (10*w+b) = true) :
    piece a b L width suffix xs period (depth+1) w = true := by
  change (_ && _) = true
  simp only [Bool.and_eq_true]
  exact ⟨u,v⟩

end EvenSquareFacts



namespace EvenSquareFront
def width (_ _ L : Nat) : Nat := if L < 10 then (L+1)/2 else max 1 ((L+1)/2-7)
def suffix (_ _ L : Nat) : Nat := if L < 10 then 0 else 10
end EvenSquareFront

namespace EvenSquareFacts
def t04 : Array Nat := #[2,100002,751002,1000002,1100002,10000002,10100002,10751002,11000002,11100002,13989998,14989998,23537502,23989998,24989998,33537502,39148998,49148998,50851002,60851002,75010002,76010002,85010002,86010002,100000002,100100002,100751002,101000002,101100002,110000002,110100002,110751002,111000002,111100002,123537502,133537502,134461498,144461498,163048502,169861002,173048502,179861002,210561498,219138998,220561498,220761002,229138998,230761002,234461498,241562498,244461498,251562498,263048502,269861002,273048502,274537502,279861002,284537502,303051498,310561498,311947502,313051498,319138998,320561498,320761002,321947502,329138998,330761002,337948502,341562498,347948502,351562498,374537502,384537502,390248998,400248998,403051498,411947502,413051498,413889998,414889998,421947502,423889998,424889998,430438502,436047502,437948502,440148998,440438502,446047502,447948502,449851002,450148998,453952498,459561498,459851002,463952498,469561498,475110002,476110002,477951498,485110002,486110002,487951498,490248998,490562498,499751002,500248998,500562498,504538502,509751002,513889998,514538502,514889998,523889998,524889998,530438502,536047502,540148998,540438502,546047502,549851002,550148998,553952498,559561498,559851002,560947502,563952498,569561498,570947502,575110002,576110002,577951498,578052498,585110002,586110002,586948502,587951498,588052498,590562498,596948502,599751002,600562498,604538502,609751002,614538502,648437502,658437502,660947502,670238998,670861002,670947502,678052498,680238998,680861002,686948502,687047502,688052498,696948502,697047502,702952498,712952498,719761002,726951498,729761002,736951498,748437502,758437502,770238998,770861002,780238998,780861002,787047502,797047502,802952498,812952498,819761002,826951498,829052498,829761002,836951498,839052498,866462498,876462498,885461498,889248998,895461498,899248998,899437502,909437502,912048502,922048502,929052498,939052498,939148998,949148998,966462498,975010002,976010002,976462498,985010002,985461498,986010002,989248998,995461498,999248998,999437502,1000000002,1000100002,1001000002,1001100002,1009437502,1010000002,1010100002,1011000002,1011100002,1012048502,1022048502,1039148998,1049148998,1052051498,1062051498,1075010002,1076010002,1085010002,1086010002,1100000002,1100100002,1101000002,1101100002,1110000002,1110100002,1111000002,1111100002,1115462498,1125462498,1134461498,1144461498,1152051498,1162051498,1169238998,1169861002,1179238998,1179438502,1179861002,1189438502,1210561498,1215462498,1220138998,1220561498,1220761002,1225462498,1230138998,1230761002,1234461498,1244461498,1255538502,1265538502,1269238998,1269861002,1274537502,1279238998,1279438502,1279861002,1284537502,1289438502,1310561498,1320138998,1320561498,1320761002,1330138998,1330761002,1337948502,1347948502,1355538502,1365538502,1374537502,1384537502,1388899998,1388999998,1389899998,1389999998,1398899998,1398999998,1399899998,1399999998,1413989998,1414989998,1423989998,1424989998,1437948502,1447948502,1450851002,1460851002,1477951498,1487951498,1488899998,1488999998,1489899998,1489999998,1490562498,1498899998,1498999998,1499899998,1499999998,1500562498,1500751002,1504538502,1510751002,1513989998,1514538502,1514989998,1523537502,1523989998,1524989998,1533537502,1550851002,1560851002,1560947502,1570947502,1577951498,1587951498,1590562498,1600562498,1600751002,1604538502,1610751002,1614538502,1623537502,1633537502,1660947502,1663048502,1670238998,1670947502,1673048502,1680238998,1687047502,1697047502,1702952498,1712952498,1719138998,1719761002,1729138998,1729761002,1741562498,1751562498,1763048502,1770238998,1773048502,1780238998,1787047502,1797047502,1802952498,1803051498,1811947502,1812952498,1813051498,1819138998,1819761002,1821947502,1829052498,1829138998,1829761002,1839052498,1841562498,1851562498,1885461498,1890248998,1895461498,1899437502,1900248998,1903051498,1909437502,1911947502,1912048502,1913051498,1913889998,1914889998,1921947502,1922048502,1923889998,1924889998,1929052498,1930438502,1936047502,1939052498,1940148998,1940438502,1946047502,1949851002,1950148998,1953952498,1959561498,1959851002,1963952498,1969561498,1975110002,1976110002,1985110002,1985461498,1986110002,1990248998,1995461498,1999437502,1999751002,2000248998,2009437502,2009751002,2012048502,2013889998,2014889998,2022048502,2023889998,2024889998,2030438502,2036047502,2040148998,2040438502,2046047502,2049851002,2050148998,2052051498,2053952498,2059561498,2059851002,2062051498,2063952498,2069561498,2075110002,2076110002,2078052498,2085110002,2086110002,2086948502,2088052498,2096948502,2099751002,2109751002,2115462498,2125462498,2148437502,2152051498,2158437502,2162051498,2169238998,2170861002,2178052498,2179238998,2179438502,2180861002,2186948502,2188052498,2189438502,2196948502,2215462498,2220138998,2225462498,2226951498,2230138998,2236951498,2248437502,2255538502,2258437502,2265538502,2269238998,2270861002,2279238998,2279438502,2280861002,2289438502,2320138998,2326951498,2330138998,2336951498,2355538502,2365538502,2366462498,2376462498,2388899998,2388999998,2389248998,2389899998,2389999998,2398899998,2398999998,2399248998,2399899998,2399999998,2413989998,2414989998,2423989998,2424989998,2439148998,2449148998,2450851002,2460851002,2466462498,2475010002,2476010002,2476462498,2485010002,2486010002,2488899998,2488999998,2489248998,2489899998,2489999998,2498899998,2498999998,2499248998,2499899998,2499999998]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_1 : EvenSquareSearch.layer 0 4 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_2 : EvenSquareSearch.layer 0 4 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_3 : EvenSquareSearch.layer 0 4 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_4 : EvenSquareSearch.layer 0 4 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_5 : EvenSquareSearch.layer 0 4 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_6 : EvenSquareSearch.layer 0 4 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_7 : EvenSquareSearch.layer 0 4 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_8 : EvenSquareSearch.layer 0 4 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_9 : EvenSquareSearch.layer 0 4 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_10 : EvenSquareSearch.layer 0 4 10 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_11 : EvenSquareSearch.layer 0 4 11 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_12 : EvenSquareSearch.layer 0 4 12 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_13 : EvenSquareSearch.layer 0 4 13 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_14 : EvenSquareSearch.layer 0 4 14 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_15 : EvenSquareSearch.layer 0 4 15 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_16 : EvenSquareSearch.layer 0 4 16 1 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_17 : EvenSquareSearch.layer 0 4 17 2 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_18 : EvenSquareSearch.layer 0 4 18 2 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_19 : EvenSquareSearch.layer 0 4 19 3 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_20 : EvenSquareSearch.layer 0 4 20 3 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_21 : EvenSquareSearch.layer 0 4 21 4 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_22 : EvenSquareSearch.layer 0 4 22 4 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_23 : EvenSquareSearch.layer 0 4 23 5 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_24 : EvenSquareSearch.layer 0 4 24 5 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_25 : EvenSquareSearch.layer 0 4 25 6 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_26 : EvenSquareSearch.layer 0 4 26 6 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_27 : EvenSquareSearch.layer 0 4 27 7 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer04_28 : EvenSquareSearch.layer 0 4 28 7 10 t04 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_29_6_0 : piece 0 4 29 8 10 t04 2500000000 6 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_29_6_4 : piece 0 4 29 8 10 t04 2500000000 6 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_29_6_40 : piece 0 4 29 8 10 t04 2500000000 6 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_29_6_44 : piece 0 4 29 8 10 t04 2500000000 6 44 = true := by decide +kernel
theorem layer04_29 : EvenSquareSearch.layer 0 4 29 8 10 t04 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 0) (depth := 6) piece04_29_6_0 piece04_29_6_4) (joinPiece (w := 4) (depth := 6) piece04_29_6_40 piece04_29_6_44))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_30_6_0 : piece 0 4 30 8 10 t04 2500000000 6 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_30_6_4 : piece 0 4 30 8 10 t04 2500000000 6 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_30_6_40 : piece 0 4 30 8 10 t04 2500000000 6 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece04_30_6_44 : piece 0 4 30 8 10 t04 2500000000 6 44 = true := by decide +kernel
theorem layer04_30 : EvenSquareSearch.layer 0 4 30 8 10 t04 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 0) (depth := 6) piece04_30_6_0 piece04_30_6_4) (joinPiece (w := 4) (depth := 6) piece04_30_6_40 piece04_30_6_44))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index04 : TwoDigitEven.residueArray 0 4 6 = t04 := by decide +kernel
theorem cover04 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 0 4 L (width 0 4 L) (suffix 0 4 L) = true := by
  interval_cases L
  · exact layer04_1
  · exact layer04_2
  · exact layer04_3
  · exact layer04_4
  · exact layer04_5
  · exact layer04_6
  · exact layer04_7
  · exact layer04_8
  · exact layer04_9
  · change EvenSquareSearch.layer 0 4 10 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_10
  · change EvenSquareSearch.layer 0 4 11 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_11
  · change EvenSquareSearch.layer 0 4 12 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_12
  · change EvenSquareSearch.layer 0 4 13 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_13
  · change EvenSquareSearch.layer 0 4 14 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_14
  · change EvenSquareSearch.layer 0 4 15 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_15
  · change EvenSquareSearch.layer 0 4 16 1 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_16
  · change EvenSquareSearch.layer 0 4 17 2 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_17
  · change EvenSquareSearch.layer 0 4 18 2 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_18
  · change EvenSquareSearch.layer 0 4 19 3 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_19
  · change EvenSquareSearch.layer 0 4 20 3 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_20
  · change EvenSquareSearch.layer 0 4 21 4 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_21
  · change EvenSquareSearch.layer 0 4 22 4 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_22
  · change EvenSquareSearch.layer 0 4 23 5 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_23
  · change EvenSquareSearch.layer 0 4 24 5 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_24
  · change EvenSquareSearch.layer 0 4 25 6 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_25
  · change EvenSquareSearch.layer 0 4 26 6 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_26
  · change EvenSquareSearch.layer 0 4 27 7 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_27
  · change EvenSquareSearch.layer 0 4 28 7 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_28
  · change EvenSquareSearch.layer 0 4 29 8 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_29
  · change EvenSquareSearch.layer 0 4 30 8 10 (TwoDigitEven.residueArray 0 4 6) 2500000000 = true
    rw [index04]
    exact layer04_30
end EvenSquareFront

namespace EvenSquareFacts
def t06 : Array Nat := #[]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_1 : EvenSquareSearch.layer 0 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_2 : EvenSquareSearch.layer 0 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_3 : EvenSquareSearch.layer 0 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_4 : EvenSquareSearch.layer 0 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_5 : EvenSquareSearch.layer 0 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_6 : EvenSquareSearch.layer 0 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_7 : EvenSquareSearch.layer 0 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_8 : EvenSquareSearch.layer 0 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_9 : EvenSquareSearch.layer 0 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_10 : EvenSquareSearch.layer 0 6 10 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_11 : EvenSquareSearch.layer 0 6 11 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_12 : EvenSquareSearch.layer 0 6 12 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_13 : EvenSquareSearch.layer 0 6 13 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_14 : EvenSquareSearch.layer 0 6 14 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_15 : EvenSquareSearch.layer 0 6 15 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_16 : EvenSquareSearch.layer 0 6 16 1 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_17 : EvenSquareSearch.layer 0 6 17 2 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_18 : EvenSquareSearch.layer 0 6 18 2 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_19 : EvenSquareSearch.layer 0 6 19 3 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_20 : EvenSquareSearch.layer 0 6 20 3 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_21 : EvenSquareSearch.layer 0 6 21 4 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_22 : EvenSquareSearch.layer 0 6 22 4 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_23 : EvenSquareSearch.layer 0 6 23 5 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_24 : EvenSquareSearch.layer 0 6 24 5 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_25 : EvenSquareSearch.layer 0 6 25 6 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_26 : EvenSquareSearch.layer 0 6 26 6 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_27 : EvenSquareSearch.layer 0 6 27 7 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer06_28 : EvenSquareSearch.layer 0 6 28 7 10 t06 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_29_6_0 : piece 0 6 29 8 10 t06 2500000000 6 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_29_6_6 : piece 0 6 29 8 10 t06 2500000000 6 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_29_6_60 : piece 0 6 29 8 10 t06 2500000000 6 60 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_29_6_66 : piece 0 6 29 8 10 t06 2500000000 6 66 = true := by decide +kernel
theorem layer06_29 : EvenSquareSearch.layer 0 6 29 8 10 t06 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 0) (depth := 6) piece06_29_6_0 piece06_29_6_6) (joinPiece (w := 6) (depth := 6) piece06_29_6_60 piece06_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_30_6_0 : piece 0 6 30 8 10 t06 2500000000 6 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_30_6_6 : piece 0 6 30 8 10 t06 2500000000 6 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_30_6_60 : piece 0 6 30 8 10 t06 2500000000 6 60 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece06_30_6_66 : piece 0 6 30 8 10 t06 2500000000 6 66 = true := by decide +kernel
theorem layer06_30 : EvenSquareSearch.layer 0 6 30 8 10 t06 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 0) (depth := 6) piece06_30_6_0 piece06_30_6_6) (joinPiece (w := 6) (depth := 6) piece06_30_6_60 piece06_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index06 : TwoDigitEven.residueArray 0 6 6 = t06 := by decide +kernel
theorem cover06 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 0 6 L (width 0 6 L) (suffix 0 6 L) = true := by
  interval_cases L
  · exact layer06_1
  · exact layer06_2
  · exact layer06_3
  · exact layer06_4
  · exact layer06_5
  · exact layer06_6
  · exact layer06_7
  · exact layer06_8
  · exact layer06_9
  · change EvenSquareSearch.layer 0 6 10 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_10
  · change EvenSquareSearch.layer 0 6 11 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_11
  · change EvenSquareSearch.layer 0 6 12 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_12
  · change EvenSquareSearch.layer 0 6 13 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_13
  · change EvenSquareSearch.layer 0 6 14 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_14
  · change EvenSquareSearch.layer 0 6 15 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_15
  · change EvenSquareSearch.layer 0 6 16 1 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_16
  · change EvenSquareSearch.layer 0 6 17 2 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_17
  · change EvenSquareSearch.layer 0 6 18 2 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_18
  · change EvenSquareSearch.layer 0 6 19 3 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_19
  · change EvenSquareSearch.layer 0 6 20 3 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_20
  · change EvenSquareSearch.layer 0 6 21 4 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_21
  · change EvenSquareSearch.layer 0 6 22 4 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_22
  · change EvenSquareSearch.layer 0 6 23 5 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_23
  · change EvenSquareSearch.layer 0 6 24 5 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_24
  · change EvenSquareSearch.layer 0 6 25 6 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_25
  · change EvenSquareSearch.layer 0 6 26 6 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_26
  · change EvenSquareSearch.layer 0 6 27 7 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_27
  · change EvenSquareSearch.layer 0 6 28 7 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_28
  · change EvenSquareSearch.layer 0 6 29 8 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_29
  · change EvenSquareSearch.layer 0 6 30 8 10 (TwoDigitEven.residueArray 0 6 6) 2500000000 = true
    rw [index06]
    exact layer06_30
end EvenSquareFront

namespace EvenSquareFacts
def t14 : Array Nat := #[4506012,14672462,17006012,17827538,31118988,42368988,43298512,51576488,58002538,82631012,93881012,100451488,104673512,107993988,120493988,135923512,136252538,146234962,149497462,157309962,188747462,211984962,212048512,269201488,291559962,292173512,296743988,307172462,309243988,324809962,332826488,339672462,355798512,360422462,365940038,378734962,380515038,383002538,384059962,392922462,396247462,412951488,421743988,434243988,444484962,446265038,474497462,489076488,500190038,520326488,524548512,529868988,533440038,538015038,543618988,559059962,561252538,573423512,581381012,581701488,592690038,595131012,603765038,654868988,668298512,668618988,676576488,685422462,706381012,713015038,717922462,720131012,721247462,725451488,729673512,732172462,760923512,764672462,767690038,778765038,808002538,815756012,828256012,837048512,886252538,894201488,899497462,917173512,940756012,953256012,957826488,971234962,980798512,982309962,1028752538,1032077538,1036984962,1037951488,1041559962,1057172462,1064577538,1074809962,1089672462,1110422462,1114076488,1128734962,1129506012,1130515038,1133002538,1142006012,1142922462,1145326488,1146247462,1149548512,1156118988,1167368988,1190940038,1194484962,1196265038,1198423512,1206701488,1207631012,1216559962,1218881012,1224497462,1232993988,1245493988,1249809962,1250190038,1254506012,1267006012,1275502538,1281118988,1283440038,1292368988,1293298512,1301576488,1303734962,1305515038,1309059962,1332631012,1343881012,1350451488,1353752538,1354673512,1357077538,1357993988,1366997462,1369484962,1370493988,1371265038,1385923512,1389577538,1410327538,1425190038,1435422462,1442827538,1458440038,1462048512,1463015038,1467922462,1471247462,1517690038,1519201488,1528765038,1542173512,1546743988,1559243988,1582826488,1600502538,1605798512,1613747462,1662951488,1671743988,1684243988,1691997462,1721234962,1732309962,1735327538,1739076488,1767827538,1770326488,1774548512,1778752538,1779868988,1782077538,1786984962,1793618988,1814577538,1823423512,1831381012,1831701488,1845131012,1896234962,1904868988,1907309962,1918298512,1918618988,1926576488,1938747462,1940940038,1956381012,1961984962,1966559962,1970131012,1975451488,1979673512,1999809962,2010923512,2025502538,2053734962,2055515038,2065756012,2078256012,2087048512,2103752538,2107077538,2115940038,2116997462,2119484962,2121265038,2134059962,2139577538,2144201488,2160327538,2167173512,2175190038,2190756012,2192827538,2203256012,2207826488,2208440038,2230798512,2287951488,2288015038,2311252538,2342690038,2350502538,2353765038,2363747462,2364076488,2379506012,2392006012,2395326488,2399548512,2406118988,2417368988,2441997462,2448423512,2456701488,2457631012,2468881012,2482172462,2482993988,2485327538,2495493988]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_1 : EvenSquareSearch.layer 1 4 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_2 : EvenSquareSearch.layer 1 4 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_3 : EvenSquareSearch.layer 1 4 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_4 : EvenSquareSearch.layer 1 4 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_5 : EvenSquareSearch.layer 1 4 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_6 : EvenSquareSearch.layer 1 4 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_7 : EvenSquareSearch.layer 1 4 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_8 : EvenSquareSearch.layer 1 4 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_9 : EvenSquareSearch.layer 1 4 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_10 : EvenSquareSearch.layer 1 4 10 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_11 : EvenSquareSearch.layer 1 4 11 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_12 : EvenSquareSearch.layer 1 4 12 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_13 : EvenSquareSearch.layer 1 4 13 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_14 : EvenSquareSearch.layer 1 4 14 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_15 : EvenSquareSearch.layer 1 4 15 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_16 : EvenSquareSearch.layer 1 4 16 1 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_17 : EvenSquareSearch.layer 1 4 17 2 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_18 : EvenSquareSearch.layer 1 4 18 2 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_19 : EvenSquareSearch.layer 1 4 19 3 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_20 : EvenSquareSearch.layer 1 4 20 3 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_21 : EvenSquareSearch.layer 1 4 21 4 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_22 : EvenSquareSearch.layer 1 4 22 4 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_23 : EvenSquareSearch.layer 1 4 23 5 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_24 : EvenSquareSearch.layer 1 4 24 5 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_25 : EvenSquareSearch.layer 1 4 25 6 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_26 : EvenSquareSearch.layer 1 4 26 6 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_27 : EvenSquareSearch.layer 1 4 27 7 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer14_28 : EvenSquareSearch.layer 1 4 28 7 10 t14 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_29_6_11 : piece 1 4 29 8 10 t14 2500000000 6 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_29_6_14 : piece 1 4 29 8 10 t14 2500000000 6 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_29_6_41 : piece 1 4 29 8 10 t14 2500000000 6 41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_29_6_44 : piece 1 4 29 8 10 t14 2500000000 6 44 = true := by decide +kernel
theorem layer14_29 : EvenSquareSearch.layer 1 4 29 8 10 t14 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 1) (depth := 6) piece14_29_6_11 piece14_29_6_14) (joinPiece (w := 4) (depth := 6) piece14_29_6_41 piece14_29_6_44))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_30_6_11 : piece 1 4 30 8 10 t14 2500000000 6 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_30_6_14 : piece 1 4 30 8 10 t14 2500000000 6 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_30_6_41 : piece 1 4 30 8 10 t14 2500000000 6 41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece14_30_6_44 : piece 1 4 30 8 10 t14 2500000000 6 44 = true := by decide +kernel
theorem layer14_30 : EvenSquareSearch.layer 1 4 30 8 10 t14 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 1) (depth := 6) piece14_30_6_11 piece14_30_6_14) (joinPiece (w := 4) (depth := 6) piece14_30_6_41 piece14_30_6_44))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index14 : TwoDigitEven.residueArray 1 4 6 = t14 := by decide +kernel
theorem cover14 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 1 4 L (width 1 4 L) (suffix 1 4 L) = true := by
  interval_cases L
  · exact layer14_1
  · exact layer14_2
  · exact layer14_3
  · exact layer14_4
  · exact layer14_5
  · exact layer14_6
  · exact layer14_7
  · exact layer14_8
  · exact layer14_9
  · change EvenSquareSearch.layer 1 4 10 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_10
  · change EvenSquareSearch.layer 1 4 11 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_11
  · change EvenSquareSearch.layer 1 4 12 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_12
  · change EvenSquareSearch.layer 1 4 13 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_13
  · change EvenSquareSearch.layer 1 4 14 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_14
  · change EvenSquareSearch.layer 1 4 15 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_15
  · change EvenSquareSearch.layer 1 4 16 1 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_16
  · change EvenSquareSearch.layer 1 4 17 2 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_17
  · change EvenSquareSearch.layer 1 4 18 2 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_18
  · change EvenSquareSearch.layer 1 4 19 3 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_19
  · change EvenSquareSearch.layer 1 4 20 3 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_20
  · change EvenSquareSearch.layer 1 4 21 4 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_21
  · change EvenSquareSearch.layer 1 4 22 4 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_22
  · change EvenSquareSearch.layer 1 4 23 5 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_23
  · change EvenSquareSearch.layer 1 4 24 5 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_24
  · change EvenSquareSearch.layer 1 4 25 6 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_25
  · change EvenSquareSearch.layer 1 4 26 6 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_26
  · change EvenSquareSearch.layer 1 4 27 7 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_27
  · change EvenSquareSearch.layer 1 4 28 7 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_28
  · change EvenSquareSearch.layer 1 4 29 8 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_29
  · change EvenSquareSearch.layer 1 4 30 8 10 (TwoDigitEven.residueArray 1 4 6) 2500000000 = true
    rw [index14]
    exact layer14_30
end EvenSquareFront

namespace EvenSquareFacts
def t16 : Array Nat := #[4254546,4522296,8734796,41397296,71234796,73942046,110567046,135147296,138557954,147870454,151727704,156620454,156890204,160772296,163140204,177352704,199495454,213004546,215192046,218379546,219317046,219390204,225640204,235015204,236442046,264629546,271102704,273067046,297515204,301057954,305879546,307977704,317022296,327484796,353897296,370745454,377692046,381817046,389984796,399359796,405609796,416754546,447647296,458245454,461859796,464227704,468109796,473272296,485567046,489852704,493182954,497307954,522870454,553765204,569120454,574495454,583602704,588004546,590192046,594317046,601932954,610370454,616265204,620477704,629522296,633734796,639629546,648067046,655682954,659807954,661995454,666397296,675504546,680879546,696234796,727129546,752692046,756817046,760147296,764432954,776727704,781890204,785772296,788140204,791754546,802352704,833245454,844390204,850640204,860015204,868182954,872307954,879254546,896102704,922515204,932977704,942022296,944120454,948942046,952484796,976932954,978897296,985370454,1013557954,1014984796,1024359796,1030609796,1030682954,1031620454,1034807954,1036995454,1050504546,1072647296,1086859796,1089227704,1093109796,1093379546,1098272296,1102129546,1111442046,1114852704,1139432954,1176057954,1178765204,1208602704,1241265204,1245477704,1245745454,1254254546,1254522296,1258734796,1291397296,1321234796,1323942046,1360567046,1385147296,1388557954,1397870454,1401727704,1406620454,1406890204,1410772296,1413140204,1427352704,1449495454,1463004546,1465192046,1468379546,1469317046,1469390204,1475640204,1485015204,1486442046,1514629546,1521102704,1523067046,1547515204,1551057954,1555879546,1557977704,1567022296,1577484796,1603897296,1620745454,1627692046,1631817046,1639984796,1649359796,1655609796,1666754546,1697647296,1708245454,1711859796,1714227704,1718109796,1723272296,1735567046,1739852704,1743182954,1747307954,1772870454,1803765204,1819120454,1824495454,1833602704,1838004546,1840192046,1844317046,1851932954,1860370454,1866265204,1870477704,1879522296,1883734796,1889629546,1898067046,1905682954,1909807954,1911995454,1916397296,1925504546,1930879546,1946234796,1977129546,2002692046,2006817046,2010147296,2014432954,2026727704,2031890204,2035772296,2038140204,2041754546,2052352704,2083245454,2094390204,2100640204,2110015204,2118182954,2122307954,2129254546,2146102704,2172515204,2182977704,2192022296,2194120454,2198942046,2202484796,2226932954,2228897296,2235370454,2263557954,2264984796,2274359796,2280609796,2280682954,2281620454,2284807954,2286995454,2300504546,2322647296,2336859796,2339227704,2343109796,2343379546,2348272296,2352129546,2361442046,2364852704,2389432954,2426057954,2428765204,2458602704,2491265204,2495477704,2495745454]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_1 : EvenSquareSearch.layer 1 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_2 : EvenSquareSearch.layer 1 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_3 : EvenSquareSearch.layer 1 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_4 : EvenSquareSearch.layer 1 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_5 : EvenSquareSearch.layer 1 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_6 : EvenSquareSearch.layer 1 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_7 : EvenSquareSearch.layer 1 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_8 : EvenSquareSearch.layer 1 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_9 : EvenSquareSearch.layer 1 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_10 : EvenSquareSearch.layer 1 6 10 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_11 : EvenSquareSearch.layer 1 6 11 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_12 : EvenSquareSearch.layer 1 6 12 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_13 : EvenSquareSearch.layer 1 6 13 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_14 : EvenSquareSearch.layer 1 6 14 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_15 : EvenSquareSearch.layer 1 6 15 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_16 : EvenSquareSearch.layer 1 6 16 1 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_17 : EvenSquareSearch.layer 1 6 17 2 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_18 : EvenSquareSearch.layer 1 6 18 2 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_19 : EvenSquareSearch.layer 1 6 19 3 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_20 : EvenSquareSearch.layer 1 6 20 3 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_21 : EvenSquareSearch.layer 1 6 21 4 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_22 : EvenSquareSearch.layer 1 6 22 4 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_23 : EvenSquareSearch.layer 1 6 23 5 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_24 : EvenSquareSearch.layer 1 6 24 5 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_25 : EvenSquareSearch.layer 1 6 25 6 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_26 : EvenSquareSearch.layer 1 6 26 6 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_27 : EvenSquareSearch.layer 1 6 27 7 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer16_28 : EvenSquareSearch.layer 1 6 28 7 10 t16 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_29_6_11 : piece 1 6 29 8 10 t16 2500000000 6 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_29_6_16 : piece 1 6 29 8 10 t16 2500000000 6 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_29_6_61 : piece 1 6 29 8 10 t16 2500000000 6 61 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_29_6_66 : piece 1 6 29 8 10 t16 2500000000 6 66 = true := by decide +kernel
theorem layer16_29 : EvenSquareSearch.layer 1 6 29 8 10 t16 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 1) (depth := 6) piece16_29_6_11 piece16_29_6_16) (joinPiece (w := 6) (depth := 6) piece16_29_6_61 piece16_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_30_6_11 : piece 1 6 30 8 10 t16 2500000000 6 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_30_6_16 : piece 1 6 30 8 10 t16 2500000000 6 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_30_6_61 : piece 1 6 30 8 10 t16 2500000000 6 61 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece16_30_6_66 : piece 1 6 30 8 10 t16 2500000000 6 66 = true := by decide +kernel
theorem layer16_30 : EvenSquareSearch.layer 1 6 30 8 10 t16 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 1) (depth := 6) piece16_30_6_11 piece16_30_6_16) (joinPiece (w := 6) (depth := 6) piece16_30_6_61 piece16_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index16 : TwoDigitEven.residueArray 1 6 6 = t16 := by decide +kernel
theorem cover16 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 1 6 L (width 1 6 L) (suffix 1 6 L) = true := by
  interval_cases L
  · exact layer16_1
  · exact layer16_2
  · exact layer16_3
  · exact layer16_4
  · exact layer16_5
  · exact layer16_6
  · exact layer16_7
  · exact layer16_8
  · exact layer16_9
  · change EvenSquareSearch.layer 1 6 10 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_10
  · change EvenSquareSearch.layer 1 6 11 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_11
  · change EvenSquareSearch.layer 1 6 12 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_12
  · change EvenSquareSearch.layer 1 6 13 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_13
  · change EvenSquareSearch.layer 1 6 14 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_14
  · change EvenSquareSearch.layer 1 6 15 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_15
  · change EvenSquareSearch.layer 1 6 16 1 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_16
  · change EvenSquareSearch.layer 1 6 17 2 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_17
  · change EvenSquareSearch.layer 1 6 18 2 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_18
  · change EvenSquareSearch.layer 1 6 19 3 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_19
  · change EvenSquareSearch.layer 1 6 20 3 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_20
  · change EvenSquareSearch.layer 1 6 21 4 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_21
  · change EvenSquareSearch.layer 1 6 22 4 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_22
  · change EvenSquareSearch.layer 1 6 23 5 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_23
  · change EvenSquareSearch.layer 1 6 24 5 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_24
  · change EvenSquareSearch.layer 1 6 25 6 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_25
  · change EvenSquareSearch.layer 1 6 26 6 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_26
  · change EvenSquareSearch.layer 1 6 27 7 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_27
  · change EvenSquareSearch.layer 1 6 28 7 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_28
  · change EvenSquareSearch.layer 1 6 29 8 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_29
  · change EvenSquareSearch.layer 1 6 30 8 10 (TwoDigitEven.residueArray 1 6 6) 2500000000 = true
    rw [index16]
    exact layer16_30
end EvenSquareFront

namespace EvenSquareFacts
def t24 : Array Nat := #[833332,2166662,8333332,9228338,13020838,21666662,32331168,39906168,41343832,45178338,52479162,59665838,63529162,68728338,70884162,71081168,72593832,75833332,80678338,83333332,83656168,89283338,92668832,95334162,102520838,116418832,118529162,125216662,125884162,141979162,142833338,153029162,163615838,164906168,170165838,181384162,182291668,183041668,196081168,196156168,197593832,208029162,216666662,219831168,225678338,229783338,229916668,237416668,241418832,241958332,242708332,257291668,258041668,270216662,274321662,280168832,303843832,304916668,309821662,312416668,314791668,315541668,316958332,317708332,318615838,321156168,329834162,333333338,336384162,344831168,345771662,346970838,357166662,359458332,360208332,383581168,384834162,389791668,390541668,397479162,405168832,408020838,416666668,423728338,424166668,424783338,427406168,428843832,428918832,429115838,434458332,435208332,436470838,437583332,440334162,444283338,445083332,454665838,454821662,460093832,469321662,478333338,486979162,490771662,491666668,497520838,497833338,499166668,505716662,508581168,512583332,520083332,526271662,532331168,541343832,552406168,552479162,553918832,565165838,568728338,571666662,580678338,583656168,585093832,589283338,592668832,595334162,604228338,618529162,625216662,625884162,640178338,641979162,657331168,664906168,666343832,692833338,696081168,697593832,708029162,708656168,713615838,716666662,717668832,720165838,729916668,731384162,737416668,741418832,741970838,750833332,758333332,779783338,789906168,804916668,809821662,812416668,814791668,815541668,821081168,821156168,822593832,824115838,824321662,825833332,831470838,833333332,833333338,844831168,845771662,859458332,860208332,860716662,866418832,881271662,884834162,889791668,890541668,896970838,905168832,908020838,923728338,924783338,928843832,932291668,933041668,934458332,935208332,937583332,944283338,945083332,946156168,947479162,952166662,954665838,959228338,963020838,969321662,969831168,979115838,986470838,990334162,991958332,992708332,995178338,997520838,1004821662,1005716662,1007291668,1008041668,1008581168,1009665838,1012583332,1013529162,1020083332,1020884162,1026271662,1030168832,1036979162,1040771662,1047833338,1052406168,1052520838,1053843832,1053918832,1065165838,1066958332,1067708332,1071666662,1085093832,1103029162,1104228338,1118728338,1133581168,1139283338,1140178338,1157331168,1166343832,1166666668,1168529162,1174166668,1175678338,1175884162,1177406168,1178918832,1192833338,1208656168,1210093832,1213615838,1217668832,1220165838,1220216662,1231384162,1241666668,1241970838,1249166668,1250833332,1258029162,1258333332,1268615838,1279783338,1279834162,1282331168,1286384162,1289906168,1291343832,1307166662,1321081168,1322593832,1324115838,1324321662,1325833332,1331470838,1333333332,1333656168,1342668832,1359821662,1360716662,1366418832,1381271662,1395771662,1396970838,1414906168,1428333338,1432291668,1433041668,1434834162,1446081168,1446156168,1447479162,1447593832,1452166662,1459228338,1463020838,1469831168,1473728338,1479115838,1479916668,1486470838,1487416668,1490334162,1491418832,1491958332,1492708332,1494283338,1495178338,1502479162,1504821662,1507291668,1508041668,1509665838,1513529162,1520884162,1530168832,1530678338,1536979162,1540771662,1545334162,1547833338,1552520838,1553843832,1554916668,1555716662,1562416668,1564791668,1565541668,1566958332,1567708332,1571156168,1575216662,1576271662,1591979162,1594831168,1603029162,1609458332,1610208332,1615165838,1618728338,1633581168,1639283338,1639791668,1640541668,1654228338,1655168832,1666666662,1666666668,1668529162,1674166668,1675678338,1675884162,1677406168,1678843832,1678918832,1684458332,1685208332,1687583332,1690178338,1695083332,1710093832,1720216662,1741666668,1749166668,1758029162,1758581168,1762583332,1768615838,1770083332,1779834162,1782331168,1783333338,1786384162,1791343832,1791970838,1802406168,1803918832,1807166662,1833656168,1835093832,1842668832,1858020838,1859821662,1874115838,1874783338,1881470838,1895771662,1904665838,1907331168,1910716662,1914906168,1916343832,1919321662,1928333338,1931271662,1934834162,1946081168,1947520838,1947593832,1958656168,1967668832,1973728338,1979916668,1987416668,1991418832,1994283338,2000833332,2002166662,2002479162,2008333332,2009228338,2013020838,2021666662,2030678338,2039906168,2045178338,2045334162,2054916668,2055716662,2059665838,2062416668,2063529162,2064791668,2065541668,2070884162,2071081168,2071156168,2072593832,2075216662,2075833332,2076271662,2083333332,2091979162,2094831168,2102520838,2109458332,2110208332,2115165838,2116418832,2139791668,2140541668,2142833338,2153029162,2154228338,2155168832,2163615838,2166666662,2170165838,2178843832,2181384162,2182291668,2183041668,2184458332,2185208332,2187583332,2190178338,2195083332,2196156168,2219831168,2225678338,2229783338,2241958332,2242708332,2257291668,2258041668,2258581168,2262583332,2270083332,2270216662,2274321662,2280168832,2283333338,2291970838,2302406168,2303843832,2303918832,2316958332,2317708332,2318615838,2329834162,2335093832,2336384162,2346970838,2357166662,2358020838,2374115838,2374783338,2381470838,2383581168,2397479162,2404665838,2407331168,2410716662,2416343832,2416666668,2419321662,2424166668,2427406168,2428918832,2429115838,2431271662,2436470838,2440334162,2447520838,2454821662,2458656168,2460093832,2467668832,2478333338,2486979162,2490771662,2491666668,2497833338,2499166668]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_1 : EvenSquareSearch.layer 2 4 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_2 : EvenSquareSearch.layer 2 4 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_3 : EvenSquareSearch.layer 2 4 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_4 : EvenSquareSearch.layer 2 4 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_5 : EvenSquareSearch.layer 2 4 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_6 : EvenSquareSearch.layer 2 4 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_7 : EvenSquareSearch.layer 2 4 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_8 : EvenSquareSearch.layer 2 4 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_9 : EvenSquareSearch.layer 2 4 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_10 : EvenSquareSearch.layer 2 4 10 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_11 : EvenSquareSearch.layer 2 4 11 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_12 : EvenSquareSearch.layer 2 4 12 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_13 : EvenSquareSearch.layer 2 4 13 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_14 : EvenSquareSearch.layer 2 4 14 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_15 : EvenSquareSearch.layer 2 4 15 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_16 : EvenSquareSearch.layer 2 4 16 1 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_17 : EvenSquareSearch.layer 2 4 17 2 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_18 : EvenSquareSearch.layer 2 4 18 2 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_19 : EvenSquareSearch.layer 2 4 19 3 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_20 : EvenSquareSearch.layer 2 4 20 3 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_21 : EvenSquareSearch.layer 2 4 21 4 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_22 : EvenSquareSearch.layer 2 4 22 4 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_23 : EvenSquareSearch.layer 2 4 23 5 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_24 : EvenSquareSearch.layer 2 4 24 5 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_25 : EvenSquareSearch.layer 2 4 25 6 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_26 : EvenSquareSearch.layer 2 4 26 6 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_27 : EvenSquareSearch.layer 2 4 27 7 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer24_28 : EvenSquareSearch.layer 2 4 28 7 10 t24 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_29_6_22 : piece 2 4 29 8 10 t24 2500000000 6 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_29_6_24 : piece 2 4 29 8 10 t24 2500000000 6 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_29_6_42 : piece 2 4 29 8 10 t24 2500000000 6 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_29_6_44 : piece 2 4 29 8 10 t24 2500000000 6 44 = true := by decide +kernel
theorem layer24_29 : EvenSquareSearch.layer 2 4 29 8 10 t24 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 2) (depth := 6) piece24_29_6_22 piece24_29_6_24) (joinPiece (w := 4) (depth := 6) piece24_29_6_42 piece24_29_6_44))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_30_6_22 : piece 2 4 30 8 10 t24 2500000000 6 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_30_6_24 : piece 2 4 30 8 10 t24 2500000000 6 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_30_6_42 : piece 2 4 30 8 10 t24 2500000000 6 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece24_30_6_44 : piece 2 4 30 8 10 t24 2500000000 6 44 = true := by decide +kernel
theorem layer24_30 : EvenSquareSearch.layer 2 4 30 8 10 t24 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 2) (depth := 6) piece24_30_6_22 piece24_30_6_24) (joinPiece (w := 4) (depth := 6) piece24_30_6_42 piece24_30_6_44))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index24 : TwoDigitEven.residueArray 2 4 6 = t24 := by decide +kernel
theorem cover24 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 2 4 L (width 2 4 L) (suffix 2 4 L) = true := by
  interval_cases L
  · exact layer24_1
  · exact layer24_2
  · exact layer24_3
  · exact layer24_4
  · exact layer24_5
  · exact layer24_6
  · exact layer24_7
  · exact layer24_8
  · exact layer24_9
  · change EvenSquareSearch.layer 2 4 10 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_10
  · change EvenSquareSearch.layer 2 4 11 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_11
  · change EvenSquareSearch.layer 2 4 12 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_12
  · change EvenSquareSearch.layer 2 4 13 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_13
  · change EvenSquareSearch.layer 2 4 14 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_14
  · change EvenSquareSearch.layer 2 4 15 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_15
  · change EvenSquareSearch.layer 2 4 16 1 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_16
  · change EvenSquareSearch.layer 2 4 17 2 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_17
  · change EvenSquareSearch.layer 2 4 18 2 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_18
  · change EvenSquareSearch.layer 2 4 19 3 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_19
  · change EvenSquareSearch.layer 2 4 20 3 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_20
  · change EvenSquareSearch.layer 2 4 21 4 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_21
  · change EvenSquareSearch.layer 2 4 22 4 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_22
  · change EvenSquareSearch.layer 2 4 23 5 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_23
  · change EvenSquareSearch.layer 2 4 24 5 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_24
  · change EvenSquareSearch.layer 2 4 25 6 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_25
  · change EvenSquareSearch.layer 2 4 26 6 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_26
  · change EvenSquareSearch.layer 2 4 27 7 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_27
  · change EvenSquareSearch.layer 2 4 28 7 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_28
  · change EvenSquareSearch.layer 2 4 29 8 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_29
  · change EvenSquareSearch.layer 2 4 30 8 10 (TwoDigitEven.residueArray 2 4 6) 2500000000 = true
    rw [index24]
    exact layer24_30
end EvenSquareFront

namespace EvenSquareFacts
def t26 : Array Nat := #[]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_1 : EvenSquareSearch.layer 2 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_2 : EvenSquareSearch.layer 2 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_3 : EvenSquareSearch.layer 2 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_4 : EvenSquareSearch.layer 2 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_5 : EvenSquareSearch.layer 2 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_6 : EvenSquareSearch.layer 2 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_7 : EvenSquareSearch.layer 2 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_8 : EvenSquareSearch.layer 2 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_9 : EvenSquareSearch.layer 2 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_10 : EvenSquareSearch.layer 2 6 10 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_11 : EvenSquareSearch.layer 2 6 11 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_12 : EvenSquareSearch.layer 2 6 12 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_13 : EvenSquareSearch.layer 2 6 13 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_14 : EvenSquareSearch.layer 2 6 14 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_15 : EvenSquareSearch.layer 2 6 15 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_16 : EvenSquareSearch.layer 2 6 16 1 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_17 : EvenSquareSearch.layer 2 6 17 2 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_18 : EvenSquareSearch.layer 2 6 18 2 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_19 : EvenSquareSearch.layer 2 6 19 3 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_20 : EvenSquareSearch.layer 2 6 20 3 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_21 : EvenSquareSearch.layer 2 6 21 4 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_22 : EvenSquareSearch.layer 2 6 22 4 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_23 : EvenSquareSearch.layer 2 6 23 5 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_24 : EvenSquareSearch.layer 2 6 24 5 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_25 : EvenSquareSearch.layer 2 6 25 6 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_26 : EvenSquareSearch.layer 2 6 26 6 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_27 : EvenSquareSearch.layer 2 6 27 7 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer26_28 : EvenSquareSearch.layer 2 6 28 7 10 t26 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_29_6_22 : piece 2 6 29 8 10 t26 2500000000 6 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_29_6_26 : piece 2 6 29 8 10 t26 2500000000 6 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_29_6_62 : piece 2 6 29 8 10 t26 2500000000 6 62 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_29_6_66 : piece 2 6 29 8 10 t26 2500000000 6 66 = true := by decide +kernel
theorem layer26_29 : EvenSquareSearch.layer 2 6 29 8 10 t26 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 2) (depth := 6) piece26_29_6_22 piece26_29_6_26) (joinPiece (w := 6) (depth := 6) piece26_29_6_62 piece26_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_30_6_22 : piece 2 6 30 8 10 t26 2500000000 6 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_30_6_26 : piece 2 6 30 8 10 t26 2500000000 6 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_30_6_62 : piece 2 6 30 8 10 t26 2500000000 6 62 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece26_30_6_66 : piece 2 6 30 8 10 t26 2500000000 6 66 = true := by decide +kernel
theorem layer26_30 : EvenSquareSearch.layer 2 6 30 8 10 t26 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 2) (depth := 6) piece26_30_6_22 piece26_30_6_26) (joinPiece (w := 6) (depth := 6) piece26_30_6_62 piece26_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index26 : TwoDigitEven.residueArray 2 6 6 = t26 := by decide +kernel
theorem cover26 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 2 6 L (width 2 6 L) (suffix 2 6 L) = true := by
  interval_cases L
  · exact layer26_1
  · exact layer26_2
  · exact layer26_3
  · exact layer26_4
  · exact layer26_5
  · exact layer26_6
  · exact layer26_7
  · exact layer26_8
  · exact layer26_9
  · change EvenSquareSearch.layer 2 6 10 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_10
  · change EvenSquareSearch.layer 2 6 11 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_11
  · change EvenSquareSearch.layer 2 6 12 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_12
  · change EvenSquareSearch.layer 2 6 13 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_13
  · change EvenSquareSearch.layer 2 6 14 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_14
  · change EvenSquareSearch.layer 2 6 15 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_15
  · change EvenSquareSearch.layer 2 6 16 1 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_16
  · change EvenSquareSearch.layer 2 6 17 2 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_17
  · change EvenSquareSearch.layer 2 6 18 2 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_18
  · change EvenSquareSearch.layer 2 6 19 3 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_19
  · change EvenSquareSearch.layer 2 6 20 3 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_20
  · change EvenSquareSearch.layer 2 6 21 4 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_21
  · change EvenSquareSearch.layer 2 6 22 4 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_22
  · change EvenSquareSearch.layer 2 6 23 5 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_23
  · change EvenSquareSearch.layer 2 6 24 5 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_24
  · change EvenSquareSearch.layer 2 6 25 6 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_25
  · change EvenSquareSearch.layer 2 6 26 6 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_26
  · change EvenSquareSearch.layer 2 6 27 7 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_27
  · change EvenSquareSearch.layer 2 6 28 7 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_28
  · change EvenSquareSearch.layer 2 6 29 8 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_29
  · change EvenSquareSearch.layer 2 6 30 8 10 (TwoDigitEven.residueArray 2 6 6) 2500000000 = true
    rw [index26]
    exact layer26_30
end EvenSquareFront

namespace EvenSquareFacts
def t34 : Array Nat := #[5532038,6710688,23335688,28908188,38282038,39164312,49539312,50192962,54841812,71094538,102692962,107033188,118594538,119119538,123283188,126130462,132914312,147307038,178905462,183591812,191408188,195414312,224807038,239217962,244467962,251716812,262960688,267341812,280532038,288282038,289216812,300192962,305789312,319210688,355466812,356405462,362039312,368594538,369119538,376130462,403908188,422307038,429585688,429841812,474807038,475844538,482033188,489217962,492085688,519533188,530532038,546094538,563282038,575460688,576369538,583380462,585783188,585835688,601664312,606405462,607658188,618289312,621655462,631710688,642341812,648335688,664164312,664216812,672307038,674539312,722442962,725844538,730466812,757914312,764217962,767966812,796094538,805057038,808032038,813282038,820158188,820414312,826369538,833380462,844119538,846091812,851130462,871655462,887960688,894533188,903344538,916967962,919942962,930789312,941619538,944210688,948630462,960783188,972442962,982658188,987039312,998283188,1002557038,1014217962,1049155462,1054585688,1055057038,1058032038,1058591812,1066408188,1094119538,1101130462,1117085688,1126716812,1142966812,1153344538,1166967962,1169942962,1191619538,1195158188,1198630462,1200460688,1200844538,1210835688,1221091812,1226664312,1243289312,1247442962,1252557038,1256710688,1273335688,1278908188,1289164312,1299155462,1299539312,1301369538,1304841812,1308380462,1330057038,1333032038,1346655462,1357033188,1373283188,1382914312,1398869538,1405880462,1433591812,1441408188,1441967962,1444942962,1445414312,1450844538,1485782038,1497442962,1501716812,1512960688,1517341812,1527557038,1539216812,1551369538,1555789312,1558380462,1569210688,1580057038,1583032038,1596655462,1605466812,1612039312,1628344538,1648869538,1653908188,1655880462,1666619538,1673630462,1679585688,1679841812,1686717962,1691967962,1694942962,1703905462,1732033188,1735782038,1742085688,1769533188,1774155462,1777557038,1825460688,1827692962,1835783188,1835835688,1851664312,1857658188,1868289312,1878344538,1881710688,1892341812,1893594538,1898335688,1914164312,1914216812,1916619538,1923630462,1924539312,1936717962,1953905462,1969467962,1980466812,2007914312,2010782038,2017966812,2024155462,2025192962,2070158188,2070414312,2077692962,2096091812,2123869538,2130880462,2131405462,2137960688,2143594538,2144533188,2180789312,2194210688,2199807038,2210783188,2211717962,2219467962,2232658188,2237039312,2248283188,2255532038,2260782038,2275192962,2304585688,2308591812,2316408188,2321094538,2352692962,2367085688,2373869538,2376716812,2380880462,2381405462,2392966812,2397307038,2428905462,2445158188,2449807038,2450460688,2460835688,2461717962,2471091812,2476664312,2493289312,2494467962]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_1 : EvenSquareSearch.layer 3 4 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_2 : EvenSquareSearch.layer 3 4 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_3 : EvenSquareSearch.layer 3 4 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_4 : EvenSquareSearch.layer 3 4 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_5 : EvenSquareSearch.layer 3 4 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_6 : EvenSquareSearch.layer 3 4 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_7 : EvenSquareSearch.layer 3 4 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_8 : EvenSquareSearch.layer 3 4 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_9 : EvenSquareSearch.layer 3 4 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_10 : EvenSquareSearch.layer 3 4 10 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_11 : EvenSquareSearch.layer 3 4 11 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_12 : EvenSquareSearch.layer 3 4 12 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_13 : EvenSquareSearch.layer 3 4 13 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_14 : EvenSquareSearch.layer 3 4 14 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_15 : EvenSquareSearch.layer 3 4 15 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_16 : EvenSquareSearch.layer 3 4 16 1 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_17 : EvenSquareSearch.layer 3 4 17 2 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_18 : EvenSquareSearch.layer 3 4 18 2 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_19 : EvenSquareSearch.layer 3 4 19 3 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_20 : EvenSquareSearch.layer 3 4 20 3 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_21 : EvenSquareSearch.layer 3 4 21 4 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_22 : EvenSquareSearch.layer 3 4 22 4 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_23 : EvenSquareSearch.layer 3 4 23 5 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_24 : EvenSquareSearch.layer 3 4 24 5 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_25 : EvenSquareSearch.layer 3 4 25 6 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_26 : EvenSquareSearch.layer 3 4 26 6 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_27 : EvenSquareSearch.layer 3 4 27 7 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer34_28 : EvenSquareSearch.layer 3 4 28 7 10 t34 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_29_6_33 : piece 3 4 29 8 10 t34 2500000000 6 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_29_6_34 : piece 3 4 29 8 10 t34 2500000000 6 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_29_6_43 : piece 3 4 29 8 10 t34 2500000000 6 43 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_29_6_44 : piece 3 4 29 8 10 t34 2500000000 6 44 = true := by decide +kernel
theorem layer34_29 : EvenSquareSearch.layer 3 4 29 8 10 t34 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 3) (depth := 6) piece34_29_6_33 piece34_29_6_34) (joinPiece (w := 4) (depth := 6) piece34_29_6_43 piece34_29_6_44))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_30_6_33 : piece 3 4 30 8 10 t34 2500000000 6 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_30_6_34 : piece 3 4 30 8 10 t34 2500000000 6 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_30_6_43 : piece 3 4 30 8 10 t34 2500000000 6 43 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece34_30_6_44 : piece 3 4 30 8 10 t34 2500000000 6 44 = true := by decide +kernel
theorem layer34_30 : EvenSquareSearch.layer 3 4 30 8 10 t34 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 3) (depth := 6) piece34_30_6_33 piece34_30_6_34) (joinPiece (w := 4) (depth := 6) piece34_30_6_43 piece34_30_6_44))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index34 : TwoDigitEven.residueArray 3 4 6 = t34 := by decide +kernel
theorem cover34 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 3 4 L (width 3 4 L) (suffix 3 4 L) = true := by
  interval_cases L
  · exact layer34_1
  · exact layer34_2
  · exact layer34_3
  · exact layer34_4
  · exact layer34_5
  · exact layer34_6
  · exact layer34_7
  · exact layer34_8
  · exact layer34_9
  · change EvenSquareSearch.layer 3 4 10 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_10
  · change EvenSquareSearch.layer 3 4 11 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_11
  · change EvenSquareSearch.layer 3 4 12 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_12
  · change EvenSquareSearch.layer 3 4 13 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_13
  · change EvenSquareSearch.layer 3 4 14 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_14
  · change EvenSquareSearch.layer 3 4 15 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_15
  · change EvenSquareSearch.layer 3 4 16 1 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_16
  · change EvenSquareSearch.layer 3 4 17 2 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_17
  · change EvenSquareSearch.layer 3 4 18 2 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_18
  · change EvenSquareSearch.layer 3 4 19 3 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_19
  · change EvenSquareSearch.layer 3 4 20 3 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_20
  · change EvenSquareSearch.layer 3 4 21 4 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_21
  · change EvenSquareSearch.layer 3 4 22 4 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_22
  · change EvenSquareSearch.layer 3 4 23 5 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_23
  · change EvenSquareSearch.layer 3 4 24 5 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_24
  · change EvenSquareSearch.layer 3 4 25 6 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_25
  · change EvenSquareSearch.layer 3 4 26 6 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_26
  · change EvenSquareSearch.layer 3 4 27 7 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_27
  · change EvenSquareSearch.layer 3 4 28 7 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_28
  · change EvenSquareSearch.layer 3 4 29 8 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_29
  · change EvenSquareSearch.layer 3 4 30 8 10 (TwoDigitEven.residueArray 3 4 6) 2500000000 = true
    rw [index34]
    exact layer34_30
end EvenSquareFront

namespace EvenSquareFacts
def t36 : Array Nat := #[7045306,10729694,22979694,42748844,57128656,64232806,70376156,74121344,77496344,88517194,89232806,104126156,108229694,111001156,113517194,115454694,120479694,136482806,139996344,148501156,161482806,163267194,183373844,188267194,191626156,217123844,226498844,233746344,238378656,242954694,255371344,260729694,272979694,296246344,296795306,304623844,314232806,328753656,339232806,358229694,365454694,369628656,370479694,380248844,386621344,388982806,391253656,413267194,413982806,417748844,419295306,438267194,479126156,485003656,486001156,494751156,515207806,540207806,546795306,547503656,550878656,567871344,592123844,605704694,638982806,657876156,662042194,663982806,669295306,682128656,687042194,699121344,702496344,728204694,755248844,763998844,764996344,765207806,770873844,790207806,815457806,832251156,840457806,854520306,855704694,858746344,863378656,866770306,869751156,880371344,909545306,912042194,921246344,937042194,945376156,953753656,962292194,978204694,987292194,994628656,1002020306,1011621344,1014270306,1016253656,1023501156,1032045306,1032876156,1058373844,1065457806,1066626156,1090457806,1101498844,1104520306,1110003656,1116770306,1138998844,1145873844,1159545306,1172503656,1175878656,1179623844,1192871344,1207251156,1212292194,1217954694,1235729694,1237292194,1247979694,1252020306,1262707806,1264270306,1282045306,1287707806,1292748844,1307128656,1320376156,1324121344,1327496344,1340454694,1354126156,1361001156,1383229694,1389996344,1395479694,1398501156,1409542194,1433373844,1434542194,1441626156,1467123844,1467954694,1476498844,1483746344,1485729694,1488378656,1497979694,1505371344,1512707806,1521795306,1537707806,1546246344,1554623844,1562957806,1578753656,1587957806,1590454694,1619628656,1630248844,1633229694,1636621344,1641253656,1644295306,1645479694,1659542194,1667748844,1684542194,1709792194,1729126156,1734792194,1735003656,1736001156,1744751156,1771795306,1797503656,1800878656,1812957806,1817871344,1830704694,1836017194,1837957806,1842123844,1861017194,1894295306,1907876156,1932128656,1949121344,1952496344,1953204694,1959792194,1984792194,2005248844,2013998844,2014996344,2020873844,2061732806,2080704694,2082251156,2086017194,2086732806,2108746344,2111017194,2113378656,2119751156,2129520306,2130371344,2134545306,2141770306,2160767194,2171246344,2185767194,2195376156,2203204694,2203753656,2227020306,2239270306,2244628656,2257045306,2261621344,2266253656,2273501156,2282876156,2308373844,2311732806,2316626156,2336732806,2338517194,2351498844,2360003656,2363517194,2379520306,2384545306,2386482806,2388998844,2391770306,2395873844,2410767194,2411482806,2422503656,2425878656,2429623844,2435767194,2442871344,2457251156,2477020306,2489270306,2492954694]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_1 : EvenSquareSearch.layer 3 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_2 : EvenSquareSearch.layer 3 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_3 : EvenSquareSearch.layer 3 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_4 : EvenSquareSearch.layer 3 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_5 : EvenSquareSearch.layer 3 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_6 : EvenSquareSearch.layer 3 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_7 : EvenSquareSearch.layer 3 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_8 : EvenSquareSearch.layer 3 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_9 : EvenSquareSearch.layer 3 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_10 : EvenSquareSearch.layer 3 6 10 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_11 : EvenSquareSearch.layer 3 6 11 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_12 : EvenSquareSearch.layer 3 6 12 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_13 : EvenSquareSearch.layer 3 6 13 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_14 : EvenSquareSearch.layer 3 6 14 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_15 : EvenSquareSearch.layer 3 6 15 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_16 : EvenSquareSearch.layer 3 6 16 1 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_17 : EvenSquareSearch.layer 3 6 17 2 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_18 : EvenSquareSearch.layer 3 6 18 2 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_19 : EvenSquareSearch.layer 3 6 19 3 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_20 : EvenSquareSearch.layer 3 6 20 3 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_21 : EvenSquareSearch.layer 3 6 21 4 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_22 : EvenSquareSearch.layer 3 6 22 4 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_23 : EvenSquareSearch.layer 3 6 23 5 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_24 : EvenSquareSearch.layer 3 6 24 5 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_25 : EvenSquareSearch.layer 3 6 25 6 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_26 : EvenSquareSearch.layer 3 6 26 6 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_27 : EvenSquareSearch.layer 3 6 27 7 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer36_28 : EvenSquareSearch.layer 3 6 28 7 10 t36 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_29_6_33 : piece 3 6 29 8 10 t36 2500000000 6 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_29_6_36 : piece 3 6 29 8 10 t36 2500000000 6 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_29_6_63 : piece 3 6 29 8 10 t36 2500000000 6 63 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_29_6_66 : piece 3 6 29 8 10 t36 2500000000 6 66 = true := by decide +kernel
theorem layer36_29 : EvenSquareSearch.layer 3 6 29 8 10 t36 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 3) (depth := 6) piece36_29_6_33 piece36_29_6_36) (joinPiece (w := 6) (depth := 6) piece36_29_6_63 piece36_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_30_6_33 : piece 3 6 30 8 10 t36 2500000000 6 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_30_6_36 : piece 3 6 30 8 10 t36 2500000000 6 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_30_6_63 : piece 3 6 30 8 10 t36 2500000000 6 63 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece36_30_6_66 : piece 3 6 30 8 10 t36 2500000000 6 66 = true := by decide +kernel
theorem layer36_30 : EvenSquareSearch.layer 3 6 30 8 10 t36 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 3) (depth := 6) piece36_30_6_33 piece36_30_6_36) (joinPiece (w := 6) (depth := 6) piece36_30_6_63 piece36_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index36 : TwoDigitEven.residueArray 3 6 6 = t36 := by decide +kernel
theorem cover36 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 3 6 L (width 3 6 L) (suffix 3 6 L) = true := by
  interval_cases L
  · exact layer36_1
  · exact layer36_2
  · exact layer36_3
  · exact layer36_4
  · exact layer36_5
  · exact layer36_6
  · exact layer36_7
  · exact layer36_8
  · exact layer36_9
  · change EvenSquareSearch.layer 3 6 10 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_10
  · change EvenSquareSearch.layer 3 6 11 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_11
  · change EvenSquareSearch.layer 3 6 12 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_12
  · change EvenSquareSearch.layer 3 6 13 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_13
  · change EvenSquareSearch.layer 3 6 14 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_14
  · change EvenSquareSearch.layer 3 6 15 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_15
  · change EvenSquareSearch.layer 3 6 16 1 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_16
  · change EvenSquareSearch.layer 3 6 17 2 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_17
  · change EvenSquareSearch.layer 3 6 18 2 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_18
  · change EvenSquareSearch.layer 3 6 19 3 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_19
  · change EvenSquareSearch.layer 3 6 20 3 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_20
  · change EvenSquareSearch.layer 3 6 21 4 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_21
  · change EvenSquareSearch.layer 3 6 22 4 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_22
  · change EvenSquareSearch.layer 3 6 23 5 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_23
  · change EvenSquareSearch.layer 3 6 24 5 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_24
  · change EvenSquareSearch.layer 3 6 25 6 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_25
  · change EvenSquareSearch.layer 3 6 26 6 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_26
  · change EvenSquareSearch.layer 3 6 27 7 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_27
  · change EvenSquareSearch.layer 3 6 28 7 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_28
  · change EvenSquareSearch.layer 3 6 29 8 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_29
  · change EvenSquareSearch.layer 3 6 30 8 10 (TwoDigitEven.residueArray 3 6 6) 2500000000 = true
    rw [index36]
    exact layer36_30
end EvenSquareFront

namespace EvenSquareFacts
def t45 : Array Nat := #[10743112,11045612,14269038,22920612,24168462,44693462,51756888,55204388,60829388,63230962,72494038,77744038,97631888,139579388,145506888,151670612,153881888,158618112,197255962,205005962,205306538,208006888,211769038,214868112,222193462,223329388,231418462,235420612,260730962,264269038,274168462,313230962,322494038,327744038,352079388,386045612,407295612,410131888,416993112,423545612,430204388,435829388,447255962,451454388,455005962,461769038,466381888,467704388,470556538,471081538,471118112,472193462,479493112,481418462,510730962,519693462,527368112,573243112,597494038,614256888,626943462,635743112,676756888,678331538,682980962,720556538,721081538,722631888,724755962,730005962,749168462,769693462,770506888,778881888,782295612,783618112,798545612,814170612,819795612,826454388,833006888,839868112,842704388,844519038,846668462,847494038,863954388,876943462,880480962,897920612,898056538,928331538,932980962,947193462,956418462,974755962,980005962,999168462,1000244038,1014579388,1026670612,1035131888,1041993112,1042019038,1053918462,1054443462,1091381888,1094519038,1096118112,1096668462,1098329388,1104493112,1110420612,1130480962,1148056538,1152368112,1189170612,1194795612,1195556538,1196081538,1197193462,1198243112,1206418462,1207980962,1227079388,1238954388,1239256888,1249755962,1250244038,1260743112,1261045612,1272920612,1292019038,1293581538,1301756888,1302806538,1303918462,1304443462,1305204388,1310829388,1347631888,1351943462,1369519038,1389579388,1395506888,1401670612,1403331538,1403881888,1405480962,1408618112,1445556538,1446081538,1457980962,1458006888,1464868112,1473329388,1485420612,1499755962,1500831538,1519994038,1525244038,1543581538,1552806538,1567019038,1571668462,1601943462,1602079388,1619519038,1623056538,1636045612,1652505962,1653331538,1655480962,1657295612,1660131888,1666993112,1673545612,1680204388,1685829388,1701454388,1716381888,1717704388,1721118112,1729493112,1730306538,1750831538,1769994038,1775244038,1777368112,1778918462,1779443462,1817019038,1821668462,1823243112,1864256888,1873056538,1885743112,1902505962,1926756888,1972631888,1980306538,1989269038,2018581538,2020506888,2027806538,2028881888,2028918462,2029443462,2032295612,2033618112,2038230962,2044994038,2048545612,2052744038,2064170612,2069795612,2076454388,2083006888,2089868112,2092704388,2113954388,2147920612,2172255962,2177505962,2186769038,2225831538,2235730962,2239269038,2264579388,2268581538,2276670612,2277806538,2285131888,2288230962,2291993112,2294693462,2294994038,2302744038,2341381888,2346118112,2348329388,2354493112,2360420612,2402368112,2422255962,2427505962,2436769038,2439170612,2444795612,2448243112,2455306538,2475831538,2477079388,2485730962,2488954388,2489256888]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_1 : EvenSquareSearch.layer 4 5 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_2 : EvenSquareSearch.layer 4 5 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_3 : EvenSquareSearch.layer 4 5 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_4 : EvenSquareSearch.layer 4 5 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_5 : EvenSquareSearch.layer 4 5 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_6 : EvenSquareSearch.layer 4 5 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_7 : EvenSquareSearch.layer 4 5 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_8 : EvenSquareSearch.layer 4 5 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_9 : EvenSquareSearch.layer 4 5 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_10 : EvenSquareSearch.layer 4 5 10 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_11 : EvenSquareSearch.layer 4 5 11 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_12 : EvenSquareSearch.layer 4 5 12 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_13 : EvenSquareSearch.layer 4 5 13 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_14 : EvenSquareSearch.layer 4 5 14 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_15 : EvenSquareSearch.layer 4 5 15 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_16 : EvenSquareSearch.layer 4 5 16 1 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_17 : EvenSquareSearch.layer 4 5 17 2 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_18 : EvenSquareSearch.layer 4 5 18 2 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_19 : EvenSquareSearch.layer 4 5 19 3 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_20 : EvenSquareSearch.layer 4 5 20 3 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_21 : EvenSquareSearch.layer 4 5 21 4 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_22 : EvenSquareSearch.layer 4 5 22 4 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_23 : EvenSquareSearch.layer 4 5 23 5 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_24 : EvenSquareSearch.layer 4 5 24 5 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_25 : EvenSquareSearch.layer 4 5 25 6 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_26 : EvenSquareSearch.layer 4 5 26 6 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_27 : EvenSquareSearch.layer 4 5 27 7 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer45_28 : EvenSquareSearch.layer 4 5 28 7 10 t45 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_29_6_44 : piece 4 5 29 8 10 t45 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_29_6_45 : piece 4 5 29 8 10 t45 2500000000 6 45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_29_6_54 : piece 4 5 29 8 10 t45 2500000000 6 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_29_6_55 : piece 4 5 29 8 10 t45 2500000000 6 55 = true := by decide +kernel
theorem layer45_29 : EvenSquareSearch.layer 4 5 29 8 10 t45 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece45_29_6_44 piece45_29_6_45) (joinPiece (w := 5) (depth := 6) piece45_29_6_54 piece45_29_6_55))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_30_6_44 : piece 4 5 30 8 10 t45 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_30_6_45 : piece 4 5 30 8 10 t45 2500000000 6 45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_30_6_54 : piece 4 5 30 8 10 t45 2500000000 6 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece45_30_6_55 : piece 4 5 30 8 10 t45 2500000000 6 55 = true := by decide +kernel
theorem layer45_30 : EvenSquareSearch.layer 4 5 30 8 10 t45 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece45_30_6_44 piece45_30_6_45) (joinPiece (w := 5) (depth := 6) piece45_30_6_54 piece45_30_6_55))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index45 : TwoDigitEven.residueArray 4 5 6 = t45 := by decide +kernel
theorem cover45 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 4 5 L (width 4 5 L) (suffix 4 5 L) = true := by
  interval_cases L
  · exact layer45_1
  · exact layer45_2
  · exact layer45_3
  · exact layer45_4
  · exact layer45_5
  · exact layer45_6
  · exact layer45_7
  · exact layer45_8
  · exact layer45_9
  · change EvenSquareSearch.layer 4 5 10 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_10
  · change EvenSquareSearch.layer 4 5 11 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_11
  · change EvenSquareSearch.layer 4 5 12 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_12
  · change EvenSquareSearch.layer 4 5 13 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_13
  · change EvenSquareSearch.layer 4 5 14 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_14
  · change EvenSquareSearch.layer 4 5 15 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_15
  · change EvenSquareSearch.layer 4 5 16 1 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_16
  · change EvenSquareSearch.layer 4 5 17 2 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_17
  · change EvenSquareSearch.layer 4 5 18 2 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_18
  · change EvenSquareSearch.layer 4 5 19 3 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_19
  · change EvenSquareSearch.layer 4 5 20 3 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_20
  · change EvenSquareSearch.layer 4 5 21 4 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_21
  · change EvenSquareSearch.layer 4 5 22 4 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_22
  · change EvenSquareSearch.layer 4 5 23 5 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_23
  · change EvenSquareSearch.layer 4 5 24 5 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_24
  · change EvenSquareSearch.layer 4 5 25 6 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_25
  · change EvenSquareSearch.layer 4 5 26 6 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_26
  · change EvenSquareSearch.layer 4 5 27 7 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_27
  · change EvenSquareSearch.layer 4 5 28 7 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_28
  · change EvenSquareSearch.layer 4 5 29 8 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_29
  · change EvenSquareSearch.layer 4 5 30 8 10 (TwoDigitEven.residueArray 4 5 6) 2500000000 = true
    rw [index45]
    exact layer45_30
end EvenSquareFront

namespace EvenSquareFacts
def t46 : Array Nat := #[163238,8509092,9044592,10663238,17469592,17858238,19525738,29259092,29969592,33920738,34524262,42205408,46134092,61365908,69615908,73990908,82794592,84025738,94336762,99024262,101009092,104836762,111759092,114525738,115955408,116808238,122858238,129524262,137641762,142469592,147884092,154969592,163286762,164129262,169420738,173719592,186219592,196544592,204259092,205975738,220974262,221134092,221213238,221808238,229705408,231713238,242641762,250370738,255384092,263634092,268286762,270294592,277115908,278191762,278865908,294024262,295740908,298719592,299629262,303455408,306308238,307358238,311219592,313240908,313780408,321544592,326213238,326280408,333509092,336713238,338920738,345370738,354705408,380579262,383191762,385474262,385870738,395163238,395294592,398990908,411308238,412358238,415974262,416490908,426009092,428455408,430384092,436759092,438634092,438780408,451280408,455663238,469129262,470030408,472884092,474420738,475579262,480474262,480870738,482530408,486365908,489336762,494615908,500163238,508509092,509044592,515475738,516079262,517858238,529259092,533920738,534524262,538691762,542205408,546134092,560663238,582794592,594336762,595030408,599024262,602115908,604629262,607530408,611079262,611759092,615955408,622858238,623786762,629524262,634025738,634044592,637641762,638240908,642469592,643691762,647884092,654969592,664129262,664525738,667205408,669420738,703865908,707794592,720740908,720974262,721213238,728786762,729025738,740955408,741490908,742641762,750370738,755384092,755975738,763634092,767469592,777115908,779969592,781713238,798719592,799629262,806308238,807358238,811219592,811365908,813240908,819615908,820475738,821544592,823990908,826213238,827141762,828191762,833509092,838920738,845370738,850975738,851009092,854705408,880579262,885870738,886713238,895294592,911308238,912358238,916490908,923719592,928455408,932141762,933191762,936219592,936759092,938780408,945163238,946544592,949836762,951280408,954259092,955663238,969129262,969525738,971134092,972884092,974420738,975579262,979705408,980870738,986365908,994615908,1015475738,1016079262,1020294592,1028865908,1030474262,1038691762,1045740908,1050163238,1053455408,1054836762,1060663238,1063780408,1066808238,1067858238,1076280408,1095030408,1102115908,1104629262,1107530408,1111079262,1113286762,1123786762,1134025738,1134044592,1138240908,1143691762,1148990908,1149024262,1164525738,1167205408,1171808238,1172858238,1176009092,1179524262,1180384092,1188634092,1203865908,1207794592,1218286762,1220030408,1220740908,1228786762,1229025738,1232530408,1240955408,1241490908,1244024262,1255975738,1258509092,1259044592,1267469592,1270974262,1271213238,1279259092,1279969592,1281713238,1292205408,1296134092,1311365908,1319615908,1320475738,1323990908,1327141762,1328191762,1332794592,1335474262,1350975738,1351009092,1356308238,1361759092,1365955408,1365974262,1376213238,1386713238,1388920738,1392469592,1395370738,1397884092,1404969592,1423719592,1432141762,1433191762,1436219592,1439336762,1445163238,1446544592,1449836762,1454259092,1461308238,1469525738,1471134092,1479705408,1483920738,1484524262,1505384092,1513634092,1519129262,1520294592,1524420738,1525579262,1527115908,1528865908,1530474262,1530870738,1544336762,1545740908,1548719592,1550163238,1553455408,1554836762,1561219592,1563240908,1563780408,1566808238,1567858238,1571544592,1576280408,1583509092,1587641762,1588691762,1604705408,1613286762,1614129262,1619420738,1645294592,1648990908,1649024262,1654629262,1661079262,1666490908,1671808238,1672858238,1673786762,1676009092,1678455408,1679524262,1680384092,1686759092,1688634092,1688780408,1692641762,1693691762,1700370738,1701280408,1718286762,1720030408,1722884092,1732530408,1736365908,1744024262,1744615908,1749629262,1757358238,1758509092,1759044592,1770974262,1771213238,1778786762,1779025738,1779259092,1792205408,1796134092,1830579262,1832794592,1835474262,1835870738,1845030408,1852115908,1856308238,1857530408,1861759092,1862358238,1865955408,1865974262,1870475738,1876213238,1877141762,1884044592,1888240908,1888920738,1892469592,1895370738,1897884092,1900975738,1904969592,1905663238,1917205408,1939336762,1953865908,1957794592,1961308238,1965475738,1966079262,1970740908,1982141762,1983920738,1984524262,1990955408,1991490908,1999836762,2005384092,2010663238,2013634092,2017469592,2019129262,2019525738,2024420738,2025579262,2027115908,2029969592,2030870738,2044336762,2048719592,2061219592,2061365908,2063240908,2069615908,2071544592,2073990908,2083509092,2084025738,2087641762,2088691762,2101009092,2104705408,2104836762,2114129262,2114525738,2116808238,2119420738,2145294592,2154629262,2161079262,2163286762,2166490908,2173719592,2173786762,2178455408,2186219592,2186759092,2188780408,2192641762,2193691762,2196544592,2200370738,2201280408,2204259092,2205975738,2221134092,2221808238,2222884092,2229705408,2231713238,2236365908,2244615908,2249629262,2257358238,2268286762,2270294592,2278191762,2278786762,2278865908,2279025738,2294024262,2295740908,2303455408,2313780408,2326280408,2330579262,2335870738,2336713238,2345030408,2352115908,2357530408,2362358238,2370475738,2377141762,2383191762,2384044592,2385474262,2388240908,2395163238,2398990908,2400975738,2405663238,2415974262,2417205408,2426009092,2430384092,2438634092,2453865908,2457794592,2465475738,2466079262,2470030408,2470740908,2480474262,2482141762,2482530408,2489336762,2490955408,2491490908,2499836762]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_1 : EvenSquareSearch.layer 4 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_2 : EvenSquareSearch.layer 4 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_3 : EvenSquareSearch.layer 4 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_4 : EvenSquareSearch.layer 4 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_5 : EvenSquareSearch.layer 4 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_6 : EvenSquareSearch.layer 4 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_7 : EvenSquareSearch.layer 4 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_8 : EvenSquareSearch.layer 4 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_9 : EvenSquareSearch.layer 4 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_10 : EvenSquareSearch.layer 4 6 10 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_11 : EvenSquareSearch.layer 4 6 11 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_12 : EvenSquareSearch.layer 4 6 12 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_13 : EvenSquareSearch.layer 4 6 13 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_14 : EvenSquareSearch.layer 4 6 14 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_15 : EvenSquareSearch.layer 4 6 15 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_16 : EvenSquareSearch.layer 4 6 16 1 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_17 : EvenSquareSearch.layer 4 6 17 2 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_18 : EvenSquareSearch.layer 4 6 18 2 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_19 : EvenSquareSearch.layer 4 6 19 3 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_20 : EvenSquareSearch.layer 4 6 20 3 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_21 : EvenSquareSearch.layer 4 6 21 4 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_22 : EvenSquareSearch.layer 4 6 22 4 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_23 : EvenSquareSearch.layer 4 6 23 5 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_24 : EvenSquareSearch.layer 4 6 24 5 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_25 : EvenSquareSearch.layer 4 6 25 6 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_26 : EvenSquareSearch.layer 4 6 26 6 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_27 : EvenSquareSearch.layer 4 6 27 7 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer46_28 : EvenSquareSearch.layer 4 6 28 7 10 t46 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_29_6_44 : piece 4 6 29 8 10 t46 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_29_6_46 : piece 4 6 29 8 10 t46 2500000000 6 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_29_6_64 : piece 4 6 29 8 10 t46 2500000000 6 64 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_29_6_66 : piece 4 6 29 8 10 t46 2500000000 6 66 = true := by decide +kernel
theorem layer46_29 : EvenSquareSearch.layer 4 6 29 8 10 t46 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece46_29_6_44 piece46_29_6_46) (joinPiece (w := 6) (depth := 6) piece46_29_6_64 piece46_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_30_6_44 : piece 4 6 30 8 10 t46 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_30_6_46 : piece 4 6 30 8 10 t46 2500000000 6 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_30_6_64 : piece 4 6 30 8 10 t46 2500000000 6 64 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece46_30_6_66 : piece 4 6 30 8 10 t46 2500000000 6 66 = true := by decide +kernel
theorem layer46_30 : EvenSquareSearch.layer 4 6 30 8 10 t46 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece46_30_6_44 piece46_30_6_46) (joinPiece (w := 6) (depth := 6) piece46_30_6_64 piece46_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index46 : TwoDigitEven.residueArray 4 6 6 = t46 := by decide +kernel
theorem cover46 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 4 6 L (width 4 6 L) (suffix 4 6 L) = true := by
  interval_cases L
  · exact layer46_1
  · exact layer46_2
  · exact layer46_3
  · exact layer46_4
  · exact layer46_5
  · exact layer46_6
  · exact layer46_7
  · exact layer46_8
  · exact layer46_9
  · change EvenSquareSearch.layer 4 6 10 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_10
  · change EvenSquareSearch.layer 4 6 11 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_11
  · change EvenSquareSearch.layer 4 6 12 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_12
  · change EvenSquareSearch.layer 4 6 13 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_13
  · change EvenSquareSearch.layer 4 6 14 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_14
  · change EvenSquareSearch.layer 4 6 15 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_15
  · change EvenSquareSearch.layer 4 6 16 1 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_16
  · change EvenSquareSearch.layer 4 6 17 2 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_17
  · change EvenSquareSearch.layer 4 6 18 2 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_18
  · change EvenSquareSearch.layer 4 6 19 3 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_19
  · change EvenSquareSearch.layer 4 6 20 3 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_20
  · change EvenSquareSearch.layer 4 6 21 4 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_21
  · change EvenSquareSearch.layer 4 6 22 4 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_22
  · change EvenSquareSearch.layer 4 6 23 5 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_23
  · change EvenSquareSearch.layer 4 6 24 5 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_24
  · change EvenSquareSearch.layer 4 6 25 6 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_25
  · change EvenSquareSearch.layer 4 6 26 6 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_26
  · change EvenSquareSearch.layer 4 6 27 7 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_27
  · change EvenSquareSearch.layer 4 6 28 7 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_28
  · change EvenSquareSearch.layer 4 6 29 8 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_29
  · change EvenSquareSearch.layer 4 6 30 8 10 (TwoDigitEven.residueArray 4 6 6) 2500000000 = true
    rw [index46]
    exact layer46_30
end EvenSquareFront

namespace EvenSquareFacts
def t47 : Array Nat := #[3923962,58065088,74651038,76815088,89667412,97963538,101111462,105809912,130463538,152138538,166286462,171423962,174082588,175440088,198786462,214667412,223888538,226213538,232151038,235684912,239707588,252207588,254434912,258713538,258901038,262059912,269326038,272861462,293309912,294536462,299082588,308611462,311542412,324042412,327036462,331690088,333598962,338417412,362940088,364707588,370565088,377207588,388173962,389315088,407151038,416401038,422832588,422963538,436542412,436826038,449042412,449559912,455463538,463417412,477138538,480673962,491286462,517848962,519190088,523786462,547832588,548184912,551213538,566098962,566934912,583713538,591401038,597861462,619536462,619638538,633611462,648888538,652036462,653576038,655673962,683065088,701815088,702167412,730809912,746076038,750348962,786582588,800440088,800957588,805361462,813457588,824651038,827167412,828923962,860684912,872792412,879434912,885292412,887059912,911582588,918309912,921076038,921423962,925957588,938457588,944638538,950917412,956690088,973888538,987940088,995565088,997792412,999651038,1008901038,1010292412,1014315088,1035332588,1058611462,1074559912,1075917412,1094326038,1096423962,1116388538,1130361462,1138173962,1144190088,1157151038,1158598962,1160332588,1173184912,1183901038,1186826038,1191934912,1308065088,1313173962,1316098962,1326815088,1339667412,1341401038,1342848962,1355809912,1361826038,1369638538,1383611462,1403576038,1405673962,1424082588,1425440088,1441388538,1464667412,1485684912,1489707588,1491098962,1500348962,1502207588,1504434912,1512059912,1526111462,1543309912,1549082588,1555361462,1561542412,1574042412,1578576038,1578923962,1581690088,1588417412,1612940088,1614707588,1620565088,1627207588,1639315088,1671076038,1672832588,1675348962,1686542412,1694638538,1699042412,1699559912,1713417412,1749651038,1753923962,1769190088,1797832588,1798184912,1816934912,1844326038,1846423962,1847963538,1851111462,1866388538,1880361462,1880463538,1902138538,1908598962,1916286462,1933065088,1933901038,1948786462,1951815088,1952167412,1976213538,1980809912,1982151038,2008713538,2019326038,2022861462,2036582588,2044536462,2050440088,2050957588,2063173962,2063457588,2077036462,2077167412,2083598962,2092848962,2110684912,2111826038,2122792412,2129434912,2135292412,2137059912,2161582588,2166401038,2168309912,2172963538,2175957588,2188457588,2191388538,2200917412,2205463538,2206690088,2227138538,2230673962,2237940088,2241098962,2241286462,2245565088,2247792412,2260292412,2264315088,2267848962,2273786462,2276111462,2285332588,2301213538,2324559912,2325917412,2328576038,2333713538,2347861462,2369536462,2394190088,2398888538,2402036462,2410332588,2423184912,2425348962,2441934912,2496076038]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_1 : EvenSquareSearch.layer 4 7 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_2 : EvenSquareSearch.layer 4 7 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_3 : EvenSquareSearch.layer 4 7 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_4 : EvenSquareSearch.layer 4 7 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_5 : EvenSquareSearch.layer 4 7 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_6 : EvenSquareSearch.layer 4 7 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_7 : EvenSquareSearch.layer 4 7 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_8 : EvenSquareSearch.layer 4 7 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_9 : EvenSquareSearch.layer 4 7 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_10 : EvenSquareSearch.layer 4 7 10 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_11 : EvenSquareSearch.layer 4 7 11 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_12 : EvenSquareSearch.layer 4 7 12 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_13 : EvenSquareSearch.layer 4 7 13 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_14 : EvenSquareSearch.layer 4 7 14 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_15 : EvenSquareSearch.layer 4 7 15 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_16 : EvenSquareSearch.layer 4 7 16 1 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_17 : EvenSquareSearch.layer 4 7 17 2 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_18 : EvenSquareSearch.layer 4 7 18 2 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_19 : EvenSquareSearch.layer 4 7 19 3 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_20 : EvenSquareSearch.layer 4 7 20 3 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_21 : EvenSquareSearch.layer 4 7 21 4 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_22 : EvenSquareSearch.layer 4 7 22 4 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_23 : EvenSquareSearch.layer 4 7 23 5 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_24 : EvenSquareSearch.layer 4 7 24 5 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_25 : EvenSquareSearch.layer 4 7 25 6 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_26 : EvenSquareSearch.layer 4 7 26 6 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_27 : EvenSquareSearch.layer 4 7 27 7 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer47_28 : EvenSquareSearch.layer 4 7 28 7 10 t47 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_29_6_44 : piece 4 7 29 8 10 t47 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_29_6_47 : piece 4 7 29 8 10 t47 2500000000 6 47 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_29_6_74 : piece 4 7 29 8 10 t47 2500000000 6 74 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_29_6_77 : piece 4 7 29 8 10 t47 2500000000 6 77 = true := by decide +kernel
theorem layer47_29 : EvenSquareSearch.layer 4 7 29 8 10 t47 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece47_29_6_44 piece47_29_6_47) (joinPiece (w := 7) (depth := 6) piece47_29_6_74 piece47_29_6_77))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_30_6_44 : piece 4 7 30 8 10 t47 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_30_6_47 : piece 4 7 30 8 10 t47 2500000000 6 47 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_30_6_74 : piece 4 7 30 8 10 t47 2500000000 6 74 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece47_30_6_77 : piece 4 7 30 8 10 t47 2500000000 6 77 = true := by decide +kernel
theorem layer47_30 : EvenSquareSearch.layer 4 7 30 8 10 t47 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece47_30_6_44 piece47_30_6_47) (joinPiece (w := 7) (depth := 6) piece47_30_6_74 piece47_30_6_77))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index47 : TwoDigitEven.residueArray 4 7 6 = t47 := by decide +kernel
theorem cover47 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 4 7 L (width 4 7 L) (suffix 4 7 L) = true := by
  interval_cases L
  · exact layer47_1
  · exact layer47_2
  · exact layer47_3
  · exact layer47_4
  · exact layer47_5
  · exact layer47_6
  · exact layer47_7
  · exact layer47_8
  · exact layer47_9
  · change EvenSquareSearch.layer 4 7 10 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_10
  · change EvenSquareSearch.layer 4 7 11 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_11
  · change EvenSquareSearch.layer 4 7 12 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_12
  · change EvenSquareSearch.layer 4 7 13 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_13
  · change EvenSquareSearch.layer 4 7 14 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_14
  · change EvenSquareSearch.layer 4 7 15 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_15
  · change EvenSquareSearch.layer 4 7 16 1 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_16
  · change EvenSquareSearch.layer 4 7 17 2 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_17
  · change EvenSquareSearch.layer 4 7 18 2 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_18
  · change EvenSquareSearch.layer 4 7 19 3 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_19
  · change EvenSquareSearch.layer 4 7 20 3 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_20
  · change EvenSquareSearch.layer 4 7 21 4 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_21
  · change EvenSquareSearch.layer 4 7 22 4 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_22
  · change EvenSquareSearch.layer 4 7 23 5 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_23
  · change EvenSquareSearch.layer 4 7 24 5 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_24
  · change EvenSquareSearch.layer 4 7 25 6 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_25
  · change EvenSquareSearch.layer 4 7 26 6 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_26
  · change EvenSquareSearch.layer 4 7 27 7 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_27
  · change EvenSquareSearch.layer 4 7 28 7 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_28
  · change EvenSquareSearch.layer 4 7 29 8 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_29
  · change EvenSquareSearch.layer 4 7 30 8 10 (TwoDigitEven.residueArray 4 7 6) 2500000000 = true
    rw [index47]
    exact layer47_30
end EvenSquareFront

namespace EvenSquareFacts
def t48 : Array Nat := #[4486478,8261022,11413522,14414522,24414522,37351022,38202022,41485478,41638978,44585478,48361022,48514522,51485478,52648978,58361022,59923522,62648978,75585478,80104522,90104522,91076478,98261022,102995478,108261022,128202022,128351022,132638978,138202022,147586478,163292022,163486478,165176478,170897978,173292022,175176478,180104522,180797978,180897978,189261022,199261022,199514522,202548978,206451022,218923522,226807978,236807978,246004522,250076478,263292022,264192022,265176478,265414522,265823522,270797978,270897978,280797978,289261022,289514522,296451022,298586478,299514522,306451022,314486478,320102022,324176478,326807978,327707978,331104522,334176478,343995478,353995478,354192022,363192022,364192022,387451022,397451022,400738978,410102022,412995478,417707978,419102022,420102022,421104522,424176478,424823522,426513522,426707978,427707978,431104522,436513522,438351022,442413522,442638978,443995478,452413522,457361022,457586478,461648978,467361022,471648978,473486478,478895478,482292022,487004522,487451022,489897978,497004522,509895478,512548978,526513522,542413522,545807978,556004522,557361022,561648978,568895478,572292022,575823522,578895478,579897978,582292022,585513522,587004522,589897978,595513522,601413522,603548978,610485478,611413522,614414522,629202022,634585478,635807978,641485478,644585478,645807978,648361022,649923522,652648978,659923522,673192022,681076478,685513522,691076478,693548978,698261022,700485478,701413522,703548978,710485478,710738978,719202022,728202022,729102022,729202022,734585478,734823522,736707978,749923522,771797978,781076478,801738978,808923522,818923522,819895478,840076478,847351022,850076478,851638978,855414522,858514522,861797978,865414522,870797978,871797978,885585478,888586478,889514522,891738978,896451022,898586478,901738978,904486478,908923522,914486478,924414522,937351022,940076478,941638978,947351022,948514522,951485478,951638978,954192022,955414522,958361022,958514522,962648978,975585478,985585478,988586478,990104522,1002995478,1004486478,1008261022,1010102022,1012995478,1017707978,1021104522,1028351022,1032638978,1038202022,1038351022,1042638978,1047586478,1057586478,1063486478,1073292022,1073486478,1075176478,1080104522,1080897978,1090104522,1099261022,1102548978,1102995478,1112548978,1128351022,1132638978,1136807978,1146004522,1147586478,1156004522,1163292022,1163486478,1165176478,1165823522,1168895478,1170897978,1172292022,1173292022,1175176478,1175823522,1179897978,1180797978,1180897978,1189261022,1199261022,1199514522,1202548978,1206451022,1226807978,1234176478,1235807978,1236807978,1246004522,1253995478,1263192022,1264192022,1265823522,1273192022,1293548978,1297451022,1300485478,1300738978,1310738978,1319102022,1319202022,1320102022,1324176478,1324823522,1326707978,1327707978,1329102022,1331104522,1334176478,1334823522,1336513522,1336707978,1343995478,1352413522,1353995478,1363192022,1367361022,1371648978,1387451022,1397004522,1397451022,1400738978,1409895478,1419102022,1419895478,1424823522,1426513522,1426707978,1436513522,1442413522,1452413522,1457361022,1461648978,1461797978,1467361022,1471648978,1478895478,1482292022,1487004522,1489897978,1491738978,1495513522,1497004522,1509895478,1511413522,1514414522,1524414522,1537351022,1541485478,1541638978,1544585478,1545807978,1548361022,1548514522,1551485478,1552648978,1558361022,1559923522,1562648978,1575585478,1585513522,1591076478,1595513522,1598261022,1601413522,1603548978,1608261022,1610485478,1611413522,1614414522,1628202022,1629202022,1634585478,1638202022,1641485478,1644585478,1648361022,1649923522,1652648978,1659923522,1680104522,1681076478,1691076478,1698261022,1718923522,1728202022,1750076478,1763292022,1765176478,1765414522,1770797978,1770897978,1771797978,1780797978,1789261022,1789514522,1796451022,1798586478,1799514522,1801738978,1806451022,1808923522,1814486478,1818923522,1826807978,1840076478,1847351022,1850076478,1851638978,1854192022,1855414522,1858514522,1864192022,1865414522,1870797978,1885585478,1888586478,1889514522,1896451022,1898586478,1904486478,1910102022,1912995478,1914486478,1917707978,1920102022,1921104522,1924176478,1927707978,1931104522,1938351022,1942638978,1943995478,1954192022,1957586478,1973486478,1987451022,1990104522,2002995478,2010102022,2012548978,2012995478,2017707978,2021104522,2026513522,2028351022,2032638978,2038351022,2042413522,2042638978,2047586478,2056004522,2057361022,2057586478,2061648978,2063486478,2068895478,2072292022,2073292022,2073486478,2075176478,2075823522,2078895478,2079897978,2080897978,2082292022,2087004522,2089897978,2099261022,2102548978,2112548978,2135807978,2136807978,2145807978,2146004522,2156004522,2165823522,2168895478,2172292022,2173192022,2175823522,2179897978,2185513522,2193548978,2200485478,2201413522,2203548978,2210485478,2210738978,2219202022,2229102022,2229202022,2234176478,2234585478,2234823522,2235807978,2236707978,2249923522,2253995478,2263192022,2273192022,2281076478,2293548978,2297451022,2300485478,2300738978,2310738978,2319102022,2319202022,2319895478,2324823522,2326707978,2329102022,2334823522,2336513522,2336707978,2352413522,2361797978,2367361022,2371648978,2371797978,2391738978,2397004522,2401738978,2408923522,2409895478,2419895478,2424414522,2437351022,2440076478,2441638978,2447351022,2448514522,2451485478,2451638978,2455414522,2458361022,2458514522,2461797978,2462648978,2475585478,2485585478,2488586478,2491738978,2495513522]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_1 : EvenSquareSearch.layer 4 8 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_2 : EvenSquareSearch.layer 4 8 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_3 : EvenSquareSearch.layer 4 8 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_4 : EvenSquareSearch.layer 4 8 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_5 : EvenSquareSearch.layer 4 8 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_6 : EvenSquareSearch.layer 4 8 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_7 : EvenSquareSearch.layer 4 8 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_8 : EvenSquareSearch.layer 4 8 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_9 : EvenSquareSearch.layer 4 8 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_10 : EvenSquareSearch.layer 4 8 10 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_11 : EvenSquareSearch.layer 4 8 11 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_12 : EvenSquareSearch.layer 4 8 12 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_13 : EvenSquareSearch.layer 4 8 13 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_14 : EvenSquareSearch.layer 4 8 14 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_15 : EvenSquareSearch.layer 4 8 15 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_16 : EvenSquareSearch.layer 4 8 16 1 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_17 : EvenSquareSearch.layer 4 8 17 2 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_18 : EvenSquareSearch.layer 4 8 18 2 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_19 : EvenSquareSearch.layer 4 8 19 3 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_20 : EvenSquareSearch.layer 4 8 20 3 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_21 : EvenSquareSearch.layer 4 8 21 4 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_22 : EvenSquareSearch.layer 4 8 22 4 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_23 : EvenSquareSearch.layer 4 8 23 5 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_24 : EvenSquareSearch.layer 4 8 24 5 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_25 : EvenSquareSearch.layer 4 8 25 6 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_26 : EvenSquareSearch.layer 4 8 26 6 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_27 : EvenSquareSearch.layer 4 8 27 7 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer48_28 : EvenSquareSearch.layer 4 8 28 7 10 t48 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_29_6_44 : piece 4 8 29 8 10 t48 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_29_6_48 : piece 4 8 29 8 10 t48 2500000000 6 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_29_6_84 : piece 4 8 29 8 10 t48 2500000000 6 84 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_29_6_88 : piece 4 8 29 8 10 t48 2500000000 6 88 = true := by decide +kernel
theorem layer48_29 : EvenSquareSearch.layer 4 8 29 8 10 t48 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece48_29_6_44 piece48_29_6_48) (joinPiece (w := 8) (depth := 6) piece48_29_6_84 piece48_29_6_88))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_30_6_44 : piece 4 8 30 8 10 t48 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_30_6_48 : piece 4 8 30 8 10 t48 2500000000 6 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_30_6_84 : piece 4 8 30 8 10 t48 2500000000 6 84 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece48_30_6_88 : piece 4 8 30 8 10 t48 2500000000 6 88 = true := by decide +kernel
theorem layer48_30 : EvenSquareSearch.layer 4 8 30 8 10 t48 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece48_30_6_44 piece48_30_6_48) (joinPiece (w := 8) (depth := 6) piece48_30_6_84 piece48_30_6_88))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index48 : TwoDigitEven.residueArray 4 8 6 = t48 := by decide +kernel
theorem cover48 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 4 8 L (width 4 8 L) (suffix 4 8 L) = true := by
  interval_cases L
  · exact layer48_1
  · exact layer48_2
  · exact layer48_3
  · exact layer48_4
  · exact layer48_5
  · exact layer48_6
  · exact layer48_7
  · exact layer48_8
  · exact layer48_9
  · change EvenSquareSearch.layer 4 8 10 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_10
  · change EvenSquareSearch.layer 4 8 11 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_11
  · change EvenSquareSearch.layer 4 8 12 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_12
  · change EvenSquareSearch.layer 4 8 13 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_13
  · change EvenSquareSearch.layer 4 8 14 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_14
  · change EvenSquareSearch.layer 4 8 15 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_15
  · change EvenSquareSearch.layer 4 8 16 1 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_16
  · change EvenSquareSearch.layer 4 8 17 2 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_17
  · change EvenSquareSearch.layer 4 8 18 2 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_18
  · change EvenSquareSearch.layer 4 8 19 3 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_19
  · change EvenSquareSearch.layer 4 8 20 3 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_20
  · change EvenSquareSearch.layer 4 8 21 4 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_21
  · change EvenSquareSearch.layer 4 8 22 4 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_22
  · change EvenSquareSearch.layer 4 8 23 5 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_23
  · change EvenSquareSearch.layer 4 8 24 5 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_24
  · change EvenSquareSearch.layer 4 8 25 6 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_25
  · change EvenSquareSearch.layer 4 8 26 6 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_26
  · change EvenSquareSearch.layer 4 8 27 7 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_27
  · change EvenSquareSearch.layer 4 8 28 7 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_28
  · change EvenSquareSearch.layer 4 8 29 8 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_29
  · change EvenSquareSearch.layer 4 8 30 8 10 (TwoDigitEven.residueArray 4 8 6) 2500000000 = true
    rw [index48]
    exact layer48_30
end EvenSquareFront

namespace EvenSquareFacts
def t49 : Array Nat := #[10600212,16723038,22160538,29112712,29350212,42964462,48774788,49737712,57475212,64348038,80987712,82035538,102839462,127137288,131714462,138725212,141723038,163098038,176899788,185362712,189348038,216850212,231512288,244975212,256714462,259660538,262762288,279223038,280464462,283387288,288098038,308410538,319526962,326848038,341612712,362237712,380024788,384660538,393487712,404223038,405464462,408149788,425598038,433410538,439637288,444526962,448100212,451848038,454089462,486274788,494214462,497862712,542973038,544012288,550598038,567524788,575262288,576225212,579089462,582026962,595649788,595887288,614399788,619214462,630785538,635600212,654112712,654350212,667973038,670910538,673774788,674737712,682475212,699401962,705987712,707026962,752137288,755785538,763725212,795910538,798151962,801899788,805473038,810362712,816589462,824401962,841850212,844535538,845776962,856512288,865339462,869975212,887762288,908387288,923151962,930473038,941589462,961901962,966612712,969535538,970776962,987237712,990339462,993285538,1005024788,1018487712,1033149788,1060651962,1064637288,1073100212,1086901962,1108276962,1111274788,1118285538,1122862712,1147160538,1167964462,1169012288,1185651962,1192524788,1200262288,1201225212,1207035538,1220649788,1220887288,1227839462,1233276962,1239399788,1260600212,1266723038,1272160538,1279112712,1279350212,1292964462,1298774788,1299737712,1307475212,1314348038,1330987712,1332035538,1352839462,1377137288,1381714462,1388725212,1391723038,1413098038,1426899788,1435362712,1439348038,1466850212,1481512288,1494975212,1506714462,1509660538,1512762288,1529223038,1530464462,1533387288,1538098038,1558410538,1569526962,1576848038,1591612712,1612237712,1630024788,1634660538,1643487712,1654223038,1655464462,1658149788,1675598038,1683410538,1689637288,1694526962,1698100212,1701848038,1704089462,1736274788,1744214462,1747862712,1792973038,1794012288,1800598038,1817524788,1825262288,1826225212,1829089462,1832026962,1845649788,1845887288,1864399788,1869214462,1880785538,1885600212,1904112712,1904350212,1917973038,1920910538,1923774788,1924737712,1932475212,1949401962,1955987712,1957026962,2002137288,2005785538,2013725212,2045910538,2048151962,2051899788,2055473038,2060362712,2066589462,2074401962,2091850212,2094535538,2095776962,2106512288,2115339462,2119975212,2137762288,2158387288,2173151962,2180473038,2191589462,2211901962,2216612712,2219535538,2220776962,2237237712,2240339462,2243285538,2255024788,2268487712,2283149788,2310651962,2314637288,2323100212,2336901962,2358276962,2361274788,2368285538,2372862712,2397160538,2417964462,2419012288,2435651962,2442524788,2450262288,2451225212,2457035538,2470649788,2470887288,2477839462,2483276962,2489399788]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_1 : EvenSquareSearch.layer 4 9 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_2 : EvenSquareSearch.layer 4 9 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_3 : EvenSquareSearch.layer 4 9 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_4 : EvenSquareSearch.layer 4 9 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_5 : EvenSquareSearch.layer 4 9 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_6 : EvenSquareSearch.layer 4 9 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_7 : EvenSquareSearch.layer 4 9 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_8 : EvenSquareSearch.layer 4 9 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_9 : EvenSquareSearch.layer 4 9 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_10 : EvenSquareSearch.layer 4 9 10 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_11 : EvenSquareSearch.layer 4 9 11 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_12 : EvenSquareSearch.layer 4 9 12 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_13 : EvenSquareSearch.layer 4 9 13 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_14 : EvenSquareSearch.layer 4 9 14 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_15 : EvenSquareSearch.layer 4 9 15 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_16 : EvenSquareSearch.layer 4 9 16 1 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_17 : EvenSquareSearch.layer 4 9 17 2 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_18 : EvenSquareSearch.layer 4 9 18 2 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_19 : EvenSquareSearch.layer 4 9 19 3 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_20 : EvenSquareSearch.layer 4 9 20 3 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_21 : EvenSquareSearch.layer 4 9 21 4 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_22 : EvenSquareSearch.layer 4 9 22 4 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_23 : EvenSquareSearch.layer 4 9 23 5 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_24 : EvenSquareSearch.layer 4 9 24 5 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_25 : EvenSquareSearch.layer 4 9 25 6 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_26 : EvenSquareSearch.layer 4 9 26 6 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_27 : EvenSquareSearch.layer 4 9 27 7 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer49_28 : EvenSquareSearch.layer 4 9 28 7 10 t49 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_29_6_44 : piece 4 9 29 8 10 t49 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_29_6_49 : piece 4 9 29 8 10 t49 2500000000 6 49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_29_6_94 : piece 4 9 29 8 10 t49 2500000000 6 94 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_29_6_99 : piece 4 9 29 8 10 t49 2500000000 6 99 = true := by decide +kernel
theorem layer49_29 : EvenSquareSearch.layer 4 9 29 8 10 t49 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece49_29_6_44 piece49_29_6_49) (joinPiece (w := 9) (depth := 6) piece49_29_6_94 piece49_29_6_99))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_30_6_44 : piece 4 9 30 8 10 t49 2500000000 6 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_30_6_49 : piece 4 9 30 8 10 t49 2500000000 6 49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_30_6_94 : piece 4 9 30 8 10 t49 2500000000 6 94 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece49_30_6_99 : piece 4 9 30 8 10 t49 2500000000 6 99 = true := by decide +kernel
theorem layer49_30 : EvenSquareSearch.layer 4 9 30 8 10 t49 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 4) (depth := 6) piece49_30_6_44 piece49_30_6_49) (joinPiece (w := 9) (depth := 6) piece49_30_6_94 piece49_30_6_99))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index49 : TwoDigitEven.residueArray 4 9 6 = t49 := by decide +kernel
theorem cover49 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 4 9 L (width 4 9 L) (suffix 4 9 L) = true := by
  interval_cases L
  · exact layer49_1
  · exact layer49_2
  · exact layer49_3
  · exact layer49_4
  · exact layer49_5
  · exact layer49_6
  · exact layer49_7
  · exact layer49_8
  · exact layer49_9
  · change EvenSquareSearch.layer 4 9 10 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_10
  · change EvenSquareSearch.layer 4 9 11 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_11
  · change EvenSquareSearch.layer 4 9 12 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_12
  · change EvenSquareSearch.layer 4 9 13 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_13
  · change EvenSquareSearch.layer 4 9 14 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_14
  · change EvenSquareSearch.layer 4 9 15 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_15
  · change EvenSquareSearch.layer 4 9 16 1 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_16
  · change EvenSquareSearch.layer 4 9 17 2 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_17
  · change EvenSquareSearch.layer 4 9 18 2 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_18
  · change EvenSquareSearch.layer 4 9 19 3 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_19
  · change EvenSquareSearch.layer 4 9 20 3 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_20
  · change EvenSquareSearch.layer 4 9 21 4 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_21
  · change EvenSquareSearch.layer 4 9 22 4 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_22
  · change EvenSquareSearch.layer 4 9 23 5 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_23
  · change EvenSquareSearch.layer 4 9 24 5 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_24
  · change EvenSquareSearch.layer 4 9 25 6 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_25
  · change EvenSquareSearch.layer 4 9 26 6 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_26
  · change EvenSquareSearch.layer 4 9 27 7 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_27
  · change EvenSquareSearch.layer 4 9 28 7 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_28
  · change EvenSquareSearch.layer 4 9 29 8 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_29
  · change EvenSquareSearch.layer 4 9 30 8 10 (TwoDigitEven.residueArray 4 9 6) 2500000000 = true
    rw [index49]
    exact layer49_30
end EvenSquareFront

namespace EvenSquareFacts
def t56 : Array Nat := #[20529166,26485216,29167716,37292716,48957284,56610216,59591666,60341666,70235216,72082284,75207284,95604166,95832284,99639784,130889784,134591666,135341666,162292716,166220834,173645834,173957284,190417716,197082284,200207284,208416666,213029166,213104166,215916666,242264784,283416666,286014784,286457284,287139784,290916666,291145834,291667716,298720834,315417716,337860216,338985216,372158334,372908334,382735216,401354166,404470834,408779166,411457284,416667716,447158334,447908334,451279166,458854166,479395834,494110216,525360216,536895834,536970834,554764784,568389784,598514784,638029166,638104166,651485216,681610216,695235216,716145834,723720834,724639784,755889784,770529166,809591666,810341666,833332284,833333334,834166666,838542716,840833334,841666666,845604166,867264784,884591666,885341666,908333334,909166666,911014784,912139784,915833334,916220834,916666666,923645834,934582284,958332284,958416666,962860216,963542716,963985216,965916666,1007735216,1026279166,1033416666,1033854166,1040916666,1049792716,1052917716,1059582284,1076042716,1087707284,1111895834,1111970834,1119110216,1122158334,1122908334,1150360216,1151354166,1154167716,1154470834,1158779166,1174792716,1177917716,1179764784,1193389784,1197158334,1197908334,1201042716,1212707284,1220832284,1223514784,1229395834,1270604166,1276485216,1279167716,1287292716,1298957284,1302091666,1302841666,1306610216,1320235216,1322082284,1325207284,1341220834,1345529166,1345832284,1348645834,1349639784,1377091666,1377841666,1380889784,1388029166,1388104166,1412292716,1423957284,1440417716,1447082284,1450207284,1459083334,1466145834,1466583334,1473720834,1492264784,1534083334,1536014784,1536457284,1537139784,1541583334,1541667716,1565417716,1576354166,1583333334,1583779166,1584166666,1587860216,1588985216,1590833334,1591666666,1614658334,1615408334,1632735216,1654395834,1658333334,1659166666,1661457284,1665833334,1666666666,1666667716,1689658334,1690408334,1729470834,1744110216,1775360216,1776279166,1783854166,1804764784,1818389784,1848514784,1861895834,1861970834,1901485216,1931610216,1945235216,1963029166,1963104166,1974639784,2005889784,2020604166,2041145834,2048720834,2052091666,2052841666,2083332284,2088542716,2091220834,2095529166,2098645834,2117264784,2127091666,2127841666,2161014784,2162139784,2184582284,2201279166,2208332284,2208854166,2209083334,2212860216,2213542716,2213985216,2216583334,2257735216,2284083334,2286895834,2286970834,2291583334,2299792716,2302917716,2309582284,2326042716,2326354166,2333779166,2337707284,2364658334,2365408334,2369110216,2400360216,2404167716,2404395834,2424792716,2427917716,2429764784,2439658334,2440408334,2443389784,2451042716,2462707284,2470832284,2473514784,2479470834]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_1 : EvenSquareSearch.layer 5 6 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_2 : EvenSquareSearch.layer 5 6 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_3 : EvenSquareSearch.layer 5 6 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_4 : EvenSquareSearch.layer 5 6 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_5 : EvenSquareSearch.layer 5 6 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_6 : EvenSquareSearch.layer 5 6 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_7 : EvenSquareSearch.layer 5 6 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_8 : EvenSquareSearch.layer 5 6 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_9 : EvenSquareSearch.layer 5 6 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_10 : EvenSquareSearch.layer 5 6 10 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_11 : EvenSquareSearch.layer 5 6 11 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_12 : EvenSquareSearch.layer 5 6 12 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_13 : EvenSquareSearch.layer 5 6 13 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_14 : EvenSquareSearch.layer 5 6 14 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_15 : EvenSquareSearch.layer 5 6 15 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_16 : EvenSquareSearch.layer 5 6 16 1 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_17 : EvenSquareSearch.layer 5 6 17 2 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_18 : EvenSquareSearch.layer 5 6 18 2 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_19 : EvenSquareSearch.layer 5 6 19 3 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_20 : EvenSquareSearch.layer 5 6 20 3 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_21 : EvenSquareSearch.layer 5 6 21 4 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_22 : EvenSquareSearch.layer 5 6 22 4 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_23 : EvenSquareSearch.layer 5 6 23 5 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_24 : EvenSquareSearch.layer 5 6 24 5 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_25 : EvenSquareSearch.layer 5 6 25 6 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_26 : EvenSquareSearch.layer 5 6 26 6 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_27 : EvenSquareSearch.layer 5 6 27 7 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer56_28 : EvenSquareSearch.layer 5 6 28 7 10 t56 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_29_6_55 : piece 5 6 29 8 10 t56 2500000000 6 55 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_29_6_56 : piece 5 6 29 8 10 t56 2500000000 6 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_29_6_65 : piece 5 6 29 8 10 t56 2500000000 6 65 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_29_6_66 : piece 5 6 29 8 10 t56 2500000000 6 66 = true := by decide +kernel
theorem layer56_29 : EvenSquareSearch.layer 5 6 29 8 10 t56 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 5) (depth := 6) piece56_29_6_55 piece56_29_6_56) (joinPiece (w := 6) (depth := 6) piece56_29_6_65 piece56_29_6_66))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_30_6_55 : piece 5 6 30 8 10 t56 2500000000 6 55 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_30_6_56 : piece 5 6 30 8 10 t56 2500000000 6 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_30_6_65 : piece 5 6 30 8 10 t56 2500000000 6 65 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece56_30_6_66 : piece 5 6 30 8 10 t56 2500000000 6 66 = true := by decide +kernel
theorem layer56_30 : EvenSquareSearch.layer 5 6 30 8 10 t56 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 5) (depth := 6) piece56_30_6_55 piece56_30_6_56) (joinPiece (w := 6) (depth := 6) piece56_30_6_65 piece56_30_6_66))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index56 : TwoDigitEven.residueArray 5 6 6 = t56 := by decide +kernel
theorem cover56 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 5 6 L (width 5 6 L) (suffix 5 6 L) = true := by
  interval_cases L
  · exact layer56_1
  · exact layer56_2
  · exact layer56_3
  · exact layer56_4
  · exact layer56_5
  · exact layer56_6
  · exact layer56_7
  · exact layer56_8
  · exact layer56_9
  · change EvenSquareSearch.layer 5 6 10 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_10
  · change EvenSquareSearch.layer 5 6 11 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_11
  · change EvenSquareSearch.layer 5 6 12 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_12
  · change EvenSquareSearch.layer 5 6 13 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_13
  · change EvenSquareSearch.layer 5 6 14 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_14
  · change EvenSquareSearch.layer 5 6 15 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_15
  · change EvenSquareSearch.layer 5 6 16 1 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_16
  · change EvenSquareSearch.layer 5 6 17 2 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_17
  · change EvenSquareSearch.layer 5 6 18 2 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_18
  · change EvenSquareSearch.layer 5 6 19 3 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_19
  · change EvenSquareSearch.layer 5 6 20 3 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_20
  · change EvenSquareSearch.layer 5 6 21 4 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_21
  · change EvenSquareSearch.layer 5 6 22 4 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_22
  · change EvenSquareSearch.layer 5 6 23 5 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_23
  · change EvenSquareSearch.layer 5 6 24 5 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_24
  · change EvenSquareSearch.layer 5 6 25 6 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_25
  · change EvenSquareSearch.layer 5 6 26 6 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_26
  · change EvenSquareSearch.layer 5 6 27 7 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_27
  · change EvenSquareSearch.layer 5 6 28 7 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_28
  · change EvenSquareSearch.layer 5 6 29 8 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_29
  · change EvenSquareSearch.layer 5 6 30 8 10 (TwoDigitEven.residueArray 5 6 6) 2500000000 = true
    rw [index56]
    exact layer56_30
end EvenSquareFront

namespace EvenSquareFacts
def t67 : Array Nat := #[9763026,12811974,15049474,15488924,41738924,43886076,45556424,50818576,52450526,69568576,76806424,83261076,90049474,92938026,93613924,99561974,107374474,110693576,135125526,140488924,149375526,154299474,168886076,192636076,205311974,208124474,210125526,218613924,221799474,224375526,233056424,238486974,242931424,257736974,261681424,279238924,283124474,296799474,317263026,317636076,336513026,363318576,377988924,382068576,391943576,404238924,413486974,453200526,454013026,455136076,466875526,482061974,492263026,502988924,514306424,520700526,525624474,539874474,548193576,555431424,565236974,567625526,574181424,579443576,580136076,587811974,595700526,642625526,657061974,659950526,669863924,670556424,674561974,675818576,694568576,701806424,720986974,727450526,735693576,740236974,747011076,762811974,765049474,780311974,794863924,802450526,845761076,849561974,858056424,867931424,872011076,885125526,886681424,899375526,932363924,955311974,958124474,969688026,970761076,971799474,988318576,988486974,1007068576,1016943576,1022549474,1029013026,1031386076,1057363924,1067263026,1075438026,1081113924,1109511076,1139306424,1156386076,1162188026,1166738924,1173193576,1180431424,1182374474,1184763026,1199181424,1204013026,1204443576,1206113924,1208261076,1229299474,1232061974,1234511076,1265488924,1267938026,1270700526,1291738924,1293886076,1295556424,1295986974,1300818576,1315236974,1317625526,1319568576,1326806424,1333261076,1337811974,1343613924,1360693576,1390488924,1418886076,1424561974,1432736974,1442636076,1468613924,1470986974,1477450526,1483056424,1492931424,1511513026,1511681424,1528200526,1529238924,1530311974,1541875526,1544688026,1567636076,1600624474,1613318576,1614874474,1627988924,1632068576,1641943576,1650438026,1654238924,1697549474,1705136076,1719688026,1734950526,1737188026,1752988924,1759763026,1764306424,1772549474,1779013026,1798193576,1805431424,1824181424,1825438026,1829443576,1830136076,1840049474,1842938026,1857374474,1904299474,1912188026,1919863924,1920556424,1925818576,1932374474,1934763026,1944568576,1951806424,1960125526,1974375526,1979299474,1985693576,1997011076,2007736974,2017938026,2033124474,2044863924,2045986974,2046799474,2086513026,2095761076,2108056424,2117931424,2122011076,2136681424,2163486974,2182363924,2182736974,2203200526,2216875526,2220761076,2238318576,2242263026,2257068576,2261513026,2266943576,2275624474,2278200526,2281386076,2289874474,2291875526,2294688026,2307363924,2331113924,2345700526,2350624474,2359511076,2364874474,2389306424,2392625526,2400438026,2406386076,2407061974,2409950526,2416738924,2423193576,2430431424,2447549474,2449181424,2454443576,2456113924,2458261076,2484511076,2484950526,2487188026,2490236974]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_1 : EvenSquareSearch.layer 6 7 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_2 : EvenSquareSearch.layer 6 7 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_3 : EvenSquareSearch.layer 6 7 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_4 : EvenSquareSearch.layer 6 7 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_5 : EvenSquareSearch.layer 6 7 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_6 : EvenSquareSearch.layer 6 7 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_7 : EvenSquareSearch.layer 6 7 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_8 : EvenSquareSearch.layer 6 7 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_9 : EvenSquareSearch.layer 6 7 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_10 : EvenSquareSearch.layer 6 7 10 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_11 : EvenSquareSearch.layer 6 7 11 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_12 : EvenSquareSearch.layer 6 7 12 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_13 : EvenSquareSearch.layer 6 7 13 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_14 : EvenSquareSearch.layer 6 7 14 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_15 : EvenSquareSearch.layer 6 7 15 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_16 : EvenSquareSearch.layer 6 7 16 1 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_17 : EvenSquareSearch.layer 6 7 17 2 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_18 : EvenSquareSearch.layer 6 7 18 2 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_19 : EvenSquareSearch.layer 6 7 19 3 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_20 : EvenSquareSearch.layer 6 7 20 3 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_21 : EvenSquareSearch.layer 6 7 21 4 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_22 : EvenSquareSearch.layer 6 7 22 4 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_23 : EvenSquareSearch.layer 6 7 23 5 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_24 : EvenSquareSearch.layer 6 7 24 5 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_25 : EvenSquareSearch.layer 6 7 25 6 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_26 : EvenSquareSearch.layer 6 7 26 6 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_27 : EvenSquareSearch.layer 6 7 27 7 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer67_28 : EvenSquareSearch.layer 6 7 28 7 10 t67 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_29_6_66 : piece 6 7 29 8 10 t67 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_29_6_67 : piece 6 7 29 8 10 t67 2500000000 6 67 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_29_6_76 : piece 6 7 29 8 10 t67 2500000000 6 76 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_29_6_77 : piece 6 7 29 8 10 t67 2500000000 6 77 = true := by decide +kernel
theorem layer67_29 : EvenSquareSearch.layer 6 7 29 8 10 t67 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece67_29_6_66 piece67_29_6_67) (joinPiece (w := 7) (depth := 6) piece67_29_6_76 piece67_29_6_77))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_30_6_66 : piece 6 7 30 8 10 t67 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_30_6_67 : piece 6 7 30 8 10 t67 2500000000 6 67 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_30_6_76 : piece 6 7 30 8 10 t67 2500000000 6 76 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece67_30_6_77 : piece 6 7 30 8 10 t67 2500000000 6 77 = true := by decide +kernel
theorem layer67_30 : EvenSquareSearch.layer 6 7 30 8 10 t67 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece67_30_6_66 piece67_30_6_67) (joinPiece (w := 7) (depth := 6) piece67_30_6_76 piece67_30_6_77))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index67 : TwoDigitEven.residueArray 6 7 6 = t67 := by decide +kernel
theorem cover67 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 6 7 L (width 6 7 L) (suffix 6 7 L) = true := by
  interval_cases L
  · exact layer67_1
  · exact layer67_2
  · exact layer67_3
  · exact layer67_4
  · exact layer67_5
  · exact layer67_6
  · exact layer67_7
  · exact layer67_8
  · exact layer67_9
  · change EvenSquareSearch.layer 6 7 10 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_10
  · change EvenSquareSearch.layer 6 7 11 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_11
  · change EvenSquareSearch.layer 6 7 12 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_12
  · change EvenSquareSearch.layer 6 7 13 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_13
  · change EvenSquareSearch.layer 6 7 14 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_14
  · change EvenSquareSearch.layer 6 7 15 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_15
  · change EvenSquareSearch.layer 6 7 16 1 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_16
  · change EvenSquareSearch.layer 6 7 17 2 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_17
  · change EvenSquareSearch.layer 6 7 18 2 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_18
  · change EvenSquareSearch.layer 6 7 19 3 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_19
  · change EvenSquareSearch.layer 6 7 20 3 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_20
  · change EvenSquareSearch.layer 6 7 21 4 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_21
  · change EvenSquareSearch.layer 6 7 22 4 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_22
  · change EvenSquareSearch.layer 6 7 23 5 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_23
  · change EvenSquareSearch.layer 6 7 24 5 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_24
  · change EvenSquareSearch.layer 6 7 25 6 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_25
  · change EvenSquareSearch.layer 6 7 26 6 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_26
  · change EvenSquareSearch.layer 6 7 27 7 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_27
  · change EvenSquareSearch.layer 6 7 28 7 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_28
  · change EvenSquareSearch.layer 6 7 29 8 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_29
  · change EvenSquareSearch.layer 6 7 30 8 10 (TwoDigitEven.residueArray 6 7 6) 2500000000 = true
    rw [index67]
    exact layer67_30
end EvenSquareFront

namespace EvenSquareFacts
def t68 : Array Nat := #[]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_1 : EvenSquareSearch.layer 6 8 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_2 : EvenSquareSearch.layer 6 8 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_3 : EvenSquareSearch.layer 6 8 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_4 : EvenSquareSearch.layer 6 8 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_5 : EvenSquareSearch.layer 6 8 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_6 : EvenSquareSearch.layer 6 8 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_7 : EvenSquareSearch.layer 6 8 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_8 : EvenSquareSearch.layer 6 8 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_9 : EvenSquareSearch.layer 6 8 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_10 : EvenSquareSearch.layer 6 8 10 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_11 : EvenSquareSearch.layer 6 8 11 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_12 : EvenSquareSearch.layer 6 8 12 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_13 : EvenSquareSearch.layer 6 8 13 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_14 : EvenSquareSearch.layer 6 8 14 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_15 : EvenSquareSearch.layer 6 8 15 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_16 : EvenSquareSearch.layer 6 8 16 1 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_17 : EvenSquareSearch.layer 6 8 17 2 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_18 : EvenSquareSearch.layer 6 8 18 2 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_19 : EvenSquareSearch.layer 6 8 19 3 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_20 : EvenSquareSearch.layer 6 8 20 3 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_21 : EvenSquareSearch.layer 6 8 21 4 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_22 : EvenSquareSearch.layer 6 8 22 4 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_23 : EvenSquareSearch.layer 6 8 23 5 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_24 : EvenSquareSearch.layer 6 8 24 5 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_25 : EvenSquareSearch.layer 6 8 25 6 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_26 : EvenSquareSearch.layer 6 8 26 6 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_27 : EvenSquareSearch.layer 6 8 27 7 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer68_28 : EvenSquareSearch.layer 6 8 28 7 10 t68 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_29_6_66 : piece 6 8 29 8 10 t68 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_29_6_68 : piece 6 8 29 8 10 t68 2500000000 6 68 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_29_6_86 : piece 6 8 29 8 10 t68 2500000000 6 86 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_29_6_88 : piece 6 8 29 8 10 t68 2500000000 6 88 = true := by decide +kernel
theorem layer68_29 : EvenSquareSearch.layer 6 8 29 8 10 t68 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece68_29_6_66 piece68_29_6_68) (joinPiece (w := 8) (depth := 6) piece68_29_6_86 piece68_29_6_88))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_30_6_66 : piece 6 8 30 8 10 t68 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_30_6_68 : piece 6 8 30 8 10 t68 2500000000 6 68 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_30_6_86 : piece 6 8 30 8 10 t68 2500000000 6 86 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece68_30_6_88 : piece 6 8 30 8 10 t68 2500000000 6 88 = true := by decide +kernel
theorem layer68_30 : EvenSquareSearch.layer 6 8 30 8 10 t68 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece68_30_6_66 piece68_30_6_68) (joinPiece (w := 8) (depth := 6) piece68_30_6_86 piece68_30_6_88))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index68 : TwoDigitEven.residueArray 6 8 6 = t68 := by decide +kernel
theorem cover68 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 6 8 L (width 6 8 L) (suffix 6 8 L) = true := by
  interval_cases L
  · exact layer68_1
  · exact layer68_2
  · exact layer68_3
  · exact layer68_4
  · exact layer68_5
  · exact layer68_6
  · exact layer68_7
  · exact layer68_8
  · exact layer68_9
  · change EvenSquareSearch.layer 6 8 10 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_10
  · change EvenSquareSearch.layer 6 8 11 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_11
  · change EvenSquareSearch.layer 6 8 12 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_12
  · change EvenSquareSearch.layer 6 8 13 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_13
  · change EvenSquareSearch.layer 6 8 14 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_14
  · change EvenSquareSearch.layer 6 8 15 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_15
  · change EvenSquareSearch.layer 6 8 16 1 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_16
  · change EvenSquareSearch.layer 6 8 17 2 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_17
  · change EvenSquareSearch.layer 6 8 18 2 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_18
  · change EvenSquareSearch.layer 6 8 19 3 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_19
  · change EvenSquareSearch.layer 6 8 20 3 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_20
  · change EvenSquareSearch.layer 6 8 21 4 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_21
  · change EvenSquareSearch.layer 6 8 22 4 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_22
  · change EvenSquareSearch.layer 6 8 23 5 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_23
  · change EvenSquareSearch.layer 6 8 24 5 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_24
  · change EvenSquareSearch.layer 6 8 25 6 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_25
  · change EvenSquareSearch.layer 6 8 26 6 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_26
  · change EvenSquareSearch.layer 6 8 27 7 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_27
  · change EvenSquareSearch.layer 6 8 28 7 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_28
  · change EvenSquareSearch.layer 6 8 29 8 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_29
  · change EvenSquareSearch.layer 6 8 30 8 10 (TwoDigitEven.residueArray 6 8 6) 2500000000 = true
    rw [index68]
    exact layer68_30
end EvenSquareFront

namespace EvenSquareFacts
def t69 : Array Nat := #[4940614,10247764,10872764,13200264,26627236,37809386,45978114,51497764,74746886,75700264,80549736,87825264,105924736,122753114,124165614,127246886,143049736,161002236,172747764,200253114,202252236,204021886,206575264,212190614,217877236,224674736,244622764,254940614,263228114,305584386,320978114,323502236,324746886,374165614,385247764,385872764,397753114,400325264,401627236,409271886,418424736,450253114,481521886,481950264,513228114,519075264,536002236,537174736,544450264,549299736,551665614,555584386,570003114,570978114,592877236,611799736,619622764,630377236,638200264,647753114,657122764,659271886,687190614,697559386,700700264,705549736,712825264,713997764,729940614,730924736,731521886,733084386,740309386,767503114,768049736,784690614,788228114,791915614,801665614,820003114,827440614,831575264,848372764,849165614,849674736,864127236,864752236,926497764,934271886,937190614,947559386,957496886,973334386,979940614,983084386,990309386,1005377236,1006521886,1017503114,1025325264,1030584386,1032122764,1034690614,1038228114,1041915614,1043424736,1047747764,1077252236,1077440614,1088997764,1095003114,1099165614,1106950264,1144075264,1154996886,1162174736,1169450264,1174299736,1184271886,1198502236,1207496886,1219415614,1223334386,1223372764,1236799736,1239127236,1239752236,1243478114,1256521886,1260247764,1260872764,1263200264,1276627236,1276665614,1280584386,1292503114,1301497764,1315728114,1325700264,1330549736,1337825264,1345003114,1355924736,1393049736,1400834386,1404996886,1411002236,1422559386,1422747764,1452252236,1456575264,1458084386,1461771886,1465309386,1467877236,1469415614,1474674736,1482496886,1493478114,1494622764,1509690614,1516915614,1520059386,1526665614,1542503114,1552440614,1562809386,1565728114,1573502236,1635247764,1635872764,1650325264,1650834386,1651627236,1668424736,1672559386,1679996886,1698334386,1708084386,1711771886,1715309386,1731950264,1732496886,1759690614,1766915614,1768478114,1769075264,1770059386,1786002236,1787174736,1794450264,1799299736,1802440614,1812809386,1840728114,1842877236,1852246886,1861799736,1869622764,1880377236,1888200264,1907122764,1929021886,1929996886,1944415614,1948334386,1950700264,1955549736,1962825264,1963997764,1980924736,1986771886,2018049736,2018478114,2049746886,2081575264,2090728114,2098372764,2099674736,2102246886,2114127236,2114752236,2125834386,2175253114,2176497764,2179021886,2194415614,2236771886,2245059386,2255377236,2275325264,2282122764,2287809386,2293424736,2295978114,2297747764,2299746886,2327252236,2338997764,2356950264,2372753114,2375834386,2377246886,2394075264,2412174736,2419450264,2424299736,2425253114,2448502236,2454021886,2462190614,2473372764,2486799736,2489127236,2489752236,2495059386]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_1 : EvenSquareSearch.layer 6 9 1 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_2 : EvenSquareSearch.layer 6 9 2 1 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_3 : EvenSquareSearch.layer 6 9 3 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_4 : EvenSquareSearch.layer 6 9 4 2 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_5 : EvenSquareSearch.layer 6 9 5 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_6 : EvenSquareSearch.layer 6 9 6 3 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_7 : EvenSquareSearch.layer 6 9 7 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_8 : EvenSquareSearch.layer 6 9 8 4 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_9 : EvenSquareSearch.layer 6 9 9 5 0 #[0] 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_10 : EvenSquareSearch.layer 6 9 10 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_11 : EvenSquareSearch.layer 6 9 11 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_12 : EvenSquareSearch.layer 6 9 12 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_13 : EvenSquareSearch.layer 6 9 13 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_14 : EvenSquareSearch.layer 6 9 14 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_15 : EvenSquareSearch.layer 6 9 15 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_16 : EvenSquareSearch.layer 6 9 16 1 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_17 : EvenSquareSearch.layer 6 9 17 2 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_18 : EvenSquareSearch.layer 6 9 18 2 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_19 : EvenSquareSearch.layer 6 9 19 3 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_20 : EvenSquareSearch.layer 6 9 20 3 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_21 : EvenSquareSearch.layer 6 9 21 4 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_22 : EvenSquareSearch.layer 6 9 22 4 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_23 : EvenSquareSearch.layer 6 9 23 5 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_24 : EvenSquareSearch.layer 6 9 24 5 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_25 : EvenSquareSearch.layer 6 9 25 6 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_26 : EvenSquareSearch.layer 6 9 26 6 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_27 : EvenSquareSearch.layer 6 9 27 7 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem layer69_28 : EvenSquareSearch.layer 6 9 28 7 10 t69 2500000000 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_29_6_66 : piece 6 9 29 8 10 t69 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_29_6_69 : piece 6 9 29 8 10 t69 2500000000 6 69 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_29_6_96 : piece 6 9 29 8 10 t69 2500000000 6 96 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_29_6_99 : piece 6 9 29 8 10 t69 2500000000 6 99 = true := by decide +kernel
theorem layer69_29 : EvenSquareSearch.layer 6 9 29 8 10 t69 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece69_29_6_66 piece69_29_6_69) (joinPiece (w := 9) (depth := 6) piece69_29_6_96 piece69_29_6_99))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_30_6_66 : piece 6 9 30 8 10 t69 2500000000 6 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_30_6_69 : piece 6 9 30 8 10 t69 2500000000 6 69 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_30_6_96 : piece 6 9 30 8 10 t69 2500000000 6 96 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem piece69_30_6_99 : piece 6 9 30 8 10 t69 2500000000 6 99 = true := by decide +kernel
theorem layer69_30 : EvenSquareSearch.layer 6 9 30 8 10 t69 2500000000 = true :=
  (joinPiece (w := 0) (depth := 7) (joinPiece (w := 6) (depth := 6) piece69_30_6_66 piece69_30_6_69) (joinPiece (w := 9) (depth := 6) piece69_30_6_96 piece69_30_6_99))
end EvenSquareFacts

namespace EvenSquareFront
open EvenSquareFacts EvenSquareBridge
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem index69 : TwoDigitEven.residueArray 6 9 6 = t69 := by decide +kernel
theorem cover69 (L : Nat) (h : 0 < L) (u : L ≤ 30) : certifiedLayer 6 9 L (width 6 9 L) (suffix 6 9 L) = true := by
  interval_cases L
  · exact layer69_1
  · exact layer69_2
  · exact layer69_3
  · exact layer69_4
  · exact layer69_5
  · exact layer69_6
  · exact layer69_7
  · exact layer69_8
  · exact layer69_9
  · change EvenSquareSearch.layer 6 9 10 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_10
  · change EvenSquareSearch.layer 6 9 11 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_11
  · change EvenSquareSearch.layer 6 9 12 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_12
  · change EvenSquareSearch.layer 6 9 13 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_13
  · change EvenSquareSearch.layer 6 9 14 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_14
  · change EvenSquareSearch.layer 6 9 15 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_15
  · change EvenSquareSearch.layer 6 9 16 1 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_16
  · change EvenSquareSearch.layer 6 9 17 2 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_17
  · change EvenSquareSearch.layer 6 9 18 2 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_18
  · change EvenSquareSearch.layer 6 9 19 3 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_19
  · change EvenSquareSearch.layer 6 9 20 3 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_20
  · change EvenSquareSearch.layer 6 9 21 4 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_21
  · change EvenSquareSearch.layer 6 9 22 4 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_22
  · change EvenSquareSearch.layer 6 9 23 5 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_23
  · change EvenSquareSearch.layer 6 9 24 5 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_24
  · change EvenSquareSearch.layer 6 9 25 6 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_25
  · change EvenSquareSearch.layer 6 9 26 6 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_26
  · change EvenSquareSearch.layer 6 9 27 7 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_27
  · change EvenSquareSearch.layer 6 9 28 7 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_28
  · change EvenSquareSearch.layer 6 9 29 8 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_29
  · change EvenSquareSearch.layer 6 9 30 8 10 (TwoDigitEven.residueArray 6 9 6) 2500000000 = true
    rw [index69]
    exact layer69_30
end EvenSquareFront

namespace EvenSquareFront
open EvenSquareBridge EvenSquareDigits
theorem throughFifteen (k : Nat) (bound : k ≤ 10^15) (h10 : k%10 ≠ 0) (he : k%2 = 0) (hp : OMA.S_oeis_a016069.P k) : RootList k := by
  apply bounded_powTen 15 (by decide) width suffix _ k bound h10 he hp
  intro a b hm
  rw [pairs_explicit] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact cover04
  · exact cover06
  · exact cover14
  · exact cover16
  · exact cover24
  · exact cover26
  · exact cover34
  · exact cover36
  · exact cover45
  · exact cover46
  · exact cover47
  · exact cover48
  · exact cover49
  · exact cover56
  · exact cover67
  · exact cover68
  · exact cover69
end EvenSquareFront

namespace EvenSquareFront

theorem listed_roots_have_two_digits {k : ℕ} (h : EvenSquareBridge.RootList k) :
    OMA.S_oeis_a016069.P k := by
  simp only [EvenSquareBridge.RootList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold OMA.S_oeis_a016069.P <;> decide

end EvenSquareFront

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1_H3_R2.H1 := EvenSquareFront.throughFifteen

