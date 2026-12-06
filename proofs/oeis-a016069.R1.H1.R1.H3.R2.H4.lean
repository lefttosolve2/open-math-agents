import OMAReductions.R_oeis_a016069_R1_H1_R1_H3_R2
import Mathlib

/- The upper prefixes restrict the range of possible square roots. The lower sixteen digits restrict their residue classes. Both the modular table and the arithmetic interval checks below are checked by the kernel. -/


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

namespace EvenFast
open EvenSquareSearch
/-- Test a sorted subarray at every index whose value is in the closed interval. -/
def readScan (read : ℕ → ℕ) (low high : ℕ) (check : ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (b ≤ a)
  | fuel + 1, a, b =>
    if b ≤ a then true else
    let mid := (a+b)/2
    let v := (read mid)
    if high < v then readScan read low high check fuel a mid
    else if v < low then readScan read low high check fuel (mid+1) b
    else check v && readScan read low high check fuel a mid &&
      readScan read low high check fuel (mid+1) b

def Increasing (size : ℕ) (read : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < size → (read i) ≤ (read j)

theorem readScan_sound (size : ℕ) (read : ℕ → ℕ) (sorted : Increasing size read)
    (low high : ℕ) (check : ℕ → Bool) (fuel a b i : ℕ)
    (hab : a ≤ i) (hib : i < b) (hb : b ≤ size)
    (hl : low ≤ (read i)) (hh : (read i) ≤ high)
    (valid : readScan read low high check fuel a b = true) : check (read i) = true := by
  induction fuel generalizing a b with
  | zero =>
    simp only [readScan, decide_eq_true_eq] at valid
    omega
  | succ fuel ih =>
    simp only [readScan, if_neg (by omega : ¬ b ≤ a)] at valid
    let mid := (a+b)/2
    have hm : a ≤ mid ∧ mid < b := by dsimp [mid]; omega
    change (if high < (read mid) then _ else _) = true at valid
    split at valid
    · rename_i hit
      have hi : i < mid := by
        by_contra! h
        have hle := sorted mid i h (by omega)
        omega
      exact ih a mid hab hi (by omega) valid
    · split at valid
      · rename_i hit
        change (read mid) < low at hit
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


/-- A conservative root interval from a reference root in the same decimal prefix. -/
theorem enclosed {k A B left right : ℕ} (hA : 0 < A) (ha : A ≤ k) (hb : k ≤ B)
    (hl : left ≤ k^2) (hr : k^2 ≤ right) :
    A + (left-A^2)/(B+A) ≤ k ∧ k ≤ A + (right-A^2)/(A+A) := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le ha
  have ident : k^2 = A^2+j*(k+A) := by rw [e]; ring
  have bpos : 0 < B+A := by omega
  have apos : 0 < A+A := by omega
  have h1 : left-A^2 ≤ j*(B+A) := by
    have mul := Nat.mul_le_mul_left j (show k+A ≤ B+A by omega)
    omega
  have h2 : j*(A+A) ≤ right-A^2 := by
    have mul := Nat.mul_le_mul_left j (show A+A ≤ k+A by omega)
    omega
  have ldiv : (left-A^2)/(B+A) ≤ j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul bpos).2
    rw [Nat.succ_mul]; omega
  have rdiv := (Nat.le_div_iff_mul_le apos).2 h2
  omega

def band (read : ℕ → ℕ) (size period low high : ℕ) (ck : ℕ → Bool) : Bool :=
  if high < low then true else
  span (fun b =>
    let off := b*period
    readScan read (low-off) (high-off) (fun r => ck (off+r))
      22 0 size) (low/period) (high/period+1-low/period)

theorem band_sound {read : ℕ → ℕ} {size period low high k i : ℕ} {ck : ℕ → Bool}
    (sorted : Increasing size read) (kl : low ≤ k) (kh : k ≤ high)
    (hi : i < size) (hr : read i = k%period)
    (valid : band read size period low high ck = true) : ck k = true := by
  simp only [band,if_neg (by omega : ¬high < low)] at valid
  have bl : low/period ≤ k/period := Nat.div_le_div_right kl
  have bh : k/period ≤ high/period := Nat.div_le_div_right kh
  have ix : k/period < low/period+(high/period+1-low/period) := by omega
  have w := span_sound _ _ _ _ bl ix valid
  let off := k/period*period
  have recover : off+k%period=k := by simpa [off,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k period
  have lo : low-off ≤ read i := by rw [hr]; omega
  have hi' : read i ≤ high-off := by rw [hr]; omega
  have h := readScan_sound size read sorted _ _ _ _ _ _ i (by omega) hi (by omega) lo hi' w
  change ck (off+read i) = true at h
  rwa [hr,recover] at h

/-- Check the candidate indices between two offsets supplied by a bucket table.
The endpoint inequalities independently certify that the discarded indices cannot contribute. -/
def window (read cut : ℕ → ℕ) (size cell low high : ℕ) (ck : ℕ → Bool) : Bool :=
  let first := cut (low/cell)
  let stop := cut (high/cell+1)
  decide (first ≤ stop ∧ stop ≤ size ∧
    (first = 0 ∨ read (first-1) < low) ∧ (stop = size ∨ high < read stop)) &&
  span (fun i => read i < low || high < read i || ck (read i)) first (stop-first)

theorem window_sound {read cut : ℕ → ℕ} {size cell low high i : ℕ} {ck : ℕ → Bool}
    (sorted : Increasing size read) (hi : i < size) (lo : low ≤ read i) (up : read i ≤ high)
    (v : window read cut size cell low high ck = true) : ck (read i) = true := by
  unfold window at v
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨fs,hs,fbound,sbound⟩,valid⟩ := v
  have il : cut (low/cell) ≤ i := by
    by_contra! h
    rcases fbound with h0|le
    · omega
    · have ord := sorted i (cut (low/cell)-1) (by omega) (by omega)
      omega
  have iu : i < cut (high/cell+1) := by
    by_contra! h
    rcases sbound with h0|le
    · omega
    · have ord := sorted (cut (high/cell+1)) i h hi
      omega
  have hx := span_sound _ _ _ i il (by omega) valid
  simpa only [decide_eq_false (not_lt_of_ge lo),decide_eq_false (not_lt_of_ge up),
    Bool.false_or] using hx

def bandFast (read cut : ℕ → ℕ) (size cell period low high : ℕ) (ck : ℕ → Bool) : Bool :=
  if high < low then true else
  span (fun b =>
    let off := b*period
    window read cut size cell (low-off) (min (period-1) (high-off)) (fun r => ck (off+r)))
    (low/period) (high/period+1-low/period)

theorem bandFast_sound {read cut : ℕ → ℕ} {size cell period low high k i : ℕ} {ck : ℕ → Bool}
    (sorted : Increasing size read) (hpos : period > 0) (kl : low ≤ k) (kh : k ≤ high)
    (hi : i < size) (hr : read i = k%period)
    (valid : bandFast read cut size cell period low high ck = true) : ck k = true := by
  simp only [bandFast,if_neg (by omega : ¬high < low)] at valid
  have bl : low/period ≤ k/period := Nat.div_le_div_right kl
  have bh : k/period ≤ high/period := Nat.div_le_div_right kh
  have ix : k/period < low/period+(high/period+1-low/period) := by omega
  have w := span_sound _ _ _ _ bl ix valid
  let off := k/period*period
  have recover : off+k%period=k := by simpa [off,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k period
  have lo : low-off ≤ read i := by rw [hr]; omega
  have hi' : read i ≤ min (period-1) (high-off) := by
    rw [hr]
    have := Nat.mod_lt k hpos
    exact Nat.le_min.mpr ⟨by omega,by omega⟩
  have h := window_sound sorted hi lo hi' w
  change ck (off+read i) = true at h
  rwa [hr,recover] at h

end EvenFast


namespace EvenQuick
open EvenSquareSearch EvenFast

/-- The sorted index cut at each decimal bucket. Only monotonicity and enclosure are needed. -/
structure BucketSpec (read cut : ℕ → ℕ) (size cell : ℕ) : Prop where
  monotone : Monotone cut
  encloses : ∀ i < size, cut (read i / cell) ≤ i ∧ i < cut (read i / cell + 1)

/-- All rows between two pre-certified bucket boundaries. -/
def window (read cut : ℕ → ℕ) (cell low high : ℕ) (ck : ℕ → Bool) : Bool :=
  let first := cut (low/cell)
  let stop := cut (high/cell+1)
  span (fun i =>
    let r := read i
    r < low || high < r || ck r) first (stop-first)

theorem window_sound {read cut : ℕ → ℕ} {size cell low high i : ℕ} {ck : ℕ → Bool}
    (grid : BucketSpec read cut size cell) (hi : i < size)
    (lo : low ≤ read i) (up : read i ≤ high)
    (valid : window read cut cell low high ck = true) : ck (read i) = true := by
  obtain ⟨left,right⟩ := grid.encloses i hi
  have il := (grid.monotone (Nat.div_le_div_right lo)).trans left
  have ir := right.trans_le (grid.monotone (Nat.succ_le_succ (Nat.div_le_div_right up)))
  change i < cut (high/cell+1) at ir
  have h := span_sound _ _ _ i il (by omega) valid
  simpa only [decide_eq_false (not_lt_of_ge lo), decide_eq_false (not_lt_of_ge up), Bool.false_or] using h

def band (read cut : ℕ → ℕ) (cell period low high : ℕ) (ck : ℕ → Bool) : Bool :=
  if high < low then true else
  span (fun b =>
    let off := b*period
    window read cut cell (low-off) (min (period-1) (high-off)) (fun r => ck (off+r)))
    (low/period) (high/period+1-low/period)

theorem band_sound {read cut : ℕ → ℕ} {size cell period low high k i : ℕ} {ck : ℕ → Bool}
    (grid : BucketSpec read cut size cell) (hpos : period > 0) (kl : low ≤ k) (kh : k ≤ high)
    (hi : i < size) (hr : read i = k%period)
    (valid : band read cut cell period low high ck = true) : ck k = true := by
  simp only [band,if_neg (by omega : ¬high < low)] at valid
  have bl : low/period ≤ k/period := Nat.div_le_div_right kl
  have bh : k/period ≤ high/period := Nat.div_le_div_right kh
  have ix : k/period < low/period+(high/period+1-low/period) := by omega
  have w := span_sound _ _ _ _ bl ix valid
  let off := k/period*period
  have recover : off+k%period=k := by simpa [off,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k period
  have lo : low-off ≤ read i := by rw [hr]; omega
  have hi' : read i ≤ min (period-1) (high-off) := by
    rw [hr]
    have := Nat.mod_lt k hpos
    exact Nat.le_min.mpr ⟨by omega,by omega⟩
  have h := window_sound grid hi lo hi' w
  change ck (off+read i) = true at h
  rwa [hr,recover] at h

end EvenQuick


namespace EvenQuick
open EvenSquareSearch

/-- Saturate a finite table at the total number of residues. -/
def capped (raw : ℕ → ℕ) (cap size i : ℕ) := if i < cap then raw i else size

theorem grid_of_checks (read raw : ℕ → ℕ) (size cell cap : ℕ)
    (steps : span (fun j => decide (capped raw cap size j ≤ capped raw cap size (j+1))) 0 cap = true)
    (items : span (fun i =>
      decide (capped raw cap size (read i / cell) ≤ i ∧
      i < capped raw cap size (read i / cell + 1))) 0 size = true) :
    BucketSpec read (capped raw cap size) size cell := by
  constructor
  · have step (i : ℕ) : capped raw cap size i ≤ capped raw cap size (i+1) := by
      by_cases h : i < cap
      · exact of_decide_eq_true (span_sound _ 0 cap i (by omega) (by omega) steps)
      · simp [capped,h,show ¬i+1 < cap by omega]
    intro i j h
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact le_trans ih (step j)
  · intro i hi
    exact of_decide_eq_true (span_sound _ 0 size i (by omega) (by omega) items)

end EvenQuick



namespace EvenQuick
open EvenSquareSearch

theorem span_join {f : ℕ → Bool} {a n m : ℕ} (front : span f a n = true)
    (back : span f (a+n) m = true) : span f a (n+m) = true := by
  induction n generalizing a with
  | zero => simpa using back
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [span,Bool.and_eq_true] at front ⊢
    apply And.intro front.1
    apply ih front.2
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using back

theorem word_join {a b : ℕ} {f : ℕ → Bool} {d w : ℕ}
    (left : eachWord a b f d (10*w+a) = true)
    (right : eachWord a b f d (10*w+b) = true) :
    eachWord a b f (d+1) w = true := by
  change (_ && _) = true
  simp only [Bool.and_eq_true]
  exact ⟨left,right⟩

end EvenQuick



namespace QuickArithmetic
open EvenSquareSearch
def coarse (a b shift extra suffix size cell period : ℕ) (read cut : ℕ → ℕ) (headWord : ℕ) : Bool :=
  let coarseScale := 10^(shift+extra)
  let A := rootEstimate (headWord*coarseScale)
  let B := rootEstimate ((headWord+1)*coarseScale) + 1
  let sq := A^2
  let scale := 10^shift
  decide (0 < A ∧ sq ≤ headWord*coarseScale ∧ (headWord+1)*coarseScale ≤ B^2) &&
  eachWord a b (fun w =>
    let low := A + (w*scale-sq)/(B+A)
    let high := A + ((w+1)*scale-1-sq)/(A+A)
    EvenQuick.band read cut cell period low high (acceptsRoot a b (10^suffix))) extra headWord
end QuickArithmetic


namespace QuickHigh
open EvenSquareSearch EvenFast EvenSquareDigits

/-- Two verified square-root bounds for the coarse decimal headWord are shared by its children. -/
def coarse (a b shift extra suffix size cell period : ℕ) (read cut : ℕ → ℕ) (headWord : ℕ) : Bool :=
  let coarseScale := 10^(shift+extra)
  let A := rootEstimate (headWord*coarseScale)
  let B := rootEstimate ((headWord+1)*coarseScale) + 1
  let sq := A^2
  let scale := 10^shift
  decide (0 < A ∧ sq ≤ headWord*coarseScale ∧ (headWord+1)*coarseScale ≤ B^2) &&
  eachWord a b (fun w =>
    let low := A + (w*scale-sq)/(B+A)
    let high := A + ((w+1)*scale-1-sq)/(A+A)
    EvenQuick.band read cut cell period low high (acceptsRoot a b (10^suffix))) extra headWord

theorem eachWord_branches (a b : ℕ) (ck : ℕ → Bool) (h p : ℕ) :
    eachWord a b ck h p = branches a b ck h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [eachWord,branches,ih]

theorem coarse_sound {a b shift extra suffix size cell period k i : ℕ} {read cut : ℕ → ℕ}
    (digits : AllDigits a b (k^2)) (pos : 0 < k^2 / 10^(shift+extra))
    (grid : EvenQuick.BucketSpec read cut size cell) (hp : 0 < period) (hi : i < size)
    (res : read i = k%period)
    (checked : coarse a b shift extra suffix size cell period read cut (k^2/10^(shift+extra)) = true) :
    acceptsRoot a b (10^suffix) k = true := by
  let w := k^2 / 10^shift
  let p := k^2 / 10^(shift+extra)
  let c := 10^(shift+extra)
  let A := rootEstimate (p*c)
  let B := rootEstimate ((p+1)*c) + 1
  have ac := Nat.div_mul_le_self (k^2) c
  have bc : k^2 < (p+1)*c :=
    (Nat.div_lt_iff_lt_mul (show 0 < c by dsimp [c]; positivity)).mp (Nat.lt_succ_self p)
  unfold coarse at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨ha, lower, upper⟩, ch⟩ := checked
  change 0 < A at ha
  change A^2 ≤ p*c at lower
  change (p+1)*c ≤ B^2 at upper
  have ak : A ≤ k := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (lower.trans ac)) h'
  have kb : k ≤ B := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h.le 2
    omega
  have left := Nat.div_mul_le_self (k^2) (10^shift)
  have right : k^2 < (w+1)*10^shift :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^shift)).mp (Nat.lt_succ_self w)
  change w*10^shift ≤ k^2 at left
  have bounds := enclosed ha ak kb left (show k^2 ≤ (w+1)*10^shift-1 by omega)
  rw [eachWord_branches] at ch
  have valid := branches_prefix_sound digits _ shift extra pos ch
  apply EvenQuick.band_sound grid hp bounds.1 bounds.2 hi res
  exact valid

end QuickHigh


namespace QuickHigh
open EvenSquareSearch EvenFast EvenSquareDigits

/-- Visit all leading words of length `top`, then refine each at a common root anchor. -/
def fullLayer (a b shift extra top suffix size cell period : ℕ) (read cut : ℕ → ℕ) : Bool :=
  eachWord a b (fun w => w < 10^(top-1) ||
    coarse a b shift extra suffix size cell period read cut w) top 0

theorem fullLayer_sound {a b shift extra t suffix size cell period k i : ℕ} {read cut : ℕ → ℕ}
    (digits : AllDigits a b (k^2)) (lo : 10^(shift+extra+t) ≤ k^2)
    (up : k^2 < 10^(shift+extra+(t+1))) (grid : EvenQuick.BucketSpec read cut size cell)
    (hp : 0 < period) (hi : i < size) (res : read i = k%period)
    (v : fullLayer a b shift extra (t+1) suffix size cell period read cut = true) :
    acceptsRoot a b (10^suffix) k = true := by
  unfold fullLayer at v
  rw [eachWord_branches] at v
  have h := branches_word_sound digits _ (shift+extra) t lo up v
  have base : 0 < (10:ℕ)^(shift+extra) := by positivity
  have hl : 10^t ≤ k^2/10^(shift+extra) := by
    apply (Nat.le_div_iff_mul_le base).mpr
    rwa [← pow_add,Nat.add_comm]
  have pos := lt_of_lt_of_le (show 0 < (10:ℕ)^t by positivity) hl
  apply coarse_sound digits pos grid hp hi res
  simpa only [Nat.add_sub_cancel,decide_eq_false (not_lt_of_ge hl),Bool.false_or] using h

end QuickHigh



namespace PackedEven

structure Table where
  size : ℕ
  value : ℕ → ℕ

def Sorted (T : Table) : Prop :=
  ∀ i j, i ≤ j → j < T.size → T.value i ≤ T.value j

structure Valid (a b d : ℕ) (T : Table) : Prop where
  bound : ∀ i < T.size, T.value i < TwoDigitEven.modulus d
  sorted : Sorted T
  covers : ∀ r ∈ TwoDigitEven.residues a b d, ∃ i < T.size, T.value i = r

theorem Valid.covers_root {a b d : ℕ} {T : Table} (v : Valid a b d T)
    {k : ℕ} (h2 : k%2 = 0) (h5 : k%5 ≠ 0) (h : TwoDigitEven.goodLow a b (d+4) k) :
    ∃ i < T.size, T.value i = k % TwoDigitEven.modulus d :=
  v.covers _ (TwoDigitEven.mem_residues_mod h2 h5 h)

def fromArray (xs : Array ℕ) : Table := ⟨xs.size,fun i => xs[i]!⟩

theorem valid_from_array {a b d : ℕ} {xs : Array ℕ}
    (eq : xs = TwoDigitEven.residueArray a b d) : Valid a b d (fromArray xs) := by
  have hm (i : ℕ) (hi : i < xs.size) : xs[i] ∈ TwoDigitEven.residues a b d := by
    apply TwoDigitEven.mem_residueArray.mp
    rw [← eq]
    exact Array.getElem_mem hi
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change xs[i]! < _
    rw [getElem!_pos xs i hi]
    exact ((TwoDigitEven.mem_residues_iff _ _ _ _).1 (hm i hi)).1
  · intro i j hij hj
    change xs[i]! ≤ xs[j]!
    have hji : j < xs.size := hj
    have hi := lt_of_le_of_lt hij hji
    rcases lt_or_eq_of_le hij with h | rfl
    · have hs : xs.toList.Pairwise (· < ·) := eq ▸ TwoDigitEven.pairwise_residueArray a b d
      have hv := List.pairwise_iff_getElem.mp hs i j (by simpa using hi) (by simpa using hji) h
      simpa [hi,hji] using le_of_lt hv
    · exact le_rfl
  · intro r hr
    have hmem : r ∈ xs := eq ▸ TwoDigitEven.mem_residueArray.mpr hr
    obtain ⟨i,hi,e⟩ := Array.getElem_of_mem hmem
    exact ⟨i,hi,by simpa [fromArray,hi] using e⟩

theorem empty_lift {a b d : ℕ} (v : Valid a b d (fromArray #[])) :
    Valid a b (d+1) (fromArray #[]) := by
  refine ⟨fun _ hi => by simp [fromArray] at hi,fun _ _ _ hj => by simp [fromArray] at hj,?_⟩
  intro r hr
  rw [TwoDigitEven.residues,List.mem_flatMap] at hr
  obtain ⟨t,_,ht⟩ := hr
  obtain ⟨⟨p,hp,_⟩,_⟩ := TwoDigitEven.mem_liftBlock.mp ht
  obtain ⟨i,hi,_⟩ := v.covers p hp
  simp [fromArray] at hi

def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n+1 => f lo && every f (lo+1) n

theorem every_sound {f : ℕ → Bool} {lo n i : ℕ} (hl : lo ≤ i) (hh : i < lo+n)
    (hc : every f lo n = true) : f i = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hl with h|h
    · simpa [h] using hc.1
    · exact ih (by omega) (by omega) hc.2

def Range (f : ℕ → Bool) (lo stop : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < stop → f i = true

theorem certify {f : ℕ → Bool} {lo stop : ℕ}
    (hc : every f lo (stop-lo) = true) : Range f lo stop :=
  fun _ hl hh => every_sound hl (by omega) hc

theorem stitch {f : ℕ → Bool} {lo mid stop : ℕ}
    (left : Range f lo mid) (right : Range f mid stop) : Range f lo stop := by
  intro i hl hh
  exact (lt_or_ge i mid).elim (fun h => left i hl h) (fun h => right i h hh)

theorem range_by_chunks {f : ℕ → Bool} {stop block chunks : ℕ} (hb : 0 < block)
    (cap : stop ≤ chunks*block)
    (parts : ∀ j < chunks, every f (j*block) (min block (stop-j*block)) = true) :
    Range f 0 stop := by
  intro i _ hi
  have hj : i / block < chunks := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have low := Nat.div_mul_le_self i block
  have next : i < (i/block+1)*block :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at next
  exact every_sound low (by omega) (parts (i/block) hj)

/-- Transfer the certificate to a faster lookup after verifying every stored value. -/
theorem transfer_valid {a b d : ℕ} {T U : Table} (v : Valid a b d T)
    (size_eq : U.size = T.size)
    (eq : Range (fun i => T.value i == U.value i) 0 U.size) : Valid a b d U := by
  have e (i : ℕ) (hi : i < U.size) : T.value i = U.value i :=
    beq_iff_eq.mp (eq i (Nat.zero_le i) hi)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [← e i hi]
    exact v.bound i (size_eq ▸ hi)
  · intro i j hij hj
    rw [← e i (lt_of_le_of_lt hij hj), ← e j hj]
    exact v.sorted i j hij (size_eq ▸ hj)
  · intro r hr
    obtain ⟨i,hi,ev⟩ := v.covers r hr
    have ui : i < U.size := size_eq ▸ hi
    exact ⟨i,ui,(e i ui).symm.trans ev⟩

/-- Slot `e` in the concatenated ten translates of an ascending parent table. -/
def gridValue (M : ℕ) (T : Table) (e : ℕ) : ℕ :=
  M * (e / T.size) + T.value (e % T.size)

def liftTable (M : ℕ) (T : Table) (n : ℕ) (slots : ℕ → ℕ) : Table :=
  ⟨n, fun i => gridValue M T (slots i)⟩

/-- Gap `j` contains the raw grid slots strictly between two retained indices.
The first and last gaps also include the outside ends of the grid. -/
def gapStart (slots : ℕ → ℕ) (j : ℕ) := if j = 0 then 0 else slots (j-1) + 1

def gapStop (T : Table) (n : ℕ) (slots : ℕ → ℕ) (j : ℕ) :=
  if j < n then slots j else 10*T.size

def gapOK (a b d : ℕ) (T : Table) (n : ℕ) (slots : ℕ → ℕ) (j : ℕ) : Bool :=
  let lo := gapStart slots j
  let hi := gapStop T n slots j
  decide (lo ≤ hi) && every (fun e =>
    !TwoDigitEven.allowedDigit a b (d+4) (gridValue (TwoDigitEven.modulus d) T e)) lo (hi-lo)

theorem lift_valid {a b d n : ℕ} {T : Table} {slots : ℕ → ℕ}
    (old : Valid a b d T) (hN : 0 < T.size)
    (check : ∀ j ≤ n, gapOK a b d T n slots j = true) :
    Valid a b (d+1) (liftTable (TwoDigitEven.modulus d) T n slots) := by
  let M := TwoDigitEven.modulus d
  let K := 10*T.size
  have checked (j : ℕ) (hj : j ≤ n) := check j hj
  simp only [gapOK,Bool.and_eq_true,decide_eq_true_eq] at checked
  have advance (j : ℕ) (hj : j ≤ n) : gapStart slots j ≤ gapStop T n slots j :=
    (checked j hj).1
  have step (j : ℕ) (hj : j+1 < n) : slots j < slots (j+1) := by
    have h := advance (j+1) (by omega)
    simp [gapStart,gapStop,hj] at h
    omega
  have ord {i j : ℕ} (h : i ≤ j) (hj : j < n) : slots i ≤ slots j := by
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le h with rfl | h
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (step j hj).le
  have endlt {j : ℕ} (hj : j < n) : slots j < K := by
    have en := advance n le_rfl
    have en' : slots (n-1) + 1 ≤ K := by simpa [K,gapStart,gapStop,show n ≠ 0 by omega] using en
    have o := ord (i:=j) (j:=n-1) (by omega) (by omega)
    omega
  have gb (e : ℕ) (he : e < K) : gridValue M T e < M*10 := by
    have hd : e/T.size < 10 := (Nat.div_lt_iff_lt_mul hN).mpr he
    have hr := old.bound (e%T.size) (Nat.mod_lt _ hN)
    have hg := Nat.mul_le_mul_left M (show e/T.size+1 ≤ 10 by omega)
    rw [Nat.mul_succ] at hg
    change T.value (e%T.size) < M at hr
    unfold gridValue
    omega
  have gm {i j : ℕ} (hij : i ≤ j) : gridValue M T i ≤ gridValue M T j := by
    have hd := Nat.div_le_div_right (c:=T.size) hij
    change M*(i/T.size)+_ ≤ M*(j/T.size)+_
    rcases eq_or_lt_of_le hd with e|e
    · have di := Nat.mod_add_div i T.size
      have dj := Nat.mod_add_div j T.size
      rw [e] at di ⊢
      exact Nat.add_le_add_left (old.sorted _ _ (by omega) (Nat.mod_lt _ hN)) _
    · have hr := old.bound (i%T.size) (Nat.mod_lt _ hN)
      change T.value (i%T.size) < M at hr
      have ht := Nat.mul_le_mul_left M (show i/T.size+1 ≤ j/T.size by omega)
      rw [Nat.mul_succ] at ht
      omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hb := gb (slots i) (endlt hi)
    simpa [liftTable,M,TwoDigitEven.modulus,pow_succ,Nat.mul_assoc] using hb
  · intro i j hij hj
    exact gm (ord hij hj)
  · intro r hr
    rw [TwoDigitEven.residues,List.mem_flatMap] at hr
    obtain ⟨t,ht,hr⟩ := hr
    obtain ⟨⟨p,hp,ep⟩,ha⟩ := TwoDigitEven.mem_liftBlock.mp hr
    obtain ⟨i,hi,ei⟩ := old.covers _ hp
    have ht' := List.mem_range.mp ht
    let e := T.size*t+i
    have idx : e < K := by
      have hd := Nat.mul_le_mul_left T.size (show t+1 ≤ 10 by omega)
      rw [Nat.mul_succ,Nat.mul_comm T.size 10] at hd
      dsimp [e,K]; omega
    have eval : gridValue M T e = r := by
      have rem : e % T.size = i := by simp [e, Nat.mod_eq_of_lt hi]
      have div : e / T.size = t := by simp [e,Nat.mul_add_div hN,Nat.div_eq_of_lt hi]
      simpa only [gridValue,rem,div,ei,M] using ep
    have findEx : ∃ j, j ≤ n ∧ e ≤ gapStop T n slots j :=
      ⟨n,le_rfl,by simpa [gapStop,K] using idx.le⟩
    let j := Nat.find findEx
    have hj := Nat.find_spec findEx
    change j ≤ n ∧ e ≤ gapStop T n slots j at hj
    have left : gapStart slots j ≤ e := by
      by_cases h0 : j = 0
      · simp [gapStart,h0]
      · have jsmall : j-1 < j := by omega
        have before : ¬ (j-1 ≤ n ∧ e ≤ gapStop T n slots (j-1)) :=
          Nat.find_min findEx jsmall
        simp only [gapStop,if_pos (show j-1 < n by omega)] at before
        simp only [gapStart,if_neg h0]
        omega
    have edge : e = gapStop T n slots j := by
      by_contra ne
      have right : e < gapStart slots j + (gapStop T n slots j - gapStart slots j) := by omega
      have bad := every_sound left right (checked j hj.1).2
      change (!TwoDigitEven.allowedDigit a b (d+4) (gridValue M T e)) = true at bad
      simp [eval,ha] at bad
    have jl : j < n := by
      by_contra! z
      have je : j = n := by omega
      simp [gapStop,je] at edge
      dsimp [K] at idx
      omega
    refine ⟨j,jl,?_⟩
    simp only [gapStop,if_pos jl] at edge
    simpa only [liftTable,← edge] using eval

/-- Read a fixed-width natural-number field from a nonnegative packed word. -/
def field (data bits index : ℕ) := (data >>> (bits*index)) % (2^bits)

/-- Packed map of each child to its slot in the ten-block parent grid. A block
stores one absolute first index and small offsets for its successive entries.
Reflection through the midpoint of the parent grid supplies the second half. -/
def mirroredSlots (n gridSize block baseBits offsetBits : ℕ)
    (bases offsets : ℕ) (i : ℕ) : ℕ :=
  let j := if i < n/2 then i else n-1-i
  let v := field bases baseBits (j/block) + field offsets offsetBits j
  if i < n/2 then v else gridSize-1-v

end PackedEven


namespace PackedEven

structure Partial (a b d limit : ℕ) (T : Table) : Prop where
  bound : ∀ i < T.size, T.value i < limit
  sorted : Sorted T
  covers : ∀ r ∈ TwoDigitEven.residues a b d, r < limit → ∃ i < T.size, T.value i = r

def gapStopFor (c : ℕ) (T : Table) (n : ℕ) (slots : ℕ → ℕ) (j : ℕ) :=
  if j < n then slots j else c*T.size

def gapOKFor (c a b d : ℕ) (T : Table) (n : ℕ) (slots : ℕ → ℕ) (j : ℕ) : Bool :=
  let lo := gapStart slots j
  let hi := gapStopFor c T n slots j
  decide (lo ≤ hi) && every (fun e =>
    !TwoDigitEven.allowedDigit a b (d+4) (gridValue (TwoDigitEven.modulus d) T e)) lo (hi-lo)

theorem partial_valid {a b d n c : ℕ} {T : Table} {slots : ℕ → ℕ}
    (old : Valid a b d T) (hN : 0 < T.size)
    (check : ∀ j ≤ n, gapOKFor c a b d T n slots j = true) :
    Partial a b (d+1) (TwoDigitEven.modulus d*c) (liftTable (TwoDigitEven.modulus d) T n slots) := by
  let M := TwoDigitEven.modulus d
  let K := c*T.size
  have checked (j : ℕ) (hj : j ≤ n) := check j hj
  simp only [gapOKFor,Bool.and_eq_true,decide_eq_true_eq] at checked
  have advance (j : ℕ) (hj : j ≤ n) : gapStart slots j ≤ gapStopFor c T n slots j :=
    (checked j hj).1
  have step (j : ℕ) (hj : j+1 < n) : slots j < slots (j+1) := by
    have h := advance (j+1) (by omega)
    simp [gapStart,gapStopFor,hj] at h
    omega
  have ord {i j : ℕ} (h : i ≤ j) (hj : j < n) : slots i ≤ slots j := by
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le h with rfl | h
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (step j hj).le
  have endlt {j : ℕ} (hj : j < n) : slots j < K := by
    have en := advance n le_rfl
    have en' : slots (n-1) + 1 ≤ K := by simpa [K,gapStart,gapStopFor,show n ≠ 0 by omega] using en
    have o := ord (i:=j) (j:=n-1) (by omega) (by omega)
    omega
  have gb (e : ℕ) (he : e < K) : gridValue M T e < M*c := by
    have hd : e/T.size < c := (Nat.div_lt_iff_lt_mul hN).mpr he
    have hr := old.bound (e%T.size) (Nat.mod_lt _ hN)
    have hg := Nat.mul_le_mul_left M (show e/T.size+1 ≤ c by omega)
    rw [Nat.mul_succ] at hg
    change T.value (e%T.size) < M at hr
    unfold gridValue
    omega
  have gm {i j : ℕ} (hij : i ≤ j) : gridValue M T i ≤ gridValue M T j := by
    have hd := Nat.div_le_div_right (c:=T.size) hij
    change M*(i/T.size)+_ ≤ M*(j/T.size)+_
    rcases eq_or_lt_of_le hd with e|e
    · have di := Nat.mod_add_div i T.size
      have dj := Nat.mod_add_div j T.size
      rw [e] at di ⊢
      exact Nat.add_le_add_left (old.sorted _ _ (by omega) (Nat.mod_lt _ hN)) _
    · have hr := old.bound (i%T.size) (Nat.mod_lt _ hN)
      change T.value (i%T.size) < M at hr
      have ht := Nat.mul_le_mul_left M (show i/T.size+1 ≤ j/T.size by omega)
      rw [Nat.mul_succ] at ht
      omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hb := gb (slots i) (endlt hi)
    exact hb
  · intro i j hij hj
    exact gm (ord hij hj)
  · intro r hr rSmall
    rw [TwoDigitEven.residues,List.mem_flatMap] at hr
    obtain ⟨t,ht,hr⟩ := hr
    obtain ⟨⟨p,hp,ep⟩,ha⟩ := TwoDigitEven.mem_liftBlock.mp hr
    obtain ⟨i,hi,ei⟩ := old.covers _ hp
    have ht' : t < c := by
      by_contra! z
      have hh := Nat.mul_le_mul_left (TwoDigitEven.modulus d) z
      omega
    let e := T.size*t+i
    have idx : e < K := by
      have hd := Nat.mul_le_mul_left T.size (show t+1 ≤ c by omega)
      rw [Nat.mul_succ,Nat.mul_comm T.size c] at hd
      dsimp [e,K]; omega
    have eval : gridValue M T e = r := by
      have rem : e % T.size = i := by simp [e, Nat.mod_eq_of_lt hi]
      have div : e / T.size = t := by simp [e,Nat.mul_add_div hN,Nat.div_eq_of_lt hi]
      simpa only [gridValue,rem,div,ei,M] using ep
    have findEx : ∃ j, j ≤ n ∧ e ≤ gapStopFor c T n slots j :=
      ⟨n,le_rfl,by simpa [gapStopFor,K] using idx.le⟩
    let j := Nat.find findEx
    have hj := Nat.find_spec findEx
    change j ≤ n ∧ e ≤ gapStopFor c T n slots j at hj
    have left : gapStart slots j ≤ e := by
      by_cases h0 : j = 0
      · simp [gapStart,h0]
      · have jsmall : j-1 < j := by omega
        have before : ¬ (j-1 ≤ n ∧ e ≤ gapStopFor c T n slots (j-1)) :=
          Nat.find_min findEx jsmall
        simp only [gapStopFor,if_pos (show j-1 < n by omega)] at before
        simp only [gapStart,if_neg h0]
        omega
    have edge : e = gapStopFor c T n slots j := by
      by_contra ne
      have right : e < gapStart slots j + (gapStopFor c T n slots j - gapStart slots j) := by omega
      have bad := every_sound left right (checked j hj.1).2
      change (!TwoDigitEven.allowedDigit a b (d+4) (gridValue M T e)) = true at bad
      simp [eval,ha] at bad
    have jl : j < n := by
      by_contra! z
      have je : j = n := by omega
      simp [gapStopFor,je] at edge
      dsimp [K] at idx
      omega
    refine ⟨j,jl,?_⟩
    simp only [gapStopFor,if_pos jl] at edge
    simpa only [liftTable,← edge] using eval

private theorem mirror_mem {a b d r : ℕ}
    (h : r ∈ TwoDigitEven.residues a b d) :
    TwoDigitEven.modulus d - r ∈ TwoDigitEven.residues a b d := by
  let M := TwoDigitEven.modulus d
  obtain ⟨rb,r2,r5,rg⟩ := (TwoDigitEven.mem_residues_iff _ _ _ _).mp h
  change r < M at rb
  have m2 : M % 2 = 0 := Nat.mod_eq_zero_of_dvd (TwoDigitEven.two_dvd_modulus d)
  have m5 : M % 5 = 0 := Nat.mod_eq_zero_of_dvd (TwoDigitEven.five_dvd_modulus d)
  have rpos : 0 < r := by omega
  have sq : (M+r)^2 = 4*M*r+(M-r)^2 := by
    have hsum : M = (M-r)+r := by omega
    calc (M+r)^2 = ((M-r)+r+r)^2 := by rw [← hsum]
         _ = 4*((M-r)+r)*r+(M-r)^2 := by ring
         _ = _ := by rw [← hsum]
  have minus : (M+r)^2 ≡ (M-r)^2 [MOD 10^(d+4)] := by
    rw [sq, ← TwoDigitEven.four_mul_modulus]
    exact Nat.ModEq.modulus_mul_add
  have plus : (M+r)^2 ≡ r^2 [MOD 10^(d+4)] := by
    simpa only [M,Nat.mul_one] using TwoDigitEven.sq_modEq_shift d r 1 r2
  exact (TwoDigitEven.mem_residues_iff _ _ _ _).mpr
    ⟨by change M-r < M; omega,by change (M-r)%2=0; omega,
      by change (M-r)%5≠0; omega,(TwoDigitEven.goodLow_of_sq_modEq (minus.symm.trans plus)).mpr rg⟩

def mirrorTable (P : ℕ) (low : Table) : Table :=
  ⟨2*low.size, fun i => if i < low.size then low.value i
    else P - max 1 (low.value (2*low.size-1-i))⟩

theorem mirror_valid {a b d : ℕ} {T : Table}
    (part : Partial a b (d+1) (TwoDigitEven.modulus d*5) T) :
    Valid a b (d+1) (mirrorTable (TwoDigitEven.modulus (d+1)) T) := by
  let H := TwoDigitEven.modulus d*5
  let P := TwoDigitEven.modulus (d+1)
  have dbl : P = 2*H := by simp [P,H,TwoDigitEven.modulus,pow_succ]; ring
  have hH : 0 < H := Nat.mul_pos (TwoDigitEven.modulus_pos _) (by decide)
  have low (i : ℕ) (hi : i < T.size) : T.value i < H := part.bound i hi
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change (if i < T.size then T.value i else P - max 1 (T.value (2*T.size-1-i))) < P
    split
    · rename_i h
      have := low i h
      omega
    · omega
  · intro i j hij hj
    change j < 2*T.size at hj
    change (if i < T.size then _ else _) ≤ (if j < T.size then _ else _)
    split <;> split
    · exact part.sorted i j hij (by assumption)
    · rename_i hi hj'
      have hp := low i hi
      have hq := low (2*T.size-1-j) (by omega)
      change T.value i ≤ P - max 1 (T.value (2*T.size-1-j))
      omega
    · omega
    · apply Nat.sub_le_sub_left
      apply max_le_max_left
      exact part.sorted _ _ (by omega) (by omega)
  · intro r hr
    have spec := (TwoDigitEven.mem_residues_iff _ _ _ _).mp hr
    have rb : r < P := spec.1
    have r5 := spec.2.2.1
    have h5 : H % 5 = 0 := by simp [H]
    have neq : r ≠ H := fun e => r5 (e ▸ h5)
    by_cases rl : r < H
    · obtain ⟨i,hi,ev⟩ := part.covers r hr rl
      exact ⟨i,by change i < 2*T.size; omega,by simpa [mirrorTable,hi] using ev⟩
    · have db : P-r < H := by omega
      obtain ⟨i,hi,ev⟩ := part.covers (P-r) (mirror_mem hr) db
      refine ⟨2*T.size-1-i, by change 2*T.size-1-i < 2*T.size; omega, ?_⟩
      change (if 2*T.size-1-i < T.size then _ else P-max 1 (T.value _)) = r
      rw [if_neg (by omega),show 2*T.size-1-(2*T.size-1-i)=i by omega,ev]
      omega

/-- The stored slots enumerate only the five low blocks. The five high blocks
are present by the exact symmetry of the square modulo the decimal modulus. -/
theorem half_lift_valid {a b d n : ℕ} {T : Table} {slots : ℕ → ℕ}
    (old : Valid a b d T) (hN : 0 < T.size)
    (check : ∀ j ≤ n, gapOKFor 5 a b d T n slots j = true) :
    Valid a b (d+1) (mirrorTable (TwoDigitEven.modulus (d+1))
      (liftTable (TwoDigitEven.modulus d) T n slots)) :=
  mirror_valid (partial_valid old hN check)

def lowSlots (block baseBits offsetBits : ℕ) (bases offsets : ℕ) (i : ℕ) : ℕ :=
  field bases baseBits (i/block) + field offsets offsetBits i

/-- A typical index advances five grid slots per retained root. Each group
stores its own lower intercept and nonnegative corrections to this line. -/
def linearSlots (block baseBits offsetBits : ℕ) (bases offsets : ℕ) (i : ℕ) : ℕ :=
  field bases baseBits (i/block) + 5*(i%block) + field offsets offsetBits i - 5*block

end PackedEven


namespace PackedEven

/-- Locate the `k`th set bit of a 128-bit window, numbering both from zero.
The prefix counts of the sixteen bytes fit into sixteen independent byte lanes.
The rank inside the chosen nibble is read from the 16-by-4 lookup constant.
The lifted residue certificate independently checks every decoded index. -/
def selectIn128 (x k : ℕ) : ℕ :=
  let ones := 0x01010101010101010101010101010101
  let high := 0x80808080808080808080808080808080
  let two := x - ((x >>> 1) &&& 0x55555555555555555555555555555555)
  let four := (two &&& 0x33333333333333333333333333333333) +
    ((two >>> 2) &&& 0x33333333333333333333333333333333)
  let eight := (four + (four >>> 4)) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let sums := eight * ones % 2^128
  let hits := ((sums ||| high) - (k+1)*ones) &&& high
  let byte := (hits ^^^ (hits &&& (hits-1))).log2 / 8
  let before := if byte=0 then 0 else (sums >>> (8*(byte-1))) % 256
  let inside := k-before
  let lower := (four >>> (8*byte)) % 16
  let off := if inside < lower then 0 else 4
  let rank := if inside < lower then inside else inside-lower
  let nibble := (x >>> (8*byte + off)) % 16
  8*byte + off + field 0xe439380e340d0c032409080204010000 2 (4*nibble+rank)

/-- Elias–Fano access to the low half of the ascending packed slot sequence. -/
def efSlots (group anchorBits lowBits : ℕ) (anchors lows highs : ℕ) (i : ℕ) : ℕ :=
  let anchor := field anchors anchorBits (i/group)
  let pos := anchor + selectIn128 ((highs >>> anchor) % 2^128) (i%group)
  ((pos-i) <<< lowBits) + field lows lowBits i

end PackedEven

open PackedEven
namespace Packed49M16CHLE15F12
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def seedData : Array ℕ := #[262288,598038,1225212,1848038,1899788,2137288,2839462,4089462,4112712,4223038,4350212,5024788,5464462,5473038,5785538,5987712,6512288,6714462,7026962,7035538,7475212,8149788,8276962,8387288,8410538,9660538,10362712,10600212,10651962,11274788,11901962,12237712,12762288,13098038,13725212,14348038,14399788,14637288,15339462,16589462,16612712,16723038,16850212,17524788,17964462,17973038,18285538,18487712,19012288,19214462,19526962,19535538,19975212,20649788,20776962,20887288,20910538,22160538,22862712,23100212,23151962,23774788,24401962,24737712]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t8 : Table := fromArray seedData
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v8 : Valid 4 9 4 t8 := valid_from_array (xs := seedData) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s9 : ℕ → ℕ := linearSlots 32 9 5 0x2649f 0x6b1d06c2138c1612a5885980430c885ba0c52dd11150938ca85be0d7cda859d4e9206200c66194e6
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t9 : Table := mirrorTable 250000000 (liftTable 25000000 t8 64 s9)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g9 := gapOKFor 5 4 9 4 t8 64 s9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all9 : Range g9 0 65 := by
  apply range_by_chunks (block := 64) (chunks := 2) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v9 : Valid 4 9 5 t9 := half_lift_valid v8 (by decide) (fun j hj => all9 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s10 : ℕ → ℕ := linearSlots 128 10 5 0x273 0x63a35c631cefb1bc4a95cd632aa926329ac7cacf6b587218c85bd4b63a53bb9d1118c11192c5b9af7c6139571cee31c6c2075b2129d1f3b631abca317a18f94698c5689635254a98619801118c64b612
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t10 : Table := mirrorTable 2500000000 (liftTable 250000000 t9 128 s10)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g10 := gapOKFor 5 4 9 5 t9 128 s10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all10 : Range g10 0 129 := by
  apply range_by_chunks (block := 64) (chunks := 3) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v10 : Valid 4 9 6 t10 := half_lift_valid v9 (by decide) (fun j hj => all10 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s11 : ℕ → ℕ := linearSlots 128 11 6 0x276a5f 0x51765848e30f4d66986df7e39e9b2cbf2c75db6d38cb5c32cb6b2b7207d55cf39255051555971969c79b71971f4d649554200420928e3d045348e41045549661c7a275d78c24728b35134d3071491440c72c728e49041051551871e7105125968a29a4a1c69c8248e4a28a26aaec6dc75d33bf3c6caeb9ebb6ec6fb1a6db59a7208a68e7a28aa6967a29aaebf0d38da38e68a565c7dc75a71e7dc7e38e4a239aaa618d961c34c0861880c60040820c718930c3d155965d81e8a5a6caa681f864
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t11 : Table := mirrorTable 25000000000 (liftTable 2500000000 t10 256 s11)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g11 := gapOKFor 5 4 9 6 t10 256 s11
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all11 : Range g11 0 257 := by
  apply range_by_chunks (block := 64) (chunks := 5) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v11 : Valid 4 9 7 t11 := half_lift_valid v10 (by decide) (fun j hj => all11 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s12 : ℕ → ℕ := linearSlots 256 12 7 0x9bd4f5 0x8d122448efdec1871a4cc9d22348973685292d5cba76ede3b4054a8c041820716347901c3840b1c4088d163c70c1028004103080c1e4c992163860b1e347932e60d1c3c509972844889182868b1e1438a0a08083081c38b102868b12306102658b9b3e852a13c893294ead1a74a9d5ac5ecd7b158bd9b36ae5cb774f5cbd7f0e146932223d7f01fb862d57313c84f9b3e812274ea552b5eb9630509d42b4a9949e449942a5c992a958a952c5ec962e54b583470f19b772ad52d5c9cb9b3c64b993a84f203e888952050b9a3470e20489d5ae62c9a3774e5d3c7d01f3c7f062c618348932c509142c60c983679021489d5ae64d9b3870edf427b0583364d18b572edcb46eed5a44aa1399367cb1a3c892a848990234ca142652b562450a963068a562d4ea95aa44992234ea14ab56b99336ecd8b44290ea1344c9132a3850918407932a64a983664c9d3e7d1a6428cfa34c9d5ad56bd3ab52b183462b58b36eede3f851a3498f1644a8f2e5ce9f4684d912e6c38f1644693060be76fdf346ce1d3b7f0e2c38f1a24780fdfc38d0a34a9d4a44a8d121c78b061448f2a244850e2c7973a6508cf5eb22e58b973064e89000828714305040c2460f225498b1c3870c
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def raw12 : Table := mirrorTable 250000000000 (liftTable 25000000000 t11 512 s12)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g12 := gapOKFor 5 4 9 7 t11 512 s12
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all12 : Range g12 0 513 := by
  apply range_by_chunks (block := 64) (chunks := 9) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem rv12 : Valid 4 9 8 raw12 := half_lift_valid v11 (by decide) (fun j hj => all12 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t12 : Table := mirrorTable 250000000000 ⟨512,fun i => 2 * field 0xe8c028609e8030266ce7c1e1122e794bacdbe76dff6dce6695737ee53b2b35ae4f77e2abe4c867b93e49af20f0e4692cf84e4532b7a0e41e8e7dee2f4a589ce230e4acce1f038e38e1d088011e184272dae163b130ae12bc6eb8dfab939a9dd7e2f09bdd73fdc8fdd2287cfcdce2a42e5dc5abde06dc0b71a2adb9db4e47d8904b36fd70cccc7bd6766c2aed569550d5d362ee928d3445f9add2cc186a5d2b8f6581d2b371dbfd29e7c9a8d261d9e3ad22f12ed4d177b1789d0c98f2f2d054296bed03b8a040d02001fb2cff3c36f0cf76f0b0fce5f9b6c5cd7ff0d13cd58e6936cceea784dcc5cf5334cb172ba8ccaea54423c9dad4bd6c9cf4ada1c9ceb34f9c9a461921c9816c8e6c8631cb29c8410c90ac81d4f9bdc7805d6d0c73896d80c62b86e0fc6035ab86c5450deecc4d5a4418c4d52eb62c4553dfc7c42c43919c41132498c3e1ac3dbc37ca4dbec32c7fd6ec30a86985c25563229c131dc21ec0c571b51c0ba1e899bfc455dfbbef3c86afbe9774d1abcff2a1d2bcac3fd37bbfbe8b2dbbccd2415bb707f701bb6afaf3fba51990c4ba284f3bab9c7e6683b91ebf46ab8be55eb5b82e79c8fb7ea9d636b76a86841b71724845b650d536ab64859f08b5a6309cdb583e7f88b5433c2f4b47f7b524b3a1dd5a3b389b9ceeb320f5620b30af3e3cb2d92ecd0b2b483cebb286d3f21b2863c679b25beaaa1b1c77f3b9b1aaf351db0d4d8b3db00ba7f8eb006216e4aff09ecc9afd780882af711e754af621ac4eaddcdcd32adcdd922cad67770fead38d629cad334f9f2ace3cca99ac993555bac8f0414fabc20fb05ab0cec3a9aa65c8cb0aa3403b44aa1e02360a9b53dc92a97cfacd1a971a7a19a8bf7c45ca7fbbb68ca7bb0f9f8a7ab5182fa6f69da78a6ee22616a68f367e5a655d7e8ba563c8eb7a5545a34aa51e4296da4845b595a42038516a316a85c6a2ed5e8bca27f6f803a223cb1cda175df035a03fcd7aea0220f9c19ea782c669e84323539c263ac699c0d1b7629b6c0ce6b9a7f085399a627c69d9a1277c129a055a8e399c252bc2992dc54e898ea5126198a827e499869c8e1e98695356897f9e9a94973b9cdfa973855e7d960660c0095be9a2b095468d2cf94fdeb07693bd8b09a936422daa934749dd99227cbef492258ce4591f7817a39170696e990edf0fd590e20264c8fe61104a8f46bf9658f0d6100b8ede4a8f38dd5cbaed8d4b342908d1ef59ce8d036d9408ceace2c28c756868e8bf197dcf8b0fe4aac8ae41ee0b8add1db468adb5434d8aac3dc358aa07afd889dc0905889da8e63d89694eb0d873bbb4d386c88b6d286858cd01861f08be184ddc3de982e85642782dd0316f82bce3a6381a1da3e1813385f56811176df780e439b7a80e285879801c6fc847fefdeffd7f3a967077f0ba51897d4018e117d34c5b597c1330ac87bfed2f597bdb466767bbad06a67b4ebeb487b0e12eb47add15fc57aaf0a9237a4a520e47a27f286979fe1339f79a57a15579978f27f7920691a278ebcc1e078d5ca9fc78a4058907803cc6267795d3a7376d5a060276b3cd47376428d94375d0f82a4757d1685e7570de34b753bf53147538fd17574a920f4f742b841b1739ba7f8b7398afdec7363c6db573578e8a27303ace5c7292177bd7220d7c8d71ff04afe713ed168d70d0d8ada70309f8706ffeda7046fe8d8f206fb43bf5e6f3d15e816f2f2afab6ed691d616eacb28976e8a5301c6e259a7dd6df78f13b6dc69224c6d85e65b86d19d4a5a6cf95ea8a6cd5d21a76cc1746386b9fdf5a76b948c2ef69c8fff77699a0e9f968e4c610368b83547c67f21f88767f06b58667c32e30967a11f1aa6732cad1f6617c169d65f7a1f9165ec4ecd963f6e131762b59c51f624f183ff620c19a2e6198e9c2d5f6b565f35efa16ac35ef89c0a85e342a1285e28674cb5df950db35df7875ba5df0862f55dc4c06545ce30d3315c5f3ca725be9d6e3e5bd1377c05bb5af7325b8970e705afed961359f65a80d59c7440f5598de579b58ee940b657f2a2ab457e6b412b57643ba1756dd2395d56af182bb56acd920c558d5b32755708235655171a06653d6ba08a538e17e3153160ae5052ce44500519c4f28351990830650dabb66c506b51b98506adc2e2502c7d2b74fea53e9f4fa6dfc184f125253e4ecf4a81d4ec22d4ee4e7228a634e559cbc74d68982954cc78999e4cae6a4974a5072dad4a2d2249a48b29573f4894d7952475ec60cb46b0d9f334655358fd45e74684445bdfcb3a44b46cbea445049b6b43b66279343804adb64370dc249427ecd27542456e91b41e682aea41de076884129538d141199570840d8e9a74401528ca43f62fd6e73f57aa42f3f1f6746e3eb6a2da03ea0a15bc3e6edc4503dc7b8d573d12955fb3c45a0fb13c3b6fba53bf0d86673ba15570e3b9bcee643b6d2e0023b06cbed43af7c83ce39728a4b23963869ac38fd2487e38e40643738ce83a1c38c8fd17237ffcc5c33729b1be3370d25d473678ba65f364e68a87364dd11df36202141535fb7643035c9b12c435b3afae0354aeb4123532c7b5d345529bdc339168e0c3350bd178332e74733328c4b1f83283cfd9631bd808bb316a1e8bf30ea07aca30a62b47130164f24b2fb5e5c962f0cbea7d2eac55d462e830c03c2d69aa1c12d64259ff2d07d2ceb2cd8bc5d32c28653c92bd57af2e2a3d303e629e0dca5129104f305281a86867280f335af27a2c8ee2267f41ed725ca1e77b25a82539225580034224f2f8d2524c372c6824a8617e7247f6713923ff7659e23ff00ce8238f9721422d14a57a22a91e2f1219c0e380215447a3020b7557432093987f62071885d71f533881a1f30437df1f05f1c071f055a35f1ef9d052a1dea50cdd1dbd796741c77afdcc1be5fd8b31b7bbe7ca1b54b43ed1a7509a3b195db45f118e0e1a1018b4a314e18991b0c018807ba42180b15e0e175cf397716a59222c1672cb2c6163628758162133341161baeb7f16088ca5b1590457531571b67d8136b5002b125e38e5211c7d8485104459d910d36f02b90cc9336d60c79e72fa0bf200e1b0bb21d4040b60a74710b567606509291175707a8de2480770f3df607507de2607041d0ef06e46c2c806a3c063405dfff86404b616922048179960046b7817c0439b3010040c3d56d03dd26e55039979da6026b4dd820166a5a24013fea4250112c3fde00d1a2a9400147caf7 36 i⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem fast12 : Range (fun i => raw12.value i == t12.value i) 0 1024 := by
  apply range_by_chunks (block := 64) (chunks := 16) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v12 : Valid 4 9 8 t12 := transfer_valid rv12 (by rfl) fast12
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s13 : ℕ → ℕ := linearSlots 32 13 6 0x9f04d0a52f1f98a4429a00ef4274737f5ae8cf2636af69682a9e4ec24f515c81e3c79c04d1c600294120079a33d14c87d429009e 0x71551865975d69b7e19268a395b79a71d75e7563051ca3000040830c62892cb3d151659461a5994114cc3860841c318734d45355820c00314820b34d34f4946153d35d23d03d04130c72082cd40d3cd44e40b38e14514920924414928d4122805554d765659a65765a69e61b7dd49151634a1431c010831055969d6d97208e5a67aaec709dc6d65db7df7608e14450c000318935151559745461559a7490451cb30f3cc2cd30e414eaa9e161a5586d76dc6dd85c5983923921462090031440c30000c308420c30a34d41254b30c30e40d38a35155149349624d3d35595d224624504400218a39150e1cb38c24d35045404008420c4135db79f6dc69d8248a0761928aecbe49e6aac24c2ce1400c70852410c72ca34f4092ce45355971f8628e128a34e40e1000c628724d28e2ca3904d359864a34d3502cb0800c614628620c31045251255555861871c3d25965997181881c60010450851831c620c3915155db75f82189c7a1926aae8e49a365c7e191765d65b1470031ca2c924c3915524d271b7197608a5963927aee9e94d54555ca34f4952c828b0040021482841461c92cf45255869e81f8e086486596681f7a01000c618628d0001041071c728828b31041459259759971a38e24c30c3c004318624b3ce2cf31048f4d66552c92cc3cf08004210728e41255869351665872089a7a17208de5585da0c52482c00c41cb3923cd2cf4954d441151871f8e7aedbee14824c31034b3922c520b3d35d95585104d01c200418a3100040c414114930824620a28a2c110624930a28e4944d3596df7db5dfac72d35a2ca2c8a479975f79f8df8a582265340024d3d141244e39149661c5000c720524c18720931051769dc6eb2040e45449259a6d654a0400c728830e45561651761c3d35db7d871a55224b38d08010704514620614924620c28a48800214824d38924a24d34d1041c210114314214728a2cf1482092091811490c010624b2cb3504135583100031472cb4d45d359850c38724a04400218410624b3cf4505175d859a99a71f85a40920924a3082c10c40021472cc24934d39244a
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t13 : Table := mirrorTable 2500000000000 (liftTable 250000000000 t12 1024 s13)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g13 := gapOKFor 5 4 9 8 t12 1024 s13
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all13 : Range g13 0 1025 := by
  apply range_by_chunks (block := 64) (chunks := 17) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v13 : Valid 4 9 9 t13 := half_lift_valid v12 (by decide) (fun j hj => all13 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s14 : ℕ → ℕ := linearSlots 16 14 6 0x9fde7a99dae7319bb669d993660296b6541940a4b3915a40c8ef23638c3e2cd8a1a240876616884660bd81d60247f49f9a7d2def27ab5e597805d9d7545d0b72e9c837105bea6e1db176a8da57682d9cf668d958640d88560c17d45df97355bb169f592d5f1569d56554654d7527d44c4fc93a34d8932d4b6d29d49491f4469515044350c8417d01b3e6cf2f3b84ea5398ce353798d983444ca83168c042f0cb822ca8ade2a44a3f277498f25348ed22a886a20747d11de072b1b1865617f05bd15cc533137448310d43ec0e0c3360be4297091c1fb06b415404380c2024c054 0x2481c92470c00440011451070031841c924830e45551561514010624c3925176de8228e75450c010524d44e30c3504d224b38e30f4c414624714004310518814708618628a0400450850031ca24c30620a30a0040861420c31020c72c628a00430b34a2cb35040d0020c608251248d3d00031ca34d3d359a18610010830f4d669961a69c65a65b7915566593cf38e48028520b3d200418420510831028e34f4514124c934d0c30040041c524c14720934f3d354e5134d23011041c10041472421810020c50850c218828e48f1472c01010041c710830f45438c3cb39110600410624524a1083105105185d11071850006de8a56de80b30d38e1000826df8a66c82c90010c71ca34514620214614600410820a3904d76df7d84871811400c104504310100218930d38820314628b3d31850862010c300318a1000c72ce41051859251551804300000110814828a39040e4504955d761871434010628c54a1870041c804314718831020718518010520c34f4925987974115490410c72081461800021490c51c41cb3cd40f49492639048e49654d2c714404000420b34f4535da69b7609257d54502ce41259a30e0801040440c218010524a35155455804500420c24a20b20930a38e0031c108218830f2870c21033103c614804214728c00420c8e29628de69430a0c3187080928b2a95669051554f3021403d248600010831051759855940e4935d64d23090020c524b28900420c3d150f4514cf49400214728e4535d669e85e8a20851c930c30a3030021891470c52061cb00218a38f4535db89755954e3c0083106285206d1869d70e3502421491c91001840411000010c004420714965c81975d86081b61a30e3c01851800451c82ce34304114300310830930e28e2cc3d049034e3904556030c41cb0021451482c728c4081400851c930d55034a1070041472071071c23cc3d130e40b3c80c00c71c700420b1882cf3ce40930a1cb0031892ca30624d4142c420a10518310110518008628e30e0c31c300304318a3505135db0c01061082cc2cf3cc34e4905821800861c934c18a20c1c544f28e31028934f4145905000801051830c718728e30e48f0042072ce45561a61b61461800200420c38824a34a2c824a28c4090041cb3882892ce4541491841c008104520a14831028a28e44e2421810c50021424ce39138d3904553912c81400c41c92ce40b20010624520b4d35983515155400c720a28b08008318710810624628e3d22c934d2c100318724d3882488524d51c9181040104201148004081148246209245208143d30aedaefcab9279985da70071a75871e7e089350d24d2c000420a30d45565b4145535981470c628c2400800000c51ca00010110830b3d15186dd8220021410c31400c520c4142ca30e49455738b14404010524700404308524d4556594c71cab27aa07575d871258708010896379f8a26d944b1c20c00c210831010624b38f20b28100430b34c2050031c934d38830f0001021460c610508628e24d0031031cb38f4d46125955176db7dd45314934f4543ce28000114828b2ce49459869d8659a58a17db6514146145980020021441c524d40d3d12cf4947986195965db75d54934e1c000218624b3104d46124d245014934f39049434e45538f2c041259870f2001041451ca30b08000218620b20c3d041034f0040c418200420828d45561424d41341048b35138d0042092092c618004214830e34a2cd69e79c7da79960d1c000420c00218820c31028b28b38828b85971f7e396675b78b0041cb8e39615d76196851ca0031ca6184d24541c100420420c4141c83082cd3512cd00318214300314831034d4144d050934f0c010828c40f35034f41244c48b34f4144cd4104c80810401c008618830d39024c40e4553d341018628004308210614908628e34a38c3920031ca34878c4103cf1452093400c51050020840c21893505187185960041cb34d4135da28b34820638e28d3900c00031451831441cb04114010824720824614920c08008418000308524c1ca1492890001041080c50841464124ce30a34e3c010714520a0c21482491c420c41155240000414724c4135596de8639e20c00c40c728c40f3d1512558085104209148246080002040
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t14 : Table := mirrorTable 25000000000000 (liftTable 2500000000000 t13 2048 s14)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g14 := gapOKFor 5 4 9 9 t13 2048 s14
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all14 : Range g14 0 2049 := by
  apply range_by_chunks (block := 64) (chunks := 33) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v14 : Valid 4 9 10 t14 := half_lift_valid v13 (by decide) (fun j hj => all14 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s15 : ℕ → ℕ := efSlots 40 14 2 0x23e08e1a3348b6a27e88521bc855e0fb82a204e7fc9f987cd9ece79d1e1676d5d4e73d1c997119bf26e55b3b6b9da9369019ec665593f639188360a57d45ded71f5b4966f58315a9555150652b145350093ad4d592ff4ab124947b518b44d10de42190303f6cf8c3cd4edb3a1ce2f3728d6b3450cba319cc0d2eb4b542be8a9d291c9f2267894e23f48a320fc7e81e547441bac68a188c5c2159450d12904490fa038a0cd02e60a14222070c15a04040af0160002 0x8dccb799904ff8de318933e888763f8633e3ac75d9c264d23fb32fbff38d84c112abb7999996911048bc649ec91457ff9dfe7a38e08a98c0539bd1b67e6acc3246f9671ef9668686f3738441767728ad75b9d1e5e3064294dd223119da55448560a3f47b05f51f9218b46dc8fe6e516813347c4f17f92efc83ff5397d975707f44e3dcc8c65d26cc26d782e0a36c9cd3a29e2e329f7727352de1133391dd09178a48de6727465896692de722327a2f5777bced7866d0bb8af49553dc4a03b8d1b3489e5ba923a044d7e0d88cded4c86f7ce44958dfe03bbaea58e6191d2498ed231ccdd307ad3ce0f97894c84ae684493908fec8d4d6218a1e5d8de4bb6ed091b26cf3749b5cd13b425e24d637b8e073f48da61272bad1a5f690e7d0d89b6382577a439313a6cc244ea27d0eda519a3e823a77bd5e014c18d3341c9e49d0a89419c626079464ca0899d07b99b9674e1d2e76cc3dd27e2b8e9c45c3d096ce1e083244812705e72486767dcb4b8e3e3a7ce4484e263778ceede0d487ce826e2de2cf24a034e5336b6dd36961003d8e98e3524be82a22c074ca51bb6950925f939447ac7d08be6759ba1454d6237a08921229f96bf50e78413bd3e0d2bafc3167b87b526de1febc4584449e790464812b39d314ba1a34d8408ac1ee4a79b61cca792145d4fb47fd0d134f1cf4f60a7a24f2cd400c9349e3b57ecd8e4efc9dd3389f09d33889c04e4d8c42a1349e39cffe8c70e7525f60e0cb0e3b8f802e10e8aeb7925ccb61925e44bc5dfed8e35b51eb389317bde6ef9249eeedaec140b4867a12d126b3c05178f43813bed24fa01690977b79df523768eaeb519a2641df82c52ee9390a79fa9611ba5ce2fc7757d41e7a34d94d83ffb69638861633a4e3f5e70c7487467d4c2de8f4844cd223674edee4c253434d1e1c82626de724af27bdee73df4b4c69f83caec94d17427883cc62478b4e26919912f899df5ce6e92f676c9be9d5f89e49cbe338dbcebf4a8122537d4359ba584f82754ee7cc653b393e522a7d3619d8f824f960a5b851727b658de032f4d12368e74a7e13b8ca19e230c671b9f84611e48d8a4b5db768e8dc40df939eed645edce9d290f4c3852f388ccb3784d9e78b9b64da545113f408da9ee4c206dce848cdd8f428eef537951a49de31b8d13f5ec83aa9e05d11f866d284c1222a0752737724879669da6e272648de5d2b9f88b9333bb487a32722097347497538c9c635f47d2867cc678a6cdcc834ee02f2a298293a003dc047902b0ec2e33bd6ba4640dc86e1db790ba0af12e035f6adeeaa589bb37788e97e6f34a4b891a285d72262beed32306d6d66904b26906e73cc564261b8193afcd95df4d3524089002aeb9c49e6c1defbb969999921157bbced8d300107310378e67c98a2c534336d0362ddd4339db348d00ef99921cc8d 0x18a56abb3816552b52a229ccb564956aea026ba564a2cd85b5d8a66a49a2899db51a6c8a86562544632adb50a125ac994c9a3552504891483b0ae18289554a9544d2b9513565525595149a82a4168710ca94c92c669ab00aa50a165a99689dd58a5445725b576d9858ab496c62a255aba6948955487169a995a4d22313585099668cac220b555d1055b52ad93532944054aa135ad4434594b56aa4d06a2821a2844a955b18256c4c592ad32aaa6aa144d89599221d22e9c8baa20c48756d311a55524982cb524a2941a8855163558ac02691a1a246a5570d554192caa22a24eace93315115d52ca8362ad35306a3332b456b7ab53442874b34aa545bb5c27252994c52ab36e945aaa822a4221ae68451862b85b638dad2aa8b6d44a02ab54953574b65a55d261a51259daab526ce50a98ed6332daad4698355aa58a6b54354a356ac93416156eaa4da82ab60cda6d72b4632d293015326b5b2c90c51ad54551b14c768544aaf04aaa98a956c4344d02d6159552d5a6ac2d0ac886399474e35b4821381a756b68b1468258594639556b399ad4a923b24a53644aa2a32e8a225355ad3665b36dc85098ccaa36aaa0ca41650da9a196b22ee50c112aa4124a552cc28946d4a84398c3955a902b2a55335994da62cb9a41c8b6d358974a972556b689489254b302b5bab69515525650273b52456ab2714a95a2ab674a6dad8a51a8d95b6a934368a53652529a75041ada8ce6dab12d2524ab755826a8aa35582a5acb5575c53052a55a836ad54e4c946a956219d2d0c42a482549a4964955b26d3441165b26d5493492c952092a1185a5cc2354ab14993955ab60ad52a50651d75569ad2a0d562a8ab20d576a92525a46adb398adac10572ca52536528b6164ab6d4d8ac528dadb29736aa2d4a94726ab51256e720535255454b6aed6a06695248948b6b55274a9748d65b689c12ce9a32d94cd66552a6a04ad54e18ce10a95b148a19a55292412aa441853ba26b4c2cad853412982aab62a998c8509db66d3365ad5652228ba62a2a913652926e24a95acce6b554e314d0d20b1468b6b572c0e42096d639714ce3089a85a1ab2d5a554d435a0591611b54a8caaa907aa9150b71946c55155ac51849a6d6b2654064a5a6316a75b2d9836aa0ad92abb54341649ab562956156b28d2ad560cb15aada6635b8ca8539b256aadcd2452c325d52d36975654956aa02915b68aaa5ad8e36d0ea30c510b3ac2212a20aaad14bb66aa5194ca52721d6ed152a966970a11656af6b516a6662b06565aa360a9a55d4454664b9ab922a22a9a4c155587552b122c2c4b201a8d56345508ac14a292569a0c925552c465b57091822ae89cba25c224cd48d9142ab2aaa65aa4d191b520c6d54a910a2c20a2b0592ab5694d16115ad642a950114a6564daa56d5045d5568221a98b34c850d64622592d4cacb4709554894b2ead522a31b496a8d0cdb756d27511528d5dc8b4cad342852a806acb31a4994a98470b412a0ac9454d5255356454ea59154a95548a0c3a86e0944890525562c994c9ad242856daa6311523530a89b2c56dcc8a2c92b328dd6d0d9a29352eb202bab54935699ca22a56a55340e6eab528c
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t15 : Table := mirrorTable 250000000000000 (liftTable 25000000000000 t14 4096 s15)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g15 := gapOKFor 5 4 9 10 t14 4096 s15
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all15 : Range g15 0 4097 := by
  apply range_by_chunks (block := 64) (chunks := 65) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v15 : Valid 4 9 11 t15 := half_lift_valid v14 (by decide) (fun j hj => all15 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def s16 : ℕ → ℕ := efSlots 40 15 2 0x47ba8ecd1c22357c6538bed164e29644d6890310ba1ea436c86270ab612cc2018351053207bc09e8084ffadfc23f2b7da2f9f5f143dd57b08f4b5e673c72781aeeadda73afb754ce92dcf5b9977274e391c40b8206f7edd9db88b6ba6cced83dad1b54769d0d22da1d33e066fccc95965b26f643ec7198b7b1126162c1718022fb05e9cbbf974eae405be2b6716a1acf15938b1095f32b895650ab3d53e2a245398a5e148f28cb50e6a0693dda7694e109ab132a25f64b3e950d278a498488a8f451bca322459a89e510c21bf42ce843505720593ffe7e88fa29ef63d36791cef59d943a8273ace459c2c37ac6de0d8f9acc34ee687cce69977322a6304c2f980d2f685d88b8096a32c9857d0acf954829e25258a1a93db27164cac9639270241e46a48aa10ff2156414c7fb0f961e643b6873e0e241b9c35a86898cc118cc303c5d08b4615d62a4051e89e8132c24f4475088f10681f383ba07190d8a19b030605b70ace1404255843e07d20e3819c82e6050608780e18164021202bc02b0000 0xdd091d4eb3f548cd25348cd623f9a774e1eddfd4de38b36cfb6b61e2d22998b3d36401221177ae204e38e29b984d70d0dd91d2ebdd0491e0ade4e9be7ec0656331ad8909efb857da5273919fc235df23baea785e33f9135c039cd321138cf9e4d2081a72186675bb336b37a0bdf33b8d333932f472fac8d499d2f05e127e41e197a859b34e568b40838ea23268f6fc652b7247a0b4ec93d3a8c93bcedccead63d782e2d19bd87936743d23c5d55e93b60249039e75c8d3b1d2c62443e0328e06d885f994e34c9c899f622dd0a4bad934d824c6e099025e1649a0ede43d2323e253d12908dcf1f93b4efdbea418f4ed470d70734eee4ba4e0b5a7b2e3510aa7ec92c9d82d8f908224a40f7a60dc366a008f534650064e3ee674d1074942624daceb73ec9cbb44a646920d88b0bb7ed3738f378c9a72e825ddace649ef9699c1d9e67849f9e13e5929433f3a7003ee71a8be63a6d378894244e137c43ebc89044e388d93d62d3e1391499d2e1341aa8c27ee7b77e212327e788e3ac89e4a0d79e29762336a328e1e6ce099357a390ad1809e13dd93ce46c1e700146f447abba8b004e65cacde12e90a4c9267d7a4df906b4fba011e5de4c75f1847a4e774c42e77de676688f66c64429eb88e47293446217e9b987d95b3a31ce13c3e3a5126b5ab207264d5163b2ae5d2f53d336d1907209cd2f9e7e7ad3e5f62a77fb33d178ca1a018250a6057a5ad4e6348d179e82b7c42e76421dec90f3b010c265d9c549499a423b32e37d1d3dbbab129d81d89a177eda250ce36e252d8fffbd181e12946ce54c144c594ba52e4a421ddde4b487ed9493815e4e4705f94926bbcf21c678cd76423ccdf67866df248e6531a7cd07ba17b5634d7a94883d5e449df13572681c7779275071919f96fe59a5b89ad1c368982ec2bbb1c249c7be27824e6233f4944c8639244937974e1aeace1eb9d0078bee1e3bf43907479079022939511da99e4905aa72e745c6723d2cc5e111d0b8595845960dc92f7e4dce4fb9ede36ed11644b8ff94cf8c05dd2708b3a347f5fb3162f767723a770a974c8e376f3907424b8d45137f9773c24d33e391e50e43750447c9346100ddc3db4a1e1ede772d3e52b645efbcb58da460ff23875861257876ef9971838e98264d86775c3ee31f68188c8b3b8984f492fc4907e11d2d14e986b8392a6ed2d876d1f9f82654b47724d2953603a3131c9b1b52274ed8d91edd49d4e102f7f9237c9238e6e518e527492ae7371ea6ef4e0e7e36541cd6810f8dfb742327449025071e99d3b4e24a7de62537d0cef8548d70208b099d4ce9e0236671db6e488da10face4d840719ab3c71a3b0f7844a96193e82e07a229223c33a4b38cd291c4554f07dd64404ac879de7f7d98b87a0eedd0f5e93e3e12f39374e1e88b827b46731f8c5e0d8bbe37393466cc66e39323411d8f4acd0b326e127d1dd4b4e239307b434394a0f8844f52d1d982024892dc5efee6882f0eaaecb978cd31e533c37797752f47d439b695eed20f135b2c3159b2fed8e4c50fb58dde4618b26637f494ce899f1df7f28dead04cf823a764825e74e138994b2fa7f9ee2737e2108d0fbd68cbea63424f4e04654b2324579e27a4dba464d379c23790207fb4e89e884b98d84e277a1b19cb3b353f63a978e722e1ea67d090b862d878465793d16d94eb878bb42f9ec079e0ed9d131dcddbd60b3443ca226d8e67d94d3db2990462d2a7b6da2d3700f6e58da1c104ae617a438722484b4b5e183c88ffb6e39c2eefa23e4fa4b934338e7c3229023bae8d1e7e2f9306234dce295f225372262076b310a02e3531df2788afcd0ce900d1ee6bb8463484910e4c8e42079c8f69aeda9ad1f8bbb4acc783726cae247255af9e49958bba93977f92f92e2f93e0134b441d2ff8914b4c545b4e29239ee7936dcee9e033764e7d27412c9e7cb1117c47d9d63cb859d1a59a406909b9b2fa279222cbd672a3b089ee4a83dde9528e36a12b512f8c25b3a64de70866d2608cc37e628cd26cb70c11679e90af2e4e4abd39e9842de1e4888b7e5e47a51e9aceebcea4c6e97b4bdb81000d87a74634cfa758422b59d8bd897b1511838b823473137e599e9eac98a67cfbf130f9c48b7e6247ec217d492b8de364e85a52af65fa7dbf5b5cd2b83310225760a438524249078c9f72f9b863383a078a457136ba8e672f715a167ba5343c3b4cb3531a982d91942b76ee3972e4dd1497ee6c660dd6626482247ece224e52edb0a2ce48a4bbf510e16f908e5282679ce5f947b48c5ca64eff1d51152ee06ebff24bc6e4c39883b49fdb85f9352a399f4c64b4d735633762974928f5e49dc534dd242737b7422124427cd55be3b47899eb93b438768398dd34eef9dc143ec23b4ee7e9dd238653641d5b2443ff253033e979a43b4909ed26498bc9969049e64c588a7d47259cd230d32384211f1dd8f796e65ee11c9c43214c58e767e9e2fb8e264434e6ffa6e3a0dff5663c8f6520fe5e77df90d87d89c79c4255fba347125a1f4e51e444e32f28f2e84e0dbe541804e1390b0c8df97b83a74373783e484f59e6b4a7f99f46ce7d8e39851e5f88776099dc9ce34e990add86f4d73f43ee76c78b138dca2493f9e7f61394aa8ac3783e26392d819b8747d2836854cc84c139cd53839c4e1f52e7217a6c060d673754d3dfe1d6a4e319ad529b4be427b4af07899e8dc5072e07393338d133081f523163311a266db725bdf78e490cd3bb738c93fca3b90334ad254513708a37c09b9327a582ad1049f9d85b336a6fc424194e485f4b9ef881478b988f8f28ed91974d34ef74522bb77bfe63831d9977874b61610c631d348e80884b4e225903768cde3a78cdea0314e8b9f88 0x6715aca69aa892684e31b59424ab4969925baad456c0ae8c4c626ab02b52d13b28b32d3a24d486a66a60ca15a6eec42d03a49092696a24474c8255158ad2ac556d59422755414849236950a9b91b150a894125566c3196a54a0a132369496b3555692c5a91529da5568990c456aee326a5b54cb32526656968b65588226a2694cca6356aaad635158672469152a1212524a611a8852ac55d6aaa1349a69a19896922ca9a909282a271552876a0ea932953b265696a56aad4d5842b2d2a6a58a374b5a62b51552ab4549025a4e224c4c6559975848acc54a96b6512ad92a66cc2599a59b466d6e8534c88a22358d34552d53a8a2395304a6466ad2a2c12c0bb6aad589a80452114b8d1231589611d5ab36249a8552a52a52d536b8a9562164d0d5a2aa8a67526ad5b4f2512265752a968a952355355919a316d2a7394b55a46c8b2aaaa4e9566b14b6d25b9add4b01a3668295b582a19b8b6e254a9424a4aad442ce4aa3474a4c8946da66b62a5a214d4234c68c9614a552a249aa4991456254460449da9ab19c960b55048ad93149561cd9d491ac410d6b93458b5d234aa42da6b64d854e0a6855ad26ad35989745146525c89555b45294525050472d4acec96c4d50b55549dacda052cd232b8c4a4b517150554a5355056e502d5959546ea9b46ac2d1026b1334945ac2551145548aed28a2128b25702d5ad0a25550a614b646d448acb4650d883b66248acd0d0d8aa94a6d5b543483359332d40e56adab554b4b50cb550b66828b5cad4ad245314b566b332959aaa5472ea51926d5806c148a041dac024d2b2a52a9a0a8cd152626d548692a5155529b2b591964d428134269690ab4352acd4d55b4e484a44922ac1468b5a36adacca556c2aa1ac4ad591b2d256d423452553a24a7610a24aa2d18d436155596d55523a61614ab490d42866d5dd09162bd228853b55a5552a2a6236a8a4cd5aca6b65acb514685cc2b48d1ac2a54155b4b729698ac48a0695ad956a5566aaa94b7552c84a2b594448544d2569326a89222b124cd52aa0b1b16b92c1696a9972d4da9682152c3098f6293b72556ab5155595565217551ab5aa1942c491a84d5844aa56b4ac2d59aed2aa52a56750924b52e91685185352a435582895535aca6a2304b2956d66a529a4aad5566aca5936b4d12b43624b46d4d052d5b2923298d5a558d92a95762ad292b0795d18ae932d8d2e55934a5d252a924d2a5d36d31942b8b0992492884d2d3ad7505bb6430259628c4c555962d5065a852a526b0a2a82966a16588516b5a224eccd659aa4a2d65501cd4aaa496a5236c8da573a56543285a6965aaa95551a8f4996b2c54d34550a869a45a8d568dc43595ab195a88ac955aab0e024d52c96cca199b8d515536355ba2ec2b26b54addd151a100c6852c8d7716ae85a928cc854429452cb324416d13b4d594a32aa368a5b9c9a856daa45842d539598d6a29516206951095b5a5928b34a4699893450dab4ceab22a8c2c8a6b2d4a1b1290d40a52caaaad956ad54bb2205568a54354dc930a2328ac92ab2965ab519ad63a0b5149a7496ab37025ad54c8b8aa6da5934256c4e2dba6da9aa0a25136b014965052a4965400153492a505349406b6452282acadb2eda391b52164d2db2a8e89955ad20766ab4972c945682e35acc56ad34a6aa49a8a6228649d9561528b550226e955ab54daaaa9a5281584a46c295a6b289a18aa26ab996ad851648ccb129668a4d2d6d48454b023454a2b58cd4e55a10d12adb50ac9ced28b62aa6294d596e45b4112669a514a1150998a4ad0bab477589a50b18042c545dda956b26a1ba2ed5636554558eccc299b49a55920386aad549a88ad4c6ad4d611d8b558ad12cb0a855165951a6b4c978ac5554aaad34b2d0a615352e752d89b6252b492aa959c05535a292acd3599b9222d6b4508d342b34a0aa286b252a50ad3055a34d551918a34d206136ed0575ae5a5908a4924c868ea14c65b65d2a5924aa525d2964d53a58da64ba8c5d4f06a4a5aa3754aa4d8d52d58ca624a6d5a50595b16923616a4596b64d29ab3555aa92ca52b35b54a690622b29ad65548a0d5612a5650c50b44ba56924857352a52aa5bacd5a1a96b52a910d590ac491a14c2ad6ac5574253554d55456ab55276e4a378c861a5420b4ad95a74cab4b41a4eb46c682aa5599246a2248ab264b52591509114d6a2909a557694aaab3552b54dad4b02891a8cb4a7696d54152a1ac5896a19d0b14569ad36b29ad59928ab6232a2a5552d56e508a25ea34485dd5b30a158496a943432e25555b4d55436158c5a2a92284372922e552516215b525a6c4d5a91ac2aa1b55299adab62d68b141aa24912909396d55959aa5616a84b4b21640a15934c4d6a6ca555452a4b0955b23254598a82caa52a6a59201adc1028941b00d5b24c52ba7152aacd4a666b3569465125a95a9d68a0b3685569856969556adab53815a664d66096156d5b294aa8d85859a892336e08d853169a8915b136943285552285ad5a075268a4228a5ba89551445521ad1496646b2045a1ab16cabb154d4d5a053b5055652955054745692918ea6259a502d9adc9555685591b49b9a95a7105052514a516d55489d2531451748cd65ab25ad50b283950d936b2da12a9625d68d164eb58411ac495cd9c3549464da8905568349cc6acadc9103115235144c92ac922a552943498b1962159422d2a36b32db14899297162a939a115aa929214a9523b68ecc2a0d6d4a0b362c0695daced25b6946b354b92aaaa689b12d5694e72a5b462cc4d56556254a8b4aa575322452796d5ab257328aaa2d5859342354a8eb655a52a52a550ac92366ad5c4348d462458e94425100ac8d5aab6e81a41a2a5ab313290654e228ae55a551658d62228899650bb5b316cd2ccd219b32a4daa4536b4a9519a890d74cd53191922392d2049516aa55456a32d697628d2b2a5a6a10d595aab52b4b5326e54a64ab82b70a554722a0a484aca9a24b48cc2cb2c9642aab5d51aa508ac43292524242a544b12730d45635aaab56329994b22b2208d5368b4b533252669956d2b263bab51184c8b552dca544ad1a4b55566b494b6264282952b4c61b35524148a8546c4eca854b624909415572214d5b551aa5a8d455209971122b4b248492e05a11bbb2d429832b32b095922e5a668a6e45a56a06ab231918ba81b515aaed24cb496a9214d6c6390b248aacb29ad473
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def t16 : Table := mirrorTable 2500000000000000 (liftTable 250000000000000 t15 8192 s16)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def g16 := gapOKFor 5 4 9 11 t15 8192 s16
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all16 : Range g16 0 8193 := by
  apply range_by_chunks (block := 64) (chunks := 129) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem v16 : Valid 4 9 12 t16 := half_lift_valid v15 (by decide) (fun j hj => all16 j (Nat.zero_le _) (Nat.lt_succ_of_le hj))
end Packed49M16CHLE15F12

namespace FastTable16
def rootWord (n : Nat) : Nat := if n < 256 then (if n < 128 then (if n < 64 then (if n < 32 then (if n < 16 then (if n < 8 then (if n < 4 then (if n < 2 then (if n < 1 then (0x408ca2c531a003fd8df098ee003c56181ffc40031f70e7aab400310f935099800309f6d8bac000302b92c64e0002ae273ba5c2002745b5b201a0024cd30b70600021f1f1eb5c6001f2d20fcdae001d91d74ce1c001c93940c494001c0c1d2b65a001839f308334001785100fede0017678ce01f200152635325460012d0718d13e0010abf21efae000f21eb36b5a000d1d7516394000b91a530d14000b162f1a2fe00098a167f26e0008916cba56e000471b829e3e00046146c198600035a01d14320001fdebb08820000fa8031c22) else (0x8f4a938c648008f0b906bcec008abe6c53148008840879e14a00846bed777740081840d0c2fa00815725c4f80007c5c1266e4e00788394acb9c00782e2dcff2200752311014e40072c58ed438c006d115b3c952006cf76af917e006c57d4c1e4e006c4653fa6d20068a62721f4c0067ea8622bba006456f329cf600601f0d8a78e0058f646a535a005459c50401800501284eaa44004f7d9cc418c004f1e370116a004ce2a3e1ca0004c659d2fe12004baa3ca8758004b324183c7c004345bd68d5600430f172fa420040a83c6c912)) else (if n < 3 then (0xcf6c03fe04c00ceb334ce33400cc359fdfaae00c5a6efeaf8400c3bd6d92bda00bf2f705e68400be475c8552000bbdee9d83d400b811d9e43d600b730c9a8e9400b1a54a05a2400b1769edd6c600b12d06227ea00b0e124aed8600b073f26164800ace764e8bac00a4286923d6400a416d065ce200a377906e9ac00a283af6cf3e00a1db675f1e0009fe21b4f3e4009b54a0fb864009964e92712e0099322dccaf000984e4b0fc8800968b8fa4e3a009424f609c3e0093ba0b753760092c92ec039a0090cd7bcb19c00907f167d7b2) else (0x116d6cde08d601164b6001db801156ec4d53440114177c634d401122171df62c0111b68ad3d2e010e875dd30b8010dd91778d06010c904251e0001077f745137a0105ceb0fe4de0101b2580a8c401001ad2080d400fe7c283895000fc8d054dbb600f9d11d05bdc00f72d054db8a00f4ac04674e600f25b0dce48e00f02a9bf4c9000efc076e447e00eb9825f25c000e9291f707cc00e7dcee8331400e6a8337aa0200e2b88d01d9e00e0efdb42d8400d81797f790600d6963f5267000d62558d63a200d478ad67e5a00d047d4fc6ea))) else (if n < 6 then (if n < 5 then (0x16e55bee0e7c016d50ecaf452016c36d7bf824016bf31889056016a09399aa4c0161f6023e4b0015fab721272a015cf7d869bd8015c9416939540152d3c5d61ce01520b78f5b30014cd70109b40014b86d19234a0149dd880c1300149b3f41381c0144ec05221e8014496f7c875401406d61c4272013d5c9d86098013c00e6102b8013bc74a4759e0134cd79c4742012ff7311e220012e710753778012bdee4aa300012b85718d2720127a050068fe0124902753adc011cc8e331ade011ca0d64f2c2011c0b272d1d0011acb02ca270) else (0x1b9b9015bf7c01b7538de66fe01b718013718001b1cd049b1b401af80dc7161801acbea77c02c01aba2d35c4b001a678a2cacc801a29cbf09c3401a0750b141f8019a47ed13dee01966ea714b3a019581eede2de0190cd505b53e018f658df11d2018f53f8cab90018f526fe6c900185862c860600184a32afc69201848bb048f840183790da054c017c1c539c6140175d1f7f62e6017587c26c00c017534aec255e017428a14ce8c0173e61b2ebf2017349de8e7940172942116a3201726bcae1b9e0172658d5f3e801724fb53dfa6)) else (if n < 7 then (0x2011f5f143b001fee9e2fd66801fa58f13524e01f8b61ff1f1401f7cee5b3d9801f736011ed6001f51ee1fa2b801f1c90cb198401f134d5cba3001f12f171f53c01eeeeff4cea601ed55b078f7601e986aedeb6601e8391aa5dea01e7cc7f2b5c401e4f006ce95801e0bf35046d601dfaf27ac0da01def65051c7e01dd72aa54abc01d9e7ecee6b201d17bfefbba801ce72945d10e01ce5147d632401ccc30bcdb9601cb15c0c273601cac61ff897601ca994e5ffda01c3fbfd83e0801bfbe4fcf6f401bea51b3ad1201b9f45fa0170) else (0x24f9ed02f364024f60d52de76024eb9060609c024b58825a9e40247f798150ae0241b4577209a023d6d1641e6e0236f9a7ebe0602337162bb7c8023088fdf17ce0228905db28480225c7476bee40223f9fbb819c022265f1659ea02213a812cb320220808e3b33e02204b1f22cba0220390a5dd92021ba40a2a8d202171c2cda0a20212698f0bb580210eccdc8310020d44894bc78020ac8ab263ea020a521c563e2020959ae4eeca0207cfb9706400207ac6343a6a02078943a7a94020753e97fcea02047eda6d20c0201c45fe650e)))) else (if n < 12 then (if n < 10 then (if n < 9 then (0x2a394490e16602a21f97f311c02a147d4533ec029a055a361e2029858f4862240294523f0f14c029183a8a5476028c3c79307d2028660f3dac0c0284230ffd3940281a874ed104027c1811a3d9a027a5dda7d2640279a84cd94a002765937baab20276414bd211a02753014481120274c3fcfeed6026ea98e31a7e026abebc6424a026aaca26d966026aa5d769c840269d737dd7c602690e9487bc00264a82f9e3a4026188bf5d4fe0260b56bd019e025990e53d1160258707bf3a82025609e5efa4802513969065ba0250f4bd74908) else (0x2f1992eb93d402f174de75ff002f068a9aff9e02f04a5aa71c202ef70d7fe5e202eb5821721a002e6d32c5357602e5db1e2297c02e49507e99ae02deadbfb456402dccf73ccdf202d546b0364b802d338c8e99b002d097813e2f402cda3ea2a64602cb497f9c70e02c639b078e0602c46d66bafde02c369fb3c37e02c2a63609db402bf23a8d02ac02bbcde6a6d1802b9c64cc108002b41c6e3677a02b3fbe837ffe02af39e7cda2a02ad28bf15ec402ac77869749202ac6aca09bf602a6ff650f71002a6cf6ab9ea202a59d2ed4cfe)) else (if n < 11 then (0x32e56dc8d182032c34f6bc84c032a141b91fc403263e0d9108e0324074cee6c003240604490aa0323b72accfd803234268eee16031e43ab8830c031d0ff59d392031a918128234031835f3e88aa031588e3ac03603152800dc18e03132090654320311cd841ca12030fd52d2bdaa030ca8e644ace030bab57855e8030a823151cfc03087eb53ae260305e1ece5d0c0305ce5cddb960304279a14f1603041befe94980302fb1088a1e030221d545d360300189fa26ae02ff1add05df002fa8960a8ee202f63da28fdd802f5d0d5091e6) else (0x36ad8675a136036ac1c921da8036ab81cc926c03687a38eb9f4036804802b2e40367345d775f80365d4ebbbf82036464d771c5003644e0ba6400035cf32f2007e035a88edb74b40359c0de6ccac0351e964328e4034f54084fdf6034f09449cf3a034c2ee7734b6034628c1e56100344ff694df000343af2617dfe0342e26f6cb260340e71cd9fe00340b5639c28a033eb877c706a0339bad53a3f803394accafcda0338f48c5113e033882c35581003387f3f7f25e0337dbd3b8d5c0335506cb4afe03344e9c9a9b40330021754584))) else (if n < 14 then (if n < 13 then (0x3b024e232eca03abd011824d603abaf5931d5803a7e05ebea2803a57be88005c03a486b92f824039b3c0ad86f203983b515efa803982fad2386803945eed0619a0393dbf7ad1620392ae4e6881e03909e3b4bef00390954cefa06038b400a07942038abb4fe72080388e911600bc03887ba3312fc038807836024403872151dfe9e03869e5c86e660385462805c400380b53ae7470037fc13eb490e037bc5e9920ce0379c7aee19240376402ed4a1803733b7374cde03731366924c2036d37f52e0c8036cc33d64c4a036b51e88337e) else (0x3f3fc83a0f3003ef87283328003ef4fb015c4803eedb45c33c803eca66cffe7e03e7270c8c56c03e5acdcd850203e54129b9b5803e3c2249b03e03e208bd3bec203db3edc9c13803d403dbaf07803cf02e69902003cece6219b4a03ce2aecd69ee03cbf404f00c603cba2b4dbaf603c62a22c1fd003c5a93560a6803c2f0af5436c03c2b4dfc3fa803c1b35632b8c03be0fb10ad7803be0a1a6cf8203bdbb81e2ff803bbde345d6b803b79cd95c13c03b669f8b2f6a03b52eb6c4c3403b5285dd107e03b296f172ce003b0bb9377376)) else (if n < 15 then (0x42b8c718ea1e042a949fdd06204252c7483e1a0423fbaa165600423b9b12221a042223117f62c041bf493a0d34041b5b62c08fc04185d3fc256e0417b40fd7d08041771528b10a0416cf7f2d71a0415ad49dd3ac04152eecaf46a04127e94521da04119a30a2746040f9f1887222040c14fdd32b0040b95e6a6d5a040acfdc7af6404099a02066ba0407dcb927bce0405d548b0e720402c755a47560402b87daae12040015aabf0d803fc2a748a93003fb05266317e03fa30b51ebc803f7adc80902e03f6f74543f5603f6250cd46ec) else (0x48e00fb14cda04859867d547c04850423d810a04833afbf6ab604828d390a1180480f7ef56e1e047b197d3d9d2047769007ee9a0475601ab830204717af93198e046bc361bf5d60466e0db568860463fdf07f75c0459960de028c04563638589c40454c399141fa044e5d9f5f7ec044d595f629ba044c111d411a0044668ca8fbd004445ae1e0d680440b2bb31d2004403ee06c740043bd2d0480dc0439716b7ba900436a44e186fc04367e41472500435b1af134b40434c0ce7df3604342a1d39a8a042d1edbf8704042cb16dc9944))))) else (if n < 24 then (if n < 20 then (if n < 18 then (if n < 17 then (0x4d5a79e1d15004d0cacadf15204cf01e9f96a804cec9d00235404cb9c745f18a04c575b376ebc04c413deeddfc04c10e3d55a5604bdc0f1d9ea004bcfcf4f31d804bb5a86d57ca04ba47ddbce6204ba282e5212604b6e41e15f4404b691c93d73404b662769892c04b42d68f412804b429a026c4404b12611af83a04b050a71f69a04ab3e5aa91b004aaa55cf077204a84b307497004a6394c8e12a04a4bbfdbaee604a17dbb83cc004a109e0be6e0049b53d1608300495fb76d15740495ab7eaf2600492ff8b1503a0492c631046ec) else (0x520a45857db2051b92792e4300514d2787863405137ae7368e4051350e6495960512b9b5573e00510ab2d36c1e050d5f7f01cae050c62b4f47d80508db74b4fc2050871c013b3c05071a3cd327a0505064ed6cf805007a279d7f804fbc6be2dacc04fab22a6a34604fa7cbb51cc204f9c2c8604ce04f54ccbd000204f23573bd18004f18e33ef25804eddc64159ca04edc0184f4d004e5922765ad004e403a1a11fa04e3bef622b3c04e10bf1174d204df1fb7ecbe604df1753d326a04dbb2133ef2404daadee553c404d948f21af66)) else (if n < 19 then (0x56a41fccf01c0565fbaefa69c0561076108f90055eeeff86c68055d874693a84055d3cb335854055c7673ea7c0055c582e522ee0557557b30f780551a835ac5a405511e60a45100550f24f8b65c0550a7ec16468055063fb2d026054fe788ca8ca054af4a7bfd7c054a6be29cb9e05477d7f872fc0545e368417e20542fb0585404053f5fc1dc38a053e39f1847e4053bc11ea76b2053b4e21e0f26053a97fb34d120539d36a27d560532fc42ee22c0531811b851a8052f25aa7d7200528d193298e8052787a0c025a052478a077c0a) else (0x5a0d57f1642005a05a6c90032059cbd32a2500059b93da0adf005999dfb3b3ae05988eb294dc205975e894a07405965a1e9096e059501071cf1c0593a975db1cc059376543f9920591d8671e7f20591a08371864058ac7b55ed26058a2ff931ac205897432273a80588210fe95c805857b5aaed220584cf036e17805847ad4463f80580b55c79212057d6e904a000057d57c47e7b0057bb159d955c057b92b6205aa057b1887b2714057978dc9874e0578554b029b605775285446ea0571df6d84092056e9fb121e28056a6f3f4ee8c))) else (if n < 22 then (if n < 21 then (0x5ef77d7ffd8e05ea4e87f036205e62fcfc88be05e3063adc94405e2a1beea61005df35ff45a6205da8fe7c8d8e05d9b21e514ac05d82d09a394c05d64ee4e5abc05d210cd316ce05cf38f1277da05cdcdfffe43c05c82983b6e3205c6d6776e41205c6d4fd224d805c4bcf830cc405c091c3b28f405bfaa691f77205bdb54f01d4005bc477bff18205b59a98267c805ae7d791be1605adac5cddbae05acb53025d3405ac007c1cf5805a939d89abf005a8ad944f05a05a5c89acaaa205a52b5196d1a05a306904c4a405a1fe2eff538) else (0x62b3cd2a8b820628a23bbeb720627f64f2f3800626b7ac2a8940625381962d8a06252bdc452140623d0443f476061e70443f44a061a05ca76a880615b5bd4f11406152e988eb2206137dd53bc86060e83d306a50060d2432142fa060b1a34441680609ec4c2329a060946beb92d20607d430059240604267bac72a0602a888e278a05fe5c733dd3e05fe34665b52205fde7266be5e05fd06a30806c05f8cf6a5727605f8752d0c4e805f6647a7e26005f4250819d5a05f21977baed405f1ea25160cc05f197d03d8bc05f047bd7a410)) else (if n < 23 then (0x68471b9e81c60681986065ed20680d1b0f7a38067dcb38d2ba6067dca5272fa4067cd4a55de36067aecbb575280678ae0768840067720eeddbaa0676e6792731e0672ca3f4034c0671d7a03b104066f1d224be040669d0436a816066986aaaf93a0668144f16f6006634e563e8f8065e779f9fc62065aa40b37c04065a369d08e44065a1e4ef401406573fdbfa426065245b5fae3c064ee5e073574064ec7a9ad552064ca560520c6064ab57490916063e127bf7bfa063abd36e0cf006387b4d7f0c206345516125fe06322b71c8448) else (0x6d3220757bd806d0cfce280f006cbc5a13a0f806ca17e59a84606c2175d4fae806c20702e7ca606c1f4d62b3f406c154e1c729406bf2431b8f4806bd8e619493406bbc96223e2406bade3c0287206b84d865265806b6043f5f5fc06b312c36a44606aeb6f59292e06ae05de93e8206adebee506ae06a7570f3845c06a6fe8a6758806a482a749dcc06a2cf1bbd0de069e4c18fcef8069dac11d889c0695c13c5caa80692cea476454068a7e330f84e0688341accc660687433e17c8a0686d853833c2068658dcd41d406855c98ef4b6)))) else (if n < 28 then (if n < 26 then (if n < 25 then (0x7100791d1338070fe71a72d02070bdb5e564a6070a51576e052070a3eea264d40705d7145aaba0704c23741be80703f53523fdc0702f2a929ad407027101ac4bc06fef12c619a606fee12a17e0e06fc6abd199a606f90b57a1a3a06f3b793dafe606f34d378ebcc06f0df14f76c406f087c6249d006ef90e58cce806ee2add7fa6206ea8b4fc00ac06ea869ad16a006e75ee02c29806e6c89820c7406e58b3eff49406e09d3cdc05006db246a8371206da70a6c7ce606da2330974d806d9ece27fdc006d9901c1c44c06d596299f8c4) else (0x75268a325870074ee0624c9c8074ebb0fe6b54074b7d400d13a0745dfbd475c20740d326899880740776e2851c073a2a6a89dae073619c893f50073282599cede073264d66d1f2072eb43f71edc072e5fbb148c2072dcdbb1a13e072aa49ab92800727c83c502900722a0f4cd87807200245d2a7a0720004b22504071f92dcf3744071f5e904e986071e574b5e432071e14cd94378071d4d31a5adc071c4589fda2c071a02c95b3de0718ff5ddc77e0717673e7986807168b91631c207126bdcd2a92071173330dd920710e685ed7f2)) else (if n < 27 then (0x79fce49fdeaa079df9bd01b04079c8156992fa0797df13e42d00797595bf3e4e0794e59ae68c0078fb122fa8d0078950eabfd280787551e4ee4e07831257f70660781c53380696077fc699b1f50077f543cb6cf6077e67d2c183c077c153b2af68077879d6ff27c0776e857ad2b2077628260256607742d51b8e4c0771eeedf5b06076c8c7757b0a076af78062c14076a1b808e16a076762e6bce1207631ee769a3c075e4306f5d56075e0c60bca42075c366f6a3a0075ba585f9912075adc58c2a7607536c8985ec807526a2c09770) else (0x7f1f097499c407f191fffb77007f122a2633a207f0ca11f90b207ef75f6f4e5a07e34073b7ab007e2265c25ffc07e0c51cd9e8807da6d8100a6e07d52c599e60007d3792bfee5c07d30f23713d607cd8968b03ce07cbde6e3bd8607c9ce2e9f29c07c6f1992619007c658de9052c07c5b174c323007c3ccf62667e07c06a090608e07bf97f1cb37a07bf347f6f8e807be12f8f46c207bd80f8f9f3e07bab4b2bcc0207b6e2bf9a42c07b5ddb74610007b41c9798ca207b1c56ad21e007ae85434749c07a3a7d5e505407a33dd12b14a))) else (if n < 30 then (if n < 29 then (0x8496f4e6c4dc08488a6e23910084791035ae380843d3beb545c0843cfd578aa208429d99938fe083fe13491220083d29be7bed2083a3109e401e0835a88f88c62082e1e13d659c082a0da8a1cf80829d9b126b5a0823753f6aee00811700d46b1a080fd3c98979e080fa94df44e6080ea2f28b60c080b265c9dd900805ad0414444080505f9521c60801b846662c407fdb5d68ed9e07fcccb81f68607fc3b2b0dca207fb532f3d93c07f8eac42b84807f7a1c98f87407f67314f7cfa07f664706e09407f62475fde4007f314e184906) else (0x89edbbfdbdbe089d190a612ae0899b61769f740894d9f80e760088f41043043c088ee364bbbf2088d916aa3a32088d69146eb9e088bc46229a0a088ac7a6557fe0888d6afb2ee8088719c0830ce0886f062160560885e3841c348088512500c372088481f29b66408825a095eec60881af62ebd820880a4aa52498087aa8bb9f72a0874c9ef88084087368fabd6d80870f7c1847bc086dbddcca9880866841b1f34a08650b6b602f8086354d6c6a86086065762b4800859c2e84d7640858dd1e2449c08557c9a78de40850fc52f6bfe)) else (if n < 31 then (0x8de9e46f64ea08daa7600de9c08da49e5ae74a08da2aa67d4dc08da18f0afb8808d862ded2b7a08d76f8884cc608d6c6e43473808d6b21b7fcde08d39125ae99408d250d7736fe08cd706fcf3b608cb8189a4fe808cb0943fed4408c947c0ee6ac08c33e784fc8e08c123712bca408bd40f44568e08bcef6b393a008bbe6bef3a7808b76ddb0569e08b74cd7342c408b1910929f2008b16bf0a1b3a08b11d2e6494008ae1e328f69808ab6bec717ec08aa62d77e1d208a94d5bf753808a0f2aaabd6c08a0e282fa8d8089fda709ad9a) else (0x92296b4e5f28092251330ccea091cc1a97350e091a2bdbe92c80915c93acdc1609155b055116809125c097bec00911e82eb68e0091006050410c090e42d9393560909ec48d9ea6090852fa05f760908525341f7e09079278ecd88090689cca7460090483f86bb660903366432dea08fcd9762ed4a08fbbd46d77d408fbbc7e916d608f9f399dec7e08f7f7ae3b81808f6aee9b864c08f4e5367b6b208ecb253ac0c808e96fddea10e08e9604730c7808e8bd9e8410c08e7c0555ab9608e5c3698597608e0af90d69fe08debc81fa506)))))) else (if n < 48 then (if n < 40 then (if n < 36 then (if n < 34 then (if n < 33 then (0x95e6dcc805080958d4e2f75ba09586a5fcee6e0955bb5b15e780950103d23128094b86477e7ce09472118e549e094450030bba60942d48d8e368093e72b4b8db4093e345730c52093d95b3c44b8093d633af29ea093b3653ead92093aa2882d918093a262f729840939393f6c98c0936a153b78d20935320fc506c0934534d069740932f42be77f409321976670a209306c824314a092efc54d6d14092e9f3fd20a0092e8efdbbbbe092c5f9ab71ec0925c5f4b33ea092502e0b32b40924b59946634092456f7dbeca0923f03e0a87c) else (0x99c524d8a7c2099b1929e2a7409996b8f3eb080998059121d7e0997155b30d9a0994ae32c7c2e09946471f032c09930d297e4bc0991568147ab209902d5dd5112098f8885bc5120989a6d7bea7e0985bc05f124a0983ebc6ffd24098398034f5e0097c8608ea4fe097be834859c8097aeec9bcef009748e2eca11609736dc580a8209735b15811ac097075599e5de096c36b2935ba096b2b57955ee096944f2f80e60967e78bc4c7a096665595fade0963e4f68b0ac096313c1b53800962f4e1a20ae0960f753ce254095ec7fa3ffe4)) else (if n < 35 then (0x9d9c8b9854cc09d8c4d9d885a09d44460a332a09d337fd78b1c09d1e737e509009cef931c4ffe09cd54c1e29c009cb3c5bb6a4e09ca9873f3f4c09ca8e73b4fb809c78c1310a7c09c774d02449209c7681396bf609c1ccb446ea209c09effd04ec09bf52cee303409bca728bfa0c09ba6944e219409b852db42a7009b52d511f78609b52991c942a09b47ef0ffc4209b1cbdc1a96c09b1b4d022d2a09aeaad14dc2409adad55c6bda09ac80f23247609a739c2bd7d209a6c99648f3c09a003f875920099e4cb6d3c72099d19de4b1bc) else (0xa19705de7b140a1819e7fc5d20a1586aa35ee20a1297c1f389a0a11b3cd0e6200a0d9b809a7000a0d274d57f9c0a0d010b9333e0a0cd8feb0b220a0b47a4341c20a074ba2167ea0a06ddb6230f40a0453852fa9c0a0444b870f180a00c143a0a6c09ff9251769ae09fdc7c31d5d009fc879eba67009fb94896ac5409f8ec6aeebb409f7ccbd59df209f76a704309209f14b24aa96c09ef7f2535dfa09ee4cde4220009ed458df26a409eca85aa12b609e646c92970e09e2b41b0697809e038c428d5009df6ab047fde09de6744c937e))) else (if n < 38 then (if n < 37 then (0xa43b29e2e8b00a42dd46a37be0a415bfa5e7960a413b571e08e0a3fd5c7318b40a3f5f0e895760a3f464388a840a3e7695edf160a3e3fb27be160a3d38cc25dec0a3abaa25efc60a3a9c51e548c0a3a284d20ad80a380d3f2a3920a3742f416b040a35b65f7f4740a33c814e5f300a30862d390360a2ff859a6c640a2e939cf9f400a2ccacda9a120a2b9a23fc5300a2ad276b8daa0a2a6ca2edc060a27a62fd1ace0a2618abbf1340a22412b848960a1f24e3a1f160a1ecc69de1960a1df85a15a1e0a1d1f1ed2d360a1b15e92f6ae) else (0xa8d5f6f4c8b00a8cc86d251dc0a8aea17069e40a87c086f1c4a0a864f321037e0a82a61156e780a801d524f22a0a7df29cdfaca0a7684dfd8d4c0a768099564fe0a7498d593e380a7477b38f9660a736b8be0d320a711094baf900a710f0bd70900a700cae5a9380a6fa12baebe40a6a5151dcdf60a6742c8764600a5eac6fa4dfe0a5ddfb8f9b260a5cd209369ea0a5bb2ad2928a0a5b630c5f4ca0a59b5c15406a0a59555338d1a0a5448163ccda0a53b3d76a6260a537c890c25e0a479532a65a20a4763fcb58980a46c9a575b26)) else (if n < 39 then (0xad8f29d0f1600ad6b1c75f3960ad3e85253b180ad39ceb8e36e0ad2f171bbe300ad167423ff6a0acea5653afbc0ace37f70c1fc0acbb8dd043760ac6cd5b0f4d60ac50f825fc940ac0b5e15bb340abeb7009ec180ab371a60f4c80ab0a6d52b91a0aadab97f581e0aac11f966f980aab92967ca060aa63d53949420aa5646a4c4880aa53da35ef2c0aa0d84312f880a9cea4922aec0a9bb0fb905700a9b5e793d46c0a98d49d275800a971d1afa6060a96c3331f0ce0a9401c6735320a91507aba9f60a8e38bd01cde0a8e10b01f4c2) else (0xb1db5c737e120b1d9eff54ce40b1c7aad792780b1bd28bbeb860b1679475734e0b16026ff017e0b12ab119602e0b0df98abeed40b0b2bb18e1a80b0ae45ddd6ee0b09bb3a6ad4e0b0633d7362fe0b045506278b80b0161da90d180aff98f0d0c1e0aff5a1a3f51c0afebf6e2803e0af88e733e2440af7f98b1798c0af7b396a67080af4e96eca8aa0af3ae2fd747c0af2a969b87100af0573088c280aeaa1eaf40cc0ae98c5560a400ae95607493280ae92836639ee0ae69ffe68af60ae4d206737c40ae2dbfb047b00adc1a57b4568)))) else (if n < 44 then (if n < 42 then (if n < 41 then (0xb602ae1a1f080b5fdb67c7a6e0b5b64e8c98a00b5b1667a9a5c0b5a2138592240b5630f8255160b50a4a93610e0b4fbe180af360b4bf37ec21ac0b4acb3077fc00b488c7c892d80b485e09a2be40b42a786e8dc80b3eb6faaf21a0b3a1b435dd720b39496a1e99c0b381cda107520b335a894f56e0b326e9c1810a0b31ccc8ba71a0b2dd699a187e0b2db7fb83d580b2ce7dbcaf740b2c977a2f7460b2a9c62142220b26a1c7ec7060b26933033d5a0b252d1ee39080b24974b936ba0b204824c4d7a0b1e8bb2c83020b1e007ec6b9c) else (0xbb8ea89ebbdc0bb85f039c6980bb4f564d9db00bb1a1ddc86f20badfcd4a203a0bad2aa86a8a40ba9736d69d780ba8fe44a1cda0ba896c05b8d40ba15d66603f60ba0016d6510a0b9e384583ab60b9bc348755e40b9b82e8b14800b9616c6ca9d20b92bec1ac88a0b914dc6183b80b8fed3d7cdc60b8c7842be98e0b88bc00ffb100b85d571f795c0b8284a2a17cc0b81084cb46ca0b78c088a5b160b77e7f25184c0b754bc6ff4160b704277203320b6e22de3e7840b6b68604f4840b67ab5eb1e840b647067faf2e0b645ad82bbd4)) else (if n < 43 then (0xc0e03501f0f20c0dde9fba0380c08d9ada29ca0c08d2bc8658c0c069225aa34e0c05c3e8deac00c051004e71540c050d87bb28a0bff33176fbe60bfca43abe3280bfc093aa44d20bfb780a5e8620bfb210c9575e0bfa1d0179be60bfa149d6026a0bf60fdf0561a0bf0aee43462e0bebc8146c1520be361fed39da0be0d778f61f00bdc0b86e2a560bd657d0627ca0bd52577df1260bd3317a663f00bcd14bd625a00bcb040ad43180bcab5dbd0cf40bc88d4b17aac0bc5a2a67d7720bbecc9b7524a0bbd89d78167e0bba9d6032e2c) else (0xc559544c1d120c54d986be9d80c54d0b3b4d560c51db59d861e0c4ed769261d60c4b18ad5d4340c4a229b8d59c0c462173620500c460aa7968000c4284ea4d25a0c3f75ea04c0a0c3efe639a4080c3eaa34726880c3dc10d39b740c3b5827f72380c3a0505b94580c35dd408b1de0c2f4ff4636140c285cc88ecae0c27e55dd5a100c26bc053e3000c23d8be41fc20c22a3b8ca3e00c2217866027a0c217b08e12c80c1a3f5f45c100c1778bbc38a80c1756e1eb0a60c14b2c6130240c125d932400c0c115297ef6ba0c104a155d002))) else (if n < 46 then (if n < 45 then (0xc968fffad5aa0c9476262574e0c9453e5e02640c94538d630e00c9352948f9b60c924fced16ea0c91f81c5b6580c90486d7edc40c8cdcb7110920c8b2b483e6620c81a9d13ca540c79ae5e177fc0c759f683c6e60c7534099a7d40c740521debb20c72d14bca3980c725ad73c2f00c6c23bcaf8880c694277d302c0c6702c3f60400c65a09f9d05e0c65692c29b9e0c64c823560040c648a3859b980c6271d6d78700c6234efaf77c0c61ba34773c20c60e0b1ce7e20c5cccb030dac0c5a7d07e5a9a0c5a5d0b6938a0c56be68346b2) else (0xcd240e59d7220cd1eb03f15a80cd143c4236800cce4335bf6e40ccc18ee497f40ccb9594ebb460ccb6025d34c20ccaa632e1cce0cc97ac2a8e160cc2ff10430080cbe72e909b080cbd12838bd6a0cbc5cf981b660cbb57b61d0320cb71682ec0280cb49b44c83ae0cb38bfc21dc20cb0bf82894200caf268d0a1ec0cae739dcc9920cacfac8c0a0c0cacd5b0ab7f20ca9ef194f45e0ca7fcda2defa0ca7e6beb23d00ca5c4feebd260ca1320e457140ca0b57433c8c0ca04037865ca0c9be194d6a0e0c9aa7a4b6f180c9a44fb05184)) else (if n < 47 then (0xd21fb7c5cb400d214765ae8260d1da5d26f78a0d1b2e076be900d18e46ff8e5e0d183add376500d15e93655d540d13ccb3e42760d13c0a59cb0c0d1321c5bd4840d0f4bceec6d80d0f2251a6d5a0d067c42ed6280d05b846069600d054bd17d3620d010d26649ae0cfe9065195060cf553dd7ce5e0cf4774de71580cf3d470ae1e40cedd199c36b00ced0e16be6ce0cea363ab47da0ce1d3c0fb4120ce18e97b841e0cdf0260ec8060cdde7107ad300cdaa7b2ac7720cd744c58c1820cd70d81e870a0cd5b91f913300cd5a3c4e7274) else (0xd6b22245d5b40d68ace54560e0d67a2a9df0c60d679f9723aac0d673d891216e0d60e75128a520d5bf1decc0340d5b1363b32c20d590fc584bfa0d58a10f75ea40d5531fe6b23e0d5378970c0c20d4a9b864691c0d49c3c2a6bec0d42b338f821c0d40ebfed66e80d40d4e2d9a240d403562efd8a0d3fe5c225fca0d3cce2d6294c0d33aed4f59ee0d314bd902f5c0d2edce22e40c0d2dcdb9315a00d2c9efe50b940d2a2a1d471d60d2a2463409040d2825667ffd00d258bf781c240d24e995b029a0d2445728d18a0d226f5722120))))) else (if n < 56 then (if n < 52 then (if n < 50 then (if n < 49 then (0xdc6bf99dbb0c0dc3638d217280dc30d6f7ba340dc07602a6c640dc05b428158e0dbfed512f0ee0db7643a0d5500dae5ddb3950c0dabc52808af80da059e27c4b60d9f7d8dca2a00d9c208f50e5a0d98c8825fba60d97d1eeeae360d924d27856da0d921e386abaa0d8e570c7617c0d8cfaf6995b00d8a07cc64d700d88a5dedfd6e0d836019c3da40d833a57740c00d82c67caeae00d82125dd60820d810ef2574220d7f1e55ffa980d7d106d50c300d7bb32b63e7a0d7974e92cc620d79136f91af40d77681a9f6600d730e211e37c) else (0xe079b03831480e05bdb5fd8080e056986d5a880e0304dc0acb40e0217bf1972e0e00c4581c8580dfdd0027fd980dfd4f151e8300dfa6552860e40df47651477e00df3d496797340def755c317880ded25cd621520ded0bdd1e97e0de83a5b446c80de5152f278460de3f399b4f020de057c20c55c0ddf1c672e2e40dde380e26ca80dda2a293aad20dd509e62df2a0dd4b0e51004c0dd49df21d4380dd42987cabb80dd3f20fad5800dd07cf6ae92c0dcf7cb43f8d00dcf1f7398cee0dcd9c1430baa0dc94882c1c380dc74ec355ed0)) else (if n < 51 then (0xe42c3fcf93900e3e330fdabc00e3dfd89111960e3df524f781a0e3bdc2a9a9be0e3aff8f5fa7a0e3938de0e8d40e38bde7f95f80e32dafc949100e31417847fea0e3085c034fee0e308371b3a440e2be3cf7a7f20e2b498abcf980e2b3de6818580e25434eb466e0e242b428b4e20e1b98d921dd80e19de73a4e0e0e19795b4c92e0e17c9deaeaa80e176806a69a60e13ce7d9ab760e13340b1ca6c0e10f6273f1f40e10e2466db200e109388a2fb20e103e8a616040e0fff7c007660e0fd11c328440e0d0dafb309e0e0928270ca62) else (0xe91e5a13a2b20e91256f8f5660e8cec3782b060e8af6748aff00e89be62a64080e8789c0e4b0a0e83f62debc460e82921b068200e7e79ce929000e7d5075fb1f00e7741777338a0e7709c4b52f20e75d9a24fa760e73b2863e8de0e6ed555bec1c0e66bca5a02020e667a899a13a0e6583d084c0e0e5f2b2c3a4000e5f14606ebb00e5dbe3c680520e5c44da692080e5917854e4660e58b76ebea580e57bbbe04bc20e564142b27380e546e45c429e0e51ae14486240e4df7d6d385c0e4d39090bde80e495d04a18c20e43d1dfb83da))) else (if n < 54 then (if n < 53 then (0xed91042816c20ed821166e6600ed798cb4a70c0ed5b1fc49c020ed59aca4bf040ed52d5c1d1440ed2e837fb9ce0ed204596a8100ecf19e125ca20ecd3b9550a280ecb8f687a7be0ec9eec22323a0ec47081f45340ec45e5adaa100ec3d751140fc0ebf5d47f73680ebd84ae2e8e60ebbdbbc6cd9e0ebacb938aeaa0eb85dd5ae6cc0eb7cde05b2180eb616cb2122e0eb4e1ebe9f420ea7338d56cfc0ea3da2f883740ea13db547a140e9fc20d138280e9f71eaf21400e9f303de4d7c0e9ea0fb27eec0e9e0fa1840660e9cc27d0d696) else (0xf2ad1131679e0f240d3c8b66c0f21cf58addf40f200342df1c60f1c79d2d10f00f17ca01ac6860f1738749aca20f13de0d798b40f137adaddd460f11705e84cfa0f0c79ded2f5c0f0bc75b860b20f0b3e83f4ce40f09b2eb1f7800f07ab5139ae80f0365c41e6de0ef56aca8da6e0ef26427637a60ef130f37b15c0ef0406ef6e500eee3287aa3480ee886b23d3ce0ee8540e664ca0ee76efbe49c20ee58a167ec4c0ee44ebe9b8dc0ee42183a409e0edeca3fb367e0eddb53dccd940edb67529308e0edb34c1ef8520eda953b5837a)) else (if n < 55 then (0xf842e01927240f7e522053a860f7d7f2d9f5ac0f75ccd5719f60f72847a6bef80f6f57003c05e0f6d6f51f0db80f6c8fcd415fc0f6c59496d08a0f6bf99c83bfe0f6b1b6bec6540f683cc67564e0f66aae4314960f5fc399d18da0f5ecd1f05aa20f5ca58e7a4440f5a6aa358c400f58270808ed20f552e537101e0f50a5d915c620f4d2f87f4d6a0f49d0eb073600f44d6fab3b5a0f435d578ad8c0f415ca3226440f3e776524d740f3b4d21928720f2f2671775560f2e145628c7c0f2caaa552e940f2c88f07b1120f2c6d56d3b1a) else (0xfd26b249269e0fd2446214dd00fce707c696f40fce5a55e65480fcc4336c1aa00fcbaa522ca680fc837c2cc0be0fc48f54e31980fc259d8cc4500fbba97e701c00fbad7ba27d9a0fb9d90968dbe0fb9c0e8271cc0fb81653ee2ae0fb70e1a116060fb634ae94b880fb28c6a184f00fb10fa8d4ca80fb0edae6733c0faf7a2c96aec0fa6c1abb6a0a0fa5c4efe27fe0fa53d4200e740fa3f28df2bd60fa2170a100ce0fa00f99993720f9d5752ebec60f9cacac78d820f9ae8da2dfb80f946adb01c920f933c0a8684a0f9007d525038)))) else (if n < 60 then (if n < 58 then (if n < 57 then (0x101d531041b5c101d009515b381017d6bfbbd4a1017d6648435010152ec07f1541013f85b6f1e810138104150fe1012eb2da268c100e779d4de9c100c6136a9680100ae55bbee6c100984d8406901005b8a1890541003cf215f9640fff7d3a5c9f80ffbacda639fe0ffa2423ffda40ff9b9cb875060ff99b90834ea0ff96e3ddee5c0ff5472f3b74a0ff360285fb7a0ff26cd211cc60ff1fd38e4c580ff1af650ccde0feff96ddaafc0feb76f3d8c040fe86db95c3b60fde893111ea80fde3bc1dcc8e0fdb783141a2c0fd83e3dd268e) else (0x1066815f76c2810621e627249e10618335a2350105fc6cf3d3f2105f4d4c98ba6105931a0bdc521057eb00abebe1057d3cc97856105113aa81418104f357d3d3c4104e0dc5cc96e104b827e9fca4104b69cbd014a104a327e43e1a10498c4748bbe1044c06a0388c103fda779d874103df30b5a7a0103a1c71c5064103812fdc4346103430e05bf7a103426c7f9b701034253f15c7010330a94fc01410320eb3c895a10310231321321030c6845ac1610294022c635610242d482cd5c1023947605f1410234f9ccef7e1023042ccc608)) else (if n < 59 then (0x10ab7cf0f9d0a10aa85cf4951210a8ae351659010a76e10b363010a582915b86c10a33441f4efe10a0fccb4066610979a5336500109508308d088109507330132410938206c25e0108b72a32b5de1088f9e6f4a1c10877851d0548108628a1225ee10861c9a5a768108555381bcee1084423c850e61082e4d551c7a10824f5b2333a108162a2ecade1080a8f7f714c107ecad3392bc107e8d32be61810799bafd46d01076a236d6cc01073d22c845ba10716dbeeacd0106d7ebfe9044106c1c2d9babe1069ac91e577c10690db2060f4) else (0x10e0a0fb73d2610dee1423952e10dcbe3b0753c10dacfb35b6a610da4c420606e10d8c97d593bc10d7e111ee24010d5fb6f8fbb210d34e9bebb7010d02a9aac78610d026db5642a10cfd38ee21f410cf7c3a8cc4210cf339a7e09410cda7ca98a1410ccb219afd2a10cc9fe912ed610cbdb73dde4610cad7046047e10c8aa9f53bda10c5c8a0fceb210c4fd0fa7eb010b9785836c3a10b94a0060c7210b74f97177c210b6e8f58ea0010b4f1da0d74810b302daaed7e10b28db44ed5210b0501e5912410afab7c54c2e10ad2dd7dea48))) else (if n < 62 then (if n < 61 then (0x112a470a13d101127fe552033e1127d6483db2211264640c67a4112248eba37ea11219dd08162011181da2dd2d4111799109f6041116c226ad2e21114735f2b99a11145531375ca1113f069d2962111305457f1b8111267b9d0092110afd556e9a4110a7c6ec2dfa1107a5a42e2b6110531db5b2e011031ff98b4041102fce0e88a21102b28b5c64410fcd2d6fa51e10fc50254780410f3c2236585a10ef41aa3032a10eda513f4d0e10ece2f88e19010ec85ea23e3c10e99329780e210e81210ff76c10e6d4b7ddf8c10e639a543a4e) else (0x1162927c335a211621d2f616c21161c6ef02b2611604c3749956115e802db2dfc115dda90307be115c5943eb796115a8a424027e115a5c5816576115973df7af1611569f7072a4a1155b7ebebfc6114fd2fd8bc5c114ee2d43f34a114cfe959d5cc114c0877158c6114569ec7ac06114222121b880113d3e7511896113d1a1d14dba113c55a7dfd2a113aceab887ac1139c9b36b1961138bacb8d6b811353ccff687e11342ea4541b811331731895d2112ff13e26364112d950b8089a112c248c8ce02112c12b806cf2112b2aecd0b78)) else (if n < 63 then (0x1198efe66caca11934da51a3201193073e138ac1192d9ca54d401192b01ec86a2119269a48fe6811917de2e34fe118f94f999076118f74fd1c966118e68d56dd321187f12b4d3ce1185e9bad66721182dbc7c9f5611820c0a6fc4c118143a35999e117e1217f30c4117b579a03dc4117a49d2d6b421177cf52c39ea1177cefb380a811769693feb6011766055ec4ca1174529cc5d1a11737f010abec116f1f72dc7e8116eb120f7626116b1fbe72c2e116a70c47ebf41167f8c5b259a11660a4fe813411644550776241163c0f8f0056) else (0x1202a10a5bc5e11f488cb3119811f418a56c2c011f3eb31ad75411f3a4caa6ce011f1af10ec39611f1774afac3611eedbc49721e11ee9a351b36e11e846689786011dc057fc134411db83d843d2c11d437974732c11cd6dd1881ba11cba41eb891a11c5c91ff92dc11c4c1785122c11c230f76fdd411c1294fc7d2411b2bad879cd411b21a648760611aeff100053211ac4dc4479f611aba0e3b421e11ab6e977d2d411ab03baddcf211aaecefffcbc11a675648d0e211a20b83421aa119fdc9c467fe119eac07297a0119b1a9bdc22a))))))) else (if n < 96 then (if n < 80 then (if n < 72 then (if n < 68 then (if n < 66 then (if n < 65 then (0x1248d3e32e87e1244d05da578012419f11797061240f3c060726123b456e51d7a1239f3da23a34123988fc5530212371f72353a41236cfd54bb8612317690e434e1230651944e9a122f8fda265fe122872420e20412264dbeb392a1225e1a76a6ee1224b883f7d4e1222ad1f499dc12213120c32fe1220e81fd8ecc121c81ab4240c121a963a5dc1e1217d2fce481812139a349fc361213736eb64141211058c9d7b212105bdbc24a0120fe6b8578aa120f237488f58120b9ad5bd23c1208e057cdf3c120732efd9a2a1204e665513b4) else (0x129254483ba5e129049108c416128b3fc0ad332128aa24a797fc12843fe4649bc1283d27635bfc1281c09465d20127f6db187f2e127e8f027701e127bf51a5265c127ad8b154a6e12744a8994e961273ed2a41e4812712e41b2516126f595f219fc126ed4cce3d2c126ba1f2c310e1267a69da08ce1265549f3f9e0126503030002a1260ac2efa85c125cab65ad2f0125bc782f0488125a4f8b384f61257329c91b7e125701319ac9c1255188cead7212531a239d7521252c3cb6ce48124e37a433948124c23c438854124bb0e68498a)) else (if n < 67 then (0x12df845f0d9d012de443aaaa7012d9c9e50224a12d9c497e25b812d887210e67e12d6a25167edc12d20095b38b812d0097a3260012cffbfaf00ca12cc9f27556f212c1f5601915012bc5aafed3f612b94aa5285ec12b7bed542f6c12b78368ea2f612b71ee0dee0c12b3a3d3d549012af115dd2dc012ae28f267c4412adbc0b3988a12aaea8709dc612aa3434b9ac412a24aacc176a12a01db7e3074129ee05ec1894129e0d91235ae129c9c4785b76129c0596416ca129a6c859d1c4129a0f7732e701293bdd232b16129365586ed96) else (0x1320a1828c736132071104a3d813200ad14828a131de4bdbaf0c131d45dddb884131a3060fcbe6131973afd7fbc13167553eb86213161e562275e131584b0d633013110d289261a13105038ea340130d56bfec930130bac2dc162e1308653d029e81308279c87d4413064977c9eb413043df3d0d6e130352069990a1300d5d56689812ff7a1df0ab812fe5f48609da12fdf888cc5e412f57ab614eba12f37068fea2012f1eb3cbfcdc12f1ea3f33f7812f090b2bc44612ef581c8ab0012e6e5da7197e12e38e7c1782e12e16fde65794))) else (if n < 70 then (if n < 69 then (0x1371c3af41eac136f1c0b3ccb0136cd8a36561e136c1fde578ee1369f1daab4c81369d4b2b31d613699f5f7f4a41366fa314c1d21363ee42f49f813635df9bb0ec1362c527942a4135d5bad4018e135aa459ee58e1353e7dac4fec1352cd30ab3901352cba7c74901350da8a181de134cd5fdfbf9c1348ff6466860134717f82378c13423205bd774133f28ddf2f52133b6ff12135c1337bcf283c3c1335dec53fbe81332542b780a6132c4fe17c6ba13290099ac0f21325dd0cf02a213256f3a1ecb013253fc3bc51a13218f6f3734e) else (0x13a98b2518c6613a8693eaf15813a62891cb662139f1829d832e139b7b7be83fc139867bb177061396f901e65041394f536dc3a813909cb1c96e613907d0c7e812138fffa6c080a138f026b6bbb2138d8431e21a4138cce4bc125c138b0462e15b213877535646081384ff6306fba1383234e6169c138139ce37fac13809de92a05e137e70e56353e137e48d880d22137d6d9780970137cb77e043c2137c0d1402194137a91391798013787ad27316413757a5172a9a137407421e9741372fa1451e1813729071ab9b61371f60d2ed3a)) else (if n < 71 then (0x13e65d6f604c213e5a37c6ecce13e1b52dc018c13d95850bf56213d80fcd18d6a13d778432a51413d75a430eb6613d604c159cc413d5e2c6ec35813d46605a8b1013d0bdc12c47813cd318799e3413cb48f150e4013cb006bfb3e613caf807e1a6a13cac9e6b611613c4ec62dc45e13c49896f4bb013c2fa23baefa13c2631adde6813bf1f8e4965613bb481d9459813bb3d81135ca13baaf38ff56013b89819daab813b881f35790c13b6dede63a0e13b4ae0dac23013b44d20739be13afde0ba479a13ab7a3e7f5d413ab5144ce382) else (0x14452766d41d61443951836274143f42bc1a18a143d2184b9ca0143c44af3b826143af2ae28072143869ebc41721433ebaac4cd6142c87cc683c0142a4ce146bbc142289f16b80a141c0a6ff19ae141bd703d49ac141a62a27fa0414198daea65061419831dd024814158a816207a14146df5551081410512709e5e1409734221a541404862c0d9c61402c46e2e8dc14027266bd6fe1401d4675379213fc8be14541e13f9ffaa7980613f6ea9a9bfc813f4bc28c37c213f20acb7570a13ed3e2f2a72213ec09959304813e692de78b46)))) else (if n < 76 then (if n < 74 then (if n < 73 then (0x148ffb8c98502148befd07bca61489cda3e86861485eb86802ba14846f66a35c21483aa2ed260e14823ad29f16e147f471e87518147d3f84a1880147be49ab5a52147bb3ebcc31c147a7890ee0a41476a8696d526147610ad402c2147563d6382ea1473cc06007e6147314624774c147108caa0e1e14702f47f823e146a789ceff1014655990a6f4e146523171320c146435ff111b61462e53335994145ae30bb2fca145a47ca6e16c1458de199838414577b452db8e144eac1e829ee144d591239fce14487b0a9c28c144595cc9e9bc) else (0x14e005bc2855a14dfbee26a30414de20d2e224214dda935b65da14db588c0e58e14daea9abc0ee14cf248f65de814ce949a1293414c79527c9c9814c31b1eacf0414c29414e65f014c281edccacc14b9b6da705d814b71dd8dde5a14b4ee16567f014b1c513a3ebc14b157a5750fc14af59a4768f414aed159529a014ad4a71126da14ac8eca0fa1614a93d31f426c14a3a3286cd6e14a2a3b12572414a16859423b4149d0fa763082149c0c3be44221498bfe816cb81496b200ca1b01496b074f0e7a1495c17c45ea41491eb6505c22)) else (if n < 75 then (0x152aad9557df81529f330063fa15280af94009e1527de0f524501527c74386c00152352435094a15219ea2e5a22151d1508a672e15181d1a023e41514251ad4ede150f1be19c36a1509a1f9c5e10150878a12e70015082316ef15215080926ab97e150769907464e1506f06a32ffa15046054ba7e014fef0e341f0214fd340d1abf814fbfbfb3601014f52772c7ad214f0072fbaf2a14ea1cbd25cee14e8995dbdbaa14e851749911414e7c231dc28414e78084ceec014e73062ad7d814e5b4ba795ec14e4b01e65a7614e3184038c8c) else (0x156b59969f2281568b5596c6361565382d8acbe156301a2ec3aa155ecf29453da155bb4893f7a8155ba8e5040681558fad29e1961558f26e8481a1556d974279be15566efe0d5bc155417732c6f0154e3487c7a08154db991b272c154c3ec1d4fea154b8309c1fee1548bf5fe644015442e72c7c70154040984166e153f288c184e2153d5ffc070ba1539b966b52181538fa98ed7a415388614608c61535445b789dc153476a4d992e1530b12d0e8c8152ecbc727b76152e3b01025a8152e1efb63a32152b90d22ffb2152afcc58d766))) else (if n < 78 then (if n < 77 then (0x159ef37778c46159eb8147c93815977d138f87815931dd9478cc15927c1e7982015923ec10038a1592070e422f2158fbdc019ce6158eafcfcb8de158c8d1d3af1c1589a35aa27d01589226d4126815862e17a47a81583ed93b634c15836de9e30b61581b9ef2d202158188e8eb578158134b9c37f81580811a11c0e157f576c3deb8157c337b577d61578bb85f5052157721538e7bc1576b3e55f9fc15761029534e01575fc4881e0c157414cedb4661573be64a45941572b90791bc2156f6b8f5129e156f289112558156c90e66595e) else (0x15f89b634ae8415f6320b7c85215f4eb6b6aabe15ede581889ce15eb44f3dcea215eac1de2660e15e774e1f6d6015e68cb2077be15e4ec0bb023a15dba25eeb02a15db2d47b850815d8949487af415d881f7bb8e615d6d905f9d9e15d11414ae22e15cfdf3576f4215cf8e35b3ab015c67c6d1a39c15c3e500455cc15c38ee29f8d815c032d5e54f415bfa3ac6b13015bda9ecff3c815b775bb8173015b67579126d415b3006013a8015b2c8e7f644815b2547da3bc815b2418ab0fb415a8ba619a35815a7d60892d1c15a69aadb4aa4)) else (if n < 79 then (0x1643b0bf6d922163d2ead1a414163c56e97a6e4163be77bc41ce162e78246ad46162e51604b15c162b0090f4fcc162593921f226161f52d89d554161e630dab6de161e1396c667a161bd04b63a4c1613e44ea2c841612e5b1ed5e6160f8a55219a0160ddf002f50c160da5dcc9232160d6170f07a61609e202703d01607d419c156816042bf3125201603e809379761603b8184cf4016039255fd25c16035157f34ca16026c45719c215ff1ecd3109e15fceaa35c29015fcc739fbff215fabd2dc4f2a15fa7c0e0d5a615f9f77927a50) else (0x167ac0e35e8da167a2ca48c2261677a6a0d49281673d0aa03b7c167331ca244f4167109396b2ac166eb792899b0166bc46855170166a9dc84b70a16682cd181d6a1667d4c7803961665d7dbab1761664f6f3644c0166483189eee01662c90bbbab2166166783f3dc165ecd0941030165cce0c806fc165a53717046c165924b68fa601658158d92bf416564a6b1f8721655a696be0a41650e5700f806164a24425e6b4164a23bb045561648b9f8a6496164867d4421de1647863a0811216461d8ce75dc16460670ea91816443f36c8de4))))) else (if n < 88 then (if n < 84 then (if n < 82 then (if n < 81 then (0x16d20b639e60616cfdbecd4fd816ce08365a17a16c87f86b74f816c3f35f7dff816beefd77fbd616bad9817780c16b8af3a0191c16b5aeab9d98016b5076bcfa5816b3c2916bee216b14eaad9d8c16b139502fcd016af68248ec9216ae39541384a16a90b5f462d016a46b6a016ca169ffd4ba74a2169920d5fd95016931dff12e1c16927b21d9ea81690ca1efe9f6168baefe0c6aa168a5449c905e1687ed443e53616875692fa08a1684986a9136616834ad6585ea16833a100264e1681a82dbe49616813a29ba6a01680762cd39d8) else (0x172268376746817222a4c6affc171fefabcafc0171daff7edfd4171aceb3117781714979884d1017142123f6c6817140c22283561711be662682c170d4411a9804170a7cc8088321705489e845ac17005a9514c7216f6aa024223c16f4fa53659a816f38237a628216f29ee25df2016f29e89e0d9c16f0e6ad609c616ecad74bbe7c16ec4acb0a0e816e8ad6c2de8616e6cd0fa19e216e63cfb8d37416e5c0617b8ec16e3350c590be16e253c9064fa16df0bb10ec3016d9f7a7005f416d81b1221fde16d7cbe2b6e1416d632ed37be0)) else (if n < 83 then (0x1760366a82d00175f7f226d7de175f0d11eb5f0175e7bb6eeb7e1757a27b5d9ec17556373851021753104751346174f2e29e8f7a174d0bfd5595a174ced6a07ba8174bff7abf132174b9a47c9dc8174931628748c1748483b4e9781747f40c26bf8174375cf4bce217424b58e07861740e7c82a8001740d0fc5efb0173cdd07053fe173ccfd433a64173bd9c263bcc173243c99386a173218e90262817319c8b63a8e172fb089872a2172e7e4da20fe172a25bf902541727eb021a75a17274e34e2fd21724bd801188417248098e9790) else (0x17a34e8f13e9e17a05281a8cee179f3955c7716179d4ca4b033a17959b1c5b6e2178b5c16599c2178abc73ea5be178a4e3502cd81787197728abe1781e26ad9eac17812e86e254017806b5a52ac6177fa6c39c1ae177e7d898329e177e1fb33aa74177ac418ca3f2177913d006fc81777e12f7f5f21777a5163820a177494dc9cff41772e84a38ebe1772d1162485617723fa9adfdc1771d875f85fa176f79b3fd758176cb3107b3f017690b0f5996e1768320fd446e17665b3b4ef0e17657766dfd3817652fc7d0e1a17644eb6f6c20))) else (if n < 86 then (if n < 85 then (0x17de5baf6572c17dd7f025728817dccdd2ee10617d9c7c75675c17d9896aa93ee17d6742fc677a17d475a1c3c3a17d1fd0ae725017ce936c2496817ce3aee93c3a17ce07e5d542417cd8afddbd5217ccd1776124e17cc9044e51fe17cc550f8e1d417cb81c0c2fb617ca7efb04cea17c7d63381ff617c67a3a86d0a17bf6e1f2b0fa17be6524a955417be318b81efe17bc3c93f030c17bbfa14cd66617bbee64ecce817b9ddb25ea6017b821b14fb9217b3c0f55ac1017ae4ab529b9a17acdf3fcf21217a61af6cae1017a388b9cee42) else (0x182297979542c181f47110f17c181dfa2a758a2181c4d365194a181b8a0f71b7c181a6fb1ca3be1818cf918287c1817d0208751e180f0a7d6f7b41808a25d81d0e1807d4f91744a18049073050e218046dcd1f8341801a9eedc41618011cfdc96a417fe366ec14f017fb9e4500d2617f9de8bc652e17f5ccfce86a617f5a4a9a8c4817f5498b9306e17f433075077e17f0f8b91cbb217eb6f870fb8017eb2f274ba1c17ea65c4025f617e79d329fed617e6d8bd6ae4617e5dfcd13ac617e5d44ded47e17e5456896e4a17e0c5ea89eb2)) else (if n < 87 then (0x1869e01dcc34a186953706c31c1868f1f0fa46418674527863ba186705c0a28c61861c550dd6f8185a0a93f608c18593a743d2a818581766a1dba185752f16cd2a1853c83fd347a18503a198387e184da905a2664184721d619e021847100193cf218444ae8d8238183e94661e41c183e65f337d28183c273f49040183afef0fee54183301ccf3c9e1831bf703a2e2183030b71a3a6182f70a8b899a182f527ac45ca182eedb35f962182cd13767ddc182bdc08175a4182b8d86f7760182add9934cae1826c78e1f0f8182651c5ba142) else (0x18a220694d83c18a10e052df8618a0e70463672189dd91156f56189d9c6877cd8189d661a605c0189c5084ccf34189c40ece699e18998e09d53da18969b3f383d81895471c63b4218944906088f01893443fe9b84188f3ed91a8f8188ef8e4a9674188e63fc82dbc188a2d6ae24721887985581ae418861d07ffc2e18859095302e81883e6453057e1882f60f3f59a18829d699974818808ee6d642e187ebe427d056187d1a78ee6c2187bc6be32e58187b4980d69561878f8e50212c1875878bcd27e18719cb9ffa4a186a77c247d88)))) else (if n < 92 then (if n < 90 then (if n < 89 then (0x18e86b1b151ba18e61a2cae07818e38b50ad96a18e34b245189218e1b4cc620d418e18e0574b7818dc2948b1b5218dae0765a06818d8890eafab618d380c9b1b3818c83b6f223e818c69e2d4121e18c63c8e654cc18c601046acf218c4a58de705a18c1e2ed6136c18c172ae1a0e218becb6cd4a1a18bd08cccf1aa18bad9e5d37fe18b8ba78b4e0418b84d0a8604418b400fe051d018b30a1d6d4e818adffd2b1ea018adad68556a218acabec54f4618aad8180ca9818aa92432607618a6a7a25955a18a41674bc85018a2ee74da3ce) else (0x193b85212384a1938cbf352bc6193092b220086192e977e2cc36192e1146c783a192d7d773d412192c02d62a7b2192a5749fc716192a390ef86fa1922303966a2a192015df8a90a191fafa74aba0191d9e53e8c5e191751441241c1916e5c1666c81915e363e9f701915e1db060701912599a2d1c819106d8fe82b4190c749487c361909d90e2421e19044c5e6a1881903fa9c0add218fd864f0a30a18fc0858ba61c18fa2a029be2418f993007475018f32c5624fea18ee1dd299a8018eb93f683b9418eb417430a9018ea08269e514)) else (if n < 91 then (0x197fe27a81d32197d312ec91f6197c1dacc9cd21979cb2269064197956ef2690019754cd4c54f619753ea2b29e019722fe61eb7e196d8211d94ec1966ae301198a19665e8f47bca1960d9c401ecc195bf109ed726195b584bc4ad019585ed2c70c01956fa161a39c195539ea0492619532a5adb0d019513c1041b8c1950a2ea68dd6194faf7baa4fc194cca22a0528194c561ddbb74194b6262d1e9a194a8d23b35fe1949b9a39b2141947ac2c3857c19471ca88f74c194536074751a19433fd19275019414b084092a193f8e730b768) else (0x19b99dadde64019b90adab05ae19b7999112b7619b5ca570065619b50b37dbf7019b3ba72484e419ae62a1fbd9619ad5191c8a5e19ad29b63bb3419a8713ab44ae19a6b9ab982b019a43e54ba68819a22bf885a7a199ed4d2123921999ace1ce95c19998c4c0401e1998a5917ee001995a74b1669419952e6bee206198f47d321e96198e0604d244c198b5de6563ac198a6ad10699019892aaca3a301988ee1fc81ca19869b8793d3a1986312c205941982adb7500e81982a3e72d8ce19829eea91564198014b99df0c1980004c8d02a))) else (if n < 94 then (if n < 93 then (0x19f3e54642b4419f2fabfbe4aa19f28dfdd0cd419ed86e0824f819ecb61bcfbd219ebd945de58c19eaf9447d0ca19e9d89175e4419e6ee774b6e019e028d9780c419df1bdfcc0a619dd8c076bcbe19d8479e733dc19d6d2da59eb219d69236e8e6219d5a9b6e751219d56a5682d7219d52693a669419d4e525da55619d4c31852f9619d280b2772f619ce9f947e59019cc892adee6c19ca4b47015f419c79fa0ddfcc19c6536ff0b1419c391129ab1e19c2995c72a5a19bf665cb058419bd47f64e76a19bc63fc0c04819bc59fbcd0b4) else (0x1a403d0d4951a1a3b9ecc197361a36e2329ded81a34afb6edbae1a313714ab1881a2eebcfc48221a2cea22d0ff21a2bc3223bb0e1a2bb14db59fe1a2884a340af81a282a758101c1a25fb1bf2dac1a23deae0bc801a230d7935f541a1f3b3d5dd6e1a1e4f502690a1a16a471d2daa1a13975a3fe541a12827bfaf061a1077ffa1eba1a0cf129368921a0c28d8d357a1a0c03a6041101a0b8dfc494461a0b0a3b3b6381a035a6c71a201a0306a8c12dc1a0259fb65b4e1a01e323fe97e19fe8bc5a482e19f789a2f8eaa19f414e1527aa)) else (if n < 95 then (0x1a7734deceada1a76ec6abcef41a75a1a37b58e1a750a410a7201a749666451401a71976a6fe981a6e42b0ca71e1a6d2288e3ece1a6cc693d7d381a6a4aacd9fda1a645bbadb0d81a630231b67841a623cd67a9cc1a61ef8f0dd4c1a61e83320c121a5b0303482e21a5a92d509e141a5a26277ff521a58532feef601a57f61aea2ec1a53fe43d980c1a5344507a91e1a529f22ba68c1a51c05ffbf941a4db930546741a4ccc404e67c1a4c4fe7936e81a495cbbfcb481a487fbb0824c1a441de232c981a4380a90b2361a40da567d2a2) else (0x1aacc7c943b241aac58e948af61aac4b0fb31641aab7a560b8121aaafcf04d80a1aa601ac6e5b21aa54825f3aae1a9ffcac93fba1a9e5d820bbc61a9e34d13cef41a9dba4494f8a1a9d9228903881a9c69199b0f61a9a401c14f381a996e2ef053e1a9946220dd221a98f8e21e65e1a904386089b41a8efac1857e81a8d8dbb389b61a8cf356bbd3a1a8b3528e982c1a871d27e48ee1a856043a2b621a81f77ad91d21a81da6ab2c4e1a8068a319ba01a7f5ff6d42781a7f199da82ca1a7d89983c7921a78f498092d21a7858f6cd18e)))))) else (if n < 112 then (if n < 104 then (if n < 100 then (if n < 98 then (if n < 97 then (0x1ae60fecc67281ae5ffc5152941ae5fdb5883e61ae5f5516ea6a1ae5c730431161ae1734fc75da1adda513c9ac81adb86834f8141ada1cd7d66561ad8d43d319681ad5d5415c6c01ad56166970e01ad38d09318c21ad280a226b121acfa5988cd3c1acf4a6a009be1acb1f66226321acb0bb0cd5881acadb553179a1aca030487c601ac64e8e5b3821ac5cefe9535c1ac4886ea5c661abe9f0da46221abdaaaed29541abbe92bc22bc1abb70e61c0181aba15736532e1ab36504a47061ab3614a1266c1ab02b8b8c8c81aacd97f11478) else (0x1b2e15519cb641b2d2f877389c1b268cf995b801b25c72679ea61b21e70460d081b1fc2dc7e4ba1b1f83759a9c61b1d6fb04a6fe1b1cd1b0e07921b193492f66781b18dcf4853a61b15faae3c8441b138975039281b12288038f7c1b121b767bd421b0fb972507c21b0da35bfe9e61b0c8ad3d925a1b09c81475e921b064dc56eb681b031ed8aee8a1b02707d2599c1b010eeba4cb81afe1bc00e1181af9e4042d8f21af7b16b90bc41af4559a4c5621af4212ff921a1af21877b28a01aed3c585708c1aebb9aca6d421ae8f34b20186)) else (if n < 99 then (0x1b8c20eb94dca1b8c06142de1e1b8b9f40836c41b87c248e520e1b853a295ad3c1b8398f80374a1b81456bacbbc1b8056da33f4e1b7f33489e1b61b7bcc13232701b784f7d359f41b72788ebab8e1b68565bc6fce1b6529a14d0461b637d30561201b5fe5d5ed3b21b5ce4c71f3081b58d45beaa641b55eff7b50721b536735511721b518153ab85e1b4ee8f451cd61b47113b2fde01b465dbbf429a1b431eb10bba41b3f616c661c81b3e68019d6f01b3d873af880a1b3d832154b241b3ab81d349d61b3175d54821c1b3087caef07a) else (0x1bd00fb026bd41bcae314fb0061bc9a6e5df7461bc7bdf0517181bc78c139ca161bc499cfbbfb61bc140fafddd01bc0999130ad41bc000d69ae701bbd244121d641bb37943c21a41bb1c61622a001bace8ae92c221baaf8d6255021ba83dad903661ba6ed1a08ca61ba62d52e71781ba4cc139b0041ba4caed756861ba3b1fc095501ba1ceb45bb421ba0e8d00d2ba1b9f6cb0305c21b95606fc58901b9501d87763c1b91a5b2fa5261b90cdf9c31c01b908dff52f6c1b90611fc52ea1b8f50a63178c1b8ec94f8d7e61b8e07ab957b8))) else (if n < 102 then (if n < 101 then (0x1c23d388575c41c2266da0164e1c21edb3bfffa1c1e2413a98661c1bfaef5e3ec1c12c51e081b41c1026269b98a1c0e7898c1d841c0d00a9a83061c0add34960981c088a9cff7c41c072bd60f0b01bffad67f2a761bfda185012d81bfb0305b555a1bf91e1c6f2421bf8a67f435da1bf7414cc67301bf20cd4da7401bef135bdcd301becedda731ae1be8f8b2bf4fc1be87eda067a21be68efbbf93a1be5683f00dde1be34a99dbfac1be20904d0e0a1be134918b65e1bd8e7e682dce1bd86d2c79b641bd52d04eee201bd114b87af00) else (0x1c76eaddefcc81c751b7ce0bde1c6f8b31477981c6aace5c35d41c69a53e1b5241c68dda22cc881c675f92cd8bc1c66f2249eafc1c64517af37881c5f2a3370d701c5c4dd507d801c5aa9ad7db7a1c5a7817d6dea1c585d45940ba1c583e304f1241c55c66e6f4021c53835ded8c61c50d8a72d0b01c491c44f0a321c467b0198ae41c461f49376781c44f079933fa1c3e4f8cdd94a1c3c9bec72a221c38375fda4ac1c38120d746381c3489cc9b7901c348843b78901c3385e63b1381c2f226461ede1c2abc0056c601c2a192b2936a)) else (if n < 103 then (0x1cb15c462173c1cad6253a4bb41cad058d412401caccf3f29b281caae5853bf9e1caabb09a6ce61ca65532e4fb01ca1bf0f215d21ca16730c1b6c1ca029d7a038c1c9f938f94d681c9e6b33700b61c9c6bd4ef9601c9c672000f541c97618a343181c974ce6c04a21c9730c4e47d61c966aa99c6301c96135ac993c1c93a538324341c91a30bae5161c8bdbcdab8b21c878e2ff295e1c84816e14b441c83ffc69752c1c83b2a2f96361c82fd3a9d0241c8230387f4181c80357717cbe1c7e2ddb93eda1c7dfeec793aa1c7cb3859ab2c) else (0x1d0620bec95c81d05bf27b360e1d05327a9306e1d009992ece2c1cfe6692792861cfa179dda7ae1cf69fa87802a1cf423cb4abac1cf25209bdbf21cf13133645581cedf87327f2e1ce9465de87641ce8a656c41081ce47cf07aff61ce26fc8772341ce0cc158d50e1cdff3e559a781cdf9b6088ba41cd31b3721b2a1cd0ee3061a041ccea4e96e9a81cce9cf62268e1ccb290d9d1dc1cc9640e2c6cc1cc7ce3e080b81cc59d8df9d6c1cc4fd9995c0c1cc4db12715181cbb2cce86f081cbb0027a74ee1cb622a198f101cb3d06869428)))) else (if n < 108 then (if n < 106 then (if n < 105 then (0x1d404ef9d2a9e1d3aec2c4d59a1d3910e05367a1d380c8f4da8c1d34acb9c61c41d32928b8e1921d2de2fb7a5e61d2cd420ccfec1d2cbbd2b81bc1d2c4e64893fc1d29de3d1f9961d29d5d90601a1d28a326562321d27bcdea91be1d27501a0d8121d23a419827081d222b7c358ce1d20240bbeb721d1ee552c49761d1ede20aa0a01d1cc11e9e5821d17d54d751fc1d17c48388ff21d15ba7751f2a1d1579579a5a61d151acf85efc1d14283080cb41d0fe8b4f7abe1d0e4468587c01d0c05b469ad81d09281d4e05c1d06423d69ea2) else (0x1d89ebccb8f941d859b11d870a1d82d2110d3961d82077edf8461d80d525381761d7f1e3fbb6dc1d7dc65548ab21d7bd83b7ce981d786e9cba5b01d7689d567fee1d755ba160f4a1d73e2408d8fe1d728144374c61d713cb271eec1d6ceca54a5781d6be2b99c8061d67eeb80e4d21d63b742334961d63651dcf1de1d61c6937bdec1d603ac39676c1d5efc2091c801d5eae08fa9221d5852aff7e8e1d5728d6420661d56e4c5511ce1d54c6fdf8bb81d4c3538e03101d4ac82a8f7621d47e7539d1aa1d47d65e4209a1d4090dbac226)) else (if n < 107 then (0x1dd157d79a8381dd00237b289e1dcebfdaf8ee21dc93d20bf2c01dc7de03f38ae1dc660ac0e70c1dc235779033c1dc01d729eb281dbf68b38e6ca1dbafa95344a21db9246fc2bc41db7701c88fbe1db0a38adb5441daec5661d6b41dad40516fb541da965623d0e61da95494ebb561da6ac47996aa1da450b0d69f01da3ec34e46bc1da2ea8dcb5361d9f95b41e3661d9e481fe55ea1d9ae7038ef121d96aab246bf01d955a9f837441d9529ee192261d95084aaaf341d94d8f80612c1d908df542da01d8e7d42b4b181d8a39c611c56) else (0x1e1852be9f1d81e17f0181c8361e0e7f81332821e0be3f6ed9c61e0bd9e80e8ec1e0b4115e7aa41e099aab428501e0983df770001e03aab5bae861e02779b7ac081e02236c52e881e01ca592e9e21dff5b8eec5461dfed15fd7a381dfd7e3d99c581dfd5112934fa1df551ec4f79c1df3e69ea9dba1df348f9e5e341df3185baefde1df1f168a40e41def93e676f8c1deb5e95b62101dea353d1eb001de9057fe717a1de61cf0aabe01de4f440c1ac81de3ebdf74b5c1dddb897264101ddaf1f3a40a81dda3d3f9b2cc1dd434c274cca))) else (if n < 110 then (if n < 109 then (0x1e528b983fc961e503b4d7bc2a1e4f90acb24421e4d41132086a1e4cc68bd552a1e4c99d4f0a8e1e4aadd3142a21e48b87e3c81c1e43f76a3bbfc1e42e84ba775a1e424b7e6ffd21e3f74f039d041e3bfdc8012841e39103c0356a1e364a83aab981e360020359a41e35d40f1caf01e354a3a14a5c1e2f9cf4900881e2f096bb53561e2dabbcfb62a1e2a7bfbd68401e29b5bc8b7ac1e296b292d57c1e2803703a3981e272dd5a10721e25eb0eb80701e257a11958321e20f6c0c69641e1cb072f1fe41e1c8330721741e1b57dea1c72) else (0x1e95643bd1da81e94bcfc03e801e92de790c5f21e92a25fc520a1e8cd5bf855fa1e8b2bb1935341e867848238081e8594f4a50de1e832f596146e1e81ec20ea3081e815884dbf0e1e80c8585a0f61e804b8f104921e7e80afad4c41e7a8fbacc8281e7a7c6bfa7de1e7979007bb7e1e74b299aada21e7438ba69c201e7377888a71c1e721ff7489cc1e7060bd121021e6b5ff692bd01e68f950c32521e5e7318d8ce21e5e20dc977181e5d48a26d7861e5839fd7b88a1e57da50923fe1e57ccc5438e01e5571543be581e53f62cd2dd4)) else (if n < 111 then (0x1ed060a6838cc1ed00e51ab0bc1ec9f57acde281ec947feb6b9a1ec9317de71601ec7dc895c2121ec61321860da1ec57e5ea04061ec2de90d32041ec17cbc4a1441ebe86035be421ebe4bd8a0e9e1ebd52e7370961eba369f547161eb9de25909961eb8289fbecac1eb7f085c79581eb41876da8be1eb14ad1a3eb01eb09865e86e21eac44816bc3c1eab405c820dc1ea6595fe69c21ea5b9bd775be1ea333799e4c41ea203dee67d61ea160485b5301e9b68a3dfac61e9ac356b6a961e9aa40d291ae1e997ad31029e1e99325771b30) else (0x1f046536b6ee81f015a07ebb841f00dd16a0ac61f0042b223e4a1ef7cb1c7b1061ef674c811cca1ef61ba5cb43e1ef601554904e1ef486b4363ee1ef42c3ebc9141ef36cad46bca1ef171795377a1ef146f111da01ef0f6f8efa8c1eeec5931ce261eeb9e9e607d01ee9383820c3a1ee7cec0ee24e1ee78d8e721fe1ee67f0a4ffb61ee5e88f029201ee57c4491cea1ee574b43d3401ee2d37d0eff61edea73f4c6901eddef0255fbe1edbb41517e501eda6b68b80fa1ed31efadcb921ed2c8cf9a3bc1ed2c506cced81ed08ff9286d4))))) else (if n < 120 then (if n < 116 then (if n < 114 then (if n < 113 then (0x1f5143b4984b21f5140c0adb4c1f50742e79db01f504e21a89041f4dff1680c9e1f4d8104455701f4bb890de11a1f4b2e00a73a61f4b1f9f78f241f46b38f548c01f468342531461f463fb48f2e01f45dae2c1cae1f43cbb4ba6be1f42978de02981f414f0f471421f4089a5314301f407ef85775a1f3ae1527fe601f3894d0618141f374a7fde94a1f356cfb573be1f30bc376863c1f2d5c61e0d741f22f47f418a41f22d242a444a1f21f899b76221f1ce2e5409321f1ca738694161f0f3050dd77e1f05630d8f5f61f0465d78aba2) else (0x1fa1b146074a81f9fcb6334a941f9ee38ebd57e1f9b8c306342e1f9aaaac8341e1f99093ecd5b61f981729fdc381f97a2bfab3b81f976b478dd801f92f5ec200d01f90cd62ec9141f8cdd7f4ee661f8cc1baa24381f8ac7fb366d01f86dcc501f281f824271133ba1f7c22934609c1f7add71edd501f7771e84d78a1f714525e3c541f6f3e5fe92f81f6ec5896047a1f6b970d007041f6afddc202cc1f64cf5e419d41f62f6c5aaaa01f60917d5971e1f5cb4cdad0a21f5c032708b0e1f5a4101f76bc1f59d393c88fc1f58a2c2d2c1a)) else (if n < 115 then (0x1fe79363224ce1fe26bb6917dc1fe1768740fa41fdfa2d77405a1fdf1211025d81fdb43168f2a81fd9c8b661a1a1fd52cff105721fd45b7e4e3201fd1c3b8fc3cc1fcf559664ec41fcb143b639481fcab13a06ad61fc936edde0081fc8e2beb62881fc7e89cc5a3a1fc7a935e1f461fc53f198e4741fc43d8ffd0581fc401c06cc941fc1a4ebe655a1fc1493a605981fc0c84cff0301fbc0b4ebaf861fb7ef8927fe01fb7bc27ec6461fb6e447713861fb67873e240a1fb48b53623da1fb2ee9411f881fabb39324ec81fa52ab46f472) else (0x2022a4641ac0020228d984f3b0201fbe1249a08201ef7e597dd2201eedef95d1c201e7836d560c201dba96e4a8e201c3a52f7d94201c30a69f2582019ba7a92f38201883989730a2010b240ec5e8200e299fb1fea200d2ac0df6dc200b5432d2b3220063d34d9b902002a2dabbae22001ac47bb3c02001a4e21d2ea1ffeeaec60dbc1ffe889a3a96a1ffe76cc8fd041ffe486dde8921ffe095e60f441ffc371fd9df81ff726923eb521ff65434751101ff386583cab61ff142b3d7d161ff044bb3951e1feec2c29d7981feeb71e62058))) else (if n < 118 then (if n < 117 then (0x20660a16a619a20633b44f40282062eb22d294020603350d451a205cde542f03c205abd79047b42059de5727a4a20583ce971be22056f0586ca7c2056826ab084a2053c93cdfbc62052a3d32664c204f169c082a4204e6fac6b7f0204d379a86c08204b8ffbad08620490e905483a20487ac0ca41220460b52e7020204554938971620453658856fa2041f306731002040c9addb9f0203c6f2212bf6203c034e83c7a203b2b6e089ba203b13291790a2035090b8e71c202d319154354202c698209b4c202afef92f5c62028365bee52a) else (0x20b1abbf8ab4820b02bb57b20620af1be13a94220ac6453a1eba20a844b00ca9c20a72f0516ee620a3eb69551ca20a1a3e15cb4e20a198d120d3a20a117519e684209b9a4e4ee60209adfc40ed32209a44d3223e620982e78561f620971af656cd22096e46eec4f2209632c847f5e20957d914b0102095594107c2c209256189b8e22090b4cd312282087d792bb2102082d67fd7b6820815bd8d4bca20811082db2f4207c703e6f304207b75ada7876207b47183ba182070373391926206c60ee98dcc206ba033f5dd62068aec438cf4)) else (if n < 119 then (0x20fccbf029bc220fc72cde333620fa1929590a620f88950f8cbe20f2a030b1eb420f1d023e6eb220f18f8075e6220f0a7007451220f067a00fd7220efe26f6755620efc061dff9620ee997b3addc20ee81be6a45e20e5aa9b6dc1420e4d2d7cdee420dff30ab18f020de8e5c27b1e20dd96a5ffa5a20d9c9b0ab13c20d604b0b46ce20d0eefc3d9de20d0c7a08d65620cd2c22fff8020cb24891a2e820c7cec6f0d5420c44c39b724c20c36e84414ae20bd294212a7a20b9d21b9f39220b65aee82d0c20b3b9a6d765020b2689d9d8a6) else (0x2146ae97429fe213ecf1f1a742213b99ed6661c213909706466a21383969baf642137539f91c9c2135fdb24c6f8213594aebdf6a2131a1bb5fdaa2130e889d15b8212d7fc587f06212d693754bfa212cd4746ef262127ee72c3892212726226057a21224a4022c5c211de3db39440211d5744f2b4e211c4c985737c2114f8939f042211286ec85eaa210f122adf7aa210df8094b4aa210d4a22e7b60210c949543d9c2107b3655cbd2210549fad3efc21042202d81da2102cf5fc3c6c2100917be63f420ff7ae8ae43620fce640abfb2)))) else (if n < 124 then (if n < 122 then (if n < 121 then (0x218f238a0d268218e3c4fcf0ec2189ee4531dae21893ffa5771e21881fd270ece2188088cc39982185d310acc50218547f666fda2182739553df4217f692c1956c217f22b6509c0217e34fc4a25e217ce57cadc122179ade675388217605a1f8cf02176004cd52e2217488e0b54a821729c06e4b6e21721f3d9af0a216e419a0791e216d52a14ff222162f87408e6421612b285511c215e7df298236215e62120e7b82158243f3e56a2153810d058382150e3b70e82a214fad007abae2149e919518222147e76c5dff22146c06bc8b0e) else (0x21cbb9c053f8e21c75632d5af621c7341ff190c21c53bd8f99d621c2f6723d1f821c0456f80aae21b9d759f1a9621b95acb98bc621b8b78e21f8a21b8a127eacdc21b76663280f621b57670c545821b3f62bab65e21a97fc56c54421a6210a1fad621a356e942bbe21a2ac48793d621a20268f26a821a05d8d2fb6221a05bfdb536a219f25f095a3c219cd7b43fc4e219aad9879776219a16e7352ca219886e1c97922195c358a1ac42195bd99f55d0219529630f67c2193f1e1962d2219232285bada2191d38dc6d48218fbc6ea22a0)) else (if n < 123 then (0x2214e14dba8f222148ce261c182213a8913286c2212c9ce7417422116aad54ff4220f1e798621a220ad61c249ec2206b6f633d422203f094ad1862203796220ab4220266bf7807c22016c433afa021ff00f74b24621fc7099545da21f79fffda37021f79e76f647021f38c0708aba21ee8a52be8c221ed7debb3b1221e67d64ace0821e61cafaf63221e455b0b73cc21e079ccf633821db4f9c64b5021daf77dd87ca21da33c844fd421d99c573162221d771934f9e821d5256b25e4c21cfda6e89e8021cd396e6508421ccfe1020e90) else (0x225881686d88822580092660ee2256fb3ea2de02255b566c19d6224af189b0d48224995d23af6822499301094aa22498233b7f1a22425b77f88ac2242066a9ee182240c47006ea6223d3e7bad7e4223d14e7b4ed0223b77796c042223ac0260b4ba223a1b6eb74c02234e6f6cb4d02233da3e123a6222d18c008d42222b099201752222a5e592d6ac2229fa97574282228a0a58b9e62227881d6625a2224fc6d82b502224c55e02e922222e55e42762221eb2d380336221e1c223be8a221ce936265b4221abb98017dc22189cb0e0184))) else (if n < 126 then (if n < 125 then (0x229f15813dcec229e96419074a229dc95050834229bbebfb2f9a229b5a49cea40229a94e5fd1722296c7d3cc370228d2152bb424228af8dde6b2e22887647886b02286d79db8f2c22854017b673c22806651bdb3a228026eada046227f055567702227d8bf4940b6227c5dc08d012227ae31f7a3b2227a622d6f20022786b11edf482274d0fde19d42272daf35db2c227183aaebcbc2270e017157ba2270a70fbf248226c7e9d3885e226c276cf6d90226ae74893e302268adcfe33aa226262486d52422615b058129a225b138b16d00) else (0x22e37adf5265422e2ca069d29c22df971948fb622da0b0ad845422d67e7d5f9b822d6267756a7e22d54d25bb5dc22d2c38a3648e22d0bc19bf73222cfc1a61816c22cb977be77ee22cb2ab74be4222cb1385e8c2c22c911bceefe622c90958d566a22c8ab133bae022c7c2ff6297c22c33af71d36622c14b7fd607c22c0550a66e6e22bccbfde8b4222b83f3af2ccc22b7fb69a7a6622b7866bc2fb422b2989c2256222b05c306e99022ab1137b2f6622ab004257e5622a81f6b6589e22a71e3521dca22a602947e27c22a2bf927220e)) else (if n < 127 then (0x231fcc5ed34d6231e4c489f0b423142ce0ecc7423121b8067af22311cf5ebfb1c230e6edb14464230e6aa57a00a2307eb24001ae23059b49fc0802304ef22cd0d223037c23937a2230286824988c23018c454c93a2300958c3740e230065888ddde22fd064e5de0a22fc34036deb822fc31db1865e22f8cff81a85222f7e6df5531422f7a7dc349b822f624f3f5e6422f481037bd7a22f3e5300fdce22eea424b137822edc041f451022edb51b61f9222eb9dcec579c22e7105471c1c22e5e05e8800622e5170861e2022e4a42f6c746) else (0x237dcc1914422237b60ca902ec2379d4faaac6c2375a6f70ab7a2375756163dea2374b9ba611262370c3b7fc402236eb87cb8ccc236a5edbb4b6c23696098741e423670bc84974e2362253f09fa02361448a46aea235b9aaf34b5e2356c6dcfab2023565302355402355e2dc706682354fb614654c23512886d3a2e234a9c57a103c23480210b9062233bc02e3d384233b4833188a8233a0fcbdf3602339215d368662337e76e4db12233774d2fce742336dfead65bc233298aabcfe8232b23702898a2327fdf33530623244a9fd2972)))))))) else (if n < 192 then (if n < 160 then (if n < 144 then (if n < 136 then (if n < 132 then (if n < 130 then (if n < 129 then (0x23e99a3faf68e23e5e6ec4ccfa23e2c16f5967623db4c34c501823d704f4aba4423d6700c8518c23d5fd71344ee23d4c3824b79a23d3d513a2ca023d29cac6975823d224b144c7c23c5e2cec8f9e23c34887e0fc423bcbc58ae5d223b8e97e3bab423b802031199823b791dd4cac023b71e02874e023b24a304d4a223aca0553b51623abbfa07806023a6d917388b223a484470de1c23a38603cd494239f2c62c9334239d212785bfe23992b2520eda23986f7e1e21623983de87748623940fe4d739423928414f1d14239018c66dbde) else (0x242940b0158ba2428cdd7201e024280480f9ffa2426d48b103e424224710bc86424202fc42006e2420249d8daf0241f40bad0c882419ffaf72232241963dc062862417bfeb8c19c24163d034d6482415fe002ccec241514e7677ae2411b304699a22411b0dc141482410de91241f6240d7f56f4222240d4f534abf2240c589a356c6240b5e5d38774240a68bbee85e2408f5bcb4f2e2408499585f802405f9bb81e5223ff7a3a07ff623ff76046db9c23fc1580c24e423fbc95f1a50e23f9b7fe9538c23ef9896e2f4c23ee1880aeb2a)) else (if n < 131 then (0x246b254d0fdf22467e24b03d842466c6aa602362465c5741c7622462e49d2a1aa2462d3a7cf09a245d88af13670245b4c435fa9e24565e73bf04c2455e975da59a2455a5a48f334245118e1994be244d8fd51b192244c995fabf84244aa9e864c9a244621e01f684244539cc465202444db86ac9962444d3229301a2442d159993d42442ba28361be24424d639a812243e233969e94243d28c5c28ce243b21554bb72243897b9c6a242437be682b58224376662226482433d9d4a9bac242e4dc63904a242b1ad8e4d64242a6a002f9ac) else (0x24b2d1546b30024ac89da00d6624ab829714adc24a5370f9ec5624a2fd96ee1d024a1bd728b27024a16642497a2249d3dcfc2db8249d04c86c846249c613496344249b09ec244d4249913e1a062c249579cd940b8249382b212e00249301c007c4e2491871ef4fee249058eaedf4a248edf8a1a8fe248dbdf4a7fba248d7e8dc44c62488a4c7cb8c424870d41c90d424856e97f99502482ec019b4d22480c38cc6bdc24771d0bb5c9024734ff984e8e24728a95b35c02472261fcf06624701b8f317cc246f4e9df18b6246ecf5e44314))) else (if n < 134 then (if n < 133 then (0x24f5482ea1e7c24f329478082424f0fba95ba4c24efc8bd4617624ef320c01cca24eaff813f89e24e91f817f16e24e8e871ff4b024e65cc21bda624e54439f661a24e3ea482abd824e386865495424e2db4d808ae24e0cc1f792be24da0aa16fc5a24d8fde8b6b3024d3c970cab4024d324b976b4624d26d6615fbe24d0cff7cd13024d0a663d481c24cd206f7b15a24cbde74e31e824cb89678975424c462abca0e624c451de78b5624c44f0d4709824c2f355d12b824b82f78c062a24b6e9a0df22024b5e44d1bf1224b5637714778) else (0x2540e6cf611702540ab711cf7c253e0a70f81802538bf745c1b42536734c3261825344888509de2533b1173d02c2532ed61a9836253295431d4b0252d6b128bcc825298f2ecac342527c82fd29ce2527677ad51f8252066f3ce4ee251f5a8cc373e251a58d879546251646688bb90251644dfa7c90251174462da26250ee3e836dba250c789c47060250b7e2009f84250a6b7d6154c2509f44ad4e7a25072de94e2be25030ec35d61424fec665fbde624fc7a322d00c24fb1b110de8c24fa3c4e4f79424f957fd203e824f90391c770e)) else (if n < 135 then (0x257e2870dfd60257c1151bb2b8257bb2b7265262579f2fdebd2e2578bb7c72984257827458ca3025782186e053c25755dfdb886e2573cdf84cd36257337470888a25710d2b423b2256ebeeeec5c4256d88e1ccc96256d87525249e256be2768f958256b389708c2a256a8df63f4422567c3d56252a2564651a15abc2559eeb3d69a225586e6ebcba825567e7c59f0a255543b79732425552d516007625548a13e943a25540d859056a254d9f7001552254aee6d44e082548a9068862a2546b0bf906f425468eacac50a25422b1f2e072) else (0x25c72473b94f225c5fd732400e25c3fbc6307de25be37df0745225bd0128737d625ba63d27c7c825b5c0a043a9625af82cd7384825af66ece9dca25acb9b72cee425aaec6b7919c25a0923e320de259fa3457a6e2259bc5a1e70f6259b48d89d49225995bfeccb582597e492acd1e2597df3d89310259436f90cc782590ff62d43ee258fafe337da2258ec22931640258e7bb368a94258b714a2e20c25889ce91b026258811ced53b02585dc52be6682585c50d111322584a4e52a8e22583f69a50252257fa88fb2f14257ec15574d98)))) else (if n < 140 then (if n < 138 then (if n < 137 then (0x2610fe9ed604e260e69f6d3bca260d53639bc0c260b157fbe3942609c2dca9e2626089ae4ae1042606317a2542e2601504a3e26426009abc9a4a025ffecd636b5625fed2b4a285625fb5df2fc15625f8ec4be2fbe25f198472ac8425f08d9a8f4b225f0010448bc025eb9a9f5f3a425e6bebd21a8625e5f66cbe76e25e1106b130da25e07ba82d40625e06519fa0fa25dcfc55b0a4825dc43242225625d85030c409625d7e72d3590825d6913ff036425d5ab75c709c25d4db6f1d99625d24af21b9e425cf15c0678be25c736483f602) else (0x265b7c41e475a265a2b38aa9b0265789f0ff2f4265412c3e2c6e2650bb9d6f586264a765b40b52264998a5cadb426461618912ac2642c05667d182640b8bc82080263d1d3ef49aa263cf5e3446222637e02ecd93226341b2ed6ec426304e39825a6262f56835a4e2262df1d4d071026291207b411c26283a44143ec261f632117ba2261f4b6447224261e247da206a261e02701aaaa261d7d3f7228e261d3ddf0daee261c555f0c19e261c14bb9b14e261b44aed014c26155b8e893422613cbb628f5a261172119ecca261118ef5843e)) else (if n < 139 then (0x26a5361b4930c26a244ab8c22a26a183f0e9234269dadabf06da26929dc7465e826926f31da78a269174a112cfc268cd45ca6d0c268c8906ad436268b0e5faa49826860d4cc6df0267d301250dd8267b8ec6e671e26788b9e7a3d42678674e36ff02677b2173a0a22677007095b0e2676c9e92b32e2675b6672be0a2673a00c5fc1a2673051b732ce26724a91331a0266ccd8de397c266c4c0e612c6266c40fe254b22669f9762ce362666b5da6b11a2665a02f755642661808be0146265ec8fe476be265db92a06dfa265c391ff74b8) else (0x26e5ae8393ad626e2e5e652a3a26e17b5d784b426e0b34e2dcac26d8dbd3f38e426d2d1b66a6f626d2b9717964626d1e190fe38626d175bd6f40a26cd1b31a661026cbf1d90ef0026c8ae86fc90626c8904bf88ea26c7d98c9afe026c56a1eb7bee26c4d64f2d7c626c254e3d4f7a26c0ad44fb3f826bf75331681026bece4379d5c26bb410c5b9b426ba1ba2a243a26b76274d17b626b6f4871558426b5a7f61041e26b406885a5b626b327667d84c26b1068b52fc426adb18eadae626aaf9bcaf6c026aaa99a8dfd826a7dac8dbe66))) else (if n < 142 then (if n < 141 then (0x271f2dc11ffa8271f221ce4868271da02448ae2271ca22baa2ea271a5e874554a271790ab0cef02716be4d434ae2711adbfa8208270fdb81210bc270f9c71a376e270f6e12f22fc270f5c4547696270ef9f321244270c3ffd64d16270c3897c6c40270b4204c651e2707a7aaa8470270290acaf4ce2700ba1ea292426ffbb3fd001626fd329e95a1826f56146eacf626f42a64ef0c826f1b438e2da826f1aa8c8a26c26f02a489d57226ef6ca8ac9f426eef6efec2e426eeecf9ea22e26ee26cd385f826eb574732c5026eb407b67400) else (0x2768ba2b12b8e2762314c5d138275af64b700782759598c1fc2627576c6b9fbf62757009810c7a275628b7959ba2755f5565a0202751d990c707a274d1c9282fd0274c9ba521a68274c3ff39baa62749e31f1536c2749a74f84fa82748a5c5f3b8c27463ba9a00ba2745fc42bc5c627450220cbd782744adf1a3ff8274333a57b52a2742d0a41e6b8273e8f491d13c273c212685c342739896133ce02738b7e071a8e27341c29205e62732a1c8f2d58272ed2ce7fa28272e42080dfa6272c6e584105c272b7928f08242726517c5fb32)) else (if n < 143 then (0x27b5421caf3e627b4114bb970427b3a3dd8a94427b1e1b8794f227b13011d4f5e27ad5362288e227aaee19d756027a915814062c27a2e70361d3427a24dd2818fc279f1f5621b86279ea67f98d08279c9fb99e3ac279672f7348762793076d942b02791c24c3bf64278ba26e6ec462787081a800d827831ce44b93027812324dfbc8278107603319a277d177c956ec277aeef361f3027767997f42802776421fd6c482775cdb5843c82774dba0b4a4a27733a32febe2277258af1ebd2276f0150c4a82276e197c4d56c276c33997ab58) else (0x28097f07f745e280881d1f2a0a27feb48ea488227f13da718bea27f101fa416ce27ebec45ca9de27eb129cddbb627eaf0604075c27e0887da128c27dd28a8199c427d877e42ac4227d69a5fa36b627d5500f207ec27d3038d021a027cd65e72a8a627cd5b3a50bd027cc95d03aebe27cb4d51a1d6827ca192ac794227c809fcc035227c7a52af2d2027c7619d2eeba27c731502d74027c2c540090dc27c2b6dedac5a27c22c4ea3ee627c063db3ca9027bfe5c90136227bd96bdd96fc27bd70b10825027bca41ed44b427bca12ae9b4e))))) else (if n < 152 then (if n < 148 then (if n < 146 then (if n < 145 then (0x283d54e65992c283b1fd8b5128283b1c0fe7c44283ac5e4a546e28337976c9f06283230ca6a1b0282ff5dd2c042282f3da035970282b11627300a2828702b44cc02828689af03162827fc507f6e0282765d53204a282657510fe022826161e93db22824aca7613c62822464121830281f1f4c651da281cede692574281c9dee70260281c73662e886281a78323b4362819b8a0c56ec28195e2b4bc122817e38a38fb22817c939b6bc22817701770336281619c306efa280da22d5e1b6280d07c8e153a280c8ad79647c28097fa8cb118) else (0x2874b288104d028746a0c71d62287340d258e5228732188cb56a28727c3ba253a286c849726ad0286be1009b82a286ab165e3b3c28682b220aa4228678b7f9b63e2862a482fff242861a05e163c4285d4c799991e285c9a0dde1502859cc68a77422855f459ba6a82855bc3fc3354285406b9f166a2853ae402d8ea285091f84af6a284f9906e1162284f5edc261be284c682337ebc284b064eaedfc28486680e1bfa2847d1bdfbf262846085625dee2844b3619aea028449ce0cb4662843ef64b41d8283dd68dd6f44283d8438fe734)) else (if n < 147 then (0x28b9eeb2af22c28b8738b461a828b6181a3e72028b60a8eefc0228b5aae20677628b09c3d1487a28afc402ea8e828af71c6a931e28a4eb8ebedae28a284e8ef430289d84226fefe289bc4e839634289a6d56f78e42899ac25183e028993245d725e28946bdf06482289368738782228935524b57d8288f642fd4b3c288d995071b6e288d1c8727f0a288c8c5aa60f2288bf8be97cf8288ab58620b9228884feadcf2228876c975e7f82882b92deeacc28810f1ffca06287b427fbcdf6287b066675a0e287927e37e180287880a3b0258) else (0x28f28d00e038e28f161af0fe8c28f1346c9001c28ecee1ebb69c28e86acdec7ce28e7f9d0c9f9028e6b709e0f8e28e5e16f47c6828e479b654a8428e42f22f685428e368e3ab7c028e03922869d628dedb73cccaa28de47eaf1f7828d89aa56d5a428d810d06551028d7e4bf4c65c28d79a5bd746828d4d4a37ea9628d1e71780d7c28ce6fef482fc28cb99611202e28cafc93da8a628c9ed754640428c52c61457e428c3370c6dd5e28c14b0a9157228c11e53acad628c0a3cc6179628be5432cfbbe28bda992063d628bb59474236a))) else (if n < 150 then (if n < 149 then (0x2939b01d0d3362933a79fe6d342932f2ebddf5829302c485bbf02929f9000d4a42928f09ec05382927c7eed74202924df5f9ae862923afa26350029228649cbdf0291e50f90b074291bf376ddf1c291acc83d3022291a9be59c1cc2919fe40d8246291892f332864291093cceeb06291066a1e83a8290f137faa5c8290e895095aba290c1a865361e290bc1732f178290b6d44073f8290a3a29c717a290461000b00029044a343f7b02902a3c99a55c29020af773714290200e89463a28ff655e4ed7e28f5f4c7657ca28f59220e2e28) else (0x2983ab19703aa297f679ccd4e8297d56ea3f26029790be77bed42978dc94d70cc2978baf168dda29788a3ffe8bc29773a2d3b4102972fddbf30ee296f9cbf9ca16296e4f2b63c9a296afa51b6aca2969f8aa9d9442969942eab61029673897e89562964904a964aa29647f7d44f1a2960a48e124ac295f1f796494c295d4154a6abc295674c2f90422954c06fbf43c2952ea4a4db5e294e7c2bf3936294dc76ce34d8294baf67f1cc429478433738f4294606db8e7522944a7bec2d40293f25048911e293de2a7cf762293c8d07e77c8)) else (if n < 151 then (0x29cd5403d5dda29c60e813ff6629c5fd8be4e5629c31cb4f289e29c1afa6a1cf029b91de18944829b7001a30e3229b6bc093ff9a29b5922f8a17229af36d6876de29aee8bef038029adaa1beb89429ac1e4c0621429aa7fc1b2e2229aa2d9d4eb6a29a5f62773b2e29a20225e57fa29a0f83a37a88299ca82d10114299b639b4ab3a299a029ef47022998893e210b629975b0a1a01229957642c7a5029920ca40516829901e8a3954e298ec69fc6924298d0fba49e8a298bdd60a27ba298b12ce74c6a298849cda98f62983f912c906c) else (0x2a07a2a21815e2a04bcc233fa42a01df2b1852829ffa0772984029fdfc2a8a54229f9bcaf0134c29f8ca0ffc10429f86b87e7a5a29f82a68300d629f6205bf900e29f60f920ce0429f123c0e3a7e29ef06bed7f6029eeff8cbd68a29edc0d3c348e29ebb9634c73229ea40c5ff8f829e694c5747ee29e62800d8e4229e541b92bdce29e40f067bfe629e406a26266a29e1967af8c0429e1290cc9e4429e110beb501429e001e407a1a29db5253f3e6e29d93825bbe3c29d5d8503457429d4d3ff2e98629d2f8b334a6629cd95e5af562)))) else (if n < 156 then (if n < 154 then (if n < 153 then (0x2a5a147718bd82a57c23de90f02a52e4b7dab122a52b810fb0f82a4909cd10ae82a48e745ec3f42a484751882942a4616a179f482a4480d1559342a42bbd1e4e242a3f47e95f9722a3f3ff6136582a3cf6af205fc2a3ac9a8604d62a2e497ef945c2a2df0fa285882a2d18c9f4af22a2b75170adcc2a2967ef0700a2a253e88bdef82a249e819989c2a1fec6c5a0d22a1cb3ac1daa82a1b92d5c440e2a19c114374542a17453709fd62a13cd41a78522a0f7e4d08d7a2a0d4b4c951d42a08b264eef922a0825b7ce9f22a07c420b8a38) else (0x2a913159e74d42a8fe5f308c562a8fb703ee1262a8daf686a3422a8bb4a702be82a8ae7a4e4fdc2a8a323c889ca2a89e518eaad42a8963716d4bc2a8656af8f6a22a820911d674e2a7c41d3d3aea2a7a3fa74fbcc2a77d184b86c42a777a35e59d02a76b41a9d82a2a7697f8c1b5e2a7683554dce82a717dbf810ac2a71790a926a02a6f79ac11f4a2a6e514fed2982a6dbb07e1c742a6c7daec04942a6c25d060a2e2a678fac9d0502a6329d5db31a2a62ff5a460622a6115a0584d82a60df5240dc02a60828bdd44c2a5c8899608c4)) else (if n < 155 then (0x2ae3cbb458c962ae328df2b3a02adec27b201222ada5ef946ec82ad95c9bca7702ad95b12e68702ad5d2d20d9c82ad5ad7fa7b542ad148f30f5de2acf9552a46b62ac8f465eec062ac7c5964a9882ac769dde951c2ac4c89a915ce2abd0c3854f502aba61819473a2ab81e7112bfe2ab5a6af32edc2ab58799edf462ab36cc7ab2162ab33b32044862ab1970a7a2802aaebaac112902aa993648e8782aa6f2bae35042aa6854cb47442aa5073d553782aa43fa166adc2aa337f9bea2c2a9e59ae3a8682a98c962a14222a96fa0192338) else (0x2b3cd027071002b38b7da931e02b3577b30849c2b34fcf8ff2322b2cb04df69a22b2bdbdab11f62b2a9a45a60542b287ca0812222b2755e3c26c62b2566057b85e2b24ec2cc2b042b20f7050ee522b1ed183a52d02b1bd80aa78c02b16a392bb8d02b153e603ea262b14c6c312dbe2b12e1d9ccaa62b10435a80d282b0e37778f58a2b06b90972f502b055a428283c2b0307aaebf682b00e435d9cfa2aff6c46c027c2afdbeb8e66762afb1fc179e4c2af1e9f023c142aefc0cbd879a2aebf72bc20062aeb7e05809b22aea11572aa3c))) else (if n < 158 then (if n < 157 then (0x2b7fdd33ec8482b7f1b8ff481a2b7e9439508742b7d83bfbcd162b7d56e02f0942b7d16e5bee402b7c3f2c87ada2b78e3070a9c42b78846fbc7702b6e782f51a3e2b6cfc0f74d462b6c162b264be2b6a32e378ab02b6919f20c97a2b6918cbe6ffc2b67b78c9ae882b66f7c57935a2b65a731f1c9a2b62ec095cafe2b60fc30ef3de2b5c1ec95f6002b5a6b9bbfe5c2b50c09e6029c2b4de408e71902b4d4b4e5152c2b4ca3e4842302b494b0fc604a2b4658cbe55ea2b4626ef308e82b443df9a28ba2b4301ca86ffa2b3dd52f5b42c) else (0x2bdd5d1492f862bdc6f0a39de42bd32cc24d62a2bd061be2d4dc2bd05da4897f62bcf7cdde49102bce83731be382bcac62e7645c2bc787238dd662bc6d3a4522202bbefbeb3032a2bbc638bd67a22bba7daa30e8e2bb7f4e7ccf8e2bb510839759c2bb1001862cf82badff0994c4e2baa67af2bee02ba8bb3e34fba2ba58e83bb0322b9b6c50c74722b9595624c60c2b9218cc5ed902b8eb196e3e4a2b8d8e054e0b22b8c9f73d54442b8a4be77e8b62b88aab6272c42b8622969cdf22b82459efe93c2b81decb541e22b81c3f3ed236)) else (if n < 159 then (0x2c24f19461e7a2c222b32db2be2c20a8872af742c1bcc67cf7602c19c3af88de62c198f4535a9e2c163373f143c2c1400db5470e2c0fc91f73ee82c0cd5f3dd3482c0b74625c6642c0ac606d31762c07971a134982c041ccb0c16e2c015a0ba8da62c0041838361a2bfe2b6d3183e2bfbc969062be2bfbbc5f490842bfa5b6a7e6d82bf7ea31457bc2bf507eafcc5a2bf4b04c8b9882bf1132ea186e2bf0752f379022bee6169e763a2bee220303b462bebfddb212f82be81db90815a2be757e5ec4802be0b5580e7642bdfcf8de549c) else (0x2c610b6070b882c5db953f57382c5a83956f9942c5a7fdadd8fa2c53cf6c1ccd22c5273f965fe82c51fbb3bfd442c503a30af6ac2c4f45d1dd9de2c495c70dc39a2c4815e0ecca42c47965126c7e2c43e1dafa3a02c43098a508662c42d92eb4a782c42c5795f9ce2c3e9a75816422c3e3f46f52c42c3b643d5b4ee2c3a57d65073e2c388378eaf202c380f9e259402c3510a2506982c33c807ab9aa2c325e5c327ec2c303fcbb85382c2c718fbaa262c281daf3eeea2c27ef8e135962c27e729f9c1a2c27e51a6cd6c2c27d4f2bb8d8)))))) else (if n < 176 then (if n < 168 then (if n < 164 then (if n < 162 then (if n < 161 then (0x2c958be8b4e722c94f04778d2e2c905b474586e2c8ecb41d9d362c8e84e8add882c8d7c3c684602c8c0a74cf3b22c8bed64a8e2e2c88849bdf49e2c86c7b79d7122c82afb6987d42c80f188c62c62c8057244964a2c7eea1dfc8182c7da1597964c2c74ebfd639a22c749ebd742de2c7476b091ac22c73a4c36d0c82c717bc5e6f0a2c7052b6f1c782c702a9aed0762c6fb00e4510c2c6f875d7643a2c6de832ee0462c689cb98e5522c67e33313a4e2c62e7ef347f62c626a89767ee2c6199cfcee9c2c618bf63950a2c611d163e4dc) else (0x2ccd0a8904d5e2cca643676dca2cc9c6fd4f3682cc5652479db42cc48823854b82cc194f7ee9182cc1189f339842cc02baf2d98c2cbc247f8606c2cbb45bcc79742cbaa08f076e22cb9e69ba87f42cb5eec497d142cb591af930a02cb3beb8020ae2cb3520a781ec2cb2e1dc39d1e2cabfcac613ee2cabf550742b42caba809076342caae2adcb87c2ca98924a6f282ca39a32a80262ca11e4baa2c82ca0c2569e1322c9fa22eb78e22c9c4d75121682c994e793cec02c98da9e778e02c98433c06a722c96f874c510c2c96b000b3526)) else (if n < 163 then (0x2d19cffe2f8562d165b3c891562d0f5919dd7d22d0c01bb836822d0b8ae41c4b22d0ade36c0d242d0a8a73105e02d02daa4469c82d0256e338bba2d01e1397def02d01bc06aea862d00f3b64b76e2cfd6cdfe01462cfb6263870fa2cfa4d85421ac2cf7406daf2562cef958f5b6f62ceea9a2242922cead7664c0ac2cea0631763802ce7e9c38f2542ce5ba6a00fe42ce5603c415082ce23391cc6022ce221bd464f22ce0fabcb100e2cdef90fbd7de2cdcadcad6e782cd93528944522cd702ace41282cd24613688ca2ccda7d238ae6) else (0x2d518ae3b4f4c2d5180e375fb82d509ce9338962d4e7e82d1a7c2d4b4b830f5a62d4a53cce74e22d47916f914ec2d46453ea40342d43999880a0c2d415bb4a31942d3f454b03a702d3b642d0ad0a2d3921c72f06a2d38ffb9a7aaa2d38be4bdb96c2d387a88ff28e2d383b289aaee2d3752a89919e2d3712052814e2d359d410ec242d3058d8163422d2ec8ffb5f5a2d2dbc0609f3c2d26f668369202d240c4e0c1bc2d22eb9b04f362d220b99a3a742d212ec3b242e2d205dfeffb082d1b56e1b132c2d1aea1fc3b562d19ff993f4bc))) else (if n < 166 then (if n < 165 then (0x2d8de492f4fd62d8dd025e40f42d8b45f4f0a9c2d8b40f8547322d8b372831f182d87b3b361a6c2d874957ee2c62d84f6bfb9e362d84ba32de5d02d837a0e7b6702d8286f92bc542d7fdedaafbb42d7e9d0c6016a2d78b67393dfa2d783d946b96c2d753f4e032002d7458937dfe22d7437fdb36a42d6f100d6fc6e2d6bb8e6fc5862d69a68ac79782d672b33e9d502d6573a4cdb522d60bb29464cc2d60934db95a22d5f823d8626a2d5a2a6d39b1c2d58d9a7a60902d581a88819aa2d564b4e6f48a2d54da04d1a522d544731a39c0) else (0x2dce566c768982dcc99d7416d62dcaa50def8b02dc8aed83aae62dc6c836f28b42dc638b349a842dc42b3be6dec2dc357bbcea022dc2827cb01662dc18ec1a648c2dc11abce1ad82dbe3563d7b042dbd41f51922a2dbca8cf404742dbaba84a6f302db8aaf57d6da2db6eac967c642db5860cbaf402db28c93bd5302db1f3d5948da2dad0b1b801342da786503a4362da736af706762da062cda8b142d9bb4f9634822d98a63ccf6202d98980abcb0a2d948df05b7002d9419bd18f9c2d91c732b832e2d90b3b0b8e0a2d8e0265002ce)) else (if n < 167 then (0x2e23dcb8e3aec2e22a36b515702e2250e8fe46c2e1fc70ce85802e1ab8895d0162e1451df0d8b02e13badce61dc2e11dc86c79e42e105e9077cf62e09ea437722e2e09988117e782e040bd15dde22e01704afa3ca2dfd774f99d4c2dfb8b4554e382df803047bf902df8017b980902df6ff1e1b9382df6939b6fbe42df0468b993a22dee3538374602dedcefff76f62debb4a61b5d62de3abd0899062de38d95858ea2de1e2095784e2de0676844bee2ddfd398ba7c62ddf4d61553ca2ddd522d61f7a2dd518ec2f43a2dd25fbe5e7b6) else (0x2e6af66aa7c322e69ce6ac57b02e673d3d28aa62e63529c5bf8a2e630cc7755682e6138f32d0ba2e6037772c95e2e5fe50cd01602e5adac214b182e59e3e17ce302e5597d4fbfbc2e552a66cd1fc2e530af9ae8022e50dc12b2e562e4f1972ad5e62e4c723167f1e2e4c01f220c942e493f519afa62e47e3db1730e2e47a8511cb342e4746b240de22e45a9705fc182e3a6415d04c82e355bd0d254a2e33046927f982e31bb96d04ae2e2c56da0d4882e2c30131ff2c2e2a99bb3076e2e2a598ed46962e27cab2d3f882e2579c46ce46)))) else (if n < 172 then (if n < 170 then (if n < 169 then (0x2ea36d1d3a2782e9c4825825b62e985d53b4d822e94ebfa7fed42e929b5eab6aa2e921e214f1a82e90ca669393e2e8f269d04faa2e8d55f8abbd22e8b4775e88b82e8aeed042a662e89fe9a51a822e88544a51d182e87c7d7823d22e864c8a0051c2e83b7749fb8e2e7f80e2ff2442e7eebfad898c2e7ea606677082e7aa09f9847c2e799bd9797102e789dc31e4be2e7749a049c282e7456d5acc262e71a3f29b6622e71945ab50cc2e707ec521a402e7048770a3282e700bce2b0aa2e6cfddb1e98e2e6cd6da5407a2e6bc476347c4) else (0x2ee79319c7ebe2ee71d5162f082ee307464d3522ee257588a8a02ee208d76aa5c2ee113a81a2242edef72c2269e2ede9264bda362ede7436c96662eddb42867c5a2edc256f47d1e2edae3128e3622ed2e5ee831ac2ed1bda038fc02ecf7eec4a2d82ecf507963be42ec999f6a9dc82ec6d4ddee30e2ec6c309681fe2ec03bd9df99c2ebdaac5fe7822eba1c9faeb862eb691ee152d62eb5cd78e02462eb4aa6b44d582eb3da4b8bf742eac1f8ea49082ea6df1edf73a2ea69fb7fbc462ea4f2ee87b9c2ea4916f15ce42ea404c1b5cb6)) else (if n < 171 then (0x2f2d1ef4f814e2f289f76eb1b62f28109194b822f2805126e53a2f270c22171ba2f2647ace212a2f237f1b7fa0a2f22b5b8365e42f227558724802f1cec266544e2f19b1d8318822f189b53eef922f184035d93b82f1817e29995a2f140653bbad22f12469a812da2f0fae70c0b102f0cc7e1b895c2f0c3af0a5bea2f097712627cc2f09546c7cf1e2f060fe66abb62f054282002f22efeda621284c2ef614befaae22ef5154dff7842ef3752db7c422ef25ad0104842ef197a9306b62eefeab50c75e2eee9dce72e842eeb4d47ecbd4) else (0x2f6a5c25b31be2f67c9e8b71f02f61059fb2dee2f5f9a2a584662f5a23ea273f02f55c32e3246e2f54072d235a02f51f67a953182f51eacab499a2f51a84b91cf42f4fb354001022f4f7fbad8aac2f4e76c056f062f476aa4fb2f62f460eac0000a2f4365e47d3162f42631ebf04a2f418fcff3e2c2f41549a9ce022f41136820db22f4059e1a62ae2f3fdcf9acbdc2f3fa9f0ee3c62f3f51735d6982f3be7d49adb02f396f3dbe3c62f3770afbb8862f345b74d8c122f341d182b8a42f31170c93efa2f3065dd2ad782f2f89301c8d4))) else (if n < 174 then (if n < 173 then (0x2fa996288b3e02fa8b517b11e62fa86d78a22c82fa789a4330f22fa5b2cfadb922fa4d9d0286922fa131cf06c102f9e6b2b848a82f9c0c6989a062f9ba535d40242f9b13c95d7aa2f9afc95491422f995002e500c2f963fc949df62f9603b002a0e2f94d10f7b0382f9320c6b7c0e2f8fc52c4758c2f8f6755fed622f8e3e1be5e522f8d79852f53a2f8cb6589fac02f8c0274a81542f86cb68595422f8396aa7f3282f83286b97a422f8288c92863e2f7849c32691e2f70983ad1cc62f6eab89ba8ea2f6d925dd93122f6a96506e162) else (0x2fe96446988702fe9275f7077c2fe696aa9f02e2fe5f9dd678a62fe3bf1ff1dac2fdf6691dff022fde3455fad5e2fdc48541e5722fdbcbf67f9d82fdba115ee7962fd20b1d1e4342fd1150b4e59c2fd107d87cc022fcd13e3230502fccfd17578002fcb9986a187a2fca6f103631e2fc5f0d35b4082fc59ca4336882fc4b37cfab742fc24a97b82382fc1e564c2ece2fc0f7757a4582fc0d8e22c6a62fbeb6b5990862fbad49830cba2fb8816bfcefe2fb64264246142faf6928934822faed7cd96a102fae65bd148222fadae74ff300)) else (if n < 175 then (0x3037b1f24a420303618fccb1ec3035c9cd600223033ed3881a0c302ed92e733d0302b91167bb06302aafd328f423028247e067143027a7e3f4c8c302717cfe061e302537735417a30219a1477f183021376ac6184301cfe322163a301b4655a1264301b45fd240e0301a62a7dbd7e3018ea8c1c65830173add3fdc4300d8a4a6d38e30089c40fda5430036817797ce3000a0cdd87fc2ffc26795b7d42ff9d8bd59caa2ff9c3bb8b3982ff94d46fd2f02ff3162c708882ff034e79402c2fedf533b70402febba93170042feb7ca81ab98) else (0x308d6eb2ae628308caab5c7960308c3cb1c3b6a308aaacf7f9b2308a9a0929a1630894c74f0c9a30868e4c87f763085f79b43aca30839095b8fa2308235e175956307d1ac08360a307b69bda8158307ac6e06f1e43074c409846b0306de793dab5e30697975809363064d9803bd30305fab8b6e7b6305e7cbaf336e305cab8f52330305c9634a8274305a224e1611e3058dd73b25a830583633e4680305535a5806e430530b5e0a7f4304ef5080242a3049f1800400830456558cab08303fdca927e86303e08f2ad028303bd97be39fa))))) else (if n < 184 then (if n < 180 then (if n < 178 then (if n < 177 then (0x30c9a5a8b921c30c7de6e976e830c7c7529aa2430c65ea579eee30c57d0b3fe2230c52ae6dbb6a30c3c1247daaa30c3c09d2394c30bcff6f727fa30b83e48c3f5c30b79a746278e30b5cf51ef40c30b4c028f25a030b3916e11b9430b116d30190430af17d640fd030ac7e6742c2430ab1bd3c654e30a961c6e312030a8edec1db4030a80d03d6e8a30a6101801c6a30a5b80e0029630a34717368f630a220772ce90309f2d4cf8650309cdba616d54309ab3155db0c309a14357e48430963e3ead6d83093b83af5dda309323fc23726) else (0x3113ed665a5b0311368d174a5a311327b1bd0d631111da58600e3110fa3c25d70310ec61250f62310b789a1063e310a93878eb36310a528984da4310a2cc7350c03109fcd64a68a3109b8ec6fae0310610c5c0a98310402dd11c303100836e9185a31003f02b8dce310005df52af430fe5a8a6066030faff2d94a1a30fa0090df37c30f214941e5b430efd148bb98630ef81d1d692230ee9206e4aac30e8514d62dda30e2e44e8d03430df937f36ea430df6cbb172ba30d1fd63bde3230d18df60791c30d0b63267bec30ca3420146de)) else (if n < 179 then (0x31674a31cd55c31660ed6ef2e431652a7de7ca8315ba354d104c315b9061de438315b1bf78bbb8315ae47f6e58031576f666f92c31566f24008d031503af282c38314e413316ed0314db2099cb0c314a55fce27283149ffdf3ca343147687267c64313e56a9ce550313e05aa0b0be313cd0cad3dd231370bd988262313562e7c671a3135504afa50c3132b797c9af83132428096fd63128f8d3d1dc63127582d7a84231266ffd8b2a0312323015b9f231229feba515e311fff5df96323118f974175423117b2d4057ae3115497c3717c) else (0x31a153f91c6a2319ebc4e6faa8319e795030d62319b2bd7f043e319a267adda6c3199d010a6b9a3197e897001f43197d4b62eb20319730fa226043196c38bf3844319529598cfae3191b1642a82a318e8d7344148318d63c5703f2318cb025be808318c5bf696a88318c2af054dfe318a76f59ef4a3189f74bcbcb43187b6c7dd8583184c27240d9831844184df830318157c2470e4317f350fb6722317e271f6831a317bddd13fd0e317ba61e81c76317b68c1087e0317ac7063a734317667cbf2788316f2ccb056c8316ef168093ba))) else (if n < 182 then (if n < 181 then (0x31e2e819f489a31e2540d5204e31dfc5e41e5ce31dfa9de7fa5831df19185a48a31dd33b27373831d96e3aa86d231d8a0840962431d55ecb2173a31d4ea469485c31d42b78ccde831d084e37af4631cebc5369b1e31cda4474099231c9b66cba39031c5257f9bbc031c261d5c001231c1a61dad01631c02b4dcf8d431bfb057ba5f831b9cd6c5591031b775e174a4431b70b6b5a64231b4f270fd7e631b4ea0ce3e6a31b23bfa7df9831b230564285831af15b63cc2631aae33c95c5631a8acb1f734231a52f86159ca31a28b48e2dd8) else (0x322acc9f49374322934c11c58a3228302508a143226b47cd48283226645ab3140322622ada5d7c3225936ae8eec32254b81c44563223c8225c312321dddafc70d63218bd6cba52e3211e8e44bff03210b0d267408320ef3fc400fe3209848ac78203206f4754f00632067b4f0d9b23205dbb8d66823205c1c892eae32056c3e53900320442e5bc1f031fec8fde5c9631f9bfc4ad12231f5c7c57fc1c31f0cfd6db8d231ec463c9c5de31ea929c316b631e61d9bfb40031e606d02fbb031e5d9e641f6231e3f1af7bc0631e3374a2a208)) else (if n < 183 then (0x327bf97a7c3de327823633c15c3277346a91186327732deb7e50327524f76b3483271d8a39dbde3270d5381ef7e326c7c863fc4c326b412e5c8dc326a41b7152923264a7ad8dd9432615615725ea32609a6e6f926325f13862f660325e8b3b0b70c325c8d3a0cf04325c1fcbde1443258f6c92b8103256c706a41a632542e0511a28324b62f1b5534324b50ca9ba10324ac9c0d50fc32464fb7b8368323f50456f6cc323ec0501c2183232fa44c5f1232328c5373a7232303ba9cba26322fc40c9fdbe322e25fd17cfc322ddf2359aa6) else (0x32c84f12e364432c569d4e5d7432c08bcd4803232bf38c0ff61232b6699a5447232b506c5e9c7c32b39d1513e9432b301d3cf03632aaffac4c66c32a9aee070e4a32a8c1c86edf432a88b4edb0b232a36c42920f0329db59789dc2329cdc14e11e2329ad07d3a8b4329a18d98181a3298810949d163297d43241d3e32973c7614ada32936c4e93f5c329230f3b5ce432920044cc5ae3290a55ae0780328e9dc0faae8328baa0ce2e92328a3ab0af9f232897578dea3e3287f95901d463284173b9997a3281f50f0635a327de952e9afe)))) else (if n < 188 then (if n < 186 then (if n < 185 then (0x33275201094ba3321db49eefb83320a6b0578de331bda140c8f6331928b6be83e3316fa44e60383313e535087fa331158fe3cbe2330c10782e86e330b7278c4902330b20715372433095eb37463a3304719d605ac32fd93b8781a232f976ea2cef832f85a5e1ff8632f461c1b1db832f45730dbafa32f3823d025fc32f20ddbad65432f1da6f9065232eb5aee167f632e397fe3b44432e15d1319c4032d9f934bd32a32d57af3bde8e32d2f23159f8e32d1a030467da32d0c35ac836032cea22367e7632ca4fc74bd8c32c8bd78ade2a) else (0x3362939ab3c7e33626aa102a2c335e06d3dd866335997bf0e642335936d1d5dd0335706011e5f2335562ec2a6f433554cc5a7548335335a682aa03352a75e6ea3633529cc1eda68334ec551389aa334b81c4a4198334aeabbc710633494c488d4503348f87ca5ba233431af8cbeea3342ecd7a05963342e47386c1a33429bee311c03340b357e81cc333d271e55b8833397ed9d94f03338021895ca83337e01e2833c33368a9c7349a33366c9c57aec3335d5126929633348c8ec2a9e332c2fb1c1e7433284163133323327877021b3e)) else (if n < 187 then (0x339beed2532c6339b546dd664a339aeacb301e83399dd9d6368c33986a8e0f56633956a0d0ee9c339353a66a6803391d7cb7fe6c33912d617dc3e3390774801690338f9c07012de338f73fa1eac2338d46f657fa2338cab114a054338ac191209643388e57c7b04633866faa1d9f83382e07ca0a4e33811693c0da4338060ad9fe5c337ee2741644e337de538c17f6337d67d3037ee337d482db891a3378efa8a5c583376ebdd9bafc33757d246a8fa3372696399c04336eccb5a9cd23367bc4db699e33657ba0d2ea8336459ba6939a) else (0x33ec55704acb233e8a51bc5ae633e875a56335033e807d291d5e33e4e445d5f0e33e194fe0594633db90b409f5a33d8061a4241833d627ecfe3c433d274ee60ca433cebc018f0ae33cbb2d9c488c33c6cce75e87433c4e57b1b7a033c10ee18606433bd0a5569e2233bb1937bab7033bb17aed6c7033b9fd04bd01433b3408593a7233b0893241e7233ab1fb7edd5c33aa86e5c6f1433a9f69c8d60833a6eaae35e2e33a4458002b5c33a4102ccee2a33a3f304d6b3833a1c5012a71233a10c3c1c9e2339ec8d445350339c213040154))) else (if n < 190 then (if n < 189 then (0x342c75011c86c342a56636a7d23426ff0510682341e8cc2f7500341d542cc5bba341bfaa04e088341bf9a2c2324341a7476835e034186a296d146340fec56b5a1c340f859721626340e6ac191548340d0f0a1b768340a92d8e86f63409a6ebb129234079b67b814c3405bd42fa2bc34057fa27f618340238b1c09d234008e1f956d033fd94a697cc033fcd7b6ef9e633f8602eabcd033f7c6895f8a233f76f8b9679e33f4712faa04433f3b47e8541a33f09f01a677c33f00021c70f433edda0e39d7633ed73cf37c2833ed435cf58ca) else (0x347a7f871326a347a270d4f4ea3473d5684f19034737859e4e3c3471df494093634714897fc48a346fd74e5ea52346f0480c076c346dc7279ef8c346b9a32c08963463b0aac853c3462fa587823a346028d448776345fbbed1a3bc345ed381af240345a410bacb703456c5fea31f43456617697d0a3456260a3f09434549a3a59a1434518a2f94c0a344bef7f68eb0344145b82c90e343de8e491f36343ddb654fa00343be449ce7483437428e1a12434355dbe73982343420479fa4834341afa7fdb6342fa0a4d7590342e608074630)) else (if n < 191 then (0x34c233f8fd67634c1c11b497ac34bfad3b4e6b834bb2114151b834bacabbe48ae34b8cc529728e34b6e3ade736434b6b242f048234b3955449b0a34b21d5c91b7834b13979d4d1034ad38b0877a434a8e1dc81fd634a890404262034a63e41e173234a242ecbeef2349f10129e2d4349e8b8060604349cb69dcfaea3499f7b5401b834999a55ed16a34930c2e2d5923491efc52f9a4348f55dd0afe2348e772dfa0d2348c244b1c2e0348a12694c4043489a4fb1d64434834295088043482a51ed4cce347d9bcef5bea347b9097465a2) else (0x3508fe7a30c4c3506b1efa85d635050487b40c435024a09c4dc434fec16af90a834fdfe272a75634fd8903bfb6034fcdf52e484e34fa7170cbbec34fa4aaae23ca34f611e29d7e834f34ea5243e234f163343fbf434ecfcbfa913434ecb3bebed0234eb37c03862434e92c5b8a2b234e803381791234e79720ce6d634e5729d73dfc34de55055ba0234dd7fc63d16634dc6e4e9dcb234d7150a3647a34d6c56d4cc5c34d45be32ccfe34d3f1055e5cc34d29f713028634ccf11f218da34cc45ce088fa34c91481dc88034c510fc53782))))))) else (if n < 224 then (if n < 208 then (if n < 200 then (if n < 196 then (if n < 194 then (if n < 193 then (0x3572ca43a5dd6356f38d858860356e08433b802356bd95c3fe5635676f7af4f1e3562f7ef823443562e124a430e3562764804d2c356243fbcdde23561971b3a60a355ee5cf81ace355bca7afa9fa355b2a070832c354cbb8fba2dc354bb3e81222c3549236730dd435481bbf88d24354240c0c96e63540770df9e463539ad483acd4353261073e2d43531df5fc0cbc35259e76ea7a0351f4aaa66c92351f091aeade2351c6d94873ca351c35ce95c6a351a4014db3203519f9add48ac3519cc3a15d4035195c1450e68350b43d5263a2) else (0x35aa23e691faa35a99f8f0a9dc35a7da8f99ecc35a5ec19cfa6635a3741b0340c35a2c5210f3d2359f33be8a9da359ec56ca5818359a65de7741435999242bc2e63597848995b3635974e4b834a0359615e449f583596158cbe61635939b0cab4be35928d457e23c358fd2c78ef3c358ca13c28662358bd8d5123b4358b0917b80aa3587fb24ab98e3585f3b434c32357f7c0a142ce357e6fe26569a357e4fe5e8f8a357c66fc9eb02357b7b3af2198357b34c0b995e357b0b152d2c0357adda16e754357a973a67ce03574f4f915536)) else (if n < 195 then (0x35e2b9f2b148835e1d2277b30e35e1c052f51fe35e04fd40176635ddf3a15bc9c35dacdadf8a2e35d9b63b2de4835d8a80f8b78235d52a13f494835d41b2c16e6a35d31633f985435d18f37a22d635d0cac26d24635d0a66a7076a35cbc2cd6678035c87af3073fa35c1dc686c73a35c0e649e4a3435bf020b42cb635be11e1f63a435b82cf39603a35b7456f0f5b635b47100070ea35b388876ba8a35b35a9d41d8235b18b9b9686a35b00a4f5184235af64b1cf20435ad98a8386aa35ac1df07f4da35abc7b02093e35ab52634ea5e) else (0x3627ab3a3e5b236271027a40743625d2ce82894362451b609f1e36215ef55e1c4362101e6f3e7036203fcb8d2f2361ea33551cd6361a22bc1c7a6361194ba3a7fc3611120887ae2360b3254259bc360ae7fe9975e360ac4e5f6bfc3608b30426d2036063f3b53d4a36036870bf2063602e78a1365c35fb7d25b1f6e35fadf9a02e4835f9f475af69e35f98fae4aa3635f971805666635f722b8d4d1e35f64bcee29fc35f5c73ca4d2c35ec470f009e035eb9bf3de81635e79e9ebb85c35e60e97444de35e5e68a61cc235e39dd56e2f0))) else (if n < 198 then (if n < 197 then (0x3660b707a35b8365e39632d3d2365d94c128edc365b572b332ae365ae204d32823658f305748b83656fbe9f3600365695486a83e36549adf2138e36546c874b3c63648e7cfda15036481c3e8514e36453a402e42636430ddb21b823642096ba41ba364144f66f12a364132c5d22d636403d14e95ec363eb14503f6c363e68a4f53be363e11509fe0c363dbe042bbd6363dba44d587a363a9643964903637e96ff244e363603cd93dc036351b6228c443633989d7bf923633152c2695a363126a47aac4362f039d48ad2362d43e40e2da) else (0x36a4d72d7bf0c36a4384d9c88436a1c8b1e654236a0661f98fbc369c772097330369a12b2fda46369742a8ab3403694492fad930368f57acc39e8368f1a0c48d44368d3be78aeb4368c823c95522368b95845ecc6368b000a303863689a2a2fcf1a36888fa7663123687c845278983687bc3e5fa1236866c8db1ab83684eaf88d5e43682723c56a22367a62d8bfa203678ddac80cdc3678dcaef4f7836764a8c4bb00366ce8144199a366ab09d8d1023668624e26794366676cece9d0366536aa6ba7036635f1038aee366267ee882f6)) else (if n < 199 then (0x36eae0b2b59f836ea9542b308236ea50697c0ec36e9b797552a436e4a4bcbbcaa36dd1e5b273ea36dce2ae4fece36dbd62bb96a636dada4a85fec36d9bfa06c39036d9be178849036d9b3ff2608636d5d1e1bdcba36d3c86dbcf9c36cff1d42786036ce0a67e478c36c924757e77436c458983944236c3b2613e1e636c27b13b1eb636c26260e235c36bfd719b569236beaf6244c3c36bcd13500be836b61112ea7aa36b5f9ded614236b4b33ec43ae36ae9792e945a36ae1e1044c0e36ac61a9dfcb036abc67d0fb6236a763800b3d8) else (0x3735a6a1af97237326cae405d4372fa91da5372372f5bae701583725772625c4a37226deba93fc371deb71a7504371c357a75322371be7a69d3a8371b780d7033a371a84b72248637189db0468b6371476a1a31a43714494efeb1637142b13faafa3713c0bb8225c371238051e602370e67a525608370a15be2269c37082c3df8fac37046007419703702ff83c3194370183a8d898036ff6d423416436faf9b1df97436fa63db6cf0236f9ec8412e1836f8b61f02eac36f60e7afdcb036f60e1fc62b636f0e44a6c4c836f091cf404a4)))) else (if n < 204 then (if n < 202 then (if n < 201 then (0x377ddd0a5cfc8377aa8d4fb7b637797a048036e3772fc0554048377138330927e37708d8c9613a376dd545e8c8e376bcdd571f323769f2518f42a3768a79d8118c37681fef9f80237672333cb5f6375e6ab2eb514375cf7311acc4375cd536ad358375b587569b103757b030ed4783756d6c5709fa3755ce8b93d52375423f75ae3437540bd61924237530d255a26637523b6111e40374b8b06b5bb03749558a9ee683745ad1cb5f4237423a8d555983741a1a8c0560373f8a899bab8373f74631890c373ba07d6d230373b79baef962) else (0x37e17788ae4e637e15bef06eee37e13a3a2f16c37dfd0895938437debe6e0aaaa37d297bdef78e37cf6d7a5d28c37cc883c5f9bc37ca8787f727437c90de4ce4a637c413f47aca037c0b5578d29637bd3f066c39e37b8b68c10fe237b5bdd77912e37b37a3c293c037b13f5107bbc37af17c07c55e37ae2145b072637a739fb50b6a37a5a8190c9b237a2c973959ac37a1eb42fe40237a18b9614f7637a1551240a0437a0758d91248379e8ddf45fa2379b6065161083798180a1060a379065b1e2a54378f92bf2e57a3789b6ddef8dc)) else (if n < 203 then (0x38334fa429c863832b01d927ae38327d8ceef7238302fa1b526c382f1a9fce9823829c35bddf6238299620e672438285ac9033b4382675e39d63e382590d11bb3638255e2d44c32381fb257d7cb8381da4708b1b0381cb3ec06ea4381b80b81e85a38187a14f4592380a7f1b639223806398e48518380431f4628803802a65b8d31c38021d83fbf4e38016b00af0a437fc7480fd30637fa6a04a42ba37fa06d20874c37f6ac6ae735e37f61addd597a37f16b0cb0f1037ede19ca2e3a37ec1586d420c37e9d7a2f699437e313cc6b862) else (0x387122627496a386fd53dfdf9a386f43e45a114386eb4a19d284386e72f48fec0386e22d26e7d8386ca72a3a5ec386a0aaff9c8c3866b1522b304385902f3980be3857ce1460dd2385616ff26de838558709d39343853194bf71563852092315262385060315371a384e87978ac98384a0d8e6df0438498684a75f03849745d8dacc3843f61d5edc638425577078423840a94a315d8383ecafe5c35e383be086177f0383afca7866323838b78364ebc38384a15360fc383832e3383fe38364c14378f43835c3c9139a03834d49d0093e))) else (if n < 206 then (if n < 205 then (0x38ca12ffc9c2638c487dae073e38c0abd67621838bfed08ae7a438bc36cb399dc38b97699bdd6238b7a39ccf8c838b629217d43e38b52d70c35a838b4cd5a33b9a38b1a00518df838b026a319fae38aed07f1345038aeb9b347c0038a8610efd3f238a76a55e7ec638a72839e1dfe389f0f89c33e4389a32594372238980b3d3258a3896db1accd0e3896a3680ec763890946986e10388f6b10ef700388b52c47b7e03889eeb1963ba38865b1e9d4f63884267cdbbf83882ee6af70103880f8a7ff4fa387cbf6ff2a9a387bff3e47d4e) else (0x3904bcb87559e3900d72fcef6238fe13c34f7bc38fde5638189a38fda655209fc38fd5156df04e38fd0299144e038fceeb842e0c38fab0d46559438fa1661e748a38f67cd8db65a38f61b00d355838f46b84356d238f4066bdd1f238f24c066022838e9b99cf6b1e38e8a190cd99238e2a6f9007a838e29b54c506838e201100780e38dd616dce5bc38dd5f1f4d01238dca3673a01638db09e2ed6f038d526f788a0838d4ac017372c38d2e5502258638d208b4e764238cfefba8a7e638cfe75670e6a38cfb1cfa744038cb20e288c70)) else (if n < 207 then (0x3946961c2c13039449c5cc03c8394048cb51456393ec56be9312393e682b42730393d67e8d36d43939f2cfd4a803939bb57b7448393946ed64bc8393933fa71fb43938daf9540d63933bab64752e392facd15b358392ec87853d1c392d8d1d75aa43929f145cd0fe3928cfb05a7ba3925aa843d9383920d902636823920bf121feae391e6f8350878391a1049088cc39196e8e3a82039137f8cfbf1c391095ca637d0391014dd02268390d2087657a8390bcd20688d2390ae0037734c39087b58ac57839082729847f8390649dbfeeb8) else (0x399ad6be63c8439967cc4e29a03994d16ff050c39946ff65539e399231b41e1863990d472313d0398ec68982568398cd5ed2abde398bd281abf7e398b1e62d3520398aaa880df40398a84c5be25c39853f00a22923983dd131d2903980e9e8e8a50397f8dd30be84397bc6a717456397b97b7fc926397612f0971ca39751c5d2245a3971c450311a6396e6751b7d60396d8afd05b4a39621fb779508395f870448af4395680a574ab0394df78e52f12394d899d00a72394d6edcdb39c394ad770065cc394a8152608d839472545a64f4))))) else (if n < 216 then (if n < 212 then (if n < 210 then (if n < 209 then (0x39eb75885fee039e99f6cf4e7639e8fb49d1d6639e858e8003dc39e5bf790203039e3c07c416fc39e3bac23ae2a39e145e13146c39e0172650a6039df07fd53bf439dc99067f0a439da360a8c61239d116b21f6b439cdff1d5c03639cdaf7c9227639cd0ffca85dc39ccf8e0ab91839cb31a689de439c4211cdb41439c349593b6e439ba6c4875f3e39b8b2e116dc239b543d00c15c39b4d519fd40639b2d17bced3e39b1f300b5fcc39acfd8e595ae39a6a7566fe9239a645485e55439a64235a2f3a39a537fa3c9f239a2c2bb24a4c) else (0x3a38411a9ad8c3a382bbff0cd03a36d75d998f63a36a019f5e7e3a333d2cd588e3a2ffdcf072d03a2ee27e957fa3a2c5647c9be23a2c111e86bee3a23aea4cd8263a20d6c8c39323a201345be9503a1a106ed3e1c3a196d919aea83a189102051a23a0f547a68afa3a0cd7b91d6523a08990e04c9e3a082c997b6a03a07689c949d839fec28ddb2a639fe99109592839fac319c4b7c39fa2439e54f439fa182b9dd8a39f7fba92c2ac39f5aa024a9b039f5006f891a239f2b6d81617039f03f0d1287639ec9d79d37da39ebe963254c0)) else (if n < 211 then (0x3a739fe47ce7c3a733d3acb0e83a72034aab5f23a6da4a7fba363a6d2f6b4e3743a6cb2d13c8ec3a681fe0962da3a65fe20cfc303a65e805541063a63f5c632ba23a610f2ed680e3a60ea16c15f43a5f7141b566e3a5ebe5277e143a5d255cf8be03a5a58e36023e3a59499ab9c523a56ce5c95fd83a528d2964fce3a5187e60049a3a50d25bf62963a4f71f6784f83a4ae5cf3eff83a446a1cd91ea3a433eaca03323a4284b9aeb3e3a424f4a964ba3a41cbf13880c3a3fa1a9c291c3a3ca11b5e9803a3bf9db90a583a3ba3f9e48de) else (0x3ab726774d94e3ab387d418c763ab367d79c5663ab1182f512543aad042db381e3aac2aab0ac3e3aabafefd28843aab7308aa7903aa95aa7284683aa91cbc2bffc3aa87bb3584623aa8443fe4fa23aa6e21b8bfc03aa4a267aefd43aa1c122d27783a9b8a0845d103a9b1393b7c683a99dfbda344e3a98b0d5e782c3a9845774591a3a9436816a8043a8c3b0e455ac3a82b9974399e3a81082870f6e3a7d9c720323c3a7becc3269a83a7b9510b09163a7a924af264a3a7991521ef203a7990f9a1d9c3a796eb95c8b23a7754dfd4a56))) else (if n < 214 then (if n < 213 then (0x3afd9aca24ffe3afc9247929463afb874c5dff43af932196efdc3af68dfd96f5a3af66c23be7583af3a5803c3f03aec69d6a0d383aebcd5921d863aeb4126b7c203aea0c214003e3ae728da43d003ae5ff81ac5f03ae58816f33523ade94eb1e9ec3ad8079ef6e223ad3dfd9c8ba83ad28cb78adc83ad023d24848c3acf3aab0f9783acee67be7bf83ace6ef57d3f63acb5ff534da63ac7da37eb8003ac7c36c1ffb03ac3c243f4a643ac2cc3224bcc3abf0d765be2a3abc0985a99e23ab9142bcd2aa3ab90b58c36283ab84f9ac02ee) else (0x3b53477f4f1d43b505b08009823b4f18440cdb63b4842390488e3b4557946a5543b432f03b130c3b42e0d4adce83b40d0221fa603b3ab3651bc103b38bf67a2eda3b378d0f1f8363b31d9589f5aa3b2d0d668be103b2a82e0ae6263b221ccb15eae3b1d35fb4d9d23b17d5007c9e63b13d04221d963b13c7de0841a3b12c3d2ec8a23b126cd52379e3b11dba4ddb2e3b1140a4c3cd83b0eb1c81241a3b08d757c6d763b08d4da9aeac3b0820f6a35403b0752b9d7cb23b051222fba743b050b31df6363b00063fc7fc83affe18f62f0e)) else (if n < 215 then (0x3ba98a075642c3ba97477870d23ba63980d017c3ba27c7f32b7c3b9fc2014387c3b9da26861cce3b98991882bea3b95fced307b43b952456dc4ea3b8cdc92cd9363b8b603ce08343b880f6d8a6a43b8528de824f03b816c9cc36723b7df7a20523a3b7c971969c483b7b261dd57763b77ce18b762e3b7261f6d0b803b7221970ca1c3b6fac99fe54a3b6de3721cef63b6c877921c0a3b654e1f2672c3b64e69ae03263b647172182883b60ba371775c3b5fe80adffc63b5c4301b990e3b58ef7aa82503b5585dbe59683b54fa5596424) else (0x3befe460bb4643bef592cb9cfe3bed9cbabd2863be94d93ee9463be8b7c09e6f83be751af4e2a63be74317958fa3be3487d6ddde3be14d65528ba3be0fd03b708c3be02ce3fe2a83be00e45e07823bdc1816c78e63bdb764369ef63bda8a5632a923bd5c805718ae3bd49b75636643bd3c99c2428e3bcf2de4d2de63bcb3d58992383bc586d5df41c3bc55862f8d283bc319af0a0403bc1f160bfe543bbe26c7770ca3bbd40364bef23bb7b3e75caea3bb3c3a728ddc3bb2ce77d85a43bb27ff6b87603bae0977ba5923badb9fde00f8)))) else (if n < 220 then (if n < 218 then (if n < 217 then (0x3c31ca87cda983c2b08e47d8503c2912d90e83c3c2744e11950a3c24bca91e6123c248ed838cd83c24588a215c03c2342f48df343c1d8daef93d83c1b3b75c98f03c1a36afaab843c18fb70b77563c163148db8f83c15eb546a6743c15566c43dbc3c0f257159fc23c0e8ac542ae43c0e4beeb13e23c0c8304f12e83c098fd95a7483c07b1084bd023c0429a5172b23c030081a49123c02b92df3e583bffeb54c312c3bfb39cdebfd23bf7e26f91e823bf76b982acb23bf21253c347a3bf16a3208d883bf045e02d31c3bf02f184a1ee) else (0x3c7fd42f62b3e3c7fac22803223c7c9464c760a3c79e3190eace3c7721ac62f323c76c7c4879fa3c7510425aa803c72866644b943c7233e3f1a903c70fa965f5143c6d0c9c6f0783c68a73c230d43c68807535b783c67a78bed6be3c625249055fa3c61d2e61b0683c6039478c7e23c5d3e0a566e63c5a733972b383c4f2ddee33e83c4d2efe264cc3c48d55d2236c3c47178472b2a3c422c027dc8a3c3face875e043c3f3f7a470443c3c7d9d420963c3af36dc61d03c3a47f3f3c923c39fc8d2e4e83c37331822c6a3c34f24272ea0)) else (if n < 219 then (0x3cc71b3a0c4da3cc680e2cc7683cc64facdba5e3cba685675da23cba3108179da3cb99cc9453263cb48f8c492e63cb42f1e2df963cb281d322b363cb2323258d763cb112d64b6163cb00526884da3caf386fdd2023ca6a2170bba03ca3938da520a3c9e43b3d341c3c9dd831276c83c9cd5d3aaf703c9cd44ac70703c9a7953a12ce3c996d2bf269a3c994c09ee1c83c9764462bb023c975fffa92b43c8ff242a25363c8dc78d32dd63c8b3ece2b1883c8795ad71c823c862458903b63c82fac87b61c3c811c725ce243c80857035750) else (0x3cf2cef6529523cf0c5c0af2ca3cefec856c5e23cef1875a3e6a3ceebffbe00ea3ceba3b3fd76a3ce7cc33c2ecc3ce63eafb05323ce3783c943fa3ce31268c92563ce24abb85ad03ce11a11d85ee3cdf5142880c03cddec85db39c3cdd5eb248fca3cda1cca9c0d03cd82e8002b8c3cd6a1eb6b4fc3cd5d7a057c6e3cd3bc92615283cd3488d9cb743cd32a3d2303a3cd0ac135c2143ccfa52d061ea3ccf6e49940ea3cce9e9bf957c3cce85d0f8a8a3cce0f185074c3ccca98863f723ccc88e52386a3ccb0798de8423cca324153750))) else (if n < 222 then (if n < 221 then (0x3d2f7d9ab8c823d2e7a2f3a0223d2dac1b592b03d2b30c47b6883d279e16588f23d213c84e0d4a3d209f518f95c3d1f98013fe003d1e65ba4c2063d1c99bad76943d167a6f3ef6e3d1618222820e3d14f8749344c3d125056173ac3d115d40c79903d101d1c64a303d0e528e0b6523d0d239be15943d09a027110e83d09915a525643d0707295ef0c3d06993d6b8163d029d3b4de3e3d010be0d14de3d00e3d3eecc23d00bd922a0643d00495ee79003cfc3112739e03cfb4d1d8e7663cf85e354c11e3cf5caf785a2e3cf474819a4ec) else (0x3d70cb0136e443d6f9828ae38e3d6de0e70c6e03d671b49390c43d66ab1cc482e3d6163ed4fb8a3d603789bb4263d5f3a0e343dc3d5c300f5f2d63d5c1903676943d5965ee823be3d58bb4db8bd63d58b78e6287a3d5592043f5903d537b9a9fe6c3d513db6c25f43d4e92109efcc3d4d45dfb1b143d4c182b3b15e3d467ccbeb40a3d46700f5db6e3d4658cc715843d43566bcd0483d434c6b8e0b43d42a883cb5b23d40901d9f6403d3eebadbd0023d3bfda79cf703d3aace2094e43d39a07edecd63d352005a97a63d341c25fcb34)) else (if n < 223 then (0x3daf1ce54201c3daced8bb3dac3daaeffddff523daad11dccc803da9ffe8f6f543da77f86225223da5fd53bd3863da49fec89f1a3da2b987eca123da1ae2ceea463d9d6f85e3a223d9a89ca00e543d9a771a0157e3d9956b0b7eea3d92f615c51103d91fcaafc6383d915ed697b023d8a4cdc32a203d89f918822dc3d8828d990db63d843e07c35823d7e5c59c5aee3d7db781aceee3d7c8e5e3a54e3d7ad7b603b443d79806d91cd43d7936acba3d23d76cf84512663d75df4e602823d747950434f83d72cbb59f58c3d719291f783e) else (0x3de9f4a1777843de98de7a61363de92f463b9cc3de8e1feced4c3de81eeacec163de18544cae143ddf55e1c64423ddf459faff603ddee88aab2ec3ddd785d3eeb63ddbcb691af5e3ddaf0b39a80c3dd991927b68c3dd8b2cfbcf943dd7438bca72e3dd4aba0156743dd3beb00f67c3dd34257546e83dd2ae8b9726e3dd081a48f6163dd04f2bbdb483dcfb088513ae3dcf722ac924c3dcb1051f3c983dc994dc7645a3dc6c3c69cb623dc25e98038323dbdd4a25eed83db829846c1883db57a7fb31923db50ffc8aa463daf771301af8)))))) else (if n < 240 then (if n < 232 then (if n < 228 then (if n < 226 then (if n < 225 then (0x3e2f285d87afa3e2d354eab6023e282175fc68a3e26248a2746a3e252740fdef43e248498513883e24750197ef23e21328bd5f383e18ffa90694e3e1735f5c99b43e15ed31467e83e13f145a33823e122860f092a3e122798aa82c3e110b69532b63e0aae7b4f2163e0960e71649a3e075b12daba03e065266952783e05928c400823e0591e57c08a3e03f896a815a3dffa20648caa3dfddeda7def43dfbfcb0cb7203dfb88d6061403df889da30e983df81ba4b43ea3df3b90398d383df123360eaf23deb93ac753163deb4e2a9c0d8) else (0x3e6e0a6ee72663e6d025c877283e6cf234d62943e6497838aac83e63820803e2e3e6278f3108143e5fc6acf29683e5cc7b11d6c03e5c78eee04c63e5c53d6580e03e5698084dd3c3e5677047c9623e51fe208e5883e50f57448c603e50a3eb3c9723e4cc16e5635c3e4aa667323723e449d1e939543e42db9b832bc3e426355dd0183e40746fb2c4a3e3b94080e9023e3a53b9d366c3e3732c4023223e371dfb4d8c83e367556fd33a3e358200af4863e33cbeed24783e33ba3904b243e339af9d38b63e333d7f741643e2f46988bb16)) else (if n < 227 then (0x3ebce88c8b4023eb868450921c3eb507c15db643eb421f73489c3ead7f6956b803eaa9008bb57a3ea8d97421d083ea760c462cb63ea02702b76783e9ced1dfd8443e9a7be4c49283e991aeff9f7c3e933c23e28d63e8d40352fb683e8c357c9627e3e8b8ad62313a3e8962ece699c3e88d28f75c8e3e88015b65cb83e86f47d6bfaa3e86cb1efef323e850e2fcf1183e831d392c8023e82207d585f63e807bcb134623e805374de5ce3e7f017ac640e3e7ea3db51bc43e790ae7738a03e742ec81808c3e70cbd520d523e6f091fa6242) else (0x3f1acffdfd6fa3f17c069841c03f17806f13f6c3f1771ca8a3063f164315f278c3f14fa1b567b83f1291b0446c43f11a9b47435e3f1118276297a3f102f08f32623f0c2c991bd3c3f08dee62fe3a3f0837db6dbbc3f02be82e42703eff41ecf69f43efe3b918db1a3efe1115f88623efc74d23b4e63eea6fa0171203ee40b2e5b4a63ee3d736e03083edfc6cbaba643ed83c4ff939e3ed3b3d59dfe23ed0bb210612e3ece03aaf0de03ecb4745ee7023eca150a0955e3eca1120ccba43ec653dc271c83ec55a715e6f03ec4759115b24))) else (if n < 230 then (if n < 229 then (0x3f6aa70e56eb63f6a3d099cfac3f5f5f9c3ab643f5c1f74afe203f59c847e935e3f5807283bf003f57021fe7bd43f53302cc53fe3f5063e6880c23f4fd1e68d93e3f4eb060127183f4e4cedb6c863f4d7ad67bf723f4a17e95b9823f48336abedd03f478c00f1ad43f46f3465be703f4416b0e2d643f4206714627a3f405b76d1c323f3ad5bc10c2a3f3a6bb3831a43f38b885e3a003f33775e815923f2d1fc2a81783f2bbe835c0043f2aa46bca5503f1e6ee88d1a63f1d1acd88f4e3f1cc23d1ec5e3f1c52df868903f1bf4483863c) else (0x3fbb7ab3788903fba7855fc1383fb30886bf58a3fb23f59886ee3fb1ae7017c603fafd87ec55be3fafa1d88c2aa3faac5f8185c43fa681f8c51ee3fa3c95ef3e963fa2ed5f1f3ec3fa158682a4f63f9bf5f18c4fa3f99b78dc91b43f97bcb97fa9a3f96fc87d4d4e3f956b0882d843f91cfa4570983f8f7d0cc07c43f8e90a2cb30a3f8e1e45d00b03f8c1fac0196a3f8ad2878af9a3f868fc1331b23f8493f4c22d83f7e33bc877303f78ff449b7403f768b838e1b23f7605cb9dd303f716388e8d063f6feb22804fc3f6e169584156)) else (if n < 231 then (0x3ffcfe599480e3ffc71ac7426e3ffb7902af56e3ff7594e1ee3e3ff67da1087983ff4e581a58823ff3e21626c223ff19f55845d43ff097addc5243fefd011edc883fef8d9423bce3fee864f3367a3fee52028e8bc3fede4945fafc3fede299af5863feb43eab47883fe61ca331d703fe34044c8d803fe0172467ec23fdf85246d73e3fdf30a0101243fdb800914e0e3fdb6285e51223fd7cb16ee0b03fd3ba74f82523fcd6d7159ae43fcd11b8f86783fc805223aa3e3fc2679f74ec63fbf29cf9b4ac3fbf047d356383fbb7c3c5c790) else (0x40384eb5e273c403454c365bb44033f7fd022404033c1aeeab2840337438ba31a4032c074fe8ee402d47a2a5fb0402859a082b6c40271c476138c402685ff55d6840235e44b09604023598fc1f54401fba020259e401e53f9f5318401d5d195d630401d05ca8a93c401a97a7f3434401a2d4ba701a4014d987e05c640117a226865a400f03b56a1f2400ef3b32065a400b73ddd5b44400af2365852c4009efaa5e024400922a84041840080dcb275464003a5f55bb2c4003938813fae400209812bb5a3ffdfdc50f2fe3ffddd4db0cc8)))) else (if n < 236 then (if n < 234 then (if n < 233 then (0x4088884692b4a40878c02ade2c40870c8bfec3e4086a1a16a3764085b0c4b539a408366ac727b2407b163b0bbac407823a325558407038cda9764406f98c685108406b15c3c4f2240696238382344066e6551aa7840668dd049ba4405ff8f131952405fdf00ee17e405f2de9ef6d2405ad21c17bba4057e0a022a04405597592f9a8405306a37f78e40521b7d5e1dc4050567ded6cc404ec0adc90b8404c8ffdbad6c404bf00956c0c404bdddc9a35a404bcd82325184043ccf9e77ba40421f3e47f08403d151159f10403ac2d82a428) else (0x40dbb96db9bb840d98fc96fa0240d5699202f3e40d327a8a131040cfd2638a40640c32f6af16ea40c13f7f2ff3a40bf1d35d4aae40befeff0ea8c40bb9f29871c440b6a50387bda40b3c6908dfec40b3ae42791bc40b340d44a3fc40af6d3fe239e40aa96894370840a5d0906b0a040a45e34d26c640a4149c177ea409ec7bd361fc409c0d3f46efc409b1aa041cb44096fe665ace24096c3f0a4456409536d8197c04092f8242aad84091103a241ca40901a8d0f05c409019a6af45a408d132e8a5c8408c4c7f1c12e4089732599e3a)) else (if n < 235 then (0x411d9d2207bf0411c4d0f44744411bfaba6bf34411bcb67c712c4119bfd7682a64117806503da041156fb275b18411515752ad8a4110de3c79f94410ffdb9161a2410fb07926ade410f886c442c2410b3c569f8764109be63d58d6410610af7c6dc41049e20c8d2e4103f8935ed664102caab3de984100c0ad6dd0640ff610c7b5b040fa670a4637a40f8b646f34de40f82f2232eec40f3df150b57840ef749b42bb640ea149b42b8a40e8b9033cdec40e8acc61f27640e72d335776c40e5ee9052c8040e542a3c348e40e2a80cd947e) else (0x416be6b082ac8416ade4f35b5c4168b98deb2e641681c44b755e4165374b32fa64164ab06e74104161e463650a841612faf5c2cc41603882a4452415f6766661ea41584a475b83841519d6382e7e41502f90802c0414e3a766288e414d531bcf70c414927e75133c41470fe25fb2841470e6813bee4145bb5bcb1ce414016df83bc4413eabee5a826413bd41250932413795fa9c5444135b7d5de6b4413432c130b54413354f7b9272412eaee03c59e412b4320979f0412adea4a56bc4127b50fb97424123965791c9e411e6d0782272))) else (if n < 238 then (if n < 237 then (0x41a375a033174419f452e601d8419c0571fdf6e4196925a3d91641958f947f64a41946c02e98b24192cc57cf8ec4192522961a5641923385a8aa441908d1b038504190764f38000418d2f8308dee41896a0b3bc08418915dc13e8841886984d32de4185c3cf98a38418470ad5ac584183b4e65053e41831d2a232da417c445c1079c417c0c786380e417a6e8b4266e417a3b69a6e344178e3d8650e441778ac0f16924176865637f8c4175562ced23e417446e446c524172510577210417127acdfb00416d8a72f1fce416d0f606bbe0) else (0x41e96c3f0a3f641e65d3ec1da641e5134c5871841debf35048e041dc63c3fce5841dae89c93dd441d411755a2aa41d34ce44d2ee41d296bda10da41d223c0da94e41cfaaedfd81c41ce851da5c7641cae9d9fcbfc41c801774081e41c6675ffad0441c378fce546241c2f037c228441bdfd56b773641bd80e454fda41bd3cf36bb9841bcf28ff69a441bcc67eddaf041bc3ca9d5a5c41b68f645108841b18cb12fd1241b16e6b9784041b0a82c4c7ac41b05d98ee57c41aef5dffb39841acdd7e7907041a7e9308796441a3a2e2b2fe4)) else (if n < 239 then (0x42349bed6709a423336f12cc3c423232cc430dc422ecd8baed96422ec5279541a422cd8ee6ab2e422a25e95f4c44229e13de0e06422852b81c530422024c732b304220087b6c636421c56ab92da8421baf6bc4e8042189813b1ffe4214221721b32421368243033e421332b517cba42121e2154534420d6ab7e48084208de90ab3084206caa2aed864205731f6e4c44205096acd03e4201822a8d828420085608035241fd39b24b3e241fb2b2a2ac2041fa93f938a6a41fa69f84b71c41f91267099cc41f2526653bd041ed40872a24e) else (0x427b1eae7d914427ae5546cfc642783960d2da04277e968b0a8c4272910e217d0426cdafec3920426c6723fe340426928e1c711a4267ab92f3ed6426599af0d69042633f829188e4262a684d8e50425d943862966425cbecdd27c64259bb3f5b3bc4259b7768ded842578268e96d442575316448cc425700c16c0bc4253bcb12feda42539d01c519e42528a58ac8364250e7ea8ee28425023eda8160424cd6a22c5aa4249d1009420442486f2c0b1444242486b22e76423f1b0f7fcac423ee2f588958423d1a14a2eae42383d4164eb0))))) else (if n < 248 then (if n < 244 then (if n < 242 then (if n < 241 then (0x42e13371b86bc42e0c603898fc42d9bac24857642d92411040ca42d833306eb4c42d7669e3adb042d740916990442d473740657042d2120f39f2442cda5ff158c042cd3224502e042c989fda129842c77c14f243042c1d3c240e6042c08b801f64642bf87402281442b921466de0642b7aea72963c42b44ed1a1d7442a9e6ef028a442a704042b77a42a2217dc2a2a429c69e650672429884c4c9cfe42967bdf031664292cb624462e428cecf02b1e2428b57a677ee8428aa9e38b54a4288e0bba9ef642884c77acb84427fe3e46d326) else (0x4317bfd2ad9144316ed9a3e0aa4316371778fd24313b42a634384312dfb91ee824311ba6af76d0430dcf34c2f28430b2c61d71ee430b1d89dd8aa43080f96d118e430608265a43243044add7b946430315030709c43024ef8db2a64301cfe1aed5042fe45c6fadde42fc4aaedf8ba42fb664b2fe2642f8b5f2d2b9642f83795a4c5442f71560548e642f6738cf6ef642f630cfaa2f842f5879fbfa9242f2897cc170442f1f04be12cc42ebc1ce029d442ea2b2e5fde642e9e9356baa042e8b86afe1e642e3503fa4f9e42e2586df35e2)) else (if n < 243 then (0x435d294c0ac8a435b4dee0f3204358bc81b0f824358b628bd3cc43577ae6cf0964356480625ec4435206ab249484350295d9f008434fdac51507e434fd52e77288434c31894f474434b2fffbe058434af4302dc9443483baa215984347babcc00304342422aa650a4341f0da91f3a433fb9f2ab612433f167d684b6433ee1f8e8fe04339e103d2f884332a602e5ec8432bdc224613e432a22bae6fc24328a3b5c84a843283802a9afe4326bdd2f5a9443213e7282182431f0999bec38431e952f6c3b8431e5db74ed804319e85be10d0) else (0x43a292f6fec8243a121a21d3b643a0acea53f38439ad178efb3e439aa96c0d3224397a4b0ad5e843941d30a06dc43921ef5eff32438e23a0cd6f2438d2fa49ab9043889eb77c3c043874682fb19a4386c38da21624385dd5c21dbc4385693c50d044384fbce21f444383298f9adf84382a4d57a6be437d4f92925fa437d46a436110437b3691197e2437a08e7d4e9e437985f27be664375b5325e7984375a98e230584372a8d4a990e43695e26527dc436868f701fa443660480c35d843623586502a8436214cdffb2a435dbffd4f136))) else (if n < 246 then (if n < 245 then (0x43dde2c82da7c43d99642e764c43d89472cd50243d6090bc92a443d565a002da243d5621c2c7f043d4f05330ec243d49a12d232643d42a0a47c0843cf2c67baf9643cd2f7be5d7643ccfdc2a802043cb0270154da43ca35b96a20243c8e5763410043c7bc1d9c9f043c1b5f80eb4a43bedb9ae50c643be90d73220a43bbfb7b4f71c43b424011535443b35bf1cab4c43b0f1b061f8243a996d3dbc0043a98008103b043a80ff3c607e43a6b0820aa0843a5e05f56d1c43a56aa69660c43a32cc2b8d9443a323166025843a30c7827eca) else (0x4418140a78e1a4417a73cf222844135b7ed911e440eca027c210440dcc3fdf952440bc30a3c2ca440ae9cef95e24409c8ef98b684409bd456d0ea44081682a446a440802f29c2f44405662a471da440362ae3030444023987fca1844013bf93d53243fe0fb25625643fc175b655ee43fac44f1cbce43f8bcdea5e7243f85bfbd5fca43f5aeeb9975643f3535e59dcc43f0d4e9e4c6e43efa133f9cf443eaa276931ea43ea2db4b502843e9dedb38f5643e9dd929394043e7a6d1f0f7243e3d0c3f003c43e1afe8c57b443df8e02f4e7e)) else (if n < 247 then (0x446847b0ad30244671574c815e4466e57a728f044617a157840a44616d58eab6e4460bc206c13c445eaaf7b45d64459e8f74a0024459c8714b88644541e92c0f80445216f8db2e8444ec136b1d54444b3ea97824c444a7ae445c8244497778c70224447ab2f091fa44429b5fe58f2444040f5579ba443d4d5e43d0c443aac169865044389e2f4bb484431156bb520e442f371fcda9c44294fd798652442809c15f684442711b32ea8a44228cbe0fe60441e740783a1e441d9a84dae3e441d7c35d2062441c70010c010441c4bb0c8c2c) else (0x44bcf0220d6f844bcab767ba4644b7daf9925b844b574638e57e44b453fa44eea44ad2f73b1e6244ac5c2024b0244a93cafe3c5c44a4d64afa44044a40da7a483a44a33f081837c44a3383d1469a44a326231ddb6449f3b5150582449920e28312a4498b4cb39eee4497a393afee644978ba7c754e44943c92a8b604493870504d9c4491cccdde266448c3c6a94efc4489c1cf84c6c448783eba73f44481a8665182e447c6136dcb8a447992a072eb444758beafbddc4473df854be1e446c9d0b2ec14446bc5478eee4446a509673e9a)))) else (if n < 252 then (if n < 250 then (if n < 249 then (0x450c207f9baf24509660514df4450690f60231645065b9bda56c4506387c3e59645061526119c045048b3133136450392c32bc1e45031c345bc164500a0563638844fcf811b9cf044fb7b50764a844f6c8b2a7f5e44f240d55772e44edabd52426e44ed99c05f34644ed645146cc244ecaa5e554ce44eb7eee1c61644e9eae3c9e6444e81d981611c44e55481cf7b844dd5be19083244da737cc683844d6eb37961fa44d077c94019244cc30880ff6644c5ed476cf5244c28c5d2761c44bf2bd97bf6444be840a5418a44be460f52c9c) else (0x4553f07fe1e90454f3fc4472ee454e268fb290c4549e8e1fe1f845434b912202645431ebf8968a4542cf1ebf8ca454121d3b446a453f9397abcdc453f724b24ef2453c68e0864584533fcf29394e453072352d544452eee8f30382452e35b7d5f26452d25aa7d92a4528f4d8b36a84526186056a3c4525abc4dc21645245e30a349a45208f2f0908a451ef5e03515a451cb5c862ac4451cb009b65d0451c1bd2d067c4518c5fd87d484516aede632a0451615f9ce26845152ebf900ec45138bee4cdb2450efafc84998450cc5806dc50)) else (if n < 251 then (0x459b952a4405a459b7f5222c18459b7914a0462459b50be6b5ce459a9b00f386c4599fec45340e4599bc3e351744598b030bfaa245985d1d15ff4459812e78bd1a4591c88be59ec458a6bd1e1ab44589592f3907c458941b48596e45885eb2fbfa0457e926f9b370457e90e6b7470457e7f5190e2e457d178f26ac2457862f0a3d22457776386d4c645739cf26e212456d6fd46de08456b4820783cc45676c3cb73384562420c25b504561263805fd4455e6403109e8455c17dae6e4c4556ccde4ae80455691519b90245542bde26084) else (0x45f319dcb7d9045f1d9b854e3045f1440932d3e45f11bfc5052245e954b82e52445e6448f7b70245e25f6df4d8e45e205fad7d0045df73d82e88845ddedae63de045d91765bd8be45d21d953aa6245d1e3f971d4845d08841fbf6845cd777dbdd8e45c94de7b98ac45c8f8da5fe1845c430eb6e7e445c4075775ed045c25e0defcb645c10dde784c045bbd9668c4d045bb1119abe3245b150c8ee6ac45b0ed071842845ae396d6f8d645abeedd43b5045a3dba5e75b445a1f1c6f8faa45a1ae07c27dc45a093f2d2bae459f8f20a1184))) else (if n < 254 then (if n < 253 then (0x463d9d0a8591646396c321a1a64637bf86abc5e46374ea02f9904635cd478a6fa462cf5043f27c462b2c528026246273cac075fe462607f0fecec4624bbc01183446224cb98fa40461e24689db82461dba438d370461b89d1b3b72461938db1ab1a4616b7da34476461413c27c424461157da3444a460f68b7496b0460dca0d79f2c460c32877773c4608162e83b224606656b30c864601549d3020046000bc8092fa45ff5d81aef4845fc2e54ae2d245fbc36da29d445f9cd631eb2c45f8761aaccbc45f7997f8024845f70e11a172a) else (0x467d65c90484e467d1763b6e64467b1bb0c1c66467a2ad40cc8a4679bfe9783c24677594fdd1c646759694723784674b2b1b551046747ff65aed24672903e8679c466e02c432c1c466c097822e20466b6130150c2466a6d4f136544669ce0f1c31e4669bc765e29c4660fd7a99454465d70ed209b8465d03bad327a465cb7d95f816465c6e40a493a465c3f957c5dc4656b415d916c4655d3059dc2a465205f5a9c2c464f9d82fcae0464eb56f2397c464a2771ef42646483def9707c4641af3fa2552463f31aab3ccc463e78db83fb4)) else (if n < 255 then (0x46cd3ca3156ee46cad5c8525be46ca9f22192aa46c2b29dfe38446c23aa2d98a846c17f42521ee46c1023ba036046bec6a880e9646be6742bde7446bdd25a975bc46b98b1a7dfe846b4ee98dcca646adc5d1f787246a98dec5830a46a5fa595f44646a53eb8600b446a19e8b8792e46a18d0ac01b246a0ed7488e8246a0d384456ae469b1f50adc744698c1ce80b1c4695b6b1b20de4695614ad5464469188cd1b1b2468c8db9bd080468c60d275d06468978f20a88c4685a457e3eb6468326732eeb8467ed94f16314467e9a4bf59b8) else (0x470cea5f503de470be6f3d177e470a8addb0bce47098398c067a47097327581c247055372c7a9247045ac902d924702ceb067d024702533a512ec4700c76a6bc6c46fec2f44b4a646fd38ed6305246fb146df4ec246f8beaa4faba46f67d52a1e0e46f65fcf7212246f5aaec79ccc46f1d8c2569a646f1514b75b6c46f05308351e446eeb7be8525246ebf2ed96a3a46e917aecafa046e69f29cffe646e3026bc7a3e46ddb94cbbb2046dd4571f654046dcd54c3166846dbedd10754c46d18ec76203c46ce0c007871246cd583cbcce6))))))))) else (if n < 384 then (if n < 320 then (if n < 288 then (if n < 272 then (if n < 264 then (if n < 260 then (if n < 258 then (if n < 257 then (0x474e71824731a474dbdbe8b8ee474a3af7a1fc4473fdbedfcab4473ef472d2998473e844d0dac0473e1072484e04738c7533c5c247352a953401a4732b21039060472fd6d16d5c6472d12007edae472b76b6cee1c472a78738e4944729f0fcad65a47261ed28a334472569ef91ede47254c6c621f247230b14b45464720b5510f13e471e90d1a0fae471d06cab8b5a471b02549839447197684b2d144718fb0e9c2fe47176ef60126e4716764c3c56e47125697abe3e471246264398647113ee153432470fe2cb32882470edf5fb3c22) else (0x479d2f730e648479cf06fedcec4798a34bd5148479625672014a479250ccf9774478f68ec8e2fa478f3c0546f80478a40f1e8e4e478668742eb9c4786130d51f22478307f0834e44780aa6e5638c477af63abe952477adc4a7b17e477a3cb443e4e477a2b337c6d247768b06a3f4c4775cf65a4bba47723bd2abcf6476e03ed0c78e4766db262735a47623ea486018475df7646ca44475d627c4618c475d03168316a475ac78363ca0475a4a7cb1e1247598f1c2a7584759172105c7c47512a9cead564750f3f6b1a42474e8d1bee912)) else (if n < 259 then (0x47dd50e38004c47dc98145033447da1a7f61aae47d38bcf6cf8447d1a24d14bda47cd144fe068447cc2c3c0752047c9c3c95a3d447c5f6b9663d647c515a92ae9447bf8a2987a2447bf5b7e5f6c647bf11e5a47ea47bec60430d8647be58d1e364847bacc446abac47b20d48a5d6447b1fbafe7ce247b15c6ff09ac47b0688eeef3e47afc046e11e047adc6fad13e447a939807d86447a749c8a912e47a7170d4eaf047a6332a91c8847a4706f26e3a47a209d58bc3e47a19eeaf737647a0ae0e4239a479eb25b4d19c479e63f5ff7b2) else (0x4824bbad628d64824303f83db8482353a4573444821fc5be54d4482006516162c481f9b6a55d2e481c6c3d550b8481bbdf6fad06481a7521d3e0048156453d337a4813b390804de480f97378c8c4480dffb18a0d4480c6107ba950480a71e4cfbb64807b5fc87bdc480511e4cfb8a480290e3e94e648003fed5048e47fe0f7b76c9047fda5566647e47f97d05745c047f70dfef27cc47f5c1ce0531447f48d12fca0247f09d6c83d9e47eed4bac4d8447e5fc777990647e47b1ed467047e40a38583a247e25d8ce9e5a47de2cb47e6ea))) else (if n < 262 then (if n < 261 then (0x487c3a9e62e7c487b35cc31452487a1bb7418244879d7f80b0564877ee191ca4c486fdae1c04b0486d90519472a486adcb7ebbd8486a78f6159544860b8a5581ce485ff05877b30485abbe08bb4048596bb11434a4857c2678e130485798d39581c4852d0e4a41e848527bd74a754484e524146272484b417d080984849e5c5922b84849ac29c959e4842b25946742483ddc10a0220483c55e6d57784839c3c42c30048396a510f2724835852f888fe48327506d5adc482aadc2b3ade482a85b5d12c24829f006af1d04828afe24c270) else (0x48c79de0ddf7c48c5386d686fe48c4fce0b918048bfb1e41d1b448bd65bbf361848baa386fe02c48b987b2de4b048b45d824ccc848b0819e8bc3448ae59ea961f848a82ccc95dee48a4538696b3a48a366ce602de489eb22fdd53e489d4a6d731d2489d38d84cb90489d374f68c9048936b0c080604892880a7e6924892708fcaf8448915ded2254c488a01331e6144883b6d7782e648836ca1ee00c4883198e4455e48820d80cee8c4881cafab0bf248812ebe107944880790098a32488050aa63b9e48804a6ce13e848803494bffa6)) else (if n < 263 then (0x490f043e963b0490ccec27f66849083dd0b724e49069aff73f144905b3c535d9849051ae0a0d60490303c17c2b848ffadec3398448ff19b54da3048ff13f6a153c48fcd3deceea648fb3a8ffaf7648f76b8e60b6648f61dfa27dea48f5b15ead5c448f2d4e65095848eea414866d648ed94072e0da48ecdb2fd3c7e48eb5789d6abc48e7cccc706b248df60de7dba848dc5773df10e48dc36275832448daa7eb4fb9648d8faa04473648d8aaff7a97648d87e2de1fda48d1e0dd05e0848cda32f516f448cc89fabcd1248c7d93f22170) else (0x495d83afb1364495d45b4afe76495c9de58809c49593d61dc9e44955dc77970ae494f9936f409a494b51f5c3e6e4944de876de06494156423d7c8493e6ddd737ce4936753d348484933ac26edee44931dedb3a19c49304ad0e79ea492f1f60aeb32492e656dbd33e492e2ffea4cba492e1de9dfd92492988e9ac8d24925010c5c0a249204e6e8db58491ed1ad4a310491b2968cdc784918ad8aa83ea491836fbd83e249173e8dd0eca4915b498f264049159142c5a6a49156e2329a94491538c901cea491263b9ef20c490fa93f6850e)))) else (if n < 268 then (if n < 266 then (if n < 265 then (0x49b179289016649b004777511c49af2cb3d53ec49a7ea39b81e249a63dd40822449a2371e9114c499f688827476499a2158b27d2499445d35cc0c499207ef7f394498f8d546f1044989fcf125d9a498842b9ff26449878d2c5b4a049843e173cab24984262b5411a498314f3ca1124982a8dc80ed6497c8e6db3a7e4978a39be624a49789181ef96649788ab6ebc844977bc175f7c64976f37409bc049728d0f203a4496f6d9edf4fe496e9a4b5219e496775c4bf1164966555b75a824963eec571a48495f1e48885ba495ed99cf6908) else (0x49ff7e0e3b3d449ff59bdf7ff049fe4d8931f9e49fe2f3a291c249fd55b7805e249f93d00f41a049f4b80bd557649f3bffda497c49f279e76b9ae49ec929f3656449eab4534edf249e32b8fb84b849e11da86b9b049de7c60c02f449db88c9ac64649d92e5f1e70e49d41e8ffae0649d252463cfde49d14edabe37e49d08b158bdb449cd0888522ac49c9b2c628d1849c7ab2c4308049c2014db877a49c1e0c7b9ffe49bd1ec74fa2a49bb0d9e97ec449ba5c661949249ba4fa98bbf649b4e4449171049b4b44a3bea249b3820e56cfe)) else (if n < 267 then (0x4a3c3bbc0f1824a3a19d63e84c4a37f8fb13fc44a3422ed1308e4a31ec2c706c04a31eae3cb0aa4a319c0a4efd84a31274870e164a2c288b0a30c4a2af4d51f3924a287660aa2344a261ad36a8aa4a236dc32e0364a230ce05e18e4a21056fe74324a1fb2639ea124a1dba0caddaa4a1a8dc5c6ace4a199037075e84a186710d3cfc4a166394bce264a13c6cc67d0c4a13b33c5fb964a120c7996f164a1200cf6b4984a10dff00aa1e4a1006b4c7d364a0dfd7f246ae4a0cffbc87df04a086e402aee24a04228211dd84a03b5b48b1e6) else (0x4a78bd46dc1364a78a6a8a3da84a789cfc4b26c4a765f186d9f44a75e95fad2e44a75193cf95f84a73b9cb3df824a7249b6f3c504a7232eb284004a6ad80ea207e4a686dcd394b44a67a5bdeecac4a5fce43b48e44a5d38e7d1df64a5cee241ef3a4a5a13c6f54b64a540da1676104a52e448cff004a51940599dfe4a50c74eeeb264a4ecbfc5bfe04a4e9a431e28a4a4c9d574906a4a479fb4bc3f84a472fac31cda4a46d96bd313e4a4667a2d78104a46641f0125e4a45c0b33ad5c4a43354c36afe4a42337c1c9b44a3de6f6d6584))) else (if n < 270 then (if n < 269 then (0x4abe09c1b4eca4ab9b4f1044d64ab99438b3d584ab5c53e40a284ab360c80205c4ab26b98b18244aa920ea5a6f24aa62030e0fa84aa6148ca58684aa243cc8819a4aa1c0d72f1624aa0932dea81e4a9e831acdef04a9e7a2c71a064a9924e9899424a98a02f692084a96cdf0e20bc4a966082b32fc4a95ec62e22444a95063161e9e4a94833c08e664a932b0787c404a8e9a1a694704a8da61e3690e4a89aac9140ce4a87ac8e639244a84250e56a184a812052f6cde4a80f846144c24a7b1cd4b00c84a7aa81ce6c4a4a7936c80537e) else (0x4b01e16322f304afd6c07b52804afd348f97c484afcc025453c84afa8b4c81e7e4af50bec0e56c4af391bc5a5024af326093bb584af1a7041d03e4aefed9cbdec24ae923bc1e1384ae1e8bb310784adce7c61b0204adcb3419bb4a4adc0fcc589ee4ad9d8e4720c64ad987945daf64ad40f0243fd04ad38e14e2a684ad0d58ed636c4ad099bf45fa84acf9835b4b8c4acbf4908cd784acbeef9eef824acba06164ff84ac9c313df6b84ac581b8de13c4ac44ed834f6a4ac3139646c344ac30d3d5307e4ac07bd0f4ce04abea072f9376)) else (if n < 271 then (0x4b39715110a1e4b38797f5f0624b33115405e1a4b31e089985604b319e90a421a4b3007f10162c4b29d97322d344b294042428fc4b26421f4456e4b2598ef59d084b2556320d10a4b24b45eaf71a4b2392295f3ac4b2313cc3146a4b206373d41da4b1f7f10247464b1d83f8092224b19f9dd552b04b197ac628d5a4b18b4bbfcf644b177ee1886ba4b15c198a9bce4b13ba2832e724b10ac35267564b109d5d2ce124b0dfa8a410d84b0a0f540c9304b08ea05e517e4b081594a0bc84b0592a78b02e4b04dc24c5f564b0409ec566ec) else (0x4b9be5da96cda4b937d475747c4b92e9035a10a4b911fdb78ab64b9072188c1184b8edcced8e1e4b88fe5cbf9d24b854de000e9a4b8344fa3a3024b7f5fd8b398e4b79a841415d64b74c5bad88864b71e2d00175c4b677aed6228c4b641b17da9c44b62a878961fa4b5c427ee17ec4b5b3e3ee49ba4b59f5fcc31a04b544daa11bd04b523fc162d684b4e979ab3d204b4e23bfee7404b49b7afca0dc4b47564afda904b44892d9a6fc4b446320c92504b43968e954b44b42a5adfff364b420efcbba8a4b3b03bb7a7044b3a964d4b944))))) else (if n < 280 then (if n < 276 then (if n < 274 then (if n < 273 then (0x4be38c7d9f1504bdeafaa611524bdce6c97b6a84bdcaeaf843544bd98153e118a4bd35a92f8ebc4bd1f8be6fdfc4bcef31cd7a564bcba5d15bea04bcae1d4751d84bc93f66577ca4bc82cbd3ee624bc80d0dd41264bc4c8fd97f444bc476a8bf7344bc447561a92c4bc21248761284bc20e7fa8c444bbf0af13183a4bbe3586a169a4bb9233a2b1b04bb88a3c727724bb6300ff69704bb41e2c1012a4bb2a0dd3cee64baf629b05cc04baeeec0406e04ba938b0e28304ba3e056535744ba3905e312604ba0e46a9703a4ba0ab10866ec) else (0x4c2e8937d9db24c297758b04304c22b757fa6344c215fc6b88e44c2135c5cb5964c209e94d93e04c1e900cb8c1e4c1b445e83cae4c1a4794767d84c16c05436fc24c16569f95b3c4c14ff1c5527a4c12eb2e58cf84c0e5f071f7f84c09ab9dafacc4c089709ec3464c08619ad3cc24c07a7a7e24ce4c0331ab520024c001a533f1804bff7313712584bfbc143979ca4bfba4f7d14d04bf37706e7ad04bf1e881231fa4bf1a3d5a4b3c4beef0d0994d24bed04976ebe64becfc335526a4be996f2c0f244be892cdd73c44be72dd19cf66)) else (if n < 275 then (0x4c7826dc5101c4c73e08e7c69c4c6eec408af904c6cd3df08c684c6b6c2615a844c6b2192b78544c6a5b536c7c04c6a3d0dd42ee4c653a5ab2f784c5f8d152e5a44c5f0340265104c5ed72f0d65c4c5e8ccb984684c5e48daaf0264c5dcc684c8ca4c58d98741d7c4c5850c21eb9e4c55625f092fc4c53c847c37e24c50dfe5074044c4d44a15e38a4c4c1ed1067e44c49a5fe296b24c49330162f264c487cdab6d124c47b849a9d564c40e1227022c4c3f65fb071a84c3d0a89ff7204c36b672ab8e84c356c804225a4c325d7ff9c0a) else (0x4caeba5e984204cae3f4c120324caaa212245004ca978b98cdf04ca782dabd3ae4ca6739216dc24ca54368cc0744ca43efe1296e4ca2e5e69ef1c4ca18e555d1cc4ca15b33c19924c9fbd46a07f24c9f8562f38644c98ac94e0d264c9814d8b3ac24c975911a93a84c9605ef6b5c84c93603a30d224c92b3e2f01784c925fb3c83f84c8e9a3bfb2124c8b536fcc0004c8b3ca4007b04c8996395b55c4c897795a25aa4c88fd67347144c875dbc1a74e4c863a2a849b64c853764c66ea4c7fc44d060924c7c8490a3e284c78541ed0e8c))) else (if n < 278 then (if n < 277 then (0x4cfd5cb781d8e4cf83367723624cf414af4a8be4cf0eb1a5e9444cf0869e6c6104ced1adec7a624ce874c74ad8e4ce796fdd34ac4ce611e92594c4ce433c467abc4cdff5acb36ce4cdd1dd0a97da4cdbb2df8043c4cd60e6338e324cd4bb56f04124cd4b9dca44d84cd2a1d7b2cc44cce76a3348f44ccd8f48a17724ccb9a2e83d404cca2c5b811824cc37f77a87c84cbc62589de164cbb913c5fbae4cba9a0fa7d344cb9e55b9ef584cb71eb81cbf04cb69273d105a4cb3ad7a4caa24cb3103118d1a4cb0eb6fce4a44cafe30e81538) else (0x4d3921b22ab824d36871b40b724d35db2eb13804d349c8bac8944d331cf8e4d8a4d3310bbc72144d31b523c14764d2c5523c144a4d27eaa9f8a884d239a9cd11144d23137810b224d2162b4bdc864d1c68b288a504d1b0911962fa4d18ff13c61684d17d12ba529a4d172b9e3b2d24d15b90f879244d120b5b2e72a4d108d686478a4d0c4152bfd3e4d0c1945dd5224d0bcc05ede5e4d0aeb828a06c4d06b449d92764d065a0c8e4e84d04495a002604d0209e79bd5a4cfffe573ced44cffcf04980cc4cff7cafbf8bc4cfe2c9cfc410)) else (if n < 279 then (0x4d9256996a1c64d8f7d3fe7ed24d8eb69079a384d8bb01854ba64d8baf31f4fa44d8ab984dfe364d88d19ad95284d8692e6ea8404d8505ce5fbaa4d84cb58a931e4d80af1ec234c4d7fbc7fbd1044d7d0201cde044d77b522ec8164d776b8a3193a4d75f92e98f604d713335c08f84d6c5c7f21c624d6888eab9c044d681b7c8ae444d68032e760144d6524bb7c4264d602a957ce3c4d5ccabff55744d5cac892f5524d5a8a3fd40c64d589a54129164d4bf75b79bfa4d48a21662cf04d46602d010c24d4239f5945fe4d4010514a448) else (0x4de106e6d9bd84ddeb4adaa0f04dd9aa80bc0f84dd7fcc51c8464dcffc3cd1ae84dcfebe269ca64dcfd9b5ad3f44dcf39c1492944dcd09113af484dcb7341169344dc9ae41a5e244dc8c31b848724dc63265d46584dc3e91ee15fc4dc0f7a2ec4464dbc9bd51492e4dbbeabe15e824dbbd0cdd26ae4db53beeba45c4db4e369e95884db26786cbdcc4db0b3fb3f0de4dac30f87eef84dab90f15a89c4da3a61bdeaa84da0b383f84544d9863129184e4d9618fa4ec664d95281d99c8a4d94bd33053c24d943dbc561d44d934178714b6)))) else (if n < 284 then (if n < 282 then (if n < 281 then (0x4e1dec71533384e1dcbf9f4d024e19c03dd84a64e183636f00524e1823c9a84d44e13bbf3dcaba4e12a716c3be84e11da14a5fdc4e10d788abad44e1055e12e4bc4e0cd60be39a64e0cc60999e0e4e0a4f9c9b9a64e06f03723a3a4e019c735cfe64e01321710bcc4dfec3f4796c44dfe6ca5a69d04dfd75c50ece84dfc0fbd01a624df8702f420ac4df86b7a536a04df543bfae2984df4ad77a2c744df3701e814944dee821c5e0504de9094a057124de8558649ce64de80810194d84de7d1c201dc04de774fb9e44c4de37b09218c4) else (0x4e604d82a78704e5cc541ce9c84e5c9fef68b544e59621f8f13a4e53c49cc95c24e4eb8060b9884e4e5c4daa51c4e480f4a0bdae4e43fea815f504e4067391eede4e4049b5ef1f24e3c991ef3edc4e3c449a968c24e3bb29a9c13e4e38897a3b2804e35ad1bd22904e3085d44f8784e2de72554a7a4e2de52aa45044e2d77bc757444e2d436fd09864e2c3c2ae04324e2bf9ad163784e2b321127adc4e2a2a697fa2c4e27e7a8dd3de4e26e43d5e77e4e254c1dfb8684e247070e51c24e2050bc54a924e1f58128fd924e1ecb656f7f2)) else (if n < 283 then (0x4eadb3297feaa4eabde9c83b044eaa66361b2fa4ea5c3f3662d04ea53e3b75e4e4ea2ca7a688c04e9d96027c8d04e9735ca41d284e9539fdd0e4e4e90f737790664e8faa13026964e8dab7933f504e8d391c38cf64e8c4cb24383c4e89fa1aacf684e865eb68127c4e84cd372f2b24e840d05845664e8212313ae4c4e7fd3cd77b064e7a7156d9b0a4e78dc5fe4c144e7800601016a4e7547c63ee124e7103c6eba3c4e6c27e677d564e6bf1403ea424e6a1b4eec3a04e698a657b9124e68c13844a764e61516907ec84e604f0b8b770) else (0x4effd576cb9c44eff76df7d7704eff0781e53a24efeaef17b0b24efd5ad676e5a4ef1255339ab04ef00b3ba7ffc4eeea9fc5be884ee8526082a6e4ee31139206004ee15e0b80e5c4ee0f402f33d64edb6e48323ce4ed9c34dbdd864ed7b30e2129c4ed4d678a81904ed43dbe1252c4ed39654452304ed1b1d5a867e4ece4ee88808e4ecd7cd14d37a4ecd195ef18e84ecbf7d8766c24ecb65d87bf3e4ec899923ec024ec4c79f1c42c4ec3c296c81004ec201771aca24ebfaa4a541e04ebc6a22c949c4eb18cb5670544eb122b0ad14a))) else (if n < 286 then (if n < 285 then (0x4f57542dee4dc4f566f4da59104f5575e2dce384f51b89e3745c4f51b4b4faaa24f508279158fe4f4dc614132204f4b0e9dfded24f4815e96601e4f438d6f0ac624f3c02f35859c4f37f28823cf84f37be90a8b5a4f315a1eecee04f1f54ecc8b1a4f1db8a90b79e4f1d8e2d764e64f1c87d20d60c4f190b3c1fd904f1391e3964444f12ead8d41c64f0f9d25e82c44f0b9ab610d9e4f0ab197a16864f0a200a8fca24f09380ebf93c4f06cfa3ad8484f0586a9118744f0457f479cfa4f04494ff00944f0409557fe404f00f9c106906) else (0x4facc09f5ddbe4faafde9e32ae4fa79af6ebf744fa2bed7907604f9d25e3b243c4f9cc8443dbf24f9b764a25a324f9b4df3f0b9e4f99a941aba0a4f98ac85d77fe4f96bb8f34ee84f94fea0050ce4f94d541980564f93c8639e3484f92f72f8e3724f9266d21d6644f903ee8e0ec64f8f94426dd824f8e8989d44984f888d9b2172a4f82aecf0a0844f814dda3f6d84f7edca1067bc4f7ba2bc4c9884f7468faa134a4f72f04ae22f84f7139b648a864f6e4a55ad4804f67a7c7cf7644f66c1fda649c4f636179fade44f5ee13278bfe)) else (if n < 287 then (0x4fec8326784ea4fe88c3f8fe9c4fe82ec53074a4fe80f85ff4dc4fe7fdd031b884fe647be54b7a4fe5546806cc64fe4abc3b67384fe496fb01cde4fe17605309944fe035b6f56fe4fdb554f513b64fd9666926fe84fd8ee2380d444fd72ca0706ac4fd12357d1c8e4fcf0850adca44fcb25d3c768e4fcad44abb3a04fc9cb9e75a784fc552ba8769e4fc531b6b62c44fbf75e8abf204fbf50d023b3a4fbf020de69404fbc0312116984fb950cbf37ec4fb847b7001d24fb7323b795384faed78a2dd6c4faec7627c8d84fadbf501cd9a) else (0x50307b9467f28503036128ecea502aa688f550e502810bb6b2c85023ae1a4fc1650233fe4d3168502040e8fdec0501fcd0e388e0501deae48610c501c27b8bb3565017d1285bea6501637d987f7650163732c3f7e501577586ed8850146eac29460501268d7edb6650111b43b4dea500abe55b0d4a5009a226597d45009a15e136d65007d87960c7e5005dc8dbd818500493c93a64c5002ca15fd6b24ffa97332e0c84ff754bd6c10e4ff74526b2c784ff6a27e0610c4ff5a534dcb964ff3a849079764fee9470589fe4feca1617c506)))))) else (if n < 304 then (if n < 296 then (if n < 292 then (if n < 290 then (if n < 289 then (0x506c52ac025085066b9c2795ba50664f3f50e6e5063a03a97e78505df51ca512850596b27007ce505505f86749e505234e28dba65050b96d10368504c57943adb4504c1936b2c52504b7a93464b8504b481a749ea50491b336cd9250488767af91850480b0ef498450471e1eee98c50448633398d2504316ef4706c5042382c889745040d90b697f4503ffe55e90a2503e5161c514a503ce13458d14503c841f540a0503c73dd3dbbe503a447a391ec5033aad4353ea5032e7c0352b450329a78c863450323bd75deca5031d51d8c87c) else (0x50aa372d0c7c250a8fe0964a7450a7506ec0b0850a5ea70a3d7e50a4fa3ab2d9a50a2931249c2e50a249517232c50a0f209004bc509f3b60c9ab2509e123d57112509d6d653e51250978bb740a7e5093a0e57324a5091d0a681d2450917ce2d15e0508a6ae86c4fe5089cd14079c85088d3a93eef05082730e4c116508152a502a8250813ff5031ac507e5a39205de507a1b92155ba50791037175ee507729d27a0e65075cc6b46c7a50744a38e1ade5071c9d60d0ac5070f8a1373805070d9c1240ae506edc3350254506cacd9c1fe4)) else (if n < 291 then (0x50e7ad99074cc50e6a9b95a85a50e229402532a50e11cdcfab1c50dfcc176709050dcde1146ffe50db39a1649c050d9213b38a4e50d87d5375f4c50d8735336fb850d570f292a7c50d559afa649250d54cf318bf650cfb193c8ea250ce83df524ec50cd37ae6503450ca8c0841a0c50c84e246419450c637bac4a7050c31230a178650c30e714b42a50c263d081c4250bfb0bb9c96c50bf99afa4d2a50bc8fb0cfc2450bb923548bda50ba65d1b447650b51ea23f7d250b4ae75caf3c50ade8d7f792050ac319655c7250aafebdcd1bc) else (0x5127553d69b145125fec77e5d251236b89b7ee251207ca17589a511f98ac90620511b80601c700511b0c2cd9f9c511ae5eb1533e511abdde32b2251192c83b61c251153081987ea5114c295a50f451123864b1a9c51122997f2f18510ea62322a6c510d7730f89ae510baca29f5d0510a6c7e3c67051097968ecc545106d14a70bb45105b19cdbdf251054f4fc509250ff30042c96c50fd6404b7dfa50fc31bdc420050fb2a6d746a450fa8d3a232b650f42ba8ab70e50f098fa8897850ee1da3aad5050ed4f8fc9fde50ec4c244b37e))) else (if n < 294 then (if n < 293 then (0x5151977db08b05150c226257be514f40d9e0796514f2036a008e514dbaa6b38b4514d43ee0b576514d2b230aa84514c5b756ff16514c2491fde16514b1daba7dec51489f81e0fc6514881316748c51480d2ca2ad85145f21eac392514527d398b0451439b3f014745141acf467f30513e6b0cbb036513ddd3928c64513c787c7bf40513aafad2ba1251397f037e5305138b7563adaa513851826fc0651358b0f53ace5133fd8b411345130260b06896512d09c323f16512cb14960196512bdd3997a1e512b03fe54d365128fac8b16ae) else (0x519b444ece8b0519aad4ca71dc5198cef6889e45195a56673c4a519434119237e51908af0d8e78518e0231d122a518bd77c61aca518469bf5ad4c51846578d84fe51827db515e3851825c93119665181506b62d32517ef5743cf90517ef3eb59090517df18ddc938517d860b30be4517836315edf6517527a7f8460516c914f26dfe516bc4987bb26516ab6e8b89ea5169978cab28a516947ebe14ca51679aa0d606a51673a32bad1a51622cf5becda516198b6ec626516161688e25e51557a12285a2515548dc378985154ae84f7b26)) else (if n < 295 then (0x51e6d77c9116051e496a6e139651e1cd31d5b1851e181cb1036e51e0d6513de3051df4c21c1f6a51dc8a44bcfbc51dc1cd68e1fc51d99dbc8637651d4b23a914d651d2f461e1c9451ce9ac0ddb3451cc9be020c1851c15685914c851be8bb4ad91a51bb90777781e51b9f6d8e8f9851b97775fea0651b422331694251b34949ce48851b32282e0f2c51aebd2294f8851aacf28a4aec51a995db1257051a94358bf46c51a6b97ca958051a501fa7c60651a4a812a10ce51a1e6a5f5532519f355a3c9f6519c1d9c83cde519bf58fa14c2) else (0x522b9aa6b9e12522b83ded6ce4522a5f8cfb2785229b76b40b8652245e26d934e5223e74f7217e52208ff11802e521bde6a40ed452191091101a85218c93d5f6ee5217a019ecd4e521418b6b82fe521239e5a98b8520f46ba12d18520d7dd052c1e520d3ef9c151c520ca44daa03e52067352c02445205de6a9998c52059876287085202ce4e4c8aa5201930f5947c52008e493a71051fe3c100ac2851f886ca760cc51f77134e2a4051f73ae6cb32851f70d15e59ee51f484ddeaaf651f2b6e5f57c451f0c0da867b051e9ff3736568)))) else (if n < 300 then (if n < 298 then (if n < 297 then (0x526e0fc123f08526dc04749a6e526949c84b8a05268fb472ba5c52680617db224526415d7a7516525e8988b810e525da2f78cf365259d85e441ac5258b00ff9fc05256715c0b2d8525642e924be452508c666adc8524c9bda3121a52480022dfd7252472e49a099c524601b99275252413f68d156e5240537b9a10a523fb1a83c71a523bbb792387e523b9cdb05d58523accbb4cf74523a7c59b17465238814196222523486a76e7065234780fb5d5a523311fe6590852327c2b156ba522e2d0446d7a522c70924a302522be55e48b9c) else (0x52c6cf696dbdc52c643e31e69852c2da445bdb052bf86bd4a6f252bbe1b42403a52bb0f87ec8a452b7584cebd7852b6e32423cda52b67b9fdd8d452af4245e23f652ade64ce710a52ac1d2505ab652a9a827f75e452a967c83348052a3fba64c9d252a0a3a12e88a529f32a59a3b8529dd21cfedc6529a5d224098e5296a0e081b105293ba517995c52906982237cc528eed2c366ca5286a56827b165285ccd1d384c528330a681416527e2756a2332527c07bdc078452794d3fd14845275903e33e84527255477cf2e52723fb7adbd4)) else (if n < 299 then (0x531be82fa10f2531bc37f3c0385316be8d249ca5316b79c0858c531477052c34e5313a8c860ac05312f4e4691545312f2673d28a530d17f6f1be6530a891a403285309ee1a264d253095ce9e0862530905ec1775e530801e0fbbe65307f97ce226a5303f4be8761a52fe93c3b662e52f9acf3ee15252f146de559da52eebc58781f052e9f06664a5652e43cafe47ca52e30a576112652e11659e83f052daf99ce45a052d8e8ea5631852d89abb52cf452d6722a99aac52d38785ff77252ccb17af724a52cb6eb70367e52c8823fb4e2c) else (0x53637a2443d125362be66409d85362b59336d56535fc0395a61e535cbc48a81d65358fd8cdf4345358077b0f59c53540652e40505353ef8718800535069c9cf25a534d5ac986c0a534ce3431c408534c8f13f4688534ba5ecbbb7453493d07792385347e9e53b4585343c2200d1de533d34d3e5614533641a810cae5335ca3d57a105334a0e4c03005331bd9dc3fc2533088984c3e0532ffc65e227a532f5fe8632c85328243ec7c1053255d9b458a853253bc16d0a6532297a59502453204272a600c531f3777716ba531e2ef4df002))) else (if n < 302 then (if n < 301 then (0x53a474df2f5aa53a25b05a774e53a238c56226453a2386ce50e053a13774119b653a034ae536ea539fdcfbdd658539e2d4d00dc4539ac1969309253991027c0662538f8eb0bea545387933d997fc53838447be6e6538318e91c7d45381ea0160bb25380b62b4c39853803fb6be2f0537a089c31888537727575502c5374e7a3780405373857f1f05e53734e0babb9e5372ad02d800453726f17dbb98537056b659870537019cf3177c536f9f13f93c2536ec591507e2536ab18fb2dac536861e767a9a536841eaeb38a5364a347b66b2) else (0x53e025c51f72253dfcfe3735a853df28a3a568053dc2815416e453d9fdcdcb7f453d97a746db4653d94505554c253d88b1263cce53d75fa22ae1653d0e3efc500853cc57c88bb0853caf7630dd6a53ca41d903b6653c93c959f03253c4fb626e02853c280244a3ae53c170dba3dc253bea4620b42053bd0b6c8c1ec53bc587d4e99253badfa842a0c53baba902d7f253b7d3f8d145e53b5e1b9afefa53b5cb9e343d053b3a9de6dd2653af16edc771453ae9a53b5c8c53ae2517085ca53a9c67458a0e53a88c8438f1853a829da87184)) else (if n < 303 then (0x542fe05bdeb40542f2c4530826542b8ab1f178a542912e6ede905426c94f7ae5e54261fbcb96505423ce15d7d545421b193662765421a5851eb0c542106a53f484541d30ae6e6d8541d073128d5a541461226f62854139d2588960541330b0ff362540ef205e69ae540c75449b506540338bcfee5e54025c2d691585401b950301e453fbb679456b053faf2f6406ce53f81b1a367da53efb8a07d41253ef73773a41e53ece7406e80653ebcbeffcd3053e88c922e77253e529a50e18253e4f2616a70a53e39dff1333053e388a469274) else (0x54790703df5b4547691c4c760e54758789610c654758476a5aac547522689416e546ecc30aaa525469d6be4e0345468f843352c25466f4a506bfa546685eef7ea4546316dded23e54615d768e0c254588065c891c5457a8a228bec545098187a21c544ed0de586e8544eb9c25ba24544e1a4271d8a544dcaa1a7fca544ab30ce494c544193b4779ee543f30b884f5c543cc1c1b040c543bb298b35a0543a83ddd2b9454380efcc91d654380942c290454360a4601fd0543370d703c245432ce753229a54322a520f18a54305436a4120))))) else (if n < 312 then (if n < 308 then (if n < 306 then (if n < 305 then (0x54d4a4795db0c54d1486ca372854d0f24efda3454ce5ae228c6454ce40220358e54cdd230b10ee54c549198f55054bc42babb50c54b9aa078aaf854ae3ec1fe4b654ad626d4c2a054aa056ed2e5a54a6ad61e1ba654a5b6ce6ce3654a03207076da54a00317ecbaa549c3bebf817c549adfd61b5b05497ecabe6d7054968abe61d6e549144f945da454911f36f60c05490ab5c30ae0548ff73d58082548ef3d1d9422548d033581a98548af54cd2c305489980ae5e7a548759c8aec625486f84f13af454854cfa216605480f300a037c) else (0x55157fe3051485513a2957f80855134e6657a885510e9bb8ccb4550ffc9e9b72e550ea9379e858550bb4e201d98550b33f4a083055084a32080e455025b30c97e05501b975fb73454fd5a3bb378854fb0aace415254faf0bca097e54f61f3ac66c854f2fa0ea984654f1d87936f0254ee3ca18e55c54ed0146b02e454ec1ceda8ca854e80f08bcad254e2eec5aff2a54e295c49204c54e282d19f43854e20e674cbb854e1d6ef2f58054de61d63092c54dd6193c18d054dd04531acee54db80f3b2baa54d72d6243c3854d533a2d7ed0)) else (if n < 307 then (0x5550a8dc7b390554c17ef5cbc0554be26893196554bda047981a5549c10a1c9be5548e46ee1a7a55471dbd908d45546a2c77b5f85540bfdc16910553f2657c9fea553e6a9fb6fee553e685135a445539c8aefc7f255392e6a3ef98553922c6038585533282e3666e553210220d4e255297db8a3dd85527c35326e0e55275e3ace92e5525aebe30aa855254ce6289a65521b35d1cb76552118ea9ea6c551edb06c11f4551ec725efb20551e786824fb2551e2369e3604551de45b82766551db5fbb4844551af28f3509e55170d068ea62) else (0x559fca80bc2b2559f0a4f11566559ad11704b065598db540cff05597a3422840855956ea066b0a5591db0d6dc46559076fa88820558c5eae14900558b35557d1f055852656f538a5584eea4372f25583be81d1a7655819765c08de557cba3540c1c5574a1852220255745f691c13a557368b006c0e556d100bbc400556cf93ff0bb0556ba31bea052556a29b9eb2085566fc64d046655669c4e40a585565a09d86bc25564262234738556253254629e555f92f3ca624555bdcb65585c555b1de88dde8555741e4238c25551b6bf3a3da))) else (if n < 310 then (if n < 309 then (0x55e6f522036c255e605f5f066055e57daacc70c55e396dbcbc0255e37fa9cdf0455e3123b9f14455e0cd177d9ce55dfe938ec81055dcfec0a7ca255db2074d2a2855d97447fc7be55d7d3a1a523a55d255617653455d2433a5ca1055d1bc30960fc55cd42277936855cb698db08e655c9c09beed9e55c8b0730ceaa55c642b5306cc55c5b2bfdd21855c3fbaaa322e55c2c6cb6bf4255b5186cd8cfc55b1bf0f0a37455af2294c9a1455ada6ec9582855ad56ca7414055ad151d66d7c55ac85daa9eec55abf4810606655aaa75c8f696) else (0x5638b5f29879e5631f21c0d66c562fb4382fdf4562de822611c6562a5eb2530f05625aee12e68656251d541cca25621c2ecfb8b456215fba5fd46561f553e06cfa561a5ebe54f5c5619ac3b080b25619236376ce4561797caa178056159030bbae856114aa3a06de56034faa0fa6e56004906e57a655ff15d2fd15c55fe254e78e5055fc17672c34855f66b91bf3ce55f638ede84ca55f553db669c255f36ef600c4c55f2339e1d8dc55f206632609e55ecaf1f3567e55eb9a1d4ed9455e94c321508e55e919a17185255e87a1ada37a)) else (if n < 311 then (0x569212e114724568c36ffd5a86568b640d215ac5683b1b4f39f656806959edef8567d3bdfbe05e567b543172db8567a74acc35fc567a3e28ef08a5679de7c05bfe5679004b6e654567621a5f764e56748fc3b3496566da879538da566cb1fe87aa2566a8a6dfc44456684f82dac4056660be78aed256631332f301e565e8ab897c62565b146776d6a5657b5ca893605652bbda35b5a565142370cd8c564f4182a4644564c5c44a6d745649320114872563d0b50f9556563bf935aac7c563a8f84d4e94563a6dcffd112563a523655b1a) else (0x56e050041469e56e0294196dd056dc555beb6f456dc3f356854856da281643aa056d98f31aea6856d61ca24e0be56d274346519856d03eb84e45056c98e5df21c056c8bc99a9d9a56c7bde8eadbe56c7a5c7a91cc56c5fb33702ae56c4f2f99360656c4198e16b8856c071499a4f056bef48856ca856bed28de933c56bd5f0c18aec56b4a68b38a0a56b3a9cf647fe56b3222182e7456b1d76d74bd656affbe9920ce56adf4791b37256ab3c326dec656aa918bfad8256a8cdb9affb856a24fba83c9256a120ea0884a569decb4a7038)))) else (if n < 316 then (if n < 314 then (if n < 313 then (0x572b37efc3b5c572ae57497b385725bb9f3dd4a5725bb4406350572313a0011545721dd3af11e8572165e3970fe5720d00d2468c571c5c7ccfe9c571a46162b6805718ca3b40e6c571769b7c269057139d810b0545711b400e1964570d6219de9f8570991b9e59fe5708090381da457079eab0950657078070054ea5707531d60e5c57032c0ebd74a57014507e1b7a570051b193cc656ffe21866c5856ff94448ecde56fdde4d5cafc56f95bd35ac0456f65298de3b656ec6e1093ea856ec20a15ec8e56e95d10c3a2c56e6231d5468e) else (0x5774663ef8c2857700341f449e576f681524350576dabaebf3f2576d322c1aba6576716803fc525765cfe02debe5765b8ac19856575ef88a03418575d1a5cbf3c4575bf2a54e96e5759675e21ca457594eab5214a5758175dc5e1a57577126cabbe5752a5498588c574dbf571f874574bd7eadc7a057480151470645745f7dd46346574215bfddf7a57420ba77bb7057420a1e97c705740ef747e014573ff3934a95a573ee710b4132573eab63dcc16573725024835657321227aed5c5731795587f145731347c50f7e5730e90c4e608)) else (if n < 315 then (0x57b961d07bd0a57b86aaecb51257b693149859057b552f03563057b36770dd86c57b1192176efe57aee1aac266657a57f32b850057a2ed100f08857a2ec128332457a166e6445e057995782ad5de5796dec676a1c57955d315254857940d80a45ee57940179dc76857933a179dcee5792271c070e65790c9b4d3c7a5790343aa533a578f47826eade578e8dd77914c578cafb2bb2bc578c7212406185787808f566d05784871658cc05781b70c065ba577f529e6ccd0577b639f6b044577a010d1dabe577791716777c5776f291880f4) else (0x57ee85daf5d2657ecc621bb52e57eaa31a8953c57e8b492dd6a657e831218806e57e6ae5cdb3bc57e5c5f17024057e3e04f11bb257e1337b6db7057de0f7a2e78657de0bbad842a57ddb86e641f457dd611a0ec4257dd187a0009457db8caa1aa1457da96f931d2a57da84c894ed657d9c0535fe4657d8bbe3e247e57d68f7ed5bda57d3ad807eeb257d2e1ef29eb057c75d37b8c3a57c72edfe2c7257c53476997c257c4cdd510a0057c2d6b98f74857c0e7ba30d7e57c07293d0d5257be34fddb12457bd905bd6c2e57bb12b760a48))) else (if n < 318 then (if n < 317 then (0x58382be995d105835e334a233e5835bb27bfb2258342b20487a458302dcb257ea582f82b003620582602825f2d458257df0216045824a7062f2e25822583ead99a58223a10b95ca5821d549549625820ea25011b858204c99520925818e234f09a45818614e44dfa58158a83b02b6581316badd2e0581104d90d4045810e1c06a8a25810976ade644580ab7b67c51e580a3504c98045801a702e785a57fd2689b232a57fb89f376d0e57fac7d81019057fa6ac9a5e3c57f77808fa0e257f5f6f08176c57f4b9975ff8c57f41e84c5a4e) else (0x5870775bb55a25870020ee36c2586fabce84b26586e3116cb956586c650d34dfc586bbf6fb27be586a3e236d79658686f21c227e5868413798576586758befcf165864844ff4a4a58639ccb6dfc6585db7dd0dc5c585cc7b3c134a585ae3751f5cc5859ed56978c658534ecbfcc06585006f19d880584b235493896584afefc96dba584a3a8761d2a5848b38b0a7ac5847ae92ed19658469fab0f6b8584321af7887e58421383d61b85840fc110b5d2583dd61da8364583b79eb0289a583a096c0ee025839f79788cf258390fcc52b78)) else (if n < 319 then (0x58a6d4c5eeaca58a132849c32058a0ec1d958ac58a0bea9d6d4058a094fe4a6a258a04e8411e68589f62c2654fe589d79d91b076589d59dc9e966589c4db4efd325895d60acf3ce5893ce9a586725890c0a74bf56588ff0e9f1c4c588f2882db99e588bf6f7750c458893c7985dc458882eb258b425885b432459ea5885b3daba0a858847b7380b60588445356e4ca5882377c47d1a588163e08cbec587d04525e7e8587c9600796265879049df4c2e587855a400bf45875dda53459a5873ef2f6a13458722a2ff96245871a5d872056) else (0x591085e9ddc5e59026daab31985901fd84ee2c05901d0112f754590189aa28ce058ff93f06e39658ff5c2a7cc3658fcc0a41921e58fc7f149d36e58f62b481986058e9ea5f4334458e968b7c5d2c58e21c76c932c58db52b10a1ba58d988fe3a91a58d3adff7b2dc58d2a657d322c58d015d6f1dd458cf0e2f49d2458c09fb7fbcd458bfff440960658bce3ef8253258ba32a3c99f658b985c33621e58b95376ff2d458b8e89a5fcf258b8d1cf81cbc58b45a440f0e258aff062c41aa58adc17bc87fe58ac90e6ab7a058a8ff7b5e22a))))))) else (if n < 352 then (if n < 336 then (if n < 328 then (if n < 324 then (if n < 322 then (if n < 321 then (0x5956b8c2b087e5952b53d27780594f83f0fb706594ed89fe272659492a4dd3d7a5947d8b9a5a3459476ddbd730259450451b73a45944b4b4cdb86593f5b706634e593e49f8c6e9a593d74b9a85fe59365721902045934329e3592a5933c686ec6ee59329d6379d4e593091fecb9dc592f1600452fe592eccff5aecc592a668ac440c59287b19dfc1e5925b7dc6681859217f1421c365921584e38414591eea6c1f7b2591e40bb444a0591dcb97d98aa591d08540af5859197fb53f23c5916c5374ff3c591517cf5ba2a5912cb44d33b4) else (0x59a03927bda5e599e2df00e416599924a02f33259988729fb7fc599224c3e69bc5991b755b7bfc598fa573e7d20598d529109f2e598c73e1f901e5989d9f9d465c5988bd90d6a6e59822f6916e965981d209c3e48597f132134516597d3e3ea39fc597cb9ac65d2c597986d24510e59758b7d228ce5973397ec19e05972e7e28202a596e910e7c85c596a90452f2f05969ac62724885968346aba4f65965177c13b7e5964e6111cc9c5962fd6c6cd725960ff031f7525960a8aaeee48595c1c83b5948595a08a3ba854595995c60698a)) else (if n < 323 then (0x59ed693e8f9d059ec291a2ca7059e7aec48424a59e7a977645b859e66c009067e59e48730e9edc59dfe575358b859ddee59b460059dde0da720ca59da8406d76f259cfda3f9b15059ca3f8f6f3f659c72f84aa5ec59c5a3b4c4f6c59c568486c2f659c503c060e0c59c188b35749059bcf63d54dc059bc0dd1e9c4459bba0eabb88a59b8cf668bdc659b819143bac459b02f8c4376a59ae02976507459acc53e4389459abf270a55ae59aa812707b7659a9ea75c36ca59a851651f1c459a7f456b4e7059a1a2b1b4b1659a14a37f0d96) else (0x5a2e86620e7365a2e55efcc3d85a2defb0ca28a5a2bc99d3cf0c5a2b2abd5d8845a2815407ebe65a27588f59fbc5a245a336d8625a240335a475e5a236990583305a1ef2081461a5a1e35186c3405a1b3b9f6e9305a19910d4362e5a164a1c849e85a160c7c09d445a142e574beb45a1222d352d6e5a1136e61b90a5a0ebab4e88985a0d5efd72ab85a0c4427e29da5a0bdd684e5e45a035f9596eba5a01554880a2059ffd01c41cdc59ffcf1eb5f7859fe75923e44659fd3cfc0cb0059f4cab9f397e59f1735b9982e59ef54bde7794))) else (if n < 326 then (if n < 325 then (0x5a7fa88ec3eac5a7d00eabecb05a7abd82e761e5a7a04bdd98ee5a77d6ba2d4c85a77b992351d65a77843f014a45a74df10ce1d25a71d322769f85a7142d93d0ec5a70aa07162a45a6b408cc218e5a6889397058e5a61ccba46fec5a60b2102d3905a60b087494905a5ebf699a1de5a5abadd7df9c5a56e443e88605a54fcd7a578c5a5016e53f7745a4d0dbd74f525a4954d0a335c5a45a1d205c3c5a43c3a4c1be85a40390afa0a65a3a34c0fe6ba5a36e5792e0f25a33c1ec722a25a335419a0cb05a3324a33e51a5a2f744eb934e) else (0x5ab770049ac665ab64e1e311585ab40d714d6625aacfd095a32e5aa9605b6a3fc5aa64c9a997065aa4dde1685045aa2da165e3a85a9e81914b6e65a9e61ec008125a9de4864280a5a9ce74aedbb25a9b6911641a45a9ab32b4325c5a98e942635b25a955a14e66085a92e44288fba5a91082de369c5a8f1eadb9fac5a8e82c8ac05e5a8c55c4e553e5a8c2db802d225a8b5277029705a8a9c5d863c25a89f1f3841945a887618999805a865fb1f51645a835f30f4a9a5a81ec21a09745a80def3d3e185a8075512d9b65a7fdaecb0d3a)) else (if n < 327 then (0x5af4424ee24c25af3885bf0cce5aef9a0d4218c5ae73d30415625ae5f4ac9ad6a5ae55d22ac5145ae53f2290b665ae3e9a0dbcc45ae3c7a66e3585ae24ae52ab105adea2a0ae4785adb16671be345ad92dd0d2e405ad8e54b7d3e65ad8dce763a6a5ad8aec6381165ad2d1425e45e5ad27d7676bb05ad0df033cefa5ad047fa5fe685acd046dcb6565ac92cfd165985ac92260955ca5ac89418815605ac67cf95cab85ac666d2d990c5ac4c3bde5a0e5ac292ed2e2305ac231fff59be5abdc2eb2679a5ab95f1e015d45ab9362450382) else (0x5b530c46561d65b5179f7b82745b4d279b9c18a5b4b06643bca05b4a298ebd8265b48d78daa0725b464ecb461725b41d08a46cd65b3a6cabea3c05b3831c0c8bbc5b306ed0ed80a5b29ef4f739ae5b29bbe3569ac5b28478201a045b27728e285065b2767fd522485b236f60e407a5b2252d4d71085b1e36068be5e5b175821a3a545b126b0b8f9c65b10a94db08dc5b1057463f6fe5b0fb946d57925b0a70c0c741e5b07e489fb8065b04cf7a1dfc85b02a108457c25affefaaf770a5afb230eac7225af9ee75150485af477bdfab46)))) else (if n < 332 then (if n < 330 then (if n < 329 then (0x5b9de06c1a5025b99d4affdca65b97b2836a6865b93d066022ba5b925446255c25b918f0e5460e5b901fb22116e5b8d2bfe095185b8b2464238805b89c97a37a525b8998cb4e31c5b885d70700a45b848d48ef5265b83f58cc22c25b8348b5ba2ea5b81b0e5827e65b80f941c974c5b7eedaa22e1e5b7e14277a23e5b785d7c71f105b733e7028f4e5b7307f69520c5b721ade931b65b70ca12b79945b68c7eb34fca5b682ca9f016c5b66c2f91a3845b656024afb8e5b5c90fe049ee5b5b3df1bbfce5b565fea1e28c5b537aac209bc) else (0x5bedea9baa55a5beda3c1ec3045bec05b2642425beb8e15385da5be93d6b9058e5be8cf7a3e0ee5bdd096ee7de85bdc7979949345bd57a074bc985bd0fffe2ef045bd078f4685f05bd066cd4eacc5bc79bb9f25d85bc502b85fe5a5bc2d2f5d87f05bbfa9f325ebc5bbf3c84f70fc5bbd3e83f88f45bbcb638d49a05bbb2f50946da5bba73a991a165bb722117626c5bb18807eed6e5bb08890a77245baf4d38c43b45baaf486e50825ba9f11b664225ba6a4c798cb85ba496e04c1b05ba4955472e7a5ba3a65bc7ea45b9fd04487c22)) else (if n < 331 then (0x5c389274d9df85c37d80f883fa5c35efd8c209e5c35c2eed44505c35ac2308c005c313722d294a5c2f838267a225c2af9e82872e5c2601f9843e45c2209fa56ede5c1d00c11e36a5c1786d947e105c165d80b07005c1607f6711525c15ee062d97e5c154e6ff664e5c14d549b4ffa5c1245343c7e05c0cd5c2c3f025c0b18ec9cbf85c09e0dab80105c030c5249ad25bfdec0f3cf2a5bf8019ca7cee5bf67e3d3fbaa5bf636541b1145bf5a7115e2845bf5656450ec05bf515422f7d85bf39999fb5ec5bf294fde7a765bf0fd1fbac8c) else (0x5c793e76212285c769a38ee6365c731d0d0ccbe5c70e6826e3aa5c6cb408c73da5c699968c17a85c698dc4860685c66dfb2201965c66d74e0681a5c64be53a99be5c6453dd8f5bc5c61fc52ae6f05c5c196749a085c5b9e713472c5c5a23a156fea5c5967e943fee5c56a43f684405c52135249c705c4e2577c366e5c4d0d6b9a4e25c4b44db890ba5c479e46372185c46df786f7a45c466af3e28c65c43293afa9dc5c425b845b92e5c3e960c908c85c3cb0a6a9b765c3c1fe0845a85c3c03dae5a325c3975b1b1fb25c38e1a50f766))) else (if n < 334 then (if n < 333 then (0x5cacd856fac465cac9cf3fe9385ca561f3118785ca102b8c98cc5ca060fdfb8205ca023a08238a5c9febedc42f25c9da29f9bce65c9c94af4d8de5c9a71fcbcf1c5c97883a247d05c97074cc32685c9412f7267a85c91d2733834c5c9152c9650b65c8f9eceaf2025c8f6dc86d5785c8f1999457f85c8e65f993c0e5c8d3c4bbfeb85c8a185ad97d65c86a065770525c850633107bc5c8498c4e19fc5c83f508d54e05c83e12803e0c5c81f9ae5d4665c81a344265945c809de713bc25c7d506ed329e5c7d0d70945585c7a75c5e795e) else (0x5d068042cce845d0416eafe8525d02d04aecabe5cfbca610a9ce5cf929d35eea25cf8a6bda860e5cf559c178d605cf47191897be5cf2d0eb3223a5ce9873e6d02a5ce912273a5085ce6797409af45ce666d73d8e65ce4bde57bd9e5cdef8f43022e5cddc414f8f425cdd731535ab05cd4614c9c39c5cd1c9dfc75cc5cd173c2218d85cce17b5674f45ccd888bed1305ccb8ecc813c85cc55a9b037305cc45a58946d45cc0e53f95a805cc0adc7784485cc0395d25bc85cc0266a32fb45cb69f411c3585cb5bae814d1c5cb47f8d36aa4)) else (if n < 335 then (0x5d51959eef9225d4b138c9c4145d4a3bc8fc6e45d49cc5b461ce5d3c5d03ecd465d3c363fcd15c5d38e57076fcc5d337871a12265d2d37b81f5545d2c47ed2d6de5d2bf8764867a5d29b52ae5a4c5d21c92e24c845d20ca916f5e65d1d6f34a39a05d1bc3dfb150c5d1b8abc4b2325d1b4650727a65d17c6e1f23d05d15b8f9435685d1210d2945205d11cce8b99765d119cf7cef405d1177357f25c5d113637754ca5d105124f39c25d0d03acb309e5d0acf82de2905d0aac197dff25d08a20d46f2a5d0860ed8f5a65d07dc58a9a50) else (0x5d88a5c2e08da5d8811840e2265d858b80569285d81b58985b7c5d8116a9a64f45d7eee18ed2ac5d7c9c720b9b05d79a947d71705d7882a7cd70a5d7611b103d6a5d75b9a7023965d73bcbb2d1765d72dbd2e64c05d7267f820ee05d70adeb3dab25d6f4b57c13dc5d6cb1e8c30305d6ab2ec026fc5d683850f246c5d67099611a605d65fa6d14bf45d642f4aa18725d638b76400a45d5eca4f918065d580921e06b45d58089a865565d569ed8284965d564cb3c41de5d556b198a1125d54026c695dc5d53eb506c9185d5224164ade4))))) else (if n < 344 then (if n < 340 then (if n < 338 then (if n < 337 then (0x5ddff043206065dddc0cc56fd85ddbed15dc17a5dd66466394f85dd1d83effff85dccd4b701bd65dc8be60f980c5dc694198391c5dc3938b1f9805dc2ec4b51a585dc1a770edee25dbf338a5bd8c5dbf1e2fb1cd05dbd4d0410c925dbc1e339584a5db6f03ec82d05db25049836ca5dade22b294a25da705b57f9505da102de94e1c5da060015bea85d9eaefe809f65d9993dd8e6aa5d9839294b05e5d95d223c05365d953b727c08a5d927d4a133665d912fb5da5ea5d911eef8464e5d8f8d0d404965d8f1f093c6a05d8e5b0c559d8) else (0x5e304d16e94685e300f2becffc5e2dd48b4cfc05e2b94d76ffd45e28b392937785e227c7806d105e22060378c685e21f101aa3565e1fa345a882c5e1b28f12b8045e1861a78a8325e132d7e065ac5e0e3f7496c725e048ee1c423c5e02df32e79a85e016717282825e0083c1dff205e00836962d9c5dfecb8ce29c65dfa92543de7c5dfa2faa8c0e85df6924bafe865df4b1ef239e25df421db0f3745df3a540fd8ec5df119ebdb0be5df038a8884fa5decf09090c305de7dc86825f45de5fff1a3fde5de5b0c238e145de417ccb9be0)) else (if n < 339 then (0x5e6e1b4a04d005e6d6401ef7de5e6cf1f16d5f05e6c609670b7e5e65875adf9ec5e634853071025e60f526d33465e5d13096af7a5e5af0dcd795a5e5ad24989ba85e59e45a411325e597f274bdc85e5716420948c5e562d1ad09785e55d8eba8bf85e515aaecdce25e503038627865e4ecca7ac8005e4eb5dbe0fb05e4ac1e6873fe5e4ab4b3b5a645e49bea1e5bcc5e4028a91586a5e3ffdc8846285e3f816ae5a8e5e3d9569092a25e3c632d240fe5e380a9f122545e35cfe19c75a5e35331464fd25e32a25f938845e3265786b790) else (0x5eb1336e95e9e5eae37612acee5ead1e35497165eab31843233a5ea37ffbdd6e25e9940f5db9c25e98a1536c5be5e98331484cd85e94fe56aaabe5e8fc74a5beac5e8f1366645405e8e5039d4ac65e8d8ba31e1ae5e8c62690529e5e8c0492bca745e88a8f84c3f25e86f8af88fc85e85c60f015f25e8589f5ba20a5e8279bc1eff45e80cd29baebe5e80b5f5a68565e8024892ffdc5e7fbd557a5fa5e7d5e937f7585e7a97effd3f05e76efeedb96e5e7616ef5646e5e74401ad0f0e5e735c4661d385e7314a752e1a5e72339678c20))) else (if n < 342 then (if n < 341 then (0x5eec408ee772c5eeb63e1d92885eeab2b2701065ee7aca6d875c5ee76e4a2b3ee5ee4590f4877a5ee25a8145c3a5edfe1ea692505edc784ba69685edc1fce15c3a5edbecc5574245edb6fdd5dd525edab656e324e5eda7524671fe5eda39ef101d45ed966a044fb65ed863da86cea5ed5bb1303ff65ed45f1a08d0a5ecd52fead0fa5ecc4a042b5545ecc166b03efe5eca21737230c5ec9def44f6665ec9d3446ece85ec7c291e0a605ec60690d1b925ec1a5d4dcc105ebc2f94abb9a5ebac41f512125eb3ffd64ce105eb16d9950e42) else (0x5f307c771742c5f2d2bf09117c5f2bdf09f78a25f2a3215d394a5f296eeef3b7c5f2854914c3be5f26b4710487c5f25b5000951e5f1cef5cf17b45f16873d03d0e5f15b9d89944a5f127552870e25f1252aca18345f0f8ece5e4165f0f01dd4b6a45f0c1b4e434f05f09832482d265f07c36b4852e5f03b1dc6a6a65f0389892ac485f032e6b1506e5f0217e6d277e5efedd989ebb25ef9546691b805ef91406cda1c5ef84aa3845f65ef5821221ed65ef4bd9cece465ef3c4ac95ac65ef3b92d6f47e5ef32a4818e4a5eeeaaca0beb2)) else (if n < 343 then (0x5f77c4fd4e34a5f77384fee31c5f76d6d07c4645f752a07083ba5f74eaa0248c65f6faa305f6f85f67ef737808c5f671f53bf2a85f65fc4623dba5f6537d0eed2a5f61ad1f5547a5f5e1ef90587e5f5b8de5246645f5506b59be025f54f4e115cf25f522fc85a2385f4c7945a041c5f4c4ad2b9d285f4a0c1ecb0405f48e3d080e545f40e6ac75c9e5f3fa44fbc2e25f3e15969c3a65f3d55883a99a5f3d375a465ca5f3cd292e19625f3ab616e9ddc5f39c0e7995a45f397266797605f38c278b6cae5f34ac6da10f85f3436a53c142) else (0x5fb00548cf83c5faef2e4aff865faecbe3e56725fabbdf0d8f565fab8147f9cd85fab4af9e25c05faa35644ef345faa25cc6899e5fa772e9573da5fa4801eba3d85fa32bfbe5b425fa22de58a8f05fa1291f6bb845f9d23b89c8f85f9cddc42b6745f9c48dc04dbc5f98124a644725f957d3503ae45f9401e781c2e5f937574b22e85f91cb24b257e5f90daeec159a5f9082491b7485f8e73c65842e5f8ca321ff0565f8aff58706c25f89ab9db4e585f892e60589565f86ddc48412c5f836c6b4f27e5f7f819981a4a5f785ca1c9d88)))) else (if n < 348 then (if n < 346 then (if n < 345 then (0x5ff64ffa971ba5ff3ff0c300785ff170302f96a5ff13003d38925fef99abe40d45fef72e4f6b785fea0e2833b525fe8c555dc0685fe66dee31ab65fe165a933b385fd6204ea43e85fd4830cc321e5fd4216de74cc5fd3e5e3eccf25fd28a6d6905a5fcfc7cce336c5fcf578d9c0e25fccb04c56a1a5fcaedac511aa5fc8bec5557fe5fc69f5836e045fc631ea080445fc1e5dd871d05fc0eefcef4e85fbbe4b233ea05fbb9247d76a25fba90cbd6f465fb8bcf78ea985fb87722a80765fb48c81db55a5fb1fb543e8505fb0d3545c3ce) else (0x60496a00a584a6046b0d2d4bc6603e7791a2086603c7c5daec36603bf6264983a603b6256bf4126039e7b5ac7b260383c297e71660381dee7a6fa60301518e8a2a602dfabf0c90a602d9486ccba0602b83336ac5e602536239441c6024caa0e86c86023c8436bf706023c6ba8807060203e79af1c8601e526f6a2b4601a597409c366017bdeda621e6012313dec1886011df7b8cdd2600b6b2e8c30a6009ed383c61c60080ee21de24600777dff675060011135a6fea5ffc02b21ba805ff978d605b945ff92653b2a905ff7ed0620514)) else (if n < 347 then (0x608dc75a03d32608b160e4b1f6608a028c4bcd26087b001eb06460873bcea8900608331b4474f660832382349e0608014c5a0b7e607b66f15b4ec6074930f9398a6074436ec9bca606ebea383ecc6069d5e96f72660693d2b46ad0606643b2490c06064def59c39c60631ec98692660610f3a5d0d0605f20efc3b8c605e87c9eadd6605d945b2c4fc605aaf0222528605a3afd5db746059474253e9a60587203355fe60579e831d2146055910bba57c605501881174c60531ae6c951a605124b114750604f2fe7c292a604d73528d768) else (0x60c7828d6064060c6efba325ae60c57e7094b7660c3af368265660c2f0175df7060c19f51ca4e460bc47817dd9660bb36714aa5e60bb0e95bdb3460b6561a364ae60b49e8b1a2b060b223343c68860b010d807a7a60acb9b19439260a791c15095c60a7712b8601e60a68a7100e0060a38c2a9869460a3134b70206609d2cb2a3e96609beae45444c609942c5d83ac60984fb08899060970f8c25a306096d2ff4a1ca6094806715d3a6094160ba259460909296d20e8609088c6af8ce609083ca13564608df9991ff0c608de52c0f02a))) else (if n < 350 then (if n < 349 then (0x6101ca25c4b446100df9f404aa610072dd52cd460fb6bc0044f860fa9afb51bd260f9be256058c60f8de23ff0ca60f7bd70f7e4460f4d356cd6e060ee0db8fa0c460ed00bf4e0a660eb70e6edcbe60e62c7df53dc60e4b7b9dbeb260e477166ae6260e38e966951260e34f3604d7260e30b732869460e2ca055c55660e2a7f7d4f9660e06591f92f660dc84740059060da6e0a60e6c60d83026835f460d584805ffcc60d4384f72b1460d175f21cb1e60d07e3bf4a5a60cd4b3c3258460cb2cd5d076a60ca48db8e04860ca3edb4f0b4) else (0x614e21eccb51a614983ab9b7366144c7121fed8614294966fbae613f1bf42d188613cd0af46822613acf0252ff26139a801bdb0e6139962d379fe61366982c2af861360f550301c6133dffb74dac6131c38d8dc806130f258b7f54612d201cdfd6e612c342fa890a6124895154daa61217c39c1e546120675b7cf06611e5cdf23eba611ad608b8892611a0db85557a6119e88586110611972dbcb4466118ef1abd63861113f4bf3a206110eb88432dc61103edae7b4e610fc8038097e610c70a52682e61056e827aeaa6101f9c0d47aa)) else (if n < 351 then (0x618519be50ada6184d14a3eef461838682fd58e6182ef208c72061827b45c7140617f7c49f1e98617c27904c71e617b076865ece617aab7359d3861782f8c5bfda6172409a5d0d86170e71138784617021b5fc9cc616fd46e8fd4c616fcd12a2c126168e7e2ca2e2616877b48be1461680b0701f526166380f70f606165dafa6c2ec6161e3235b80c6161292ffc91e616084023c68c615fa53f7df94615b9e0fd6674615ab11fd067c615a34c7156e86157419b7eb486156649a8a24c615202c1b4c98615165888d236614ebf35ff2a2) else (0x61baaca8c5b2461ba3dc8caaf661ba2fef3516461b95f358d81261b8e1cfcf80a61b3e68bf05b261b32d0575aae61ade18c15fba61ac42618dbc661ac19b0beef461ab9f2416f8a61ab77081238861aa4df91d0f661a824fb96f3861a7530e7253e61a72b018fd2261a6ddc1a065e619e28658a9b4619cdfa1077e8619b729aba9b6619ad8363dd3a61991a086b82c61950207668ee6193452324b62618fdc5a5b1d2618fbf4a34c4e618e4d829bba0618d44d656278618cfe7d2a2ca618b6e77be7926186d9778b2d261863dd64f18e)))))) else (if n < 368 then (if n < 360 then (if n < 356 then (if n < 354 then (if n < 353 then (0x61f3f4cc4872861f3e4a49729461f3e2950a3e661f3da30f0a6a61f3ac0fc511661ef582f495da61eb89f34bac861e96b62d181461e801b75865661e6b91cb396861e3ba20de6c061e34646190e061e171e8b38c261e06581a8b1261dd8a780ed3c61dd2f49829be61d90445a463261d8f0904f58861d8c034b379a61d7e7e409c6061d4336ddd38261d3b3de1735c61d26d4e27c6661cc83ed2662261cb8f8e5495461c9ce0b442bc61c955c59e01861c7fa52e732e61c149e42670661c146299466c61be106b0e8c861babe5e93478) else (0x623bfa311eb64623b1466f589c623471d917b806233ac05fbea6622fcbe3e2d08622da7bc004ba622d68551c9c6622b548fcc6fe622ab6906279262271972786786226c1d4073a66223df8dbe84462216e548592862200d5fbaf7c62200055fdd42621d9e51d27c2621b883b809e6621a6fb35b25a6217acf3f7e92621432a4f0b68621103b830e8a6210555ca799c620ef3cb26cb8620c009f901186207c8e3af8f26205964b12bc462023a79ce5626202060f7b21a61fffd57348a061fb2137d908c61f99e8c28d4261f6d82aa2186)) else (if n < 355 then (0x629a05cb16dca6299eaf3afe1e62998420056c46295a7286720e62931f08dcd3c62917dd78574a628f2a4b2ebbc628e3bb9b5f4e628d1828201b66289b0f2a52706286345cb79f462805d6e3cb8e62763b3b48fce62730e80cf0466271620fd8120626dcab56f3b2626ac9a6a13086266b93b6ca646263d4d73707262614c14d3172625f66332d85e625ccdd3d3cd66254f61ab1de06254429b7629a625103908dba4624d464be81c8624c4ce11f6f0624b6c1a7a80a624b6800d6b2462489cfcb69d6623f5ab4ca21c623e6caa7107a) else (0x62ddf48fa8bd462d8c7f47d00662d78bc56174662d5a2cfd371862d570f31ea1662d27eaf3dfb662cf25da7fdd062ce7e70b2ad462cde5b61ce7062cb0920a3d6462c15e23441a462bfaaf5a4a0062bacd8e14c2262b8ddb5a750262b6228d1236662b4d1f98aca662b412326917862b2b0f31d00462b2afccf768662b196db8b55062afb393ddb4262aecdaf8f2ba62ad518fb25c262a3454f4789062a2e6b7f963c629f8a927c526629eb2d9451c0629e72ded4f6c629e45ff472ea629d3585b378c629cae2f0f7e6629bec8b177b8))) else (if n < 358 then (if n < 357 then (0x6331b867d95c463304bb98364e632fd29341ffa632c08f32b8666329dfcee03ec6320a9fd8a1b4631e0b061d98a631c5d7843d84631ae5892a3066318c2141809863166f7c817c4631510b5910b0630d924774a76630b8664832d86308e7e53755a630702fbf124263068b5ec55da6305262c4873062fff1b45c74062fcf83b5ed3062fad2b9f51ae62f6dd92414fc62f663b9887a262f473db4193a62f34d1e82dde62f12f795dfac62efede452e0a62ef19710d65e62e6ccc604dce62e6520bfbb6462e311e470e2062def997fcf00) else (0x6384cfbd71cc86383005c62bde637d7010c9798637891c5455d463778a1d9d5246376c281aec88637544724f8bc6374d70420afc6372365a75788636d0f12f2d70636a32b489d8063688e8cffb7a63685cf758dea63664225160ba6366230fd11246363ab4df14026361683d6f8c6635ebd86af0b06357012472a3263545fe11aae463540428b96786352d559153fa634c346c5f94a634a80cbf4a2263461c3f5c4ac6345f6ecf663863426eac1d79063426d233989063416ac5bd138633d0743e3ede6338a0dfd8c606337fe0aab36a)) else (if n < 359 then (0x63bf4125a373c63bb473326bb463baea6cc324063bab41eabb2863b8ca64bdf9e63b89fe928ce663b43a1266fb063afa3eea35d263af4c1043b6c63ae0eb72238c63ad786f16d6863ac5012f20b663aa50b47196063aa4bff82f5463a54669b631863a531c6424a263a515a4667d663a44f891e63063a3f83a4b93c63a18a17b4434639f87eb305166399c0ad2d8b26395730f7495e6392664d96b446391e4a61952c639197827b6366390e21a1f0246390151801418638e1a5699cbe638c12bb15eda638be3cbfb3aa638a98651cb2c) else (0x6414059e4b5c86413a4073560e6413175a1506e640e7e726ee2c640c4b71fb2866407fc7d5c7ae64048487fa02a640208aaccbac640036e93fbf263ff1612e655863fbdd52a9f2e63f72b3d6a76463f68b364610863f261cffcff663f054a7f923463eeb0f50f50e63edd8c4dba7863ed80400aba463e10016a3b2a63ded30fe3a0463dc89c8f09a863dc81d5a468e63d90ded1f1dc63d748edae6cc63d5b31d8a0b863d3826d7bd6c63d2e27917c0c63d2bff1f351863c911ae08f0863c8e507294ee63c407811af1063c1b547eb428)))) else (if n < 364 then (if n < 362 then (if n < 361 then (0x644e33d954a9e6448d10bcf59a6446f5bfd567a6445f16ecfa8c64429199481c46440776b10192643bc7dafc5e6643ab9004efec643aa0b23a1bc643a33440b3fc6437c31ca19966437bab88801a64368805d82326435a1be2b1be643534f98f812643188f9047086430105bb78ce642e08eb40b72642cca3246976642cc3002c0a0642aa5fe205826425ba2cf71fc6425a9630aff264239f56d3f2a64235e371c5a66422ffaf07efc64220d1002cb4641dcd9479abe641c2947da7c06419ea93ebad864170cfcd005c6414271cebea2) else (0x6497d0ac3af9464937ff15a70a6490b6f08f396648fec5e61846648eba04ba176648d031f3d6dc648bab34caab26489bd1afee986486537c3c5b064846eb4e9fee64834080e2f4a6481c7200f8fe64806623b94c6647f2191f3eec647ad184cc5786479c7991e8066475d397904d264719c21b5496647149fd511de646fab72fddec646e1fa31876c646ce10013c80646c92e87c9226466378f79e8e64650db5c40666464c9a4d31ce6462abdd7abb8645a1a18623106458ad0a117626455cc331f1aa6455bb3dc409a644e75bb2e226)) else (if n < 363 then (0x64df3cb71c83864dde7173489e64dca4ba7aee264d72200412c064d5c2e3758ae64d4458b9070c64d01a571233c64ce025220b2864cd4d93106ca64c8df74b64a264c7094f44bc464c554fc0afbe64be886a5d54464bcaa459f6b464bb2530f1b5464b74a41bf0e664b739746db5664b491271b6aa64b23590589f064b1d114666bc64b0cf6d4d53664ad7a93a036664ac2cff675ea64a8cbe310f1264a48f91c8bf064a33f7f0574464a30ecd9b22664a2ed2a2cf3464a2bdd78812c649e72d4c4da0649c622236b1864981ea593c56) else (0x6526379e211d86525d4f79e836651c6460b52826519c8d66f9c66519bec7908ec651925f569aa465177f8ac4850651768bef900065118f953ce8665105c7afcc086510084bd4e88650faf38b09e2650d406e6e546650cb63f59a38650b631d1bc58650b35f2154fa650336cbd179c6501cb7e2bdba65012dd967e346500fd3b30fde64ffd648260e464fd78c5f8f8c64f943753821064f81a1ca0b0064f6ea5f6917a64f401d02cbe064f2d92043ac864f1d0bef6b5c64eb9d76a841064e8d6d3260a864e8221f1d2cc64e219a1f6cca))) else (if n < 366 then (if n < 365 then (0x65607077c1c96655e202cfdc2a655d758c34442655b25f2a286a655aab6b5752a655a7eb472a8e655892b2962a265569d5dbe81c6551dc49bdbfc6550cd2b2975a6550305df1fd2654d59cfbbd046549e2a7832846546f51b8556a65442f632cb986543e4ffb79a46543b8ee9eaf065432f1996a5c653d81d412088653cee4b37356653b909c7d62a653860db5884065379a9c0d7ac65375008af57c6535e84fbc398653512b5230726533cfee3a07065335ef117832652edba048964652a955273fe4652a680ff417465293cbe23c72) else (0x65a3491b53da865a2a1db85e8065a0c3588e5f265a0873f4720a659aba9f075fa659910911553465945d27a5808659379d4270de65911438e346e658fd1006c308658f3d645df0e658ead37dc0f6658e306e92492658c658f2f4c46588749a4e8286588614b7c7de65875ddffdb7e658297792cda265821d99ebc2065815c680c71c658004d6ca9cc657e459c94102657944d614bd06576de3045252656c57f85ace2656c05bc19718656b2d81ef78665661edcfd88a6565bf30143fe6565b1a4c58e065635633bde586561db0c54dd4)) else (if n < 367 then (0x65de4586058cc65ddf3312d0bc65d7da5a4fe2865d72cde38b9a65d7165d6916065d5c168de21265d3f801080da65d3633e2240665d0c3705520465cf619bcc14465cc6ae2dde4265cc30b822e9e65cb37c6b909665c81b7ed671665c7c3051299665c60d7f40cac65c5d5654995865c1fd565c8be65bf2fb125eb065be7d456a6e265ba2960edc3c65b9253c040dc65b43e3f689c265b39e9cf95be65b11859204c465afe8be687d665af4527dd53065a94d8361ac665a8a83638a9665a888ecab1ae65a75fb29229e65a71736f3b30) else (0x66124a1638ee8660f3ee76db84660ec1f622ac6660e2791a5e4a6605affbfd106660459a793cca660400854d43e6603e634cb04e66026b93b83ee6602111e3e9146601518cc8bca65ff5658d577a65ff2bd093da065fedbd871a8c65fcaa729ee2665f9837de27d065f71d17a2c3a65f5b3a07024e65f5726df41fe65f463e9d1fb665f3cd6e8492065f3612413cea65f35993bf34065f0b85c90ff665ec8c1ece69065ebd3e1d7fbe65e998f499e5065e850483a0fa65e103da5eb9265e0adaf1c3bc65e0a9e64eed865de74d8aa6d4))))) else (if n < 376 then (if n < 372 then (if n < 370 then (if n < 369 then (0x665f28941a4b2665f25a02fb4c665e590dfbdb0665e33012a904665be3f602c9e665b65e3c757066599d706011a665912e0293a66659047efaf246654986ed68c066546821d514666542494112e06653bfc243cae6651b0943c6be66507c6d62298664f33eec9142664e6e84b3430664e63d7d975a6648c63201e60664679afe381466452f5f6094a664351dad93be663ea116ea63c663b414162d746630d95ec38a46630b7222644a662fdd7939622662ac7c4c2932662a8c17eb416661d15305f77e661347ed115f666124ab70cba2) else (0x66af9625894a866adb042b6a9466acc86e3f57e66a9710fe542e66a88f8c0541e66a6ee1e4f5b666a5fc097fc3866a5879f2d3b866a550270fd8066a0dacba20d0669eb2426e914669ac25ed0e66669aa69a244386698acdab86d06694c1a483f2866902750953ba668a0772c809c6688c2516fd50668556c7cf78a667f2a0565c54667d233f6b2f8667caa68e247a66797bec827046678e2bba22cc6672b43dc39d46670dba52caa0666e765cdb71e666a99ad2f0a26669e8068ab0e666825e1796bc6667b8734a8fc666687a254c1a)) else (if n < 371 then (0x66f57842a44ce66f05096137dc66ef5b66c2fa466ed87b6f605a66ecf6f0845d866e927f6112a866e7ad95e3a1a66e311de9257266e2405dd032066dfa8987e3cc66dd3a75e6ec466d8f91ae594866d8961988ad666d71bcd6000866d6c79e3828866d5cd7c47a3a66d58e1563f4666d323f91047466d2226f7f05866d1e69feec9466cf89cb6855a66cf2e19e259866cead2c8103066c9f02e3cf8666c5d468a9fe066c5a1076e64666c4c926f338666c45d536440a66c27032e43da66c0d37393f8866b99872a6ec866b30f93f1472) else (0x673089439cc0067307277d13b0672da2f1cba08672cdcc519dd2672cd2cf17d1c672c5d165760c672b9f7666a8e672a1f3279d94672a15862125867279f5a14f38672668781930a671e97206e5e8671c0e7f33fea671b0fa0616dc6719391254b32671422145bb90671087ba3dae2670f91273d3c0670f89c19f2ea670ccfcbe2dbc670c6d79bc96a670c5bac11d04670c2d4d60892670bee3de2f44670a1bff5bdf867050b71c0b5267043913f711067016b37beab666ff279359d1666fe299abb51e66fca7a21f79866fc9bfde4058))) else (if n < 374 then (if n < 373 then (0x6773eef62819a67712024760286770d00254940676e18305651a676ac333b103c6768a258867b46767c336a9a4a676621c8f3be26764d537eea7c6764674a3284a6761ae1c61bc6676088b2a864c675cfb7b8a2a4675c548bed7f0675b1c7a08c08675974db2f0866756f36fd683a67565fa04c4126753f03269020675339730b71667531b38076fa674fd7e5f5100674eae8d5d9f0674a540194bf66749e82e05c7a6749104d8a9ba6748f8089990a6742edeb1071c673b1670d6354673a4e618bb4c6738e3d8b15c667361b3b7052a) else (0x67bf909f0cb4867be1094fd20667bd00c0bc94267ba493323eba67b6298f8ea9c67b513e498ee667b1d048d71ca67af88c0deb4e67af7db0a2d3a67aefc312068467a97f2dd0e6067a8c4a390d3267a829b2a43e667a61357d81f667a4ffd5d8cd267a4c94e6e4f267a417a7c9f5e67a36270cd01067a33e2089c2c67a03af81d8e2679e99acb32286795bc723d2106790bb5f59b68678f40b856bca678ef5625d2f4678a551df130467895a8d2987667892bf7bda18677e1c1313926677a45ce1adcc6779851377dd6677693a3bacf4)) else (if n < 375 then (0x680ab0cfabbc2680a57ad653366807fe08db0a668066e307acbe6800851033eb467ffb50368eb267ff745ff7e6267fe8bdff651267fe4c7f91d7267fdc74ee955667fda54161f9667fc7e5abcddc67fc669dec45e67f38f7aefc1467f2b7b74fee467edd7ea338f067ec733ba9b1e67eb7b8581a5a67e7ae902d13c67e3e990366ce67ded3dbbf9de67deac800f65667db110281f8067d909689c2e867d5b3a672d5467d231193924c67d15363c34ae67cb0e2194a7a67c7b6fb2139267c43fce04d0c67c19e865965067c04d7d1f8a6) else (0x68549376c49fe684cb3fe9c74268497ecce861c6846ee4fe666a68461e493cf646845387f13c9c6843e291ce6f86843798e3ff6a683f869ae1daa683ecd69535b8683b64a509f06683b4e16d6bfa683ab953f0f266835d3524589268350b01e257a68302f1fa4c5c682bc8babb440682b3c2474b4e682a3177d937c6822dd732104268206bcc07eaa681cf70a617aa681bdce8cd4aa681b2f0269b60681a7974c5d9c68159844debd268132eda55efc681206e25a1da6810b43f45c6c680e765b683f4680d5fc830436680acb202dfb2)))) else (if n < 380 then (if n < 378 then (if n < 377 then (0x689d08698f268689c212f510ec6897d324b3dae689724d9d971e689604b1f2ece6895ed6c459986893b7f02ec5068932cd5e8fda68905874d5df4688d4e0b9b56c688d0795d29c0688c19dbcc25e688aca5c2fc12688792c5f73886883ea817acf06883e52c572e268826dc0374a8688080e666b6e6880041d1cf0a687c26798991e687b3780d1f226870dd538ae64686f1007d711c686c62d21a236686c46f1907b86866091ec056a686165ec87838685ec8969082a685d91dffcbae6857cdf8d38226855cc4bdfff26854a54b4ab0e) else (0x68d99e9fd5f8e68d53b1257af668d518ff7390c68d320b87b9d668d0db51bf1f868ce2a4f02aae68c7bc3973a9668c73fab1abc668c69c6da3f8a68c686076ccdc68c54b42aa0f668c35b504745868c1db0b2d65e68b764a4ee54468b405e9a1ad668b13bc8c4bbe68b09127fb3d668afe748746a868ae426cb1b6268ae40dd3736a68ad0ad017a3c68aabc93c1c4e68a89277fb77668a7fbc6b72ca68a66bc14b79268a3a83823ac468a3a279775d068a30e429167c68a1d6c1182d268a01707ddada689fb86d48d48689da14e242a0)) else (if n < 379 then (0x6922c62d3c8f2692271c1e3c1869218d70b486c6920aeadf6174691f4f8cd6ff4691d03590821a6918bafba69ec69149bd5b5d426911d5742f18669115e41a2ab469104b9efa07c690f5122bcfa0690ce5d6cd246690a5578d65da690584df5c3706905835678470690170e68aaba68fc6f32408c268fb62cb35b1268f462442ee0868f4018f3163268f23a90393cc68ee5eac7833868e9347be6b5068e8dc5d5a7ca68e818a7c6fd468e78136b362268e55672d19e868e30a4aa7e4c68ddbf4e0be8068db1e4de708468dae2efa2e90) else (0x69666647ef8886965e571e80ee6964e01e24de069639a46439d66958d66932d4869577ab1bcf68695777e08b4aa6957671339f1a695040577a8ac694feb4a20e18694ea94f88ea6694b235b2f7e4694af9c736ed069495c58ee0426948a5058d4ba6948004e394c06942cbd64d4d06941bf1d943a6693afd9f8ad426938ee718375269384338af6ac6937df76d9428693685850d9e669356cfce825a6932e14d04b506932aa3d84e926930ca3dc4762692c97b302336692c0101bde8a692ace15a85b46928a077837dc6926819062184))) else (if n < 382 then (if n < 381 then (0x69acfa60bfcec69ac7b211274a69abae2fd283469a9a39f34f9a69a93f2950a4069a879c57f17269a4acb34e370699b06323d4246998ddbd68b2e69965b270a6b06994bc7d3af2c699324f73873c698e4b313fb3a698e0bca5c046698cea34e9702698b70d4160b6698a42a00f0126988c7fefc3b26988470cf120069864ff16ff486982b5dd639d46980bfd2dfb2c697f688a6dcbc697ec4f6977ba697e8bef41248697a637cba85e697a0c4c78d906978cc2815e30697692af653aa69704727ef524696f3fe50329a6968f86a98d00) else (0x69f15fbed465469f0aee61f29c69ed7bf8cafb669e7efea5a45469e4635ce19b869e40b56d8a7e69e332053d5dc69e0a869b848e69dea0f94173269dda6859a16c69d97c5b697ee69d90f96cde4269d8f8656ac2c69d6f69c70fe669d6ee385766a69d68ff2bdae069d5a7dee497c69d11fd69f36669cf305f5807c69ce39e9e8e6e69cab0dd6ab4269c6241a74ccc69c5e04929a6669c56b4b44fb469c07d7ba456269be410ff099069b8f61734f6669b8e521d9e5669b6044ae789e69b50314a3dca69b3e7740027c69b0a471f420e)) else (if n < 383 then (0x6a2db13e554d66a2c3128210b46a2211c06ec746a20005fe9af26a1fb43e41b1c6a1c53ba964646a1c4f84fc00a6a15d003821ae6a1380297e0806a12d4024f0d26a116103157a26a106b61cb88c6a0f7124ce93a6a0e7a6bb940e6a0e4a680fdde6a0aeb2ddfe0a6a0a18e2efeb86a0a16ba9a65e6a06b4d79c8526a05cbbed73146a058cbbb69b86a0409d377e646a0265e2fdd7a6a01ca0f91dce69fc89043337869fba5217651069fb99fae3f9269f982ae4779c69f4f533f3c1c69f3c53e0a00669f2fbe7e3e2069f2890eee746) else (0x6a8bb0f8964226a8945aa122ec6a87b9da2cc6c6a838bd68cb7a6a835a40e5dea6a829e99e31266a7ea8977e4026a7c9d5c3accc6a7843bb36b6c6a774577f61e46a74f0a7cb74e6a700a1e8bfa06a6f2969c8aea6a697f8eb6b5e6a64abbc7cb206a6437e1b75406a63c7bbf26686a62e040c854c6a5f0d6655a2e6a5881372303c6a55e6f03b0626a49a50dbf3846a492d129a8a86a47f4ab613606a47063cb88666a45cc4dcfb126a4559b27ee746a44c4ca585bc6a407d8a3efe86a39084faa98a6a35e2d2b73066a322f7f54972)))))))) else (if n < 448 then (if n < 416 then (if n < 400 then (if n < 392 then (if n < 388 then (if n < 386 then (if n < 385 then (0x6af77f1f3168e6af3cbcbcecfa6af0a64edb6766ae93114470186ae4e9d42da446ae454ec0718c6ae3e250b64ee6ae2a861cd79a6ae1b9f324ca06ae0818beb7586ae00990c6c7c6ad3c7ae4af9e6ad12d6762fc46acaa138305d26ac6ce5dbdab46ac5e6e2939986ac576bcceac06ac502e2094e06ac02f0fcf4a26aba8534bd5166ab9a47ffa0606ab4bdf6ba8b26ab269268fe1c6ab16ae34f4946aad11424b3346aab060707bfe6aa71004a2eda6aa6545da02166aa622c7f94866aa1f4c4593946aa068f473d146a9dfda5efbde) else (0x6b37258f978ba6b36b2b6a21e06b35e9607bffa6b34b96a923e46b302bf03e8646b2e14a3a206e6b2e097d0faf06b2d259a52c886b27e48ef42326b2748bb882866b25a4cb0e19c6b2421e2cf6486b23e2dfaecec6b22f9c6e97ae6b1f97e3eb9a26b1f95bb961486b1ec370a61f66b1b6436762226b1b3432ccbf26b1a3d79b76c66b19433cba7746b184d9b7085e6b16da9c36f2e6b162e7507f806b13de9b03e526b0d5f1989ff66b0d5ae3efb9c6b09fa60444e46b09ae3e9c50e6b079cde1738c6afd7d7664f4c6afbfd6030b2a)) else (if n < 387 then (0x6b790a2c91df26b75c72a85d846b74ab89e22366b73aa539e7626b70c97cac1aa6b70b8875109a6b6b6d8e956706b693122e1a9e6b6443534104c6b63ce555c59a6b638a84113346b5efdc11b4be6b5b74b49d1926b5a7e3f2df846b588ec7e6c9a6b5406bfa16846b531eabc85206b52c0662e9966b52b8021501a6b50b6391b3d46b509f07b81be6b5032431c8126b4c0818ebe946b4b0da5448ce6b490634cdb726b467c9948a246b45a347ad5826b454b41a46486b41beb42bbac6b3c32a5bb04a6b38ffb866d646b384edfb19ac) else (0x6bc0b633ed3006bba6eb982d666bb9677696adc6bb31bef20c566bb0e276701d06bafa2520d2706baf4b21cb7a26bab22af44db86baae9a7ee8466baa4614183446ba8eecba64d46ba6f8c12262c6ba35ead160b86ba1679194e006ba0e69f89c4e6b9f6bfe76fee6b9e3dca6ff4a6b9cc4699c8fe6b9ba2d429fba6b9b636d464c66b9689a74d8c46b94f2214b0d46b9353777b9506b90d0e11d4d26b8ea86c48bdc6b8501eb37c906b8134d906e8e6b806f75355c06b800aff510666b7e006eb37cc6b7d337d738b66b7cb43dc6314))) else (if n < 390 then (if n < 389 then (0x6c032d0e23e7c6c010e27028246bfee088dda4c6bfdad9cc81766bfd16eb83cca6bf8e460c189e6bf704610116e6bf6cd51814b06bf441a19dda66bf329197861a6bf1cf27acbd86bf16b65d69546bf0c02d028ae6beeb0fefb2be6be7ef80f1c5a6be6e2c838b306be1ae504cb406be10998f8b466be0524597fbe6bdeb4d74f1306bde8b435681c6bdb054efd15a6bd9c354651e86bd96e470b7546bd2478b4c0e66bd236bdfab566bd233ecc90986bd0d835532b86bc614584262a6bc4ce80612206bc3c92c9df126bc3485696778) else (0x6c4ecbaee31706c4e90509ef7c6c4bef507a1806c46a453de1b46c44582bb46186c422d67d29de6c4195f6bf02c6c40d2412b8366c407a229f4b06c3b4ff20dcc86c37740e4cc346c35ad0f549ce6c354c5a571f86c2e4bd3504ee6c2d3f6c4573e6c283db7fb5466c242b480db906c2429bf29c906c1f5925afa266c1cc8c7b8dba6c1a5d7bc90606c1962ff8bf846c18505ce354c6c17d92a56e7a6c1512c8d02be6c10f3a2df6146c0cab457dde66c0a5f11af00c6c08fff08fe8c6c08212dd17946c073cdca23e86c06e8714970e)) else (if n < 391 then (0x6c8c0d5061d606c89f6313d2b86c899796a85266c87d7dd6dd2e6c86a05bf49846c860c250ea306c8606666253c6c8342dd3a86e6c81b2d7ced366c811c268a88a6c7ef20ac43b26c7ca3ce6e5c46c7b6dc14ec966c7b6c31d449e6c79c756119586c791d768ac2a6c7872d5c14426c75a8b4e452a6c7249f997abc6c67d393589a26c66534e3eba86c64635bdbf0a6c632897193246c631230e20766c626ef36b43a6c61f2651256a6c5b844f835526c58d34cc6e086c568de60a62a6c54959f126f46c54738c2e50a6c500ffeb0072) else (0x6cd509533b4f26cd3e252a600e6cd1e0a5b27de6ccc1cbe894526ccae607f57d66cc848b1fe7c86cc3a57fc5a966cbd67acf58486cbd4bcc6bdca6cba9e96aeee46cb8d14afb19c6cae771db40de6cad8824fc6e26ca9aa81690f66ca92db81f4926ca740de4eb586ca5c9722ed1e6ca5c41d0b3106ca21bd88ec786c9ee442563ee6c9d94c2b9da26c9ca708b36406c9c6092eaa946c995629b020c6c9681c89d0266c95f6ae573b06c93c132406686c93a9ec931326c9289c4ac8e26c91db79d22526c8d8d6f34f146c8ca634f6d98)))) else (if n < 396 then (if n < 394 then (if n < 393 then (0x6d1ee37e5804e6d1c4ed655bca6d1b38431dc0c6d18fa5f403946d17a7bc2be266d167fc4301046d141659a742e6d0f3529c02646d0e7f9c1c4a06d0dd1b5b8b566d0cb794248566d0942d27e1566d06d12b64fbe6cff7d26acc846cfe727a114b26cfde5e3cabc06cf97f7ee13a46cf4a39ca3a866cf3db4c4076e6ceef54a950da6cee6087af4066cee49f97c0fa6ceae13532a486cea2803a42566ce63510460966ce5cc0cb79086ce4761f723646ce390554909c6ce2c04e9f9966ce02fd19d9e46cdcfa9fe98be6cd51b27c1602) else (0x6d6961216675a6d6810182c9b06d656ed0812f46d61f7a364c6e6d5ea07cf15866d585b3ac2b526d577d854cdb46d53faf8132ac6d50a535e9d186d4e9d9c040806d4b021e769aa6d4adac2c66226d45c50e4f9326d42000e58ec46d3e3319045a66d3d3b62dc4e26d3bd6b4527106d36f6e73611c6d361f23963ec6d2d480099ba26d2d3043c92246d2c095d2406a6d2be74f9caaa6d2b621ef428e6d2b22be8faee6d2a3a3e8e19e6d29f99b1d14e6d29298e5214c6d23406e0b3426d21b095aaf5a6d1f56f120cca6d1efdceda43e)) else (if n < 395 then (0x6db31afacb30c6db0298b0e22a6daf68d06b2346dab928b726da6da082a6c85e86da054115c78a6d9f598094cfc6d9ab93c28d0c6d9a6de62f4366d98f33f2c4986d93f22c48df06d8b14f1d2dd86d8973a66871e6d86707dfc3d46d864c2db8ff06d8596f6bc0a26d84e55017b0e6d84aec8ad32e6d839b46ade0a6d8184ebe1c1a6d80e9faf52ce6d802f70b51a06d7ab26d6597c6d7a30ede32c66d7a25dda74b26d77de55aee366d749ab9ed11a6d73850ef75646d6f656b621466d6cadddc96be6d6b9e0988dfa6d6a1dff794b8) else (0x6df3936315ad66df0cac5d4a3a6def603cfa4b46dee982dafcac6de6c0b3758e46de0b695ec6f66de09e50fb6466ddfc670803866ddf5a9cf140a6ddb0011286106dd9d6b890f006dd693667e9066dd6752b7a8ea6dd5be6c1cfe06dd34efe39bee6dd2bb2eaf7c66dd039c356f7a6dce92247d3f86dcd5a12988106dccb322fbd5c6dc925ebdd9b46dc800822443a6dc54754537b66dc4d966975846dc38cd59241e6dc1eb67dc5b66dc10c45ff84c6dbeeb6ad4fc46dbb966e2fae66db8de9c316c06db88e7a0ffd86db5bfa85de66))) else (if n < 398 then (if n < 397 then (0x6e2d12a0a1fa86e2d06fc668686e2b8503caae26e2a870b2c2ea6e284366c754a6e25758a8eef06e24a32cc54ae6e1f929f2a2086e1dc060a30bc6e1d81512576e6e1d52f2742fc6e1d4124c96966e1cded2a32446e1a24dce6d166e1a1d7748c406e1926e44851e6e158c8a2a4706e10758c314ce6e0e9efe249246e0da01f520166e0b177e17a186e0346266ccf66e020f44710c86dff991864da86dff8f6c0c26c6dfe0f281f5726dfd51882e9f46dfcdbcf6e2e46dfcd1d96c22e6dfc0bacba5f86df93c26b4c506df9255ae9400) else (0x6e769f0a94b8e6e70162bdf1386e68db2af20786e673e6ba1c266e65514b21bf66e64e57792c7a6e640d97179ba6e63da35dc0206e5fbe704907a6e5b017204fd06e5a8084a3a686e5a24d31daa66e57c7fe9736c6e578c2f06fa86e568aa575b8c6e542089220ba6e53e1223e5c66e52e7004dd786e5292d125ff86e511884fd52a6e50b583a06b86e4c74289f13c6e4a060607c346e476e40b5ce06e469cbff3a8e6e420108a25e66e4086a874d586e3cb7ae01a286e3c26e78ffa66e3a5337c305c6e395e08728246e34365be1b32)) else (if n < 399 then (0x6ec326fc313e66ec1f62b3b7046ec188bd0c9446ebfc697fb4f26ebf14f156f5e6ebb3841aa8e26eb8d2f9595606eb6fa60c262c6eb0cbe2e3d346eb032b2038fc6ead0435a3b866eac8b5f1ad086eaa8499203ac6ea457d6b68766ea0ec4d162b06e9fa72bbdf646e99874df0c466e94ecfa020d86e9101c3cd9306e8f080461bc86e8eec3fb519a6e8afc5c176ec6e88d3d2e3f306e845e77762806e8426ff58c486e83b295063c86e82c08036a4a6e811f1280be26e803d8ea0bd26e7ce63046a826e7bfe5bcf56c6e7a1878fcb58) else (0x6f1763e77945e6f1666b174a0a6f0c996e268826eff22869abea6efee6d9c36ce6ef9d1254c9de6ef8f77c5fbb66ef8d53fc275c6eee6d5d2328c6eeb0d879b9c46ee65cc3acc426ee47f3f256b66ee334eea27ec6ee0e86c841a06edb4ac6ac8a66edb4019d2bd06eda7aafbcebe6ed9323123d686ed7fe0a499426ed5eedc423526ed58a0a74d206ed5467cb0eba6ed5162faf7406ed0aa1f8b0dc6ed09bbe5cc5a6ed0112e25ee66ece48babea906ecdcaa8833626ecb7b9d5b6fc6ecb55908a2506eca88fe564b46eca860a6bb4e))))) else (if n < 408 then (if n < 404 then (if n < 402 then (if n < 401 then (0x6f4b39c5db92c6f4904b8371286f4900ef69c446f48aac42746e6f415e564bf066f4015a9ec1b06f3ddabcae0426f3d227fb79706f38f641f500a6f36550ac6cc06f364d7a723166f35e130016e06f354ab4b404a6f343c3091e026f33fafe15db26f329186e33c66f302b20a38306f2d042be71da6f2ad2c6145746f2a82cdf22606f2a5845b08866f285d11bd4366f279d80476ec6f27430acdc126f25c869bafb26f25ae1938bc26f2554f6f23366f23fea288efa6f1b870ce01b66f1aeca86353a6f1a6fb71847c6f1764884d118) else (0x6f829767924d06f824eebf3d626f8125b1dae526f8106684d56a6f80611b2453a6f7a6976a8ad06f79c5e01d82a6f78964565b3c6f7610018ca426f75705f1d63e6f70896281f246f6f853d983c46f6b31591b91e6f6a7eed601506f67b148297426f63d9393c6a86f63a11f453546f61eb997366a6f61931faf8ea6f5e76d7ccf6a6f5d7de6631626f5d43bba81be6f5a4d02b9ebc6f58eb2e30dfc6f564b6063bfa6f55b69d7df266f53ed35a7dee6f5298411cea06f5281c04d4666f51d444361d86f4bbb6d58f446f4b691880734)) else (if n < 403 then (0x6fc7d3923122c6fc6586ac81a86fc3fcf9c07206fc3ef6e71c026fc38fc1887766fbe811c9687a6fbda8e26c8e86fbd56a62b31e6fb2d06e40dae6fb069c8714306fab6901f1efe6fa9a9c7bb6346fa85236798e46fa791049a3e06fa717255925e6fa250be884826fa14d53098226fa13a04377d86f9d490f56b3c6f9b7e2ff3b6e6f9b0166a9f0a6f9a713a280f26f99dd9e19cf86f989a65a2b926f9634ca5ef226f955176e07f86f909e0d70acc6f8ef3ff7ea066f89275f3edf66f88eb45f7a0e6f870cc3001806f86658332258) else (0x700071e06238e6fff468e91e8c6fff194c1201c6ffad2fe3d69c6ff64fad6e7ce6ff5deb04bf906ff49be962f8e6ff3c64ec9c686ff25e95d6a846ff21402788546ff14dc32d7c06fee1e02089d66fecc0534ecaa6fec2cca73f786fe67f84ef5a46fe5f5afe75106fe5c99ece65c6fe57f3b594686fe2b98300a966fdfcbf702d7c6fdc54ceca2fc6fd97e409402e6fd8e1735c8a66fd7d254c84046fd31140c77e46fd11bebefd5e6fcf2fea135726fcf03332ead66fce88abe37966fcc391251bbe6fcb8e71883d66fc93e26c436a))) else (if n < 406 then (if n < 405 then (0x704794fc8f33670418c7f68d347040d7cb5ff58703e1127ddbf07037dddf8f4a47036d57e425387035acce594207032c43f1ce8670319481e550070306b294ddf0702c35d88d0747029d8565ff1c7028b16355022702880c51e1cc7027e3205a246702677d2b4864701e78ac70b06701e4b816a3a8701cf85f2c5c8701c6e3017aba7019ff65d561e7019a652b117870195223893f870181f094917a701245df8d00070122f13c17b0701088a91c55c700fefd6f5714700fe5c81663a700d4a3dd0d7e7003d9a6e77ca7003770064e28) else (0x70918ff8f23aa708d4c7c4f4e8708b3bc9c12607086f0c6fded47086c174590cc70869fd0eadda70866f1f808bc70851f0cbd4107080e2bb750ee707d819f1ea16707c340ae5c9a7078df3138aca7077dd8a1f9447077790e2d61070751d776a9567072752a184aa7072645cc6f1a706e896d944ac706d0458e694c706b263428abc706459a27b0427062a54f4143c7060cf29cfb5e705c610b75936705bac4c654d87059944773cc470556912f58f47053ebbb1075270528c9e44d40704d09e40b11e704bc78751762704a71e7697c8)) else (if n < 407 then (0x70db38e357dda70d3f360c1f6670d3e26b66e5670d101947489e70cf948623cf070c702c10b44870c4e4f9b2e3270c4a0e8c1f9a70c3770f0c17270bd1bb6096de70bccd9e7238070bb8efb6d89470ba032b8821470b864a134e2270b8127cd0b6a70b3db06f5b2e70afe705677fa70aedd19b9a8870aa8d0c9211470a9487accb3a70a7e77e7670270a66e1da30b670a53fe99c01270a35b2249a50709ff18387168709e0369bb54e709cab7f48924709af499cbe8a7099c240247ba7098f7adf6c6a70962ead2b8f67091ddf24b06c) else (0x711587819a15e7112a1a1b5fa4710fc40a9a528710d8556ab840710be10a0c5427107a18e8334c7106aeef7e1047106506769a5a71060f47b20d67104053b7b00e7103f4718ee0470ff08a065a7e70fceb9e59f6070fce46c3f68a70fba5b34548e70f99e42ce73270f825a5818f870f479a4f67ee70f40ce05ae4270f32698addce70f1f3e5fdfe670f1eb81e466a70ef7b5a7ac0470ef0dec4be4470eef59e3701470ede6c389a1a70e9373375e6e70e71d053de3c70e3bd2fb657470e2b8deb098670e0dd92b6a6670db7ac531562)))) else (if n < 412 then (if n < 410 then (if n < 409 then (0x7167f9569abd87165a71d6b0f07160c9975cb1271609cf07d0f87156eeac92ae87156cc256e3f471562c310a2947153fb80fbf48715265b0d79347150a0b166e24714d2cc8e1972714d24d595658714adb8ea25fc7148ae87e24d6713c2e5e7b45c713bd5d9aa588713afda976af2713959f68cdcc71374cce8900a713323683fef8713283611b89c712dd14bdc0d2712a988b9faa8712977b54640e7127a5f3b945471252a168bfd67121b22129852711d632c8ad7a711b302c171d47116974470f9271160a97509f27115a9003aa38) else (0x719f1639694d4719dcad28ac56719d9be370126719b9447ec3427199998684be87198cc8466fdc7198171c0a9ca7197c9f86cad471974850ef4bc71943b8f116a2718fedf15874e718a26b355aea71882486d1bcc7185b6643a6c471855f15679d0718498fa1f82a71847cd843b5e71846834cfce8717f629f030ac717f5dea146a0717d5e8b93f4a717c362f6f298717b9fe763c74717a628e42494717a0aafe2a2e7175748c1f05071710eb55d31a7170e439c8062716efa7fda4d8716ec431c2dc0716e676b5f44c716a6d78e28c4)) else (if n < 411 then (0x71f1b093dac9671f10dbead3a071eca75aa212271e843d8c8ec871e7417b4c77071e73ff26887071e3b7b18f9c871e3925f29b5471df2dd2915de71dd7a32266b671d6d94570c0671d5aa75cc98871d54ebd6b51c71d2ad7a135ce71caf117d6f5071c846611673a71c6035094bfe71c38b8eb4edc71c36c796ff4671c151a72d21671c120118648671bf7be9fc28071bc9f8b9329071b778441087871b4d79a6550471b46a2c3674471b2ec1cd737871b22480e8adc71b11cd940a2c71ac3e8dbc86871a6ae422342271a4dee114338) else (0x724ab5068910072469cba151e072435c928a49c7242e1d881232723a952d789a27239c0ba331f672387f2528054723661800322272353ac3446c672334ae4fd85e7232d10c44b04722edbe490e52722cb663272d07229bcea298c0722488723d8d07223233fc0a267222aba294dbe7220c6b94eaa6721e283a02d28721c1c571158a72149de8f4f5072133f220483c7210ec8a6df68720ec9155bcfa720d51264227c720ba39868676720904a0fbe4c71ffcecfa5c1471fda5ab5a79a71f9dc0b4400671f962e5029b271f7f636aca3c))) else (if n < 414 then (if n < 413 then (0x728dc2136e848728d006f7681a728c7918d2874728b689f3ed16728b3bbfb1094728afbc540e40728a240c09ada7286c7e68c9c47286694f3e770727c5d0ed3a3e727ae0eef6d467279fb0aa84be727817c2faab07276fed18e97a7276fdab68ffc72759c6c1ce887274dca4fb35a72738c1173c9a7270d0e8deafe726ee110713de726a03a8e16007268507b41e5c725ea57de229c725bc8e869190725b302dd352c725a88c40623072572fef4804a72543dab675ea72540bceb28e8725222d9248ba7250e6aa08ffa724bba0edd42c) else (0x72eb41f414f8672ea53e9bbde472e111a1cf62a72de469daf4dc72de42840b7f672dd61bd6691072dc68529de3872d8ab0df845c72d56c030fd6672d4b883d422072cce0cab232a72ca486b587a272c86289b2e8e72c5d9c74ef8e72c2f5631959c72bee4f7e4cf872bbe3e916c4e72b84c8eadee072b6a01db6fba72b373633d03272a951304947272a37a41ce60c729ffdabe0d90729c967665e4a729b72e4d00b2729a845357444729830c7008b672968f95a92c4729407761edf272902a7e8093c728fc3aad61e2728fa8d36f236)) else (if n < 415 then (0x7332d673e3e7a733010125d2be732e8d66acf747329b147517607327a88f0ade673277424b7a9e732418537343c7321e5bad670e731dadfef5ee8731abad35f34873195941de6647318aae65517673157bf995498731201aa8e16e730f3eeb2ada6730e26630561a730c104cb383e7309ae48882be7309a13ecb0847308404a006d87305cf10c77bc7302ecca7ec5a7302952c0d98872fef80e2386e72fe5a0eb990272fc46496963a72fc06e285b4672f9e2baa32f872f602988a15a72f53cc56e48072ee9a379076472edb46d6749c) else (0x736ef03ff2b88736b9e337773873686874f1994736864ba5f8fa7361b44b9ecd2736058d8e7fe8735fe09341d44735e1f10316ac735d2ab15f9de735741505e39a7355fac06eca473557b30a8c7e7351c6ba7c3a07350ee69d28667350be0e36a787350aa58e19ce734c7f5503642734c2426772c47349491cdd4ee73483cb5d273e734668586cf207345f47da79407342f581d26987341ace72d9aa7340433bb47ec733e24ab3a538733a566f3ca267336028ec0eea7335d46d955967335cc097bc1a7335c9f9eed6c7335b9d23d8d8)))))) else (if n < 432 then (if n < 424 then (if n < 420 then (if n < 418 then (if n < 417 then (0x73a370c836e7273a2d526fad2e739e4026c786e739cb0215bd36739c69c82fd88739b611bea4607399ef54513b27399d2442ae2e7396697b6149e7394ac971f712739094961a7d4738ed668482c6738e3c03cb64a738ccefd7e818738b8638fb64c7382d0dce59a27382839cf62de73825b9013ac2738189a2ef0c8737f60a568f0a737e379673c78737e0f7a6f076737d94edc710c737d6c3cf843a737bcd127004673768199105527375c81295a4e7370ccceb67f673704f68f87ee736f7eaf50e9c736f70d5bb50a736f01f5c04dc) else (0x73daef6886d5e73d84915f8dca73d7abdcd136873d34a03fbdb473d26d03074b873cf79d77091873cefd7eb598473ce108eaf98c73ca095f0806c73c92a9c4997473c8856e896e273c7cb7b2a7f473c3d3a419d1473c3768f150a073c1a397840ae73c136e9fa1ec73c0c6bbbbd1e73b9e18be33ee73b9da2ff62b473b98ce88963473b8c78d4d87c73b76e0428f2873b17f122a02673af032b2c2c873aea7362013273ad870e398e273aa32549416873a73358beec073a6bf7df98e073a6281b88a7273a4dd544710c73a494e035526)) else (if n < 419 then (0x7427b4ddb18567424401c0b156741d3df95f7d27419e69b0568274196fc39e4b27418c31642d2474186f52925e07410bf83c89c874103bc2babba740fc618ffef0740fa0e630a86740ed895cd76e740b51bf6214674094743090fa74083264c41ac7405254d3125673fd7a6edd6f673fc8e81a629273f8bc45ce0ac73f7eb10f838073f5cea31125473f39f4982fe473f3451bc350873f018714e60273f0069cc84f273eedf9c3300e73ecddef3f7de73ea92aa58e7873e71a081645273e4e78c6612873e02af2ea8ca73db8cb1baae6) else (0x745f6fc336f4c745f65c2f7fb8745e81c8b5896745c636253a7c74593062915a6745838ac694e27455764f134ec74542a1e2603474517e7802a0c744f409425194744d2a2a85a707449490c8cd0a744706a6b106a7446e49929aaa7446a32b5d96c74465f688128e744620081caee744537881b19e7444f6e4aa14e7443822090c24743e3db798342743caddf37f5a743ba0e58bf3c7434db47b89207431f12d8e1bc7430d07a86f36742ff07925a74742f13a33442e742e42de81b0874293bc13332c7428ceff45b567427e478c14bc))) else (if n < 422 then (if n < 421 then (0x749bc97276fd6749bb505660f474992ad472a9c749925d7d673274991c07b3f1874959892e3a6c74952e37702c67492db9f3be3674929f12605d074915eedfd67074906bd8adc54748dc3ba31bb4748c81ebe216a74869b5315dfa74862273ed96c7483242d8520074823d72fffe274821cdd356a4747cf4ecf1c6e74799dc67e58674778b6a49978747510136bd50747358844fb52746ea008c84cc746e782d3b5a2746d671d0826a74680f4cbbb1c7466be87280907465ff68039aa7464302df148a7462bee453a5274622c11259c0) else (0x74dc3b4bf889874da7eb6c36d674d889ed718b074d693b7bcae674d4ad16748b474d41d92cba8474d2101b68dec74d13c9b50a0274d0675c3216674cf73a12848c74ceff9c63ad874cc1a4359b0474cb26d49b22a74ca8daec247474c89f6428f3074c68fd4ff6da74c4cfa8e9c6474c36aec3cf4074c071733f53074bfd8b5168da74baeffb0213474b56b2fbc43674b51b8ef267674ae47ad2ab1474a999d8e548274a68b1c5162074a67cea3eb0a74a272cfdd70074a1fe9c9af9c749fac123a32e749e98903ae0a749be744822ce)) else (if n < 423 then (0x7531c19865aec7530884ad3570753035c88046c752dabec6a58075289d68df016752236be8f8b075219fbc681dc751fc166499e4751e436ff9cf67517cf22f922e75177d6099e787511f0b0dfde2750f552a7c3ca750b5c2f1bd4c75097024d6e387505e7e3fdf907505e65b1a0907504e3fd9d9387504787af1be474fe2b6b1b3a274fc1a17b946074fbb3df796f674f999859d5d674f190b00b90674f17275078ea74efc6e8d984e74ee4c47c6bee74edb8783c7c674ed3240d73ca74eb370ce3f7a74e2fdcbb143a74e0449de07b6) else (0x7578db4a29c327577b34a477b07575221caaaa67571377bddf8a7570f1a6f7568756f1dd2af0ba756e1c56ae95e756dc9ec521607568bfa196b187567c8c0fee3075637cb47dfbc75630f464f1fc7560efd930802755ec0f234e56755cfe522f5e6755a5710e9f1e7559e6d1a2c94755724311cfa67555c8ba9930e75558d309eb3475552b91c2de275538e4fe1c18754848f5524c8754340b05454a7540e948a9f98753fa076524ae753a3bb98f488753a14f2a1f2c75387e9ab276e75383e6e566967535af9255f8875335ea3eee46)))) else (if n < 428 then (if n < 426 then (if n < 425 then (0x75b151fcbc27875aa2d05045b675a6423336d8275a2d0da01ed475a0803e2d6aa75a00300d11a8759eaf461593e759d0b7c86faa759b3ad82dbd275992c556a8b87598d3afc4a667597e379d3a8275963929d3d187595acb7043d2759431698251c75919c5421b8e758d65c281244758cd0da5a98c758c8ae5e97087588857f1a47c758780b8fb710758682a2a04be75852e7fcbc2875823bb52ec26757f88d21d662757f793a370cc757e63a4a3a40757e2d568c328757df0adad0aa757ae2baa098e757abbb9d607a7579a955b67c4) else (0x75f577f949ebe75f50230e4f0875f0ec25cf35275f03c380c8a075efedb6eca5c75eef8879c22475ecdc0ba469e75ec77443fa3675ec59164b66675eb9907e9c5a75ea0a4ec9d1e75e8c7f21036275e0cace051ac75dfa27fbafc075dd63cbcc2d875dd3558e5be475d77ed62bdc875d4b9bd7030e75d4a7e8ea1fe75ce20b96199c75cb8fa58078275c8017f30b8675c476cd972d675c3b2586224675c28f4ac6d5875c1bf2b0df7475ba046e2690875b4c3fe6173a75b484977dc4675b2d7ce09b9c75b2764e97ce475b1e9a137cb6)) else (if n < 427 then (0x763b03d47a14e763684566d1b67635f57116b827635e9f1f053a7634f101991ba76342c8c6412a763163fb01a0a76309a97b85e476305a37f4480762ad105e744e762796b7b38827626803370f92762625155b3b87625fcc21b95a7621eb333dad276202b7a032da761d935042b10761aacc13a95c761a1fd027bea76175bf1e47cc7617394bfef1e7613f4c5ecbb676132761822f2760cbf419484c7603f99e7cae27602fa2d8178476015a0d39c4276003faf9248475ff7c88b26b675fdcf948e75e75fc82adf4e8475f932276ebd4) else (0x76784105351be7675aec8391f0766eea7f34dee766d7f09da466766808c9a93f07663a80db446e7661ec0ca55a0765fdb5a17318765fcfaa3699a765f8d2b13cf4765d983382102765d649a5aaac765c5b9fd8f0676554f847d2f67653f38b8200a76514ac3ff316765047fe4104a764f74af75e2c764f397a1ee02764ef847a2db2764e3ec1282ae764dc1d92ebdc764d8ed0703c6764d3652df6987649ccb41cdb07647541d403c67645558f3d886764240545ac12764201f7ad8a4763efbec15efa763e4abcacd78763d6e0f9e8d4))) else (if n < 430 then (if n < 429 then (0x76b77b080d3e076b699f7331e676b65258242c876b56e83b50f276b397af2fb9276b2beafaa69276af16ae88c1076ac500b068a876a9f1490ba0676a98a155602476a8f8a8df7aa76a8e174cb14276a734e26700c76a424a8cbdf676a3e88f84a0e76a2b5eefd03876a105a639c0e769daa0bc958c769d4c3580d62769c22fb67e52769b5e64b153a769a9b3821ac07699e7542a1547694b047db54276917b8a0132876910d4b19a4276906da8aa63e76862ea2a891e767e7d1a53cc6767c90693c8ea767b773d5b31276787b2ff0162) else (0x76f749261a87076f70c3ef277c76f47b8a2102e76f3debce98a676f1a3ff73dac76ed4b7161f0276ec19357cd5e76ea2d33a057276e9b0d6019d876e985f57079676dfeffca043476def9ead059c76deecb7fec0276daf8c2a505076dae1f6d980076d97e662387a76d853efb831e76d3d5b2dd40876d38183b568876d2985c7cb7476d02f773a23876cfca4444ece76cedc54fc45876cebdc1ae6a676cc9b951b08676c8b977b2cba76c6664b7eefe76c42743a661476bd4e081548276bcbcad18a1076bc4a9c9682276bb935481300)) else (if n < 431 then (0x774596d1cc4207743fddc4d1ec7743aeace20227741d21803a0c773cbe0df53d0773975f5fdb06773894b2aaf427736095d8871477358cc376c8c7734fcaf6261e77331c52d617a772f7ef3f9f18772f1c4a48184772ae311a363a77292b352326477292adca60e0772847875dd7e7726cf6b9e65877251fbcc1dc4771b6f29ef38e771681207fa5477114cf6fb7ce770e85ad5a7fc770a0b58dd7d47707bd9cdbcaa7707a89b0d398770732267f2f07700fb0bf288876fe19c71602c76fbda133904076f99f729900476f961879cb98) else (0x779b539230628779a8f9549960779a219145b6a77988faf019b277987ee8aba167797315472c9a7794732c09f767793dc7ac5aca779175753afa277901ac0f7956778affa00560a77894e9d2a1587788abbff11e47782a8e9066b0777bcc735cb5e77775e55029367772be5fbdd30776d906af07b6776c619a7536e776a906ed4330776a7b142a2747768072d9811e7766c253345a877661b136668077631a85026e47760f03d8c7f4775cd9e78442a7757d65f8600877534a384cb08774dc188a9e86774bedd22f0287749be5b659fa))))) else (if n < 440 then (if n < 436 then (if n < 434 then (if n < 433 then (0x77d78a883b21c77d5c34e196e877d5ac321ca2477d44384fbeee77d361eac1e2277d30fc65db6a77d1a603ffaaa77d1a57ca594c77cae44ef47fa77c6232845f5c77c57f53e478e77c3b4317140c77c2a508745a077c1764d93b9477befbb28390477bcfcb5c2fd077ba6346c4c2477b900b34854e77b746a66512077b6d2cb9fb4077b5f1e358e8a77b3f4f783c6a77b39ced8229677b12bf6b88f677b00556aee9077ad122c7a65077aac08598d5477a897f4dfb0c77a7f9150048477a4231e2f6d877a19d1a77dda77a108dba5726) else (0x7821d245dc5b078214db0f6a5a78210c913f0d6781f02850800e781edf1ba7d70781caaf1d2f6278195d799263e7818786710b367818376906da4781811a6b70c07817e1b5cc68a78179dcbf1ae07813f5a542a987811e7bc93c30780e684e1385a780e23e23adce780deabed4af4780c3f69e26607808e40d16a1a7807e5706137c77fff973a05b477fdb6283d98677fd66b15892277fc76e666aac77f6362ce4dda77f0c92e0f03477ed785eb8ea477ed519a992ba77dfe2433fe3277df72d58991c77de9b11e9bec77d818ff966de)) else (if n < 435 then (0x78752f114f55c7873f3b6712e478730f5d69ca8786988345304c7869754160438786900d70dbb87868c95ef058078655445f192c78645403828d0785e1fd204c38785c261298ed0785b96e91eb0c78583adc647287857e4bebea3478554d51e9c64784c3b8950550784bea898d0be784ab5aa55dd27844f0b90a262784347c74871a7843352a7c50c78409c774baf87840276018fd67836ddb353dc678353d0cfc842783454dd0d2a0783107e0dd9f2783084cb2715e782de43d7b6327826de5399542782597b3877ae78232e5bb917c) else (0x78af38d89e6a278aca12df1aa878ac5e2fb2d6278a910b77243e78a80b5a5fa6c78a7b4f028b9a78a5cd76821f478a5b995b0b2078a515d9a460478a4a86b7584478a30e390efae789f9643ac82a789c7252c6148789b48a4f23f2789a950540808789a40d618a88789a0fcfd6dfe78985bd520f4a7897dc2b4dcb478959ba75f8587892a751c2d987892266461830788f3ca1c90e4788d19ef38722788c0bfeea31a7889c2b0c1d0e78898afe03c7678894da08a7e07888abe5bc73478844cab74788787d11aa876c8787cd6478b3ba))) else (if n < 438 then (if n < 437 then (0x78f0ccf97689a78f038ecd404e78edaac3a05ce78ed8ebe01a5878ecfdf7dc48a78eb1891f573878e7531a2a6d278e685638b62478e343aaa373a78e2cf261685c78e210584ede878de69c2fcf4678dca132ebb1e78db8926c299278d79b4c3c39078d30a5f1dbc078d046b54201278cf8afd2f01678ce102d518d478cd95373c5f878c7b24bd791078c55ac0f6a4478c4f04adc64278c2d7507f7e678c2ceec65e6a78c020d9fff9878c01535c485878bcfa95bec2678b8c81c17c5678b691917934278b31465979ca78b0702864dd8) else (0x7938b17ecb374793719a09e58a793615048aa147934995c568287934493a351407934078d27d7c7933784a6aeec79333061464567931ad01de312792bc28f490d67926a24c3c52e791fcdc3cdff0791e95b1e9408791cd8dbc20fe7917696a498207914d954d10067914602e8f9b27913c098586827913a6a814eae7913511dd5900791227c53e1f0790caddd67c967907a4a42f1227903aca501c1c78feb4b65d8d278fa2b1c1e5de78f8777bb36b678f4027b7d40078f3ebafb1bb078f3bec5c3f6278f1d68efdc0678f11c29ac208)) else (if n < 439 then (0x7989de59fe3de79860842be15c7985194a13186798517be39e50798309d6ed348797fbd831fbde797eba17a0f7e797a6165c1c4c7979260dde8dc797826969729279728c8d0fd94796f3af4f45ea796e7f4df1926796cf865b1660796c701a8d70c796a72198ef04796a04ab601447966dba8ad8107964abe6261a6796212e493a28795947d137534795935aa1da107958aea0570fc795434973a368794d3524f16cc794ca52f9e2187940df2447f1279407132f5a72793e20894da26793da8ec21dbe793c0adc99cfc793bc402dbaa6) else (0x79d633f26564479d34eb467d7479ce70acca03279cd1da08161279c44e79d647279c2eba56bc7c79c181f495e9479c0e6b35103679b8e48bce66c79b793bff2e4a79b6a6a7f0df479b6702e5d0b279b15122140f079ab9a770bdc279aac0f4631e279a8b55cbc8b479a7fdb90381a79a665e8cbd1679a5b911c3d3e79a5215596ada79a1512e15f5c79a015d337ce4799fe5244e5ae799e8a3a62780799c82a07cae879998eec64e9279981f90319f279975a5860a3e7995de3883d467991fc1b1b97a798fd9ee8835a798bce326bafe)))) else (if n < 444 then (if n < 442 then (if n < 441 then (0x7a3536e08b4ba7a2fc02970fb87a2e8b8fd98de7a29bef38e8f67a270d964083e7a24df24680387a21ca148a7fa7a1f3dddbebe27a19f557b086e7a195758469027a190550d57247a174392f663a7a12567ce25ac7a0b7897fa1a27a075bc9aeef87a063f3da1f867a0246a133db87a023c105dafa7a01671c845fc79fff2bb2f65479ffbf4f1265279f93fcd987f679f17cddbd44479ef41f29bc4079e7de143f32a79e35fd33fe8e79e0d710dbf8e79df850fc87da79dea83a4a36079dc8702e9e7679d834a6cdd8c79d6a2582fe2a) else (0x7a70787a35c7e7a704f8084a2c7a6bebb35f8667a677c9e906427a671bb157dd07a64eae0a05f27a6347cbac6f47a6331a5295487a611a8604aa07a608c3df0a367a6081a16fa687a5caa30ba9aa7a5966a4261987a58cf9b491067a5731280f4507a56dd5c27ba27a50ffd84deea7a50d1b7225967a50c95308c1a7a5080cdb31c07a4e98376a1cc7a4b0bfdd7b887a4763b95b4f07a45e6f817ca87a45c4fdaa33c7a446f7bf549a7a44517bd9aec7a43b9f1eb2967a42716e44a9e7a3a149143e747a362642953327a356c4fa3b3e)) else (if n < 443 then (0x7aa9d3b1d52c67aa9394d5864a7aa8cfaab21e87aa7c27ce568c7aa64f6d915667aa34eec90e9c7aa13885ec6807a9fbcab01e6c7a9f1240ffc3e7a9e5c27836907a9d80e6832de7a9d58d9a0ac27a9b2bd5d9fa27a9a8ff0cc0547a98a670a29647a96ca5bfd0467a9454899f9f87a90c55c22a4e7a8efb7342da47a8e458d21e5c7a8cc7539844e7a8bca18437f67a8b4cb2857ee7a8b2d0d3a91a7a86d48827c587a84d0bd1dafc7a836203ec8fa7a804e431bc047a7cb1952bcd27a75a12d3899e7a73608054ea87a723e99eb39a) else (0x7afa3a4fcccb27af689fb47ae67af65a84e53507af5ecb213d5e7af2c92557f0e7aef79dd879467ae975938bf5a7ae5eaf9c44187ae40ccc803c47ae059cde2ca47adca0e1110ae7ad997b94688c7ad4b1c6e08747ad2ca5a9d7a07acef3c1080647acaef34ebe227ac8fe173cb707ac8fc8e58c707ac7e1e43f0147ac1256515a727abe6e11c3e727ab904976fd5c7ab86bc548f147ab7db7c0f6087ab4cf8db7e2e7ab22a5f84b5c7ab1f50c50e2a7ab1d7e458b387aafa9e0ac7127aaef11b9e9e27aacadb3c73507aaa060fc2154))) else (if n < 446 then (if n < 445 then (0x7b3a59e09e86c7b383b42ec7d27b34e3e4926827b2c71a2795007b2b390c47bba7b29df7fd00887b29de82443247b285956055e07b264f08ef1467b1dd13637a1c7b1d6a76a36267b1c4fa1135487b1af3e99d7687b1877b86a6f67b178bcb332927b1580473a14c7b13a2227c2bc7b136482016187b101d91429d27b0e72ff176d07b0b798619cc07b0abc96719e67b06450e2dcd07b05ab68e18a27b05546b1879e7b02560f2c0447b01995e0741a7afe83e12877c7afde501490f47afbbeedbbd767afb58aeb9c287afb283c778ca) else (0x7b8864669526a7b880becd14ea7b81ba47d11907b815d3966e3c7b7fc428c29367b7f2d777e48a7b7dbc2de0a527b7ce9604276c7b7bac0720f8c7b797f12428967b71958a4a53c7b70df37fa23a7b6e0db3ca7767b6da0cc9c3bc7b6cb861312407b6825eb2eb707b64aade251f47b64465619d0a7b640ae9c10947b627f19dba147b5f6f0f16c0a7b59d45eeaeb07b4f2a97ae90e7b4bcdc413f367b4bc044d1a007b49c929507487b45276d9c1247b43429df59827b42052721a487b41ffda01db67b3d8584595907b3c455ff6630)) else (if n < 447 then (0x7bd018d87f6767bcfa5facb7ac7bcd921ad06b87bc905f3971b87bc8af9b668ae7bc6b1321928e7bc4c88d693647bc49722724827bc17a33cbb0a7bc0023c13b787bbf1e5956d107bbb1d90097a47bb6c6bc03fd67bb6751fc46207bb42321637327bb027cc40ef27bacf4f2202d47bac705fe26047baa9b7d51aea7ba7dc94c21b87ba77f356f16a7ba0f10daf5927b9fd4a4b19a47b9d3abc8cfe27b9c5c0d7c0d27b9a092a9e2e07b97f748ce4047b9789da9f6447b9127748a8047b9089fe56cce7b8b80ae77bea7b897576c85a2) else (0x7c16e359b2c4c7c1496cf2a5d67c12e967360c47c102ee946dc47c0ca64a7b0a87c0be306ac7567c0b6de341b607c0ac4326684e7c0856504dbec7c082f8a643ca7c03f6c21f7e87c013384a63e27bff4813c1bf47bfae19f2b1347bfa989e40d027bf91c9fba6247bf7113b0c2b27bf5e817999127bf57c00506d67bf3577cf5dfc7bec39e4dda027beb64a5bf1667bea532e1fcb27be4f9e9b847a7be4aa4ccec5c7be240c2aecfe7be1d5e4e05cc7be08450b22867bdad5fea38da7bda2aad8a8fa7bd6f9615e8807bd2f5dbd5782))))))) else (if n < 480 then (if n < 464 then (if n < 456 then (if n < 452 then (if n < 450 then (if n < 449 then (0x7c80af2327dd67c7d1db7da8607c7bed22bd8027c79be3bc1e567c75545a76f1e7c70dccf043447c70c6042630e7c705b2786d2c7c7028db4fde27c6f7bfabc60a7c6ccaaf03ace7c69af5a7c9fa7c690ee68a32c7c5aa06f3c2dc7c5998c79422c7c570846b2dd47c56009f0ad247c5025a04b6e67c4e5bed7be467c479227bccd47c4045e6c02d47c3fc43f42cbc7c3383566c7a07c2d2f89e8c927c2cedfa6cde27c2a5274093ca7c2a1aae17c6a7c2824f45d3207c27de8d568ac7c27b11997d407c2740f3d2e687c1928b4a83a2) else (0x7cb808c613faa7cb7846e8c9dc7cb5bf6f1becc7cb3d0f951a667cb158fa8540c7cb0aa00913d27cad189e0c9da7cacaa4c278187ca84abdf94147ca777223e2e67ca5696917b367ca5332b054a07ca3fac3cbf587ca3fa6c406167ca17fec2d4be7ca072250023c7c9db7a710f3c7c9a861baa6627c99bdb4943b47c98edf73a0aa7c95e0042d98e7c93d893b6c327c8d60e9962ce7c8c54c1e769a7c8c34c56af8a7c8a4bdc20b027c89601a741987c8919a03b95e7c88eff4af2c07c88c280f07547c887c19e9ce07c82d9d897536)) else (if n < 451 then (0x7cf09ed2334887cefb706fd30e7cefa532771fe7cee34b3837667cebd880ddc9c7ce8b28d7aa2e7ce79b1aafe487ce68cef0d7827ce30ef3769487ce2000b98e6a7ce0fb137b8547cdf7417242d67cdeafa1ef2467cde8b49f276a7cd9a7ace87807cd65fd2893fa7ccfc147ee73a7ccecb2966a347ccce6eac4cb67ccbf6c1783a47cc611d31803a7cc52a4e915b67cc255df890ea7cc16d66eda8a7cc13f7cc3d827cbf707b1886a7cbdef2ed38427cbd4991512047cbb7d87ba6aa7cba02d0014da7cb9ac8fa293e7cb93742d0a5e) else (0x7d359019c05b27d34f507260747d33b7ae048947d3236958bf1e7d2f43d4e01c47d2ee6c675e707d2e24ab0f2f27d2c8814d3cd67d28079b9e7a67d1f7999bc7fc7d1ef6e809ae27d191733a79bc7d18ccde1b75e7d18a9c578bfc7d1697e3a8d207d14241ad5d4a7d114d50412067d10cc699565c7d09620533f6e7d08c47984e487d07d9553169e7d07748dcca367d07565fd86667d05079856d1e7d0430ae649fc7d03ac1c26d2c7cfa2bee829e07cf980d3608167cf5837e3d85c7cf3f376c64de7cf3cb69e3cc27cf182b4f02f0))) else (if n < 454 then (if n < 453 then (0x7d6e9be7255b87d6c1e42af3d27d6b79a0aaedc7d693c0ab52ae7d68c6e4552827d66d7e4f68b87d64e0c9756007d647a27ec83e7d627fbea338e7d625166cd3c67d56ccaf5c1507d56011e0714e7d531f1fb04267d50f2baa3b827d4fee4b261ba7d4f29d5f112a7d4f17a5542d67d4e21f46b5ec7d4c962485f6c7d4c4d84773be7d4bf63021e0c7d4ba2e3adbd67d4b9f245787a7d487b23184907d45ce4f7444e7d43e8ad15dc07d430041aac447d417d7cfdf927d40fa0ba895a7d3f0b83fcac47d3ce87ccaad27d3b28c3902da) else (0x7db2bc0cfdf0c7db21d2d1e8847dafad91685427dae4aff1afbc7daa5c00193307da7f7927fa467da527882d3407da22e0f2f9307d9d3c8c459e87d9cfeebcad447d9b20c70ceb47d9a671c175227d997a63e0cc67d98e4e9b23867d9787827ef1a7d967486e83127d95ad24a98987d95a11de1a127d94516d33ab87d92cfd80f5e47d90571bd8a227d8847b841a207d86c28c02cdc7d86c18e76f787d842f6bcdb007d7accf3c399a7d78957d0f1027d76472da87947d745bae509d07d731b89eda707d7143efbaaee7d704cce0a2f6)) else (if n < 455 then (0x7df8c592379f87df87a22350827df83548fe0ec7df79c76d72a47df2899c3dcaa7deb033aa93ea7deac78dd1ece7de9bb0b3b6a67de8bf2a07fec7de7a47fee3907de7a2f70a4907de798dea80867de3b6c13fcba7de1ad4d3ef9c7dddd6b3a98607ddbef476678c7dd70955007747dd23d77bb4427dd19740c01e67dd05ff333eb67dd047406435c7dcdbbf9376927dcc9441c6c3c7dcab61482be87dc3f5f26c7aa7dc3debe581427dc2981e463ae7dbc7c726b45a7dbc02efc6c0e7dba468961cb07db9ab5c91b627db5485f8d3d8) else (0x7e438b81319727e40518dc25d47e3d8dfd273727e3d408df21587e335c05a7c4a7e3052cb2b3fc7e2bd051295047e2a1a59f73227e29cc861f3a87e295cecf233a7e286996a44867e26828fc88b67e225b81251a47e222e2e80b167e220ff37cafa7e21a59b0425c7e201ce4a06027e1c4c84a76087e17fa9da469c7e16111d7afac7e1244e6c39707e10e463451947e0f68885a9807e0d5221b61647e08de91619747e0848baeef027e07d16394e187e069afe84eac7e03f35a7fcb07e03f2ff482b67dfec929ee4c87dfe76aec24a4)))) else (if n < 460 then (if n < 458 then (if n < 457 then (0x7e8bc1e9defc87e888db47d7b67e875ee40236e7e80e0e4d60487e7f1d128b27e7e7e726c1813a7e7bba256ac8e7e79b2b4f3f327e77d7311142a7e768c7d0318c7e7604cf218027e7508134d5f67e6c4f926d5147e6adc109ccc47e6aba162f3587e693d54ebb107e6595106f4787e64bba4f29fa7e63b36b15d527e6208d6dce347e61f0b59b2427e60f204dc2667e60204093e407e596fe637bb07e573a6a20e687e5391fc37f427e501f6cd75987e4f8688425607e4d6f691dab87e4d59429a90c7e49855cef2307e495e9a71962) else (0x7eef5c68304e67eef40ce88eee7eef1f19b116c7eedb568db3847eeca34d8caaa7ee07c9d7178e7edd5259df28c7eda6d1be19bc7ed86c67792747ed6f2c4504a67ed1f8d3fcca07ece9a370f2967ecb23e5ee39e7ec69b6b92fe27ec3a2b6fb12e7ec15f1bab3c07ebf243089bbc7ebcfc9ffe55e7ebc0625327267eb51edad2b6a7eb38cf88e9b27eb0ae53179ac7eafd022804027eaf707596f767eaf39f1c2a047eae5a6d132487eac72bec7fa27ea94544981087ea5fce99260a7e9e4a9164a547e9d779eb057a7e979bbd718dc)) else (if n < 459 then (0x7f413483abc867f4094fd147ae7f40626c70f727f3e14813726c7f3cff7f509827f37a83b5ff627f377b00687247f363fa8853b47f345ac31f63e7f3375b09db367f33430cc6c327f2d973759cb87f2b89500d1b07f2a98cb88ea47f296597a085a7f265ef4765927f1863fae59227f141e6dca5187f1216d3e48807f108b3b0f31c7f1002637df4e7f0f4fe0310a47f0a59607f3067f084ee4262ba7f07ebb18a74c7f04914a6935e7f03ffbd5797a7eff4fec32f107efbc67c24e3a7ef9fa665620c7ef7bc82789947ef0f8abed862) else (0x7f7f0741f696a7f7dba1d7ff9a7f7d28c3dc1147f7c99811f2847f7c57d411ec07f7c07b1f07d87f7a8c09bc5ec7f77ef8f7bc8c7f749631ad3047f66e7d31a0be7f65b2f3e2dd27f63fbdea8de87f636be9559347f60fe2b791567f5fee02972627f5e4510d571a7f5c6c770cc987f57f26deff047f576b64295f07f57593d0facc7f51dafce0dc67f503a56898427f4e8e29b35d87f4cafddde35e7f49c565997f07f48e187086327f469c62e6ebc7f462ef4b80fc7f4617c2ba3fe7f4430f3b98f47f43a8a8959a07f42b97c8293e))) else (if n < 462 then (if n < 461 then (0x7fd7f7df4bc267fd26cba6273e7fce90b5f82187fcdd1e8307a47fca1baabb9dc7fc75b793fd627fc5887c518c87fc40e00ff43e7fc31250455a87fc2b239b5b9a7fbf84e49adf87fbe0b829bfae7fbcb55e954507fbc9e92c9c007fb645ee7f3f27fb54f3569ec67fb50d1963dfe7facf469453e47fa81738c57227fa5f01cb458a7fa4bffa4ed0e7fa4884790c767f9e794908e107f9d4ff0717007f9937a3fd7e07f97d391183ba7f943ffe1f4f67f920b5c5dbf87f90d34a790107f8edd87814fa7f8aa44f74a9a7f89e41dc9d4e) else (0x8012a197f759e800ebc0f50f62800bf8a2d17bc800bca430389a800b8b34a29fc800b36366104e800ae778964e0800ad397c4e0c800895b3e75948007fb416948a800461b85d65a8003ffe05555880025063b76d28001eb4b5f1f2800030e5e22287ff79e7c78b1e7ff686704f9927ff08bd8827a87ff08034470687fefe5ef8980e7feb464d505bc7feb43fecf0127fea8846bc0167fe8eec26f6f07fe30bd70aa087fe290e0f572c7fe0ca2fa45867fdfed94696427fddd49a0c7e67fddcc35f2e6a7fdd96af294407fd905c20ac70)) else (if n < 463 then (0x80547afbae1308052813c423c8804e2daad3456804caa4b6b312804c4d0ac4730804b4cc8556d48047d7af56a808047a0373944880472bcce6bc8804718d9f3fb48046bfd8d60d680419f95c952e803d91b0dd358803cad57d5d1c803b71fcf7aa48037d6254f0fe8036b48fdc7ba80338f63bf938802ebde1e5682802ea3f1a1eae802c5462d28788027f5288a8cc8027536dbc8208021646c7df1c801e7aa9e57d0801df9bc84268801b0566e77a88019b1ffea8d28018c4e2f934c801660382e57880160c09067f880142ebb80eb8) else (0x80a8bb9de5c8480a461a4649a080a2b64f7250c80a254d5d739e80a01693a0186809eb951b33d0809cab6904568809abaccacbde8099b7612df7e809903425552080988f678ff40809869a54025c809323e0242928091c1f29f290808ecec86aa50808d72b28de848089ab869945680897c977e9268083f7d0191ca8083013ca445a807fa92fb31a6807c4c3139d60807b6fdc87b4a80700496fb508806d6be3caaf480646584f6ab0805bdc6dd4f12805b6e7c82a72805b53bc5d39c8058bc4f885cc80586631e28d880550a25284f4))))) else (if n < 472 then (if n < 468 then (if n < 466 then (if n < 465 then (0x80f95a67e1ee080f7844c76e7680f6e02953d6680f63dc7823dc80f3a4588403080f1a55bc36fc80f19fa1bce2a80ef2ac0b346c80edfc05d2a6080ececdcd5bf480ea7de6010a480e81aea0e61280defb91a16b480dbe3fcde03680db945c1427680daf4dc2a5dc80daddc02d91880d916860bde480d205fc5d41480d12e38bd6e480c85127f7f3e80c697c098dc280c328af8e15c80c2b9f97f40680c0b65b50d3e80bfd7e037fcc80bae26ddb5ae80b48c35f1e9280b42a27e055480b4271524f3a80b31cd9be9f280b0a79aa6a4c) else (0x814625fa1cd8c8146109f72cd08144bc3d1b8f6814484f977e7e8141220c5788e813de2ae892d0813cc75e177fa813a3b274bbe28139f5fe08bee813193844f826812ebba845932812df825409508127f54e55e1c812752711cea8812675e1871a2811d3959eaafa811abc989f65281167ded86c9e81161178fd6a081154d7c169d8810ca76d5d2a6810c7df0179288108a7f946b7c81080919674f48107fd0b1fd8a8105e088ae2ac81038ee1cc9b08102e54f0b1a281009bb79817080fe23ec9487680fa8259557da80f9ce42a74c0)) else (if n < 467 then (0x818184c3fee7c8181221a4d0e8817fe82a2d5f2817b89877da36817b144ad0374817a97b0be8ec817604c0182da8173e30051c308173cce4d61068171daa5b4ba2816ef40e5880e816ecef6435f4816d56213766e816ca331f9e14816b0a3c7abe081683dc2e223e81672e7a3bc528164b33c17fd881607208e6fce815f6cc58249a815eb73b78296815d56d5fa4f88158caaec0ff881524efc5b1ea8151238c223328150699930b3e8150342a184ba814fb0d0ba80c814d86894491c814a85fae09808149debb12a58814988d9668de) else (0x81c50b56cf94e81c16cb39ac7681c14cb71e56681befd0ed325481bae90d3581e81ba0f8a8cc3e81b994cf5488481b957e82c79081b73f86aa46881b7019badffc81b66092da46281b6291f66fa281b4c6fb0dfc081b2874730fd481afa6025477881a96ee7c7d1081a8f87339c6881a7c49d2544e81a695b56982c81a62a56c791a81a21b60ec804819a1fedc75ac81909e76c599e818eed07f2f6e818b81518523c8189d1a2a89a8818979f0329168188772a7464a81877631a0f20818775d923d9c81875398de8b2818539bf56a56))) else (if n < 470 then (if n < 469 then (0x820b7fa9a6ffe820a77271494682096c2bdfff4820716f8f0fdc820472dd18f5a820451034075882018a5fbe3f081fa4eb622d3881f9b238a3d8681f9260639c2081f7f100c203e81f50db9c5d0081f3e4612e5f081f36cf67535281ec79caa09ec81e5ec7e78e2281e1c4b94aba881e071970cdc881de08b1ca48c81dd1f8a9197881dccb5b69bf881dc53d4ff3f681d944d4b6da681d5bf176d80081d5a84ba1fb081d1a72376a6481d0b111a6bcc81ccf255dde2a81c9ee652b9e281c6f90b4f2aa81c6f0384562881c6347a422ee) else (0x82612c5ed11d4825e3fe782982825cfd238edb6825627188688e82533c73ec554825113e33330c8250c5b42fce8824eb501a1a60824898449dc108246a44724eda824571eea1836823fbe38215aa823af2460de10823867c030626823001aa97eae822b1adacf9d28225b9dffe9e68221b521a3d968221acbd8a41a8220a8b26e8a2822051b4a579e821fc0845fb2e821f258445cd8821c96a79441a8216bc3748d768216b9ba1ceac821605d6255408215379959cb28212f7027da748212f01161636820deb1f49fc8820dc66ee4f0e)) else (if n < 471 then (0x82b76ee6d842c82b75957090d282b41e605217c82b0615eb4b7c82ada6e0c587c82ab8747e3cce82a67df804bea82a3e1ccb27b482a309365e4ea829ac1724f9368299451c628348295f44d0c6a482930dbe044f0828f517c45672828bdc818723a828a7bf8ebc4882890afd577768285b2f83962e828046d652b80828006768ea1c827d91798054a827bc8519eef6827a6c58a3c0a827332fea872c8272cb7a62326827256519a288826e9f169975c826dccea61fc6826a27e13b90e8266d45a2a25082636abb679688262df3518424) else (0x82fdc9403d46482fd3e0c3bcfe82fb819a3f28682f732737094682f69ca0206f882f5368ed02a682f527f7178fa82f12d5cefdde82ef3244d48ba82eee1e33908c82ee11c3802a882edf3256278282e9fcf6498e682e95b22ebef682e86f35b4a9282e3ace4f38ae82e28054e566482e1ae7ba628e82dd12c454de682d922381b23882d36bb56141c82d33d427ad2882d0fe8e8c04082cfd64041e5482cc0ba6f90ca82cb2515cdef282c598c6deaea82c1a886aaddc82c0b3575a5a482c064d63a76082bbee573c59282bb9edd620f8)))) else (if n < 476 then (if n < 474 then (if n < 473 then (0x833faf674fa988338edc3ff8508336f7b89083c833529c09b50a8332a188a0612833273b7bacd883323d69a35c0833127d40ff34832b728e7b3d8832920554b8f083281b8f2cb848326e05039756832416285d8f88323d033ec67483233b4bc5dbc831d0a50dbfc2831c6fa4c4ae4831c30ce333e2831a67e4732e8831774b8dc748831595e7cdd0283120e84992b28310e5612691283109e0d75e58830dd0344512c83091ead6dfd28305c74f13e8283055077accb282fff7334547a82ff4f118ad8882fe2abfaf31c82fe13f7cc1ee) else (0x838db90ee4b3e838d910202322838a79444960a8387c7f890ace8385068be4f328384aca4099fa8382f521dca8083806b45c6b94838018c373a90837edf75e1514837af17bf107883768c1ba50d483766554b7b7883758c6b6f6be83703728875fa836fb7c59d068836e1e270e7e2836b22e9d86e683685818f4b38835d12be653e8835b13dda84cc8356ba3ca436c8354fc63f4b2a835010e1ffc8a834d91c7f7e04834d2459c9044834a627cc40968348d84d481d083482cd375c928347e16cb04e8834517f7a4c6a8342d721f4ea0)) else (if n < 475 then (0x83d500198e4da83d465c24e76883d4348c5da5e83c84d35f7da283c815e7999da83c781a8c732683c2746bcb2e683c213fdaff9683c066b2a4b3683c01711dad7683bef7b5cd61683bdea060a4da83bd1d4f5f20283b486f68dba083b1786d2720a83ac28935541c83abbd10a96c883aabab32cf7083aab92a4907083a85e33232ce83a7520b7469a83a730e9701c883a54925adb0283a544df2b2b4839dd72224536839bac6cb4dd6839923adad18883957a8cf3c8283940938123b68390dfa7fd61c838f0151dee24838e6a4fb7750) else (0x8400b3d5d495283feaaa0312ca83fdd164ee5e283fcfd5525e6a83fca4db620ea83f988937f76a83f5b11344ecc83f4238f3253283f15d1c163fa83f0f7484b25683f02f9b07ad083eefef15a5ee83ed36220a0c083ebd1655d39c83eb4391cafca83e801aa1e0d083e6135f84b8c83e486caed4fc83e3bc7fd9c6e83e1a171e352883e12d6d1eb7483e10f1ca503a83de90f2de21483dd8a0c881ea83dd5329160ea83dc837b7b57c83dc6ab07aa8a83dbf3f7d274c83da8e67e5f7283da6dc4a586a83d8ec786084283d81720d5750))) else (if n < 478 then (if n < 477 then (0x843d627a3ac82843c5f0ebc022843b90fadb2b0843915a3fd688843582f5da8f2842f216462d4a842e84311195c842d7ce0c1e00842c4a99ce206842a7e9a5969484245f4ec0f6e8423fd01aa20e8422dd541544c84203535993ac841f422049990841e01fbe6a30841c376d8d652841b087b6359484178506930e884177639d45648414ec08e0f0c84147e1ced8168410821acfe3e840ef0c0534de840ec8b370cc2840ea271ac064840e2e3e69900840a15f1f59e0840931fd1076684064314ce11e8403afd707a2e840259611c4ec) else (0x847eafe0b8e44847d7d083038e847bc5c68e6e084750028bb0c484748ffc4682e846f48ccd1b8a846e1c693d426846d1eedb63dc846a14eee12d68469fde2e969484674ace043be8466a02d3abd684669c6de487a846376e3c15908461607a21e6c845f2296445f4845c76f020fcc845b2abf33b148459fd0abd15e845461ab6d40a845454eedfb6e84543dabf358484513b4b4f0488451314b100b484508d634d5b2844e74fd21640844cd08d3f0028449e2871ef70844891c18b4e48447855e60cd6844304e52b7a6844201057eb34)) else (if n < 479 then (0x84bd01c4c401c84bad26b35dac84b8d4dd61f5284b8b5fd4ec8084b7e4c878f5484b56465a452284b3e2333f38684b284cc0bf1a84b09e676ea1284af930c70a4684ab546565a2284a86ea982e5484a85bf98357e84a73b9039eea84a0daf547110849fe18a7e638849f43b619b02849831bbb4a208497ddf8042dc84960db912db6849222e745582848c413947aee848b9c612eeee848a733dbc54e8488bc9585b448487654d13cd484871b8c3c3d28484b463d32668483c42de228284825e2fc54f88480b0952158c847f77717983e) else (0x84f7d980f978484f772c72813684f71425bd9cc84f6c6de50d4c84f603ca50c1684ef6a244ce1484ed3ac14844284ed2a7f31f6084eccd6a2d2ec84eb5d3cc0eb684e9b0489cf5e84e8d5931c80c84e77671fd68c84e697af3ef9484e5286b4c72e84e2907f9767484e1a38f9167c84e12736d66e884e0936b1926e84de66841161684de340b3fb4884dd9567d33ae84dd570a4b24c84d8f53175c9884d779bbf845a84d4a8a61eb6284d043778583284cbb981e0ed884c60e63ee18884c35f5f3519284c2f4dc0ca4684bd5bf283af8)))))) else (if n < 496 then (if n < 488 then (if n < 484 then (if n < 482 then (if n < 481 then (0x853d0d3d09afa853b1a2e2d602853606557e68a85340969a946a85330c207fef485326977d3388853259e119ef2852f176b57f388526e4888894e85251ad54b9b48523d210c87e88521d6252538285200d407292a85200c782c82c851ef048d52b68518935ad1216851745c69849a85153ff25cba085143746172788513776bc2082851376c4fe08a8511dd762a15a850d86e5cacaa850bc3b9ffef48509e1904d72085096db58814085066eb9b2e9885060084363ea85019de31ad3884ff081590af284f9788bf731684f9330a1e0d8) else (0x857bef4e69266857ae73c09728857ad7145829485727c630cac8857166e785e2e85705dd292814856dab8c74968856aac909f6c0856a5dce624c6856a38b5da0e085647ce7cfd3c85645be3fe962855fe30010588855eda53cac60855e88cabe972855aa64dd835c85588b46b4372855281fe159548550c07b052bc855048355f018854e594f34c4a854978e790902854838995566c854517a384322854502dacf8c885445a367f33a854366e0314868541b0ce5447885419f1886b2485417fd9558b68541225ef6164853d2b780db16)) else (if n < 483 then (0x85cacd6c0d40285c64d248b21c85c2eca0dfb6485c206d6b689c85bb6448d8b8085b874e83d57a85b6be53a3d0885b545a3e4cb685ae0be23967885aad1fd7f84485a860c44692885a6ffcf7bf7c85a12103648d6859b2514b1b68859a1a5c1827e85996fb5a513a859747cc6899c8596b76ef7c8e8595e63ae7cb88594d95cedfaa8594affe80f328592f30f5111885910218ae8028590055cda5f6858e60aa95462858e3854605ce858ce65a4840e858c88bad3bc48586efc6f58a0858213a79a08c857eb0b4a2d52857cedff28242) else (0x8628b4dd7f6fa8625a549061c08625654e95f6c862556aa0c306862427f57478c8622defad87b88620768fc66c4861f8e93f635e861efd06e497a861e13e875262861a11789dd3c8616c3c5b1e3a86161cbaefbbc8610a36266270860d26cc789f4860c20710fb1a860bf5f57a862860a59b1bd4e685f8547f9912085f1f00ddd4a685f1bc166230885edabab2da6485e6212f7b39e85e198b51ffe285dea0008812e85dbe88a72de085d92c257070285d7f9e98b55e85d7f6004eba485d438bba91c885d33f50e06f085d25a7097b24))) else (if n < 486 then (if n < 485 then (0x86788bedd8eb6867821e91efac866d447bbcb64866a045431e208667ad276b35e8665ec07bdf008664e6ff69bd48661150c473fe865e48c60a0c2865db6c60f93e865c953f94718865c31cd38c86865b5fb5fdf728657fcc8dd9828656184a40dd0865570e073ad48654d825dde708651fb9064d64864feb50c827a864e405653c328648ba9b92c2a86485093051a486469d6565a0086415c3e03592863b04a22a1788639a362de0048638894b4c550862c53c80f1a6862affad0af4e862aa71ca0c5e862a37bf088908629d927ba63c) else (0x86c95f92fa89086c85d357e13886c0ed664158a86c024390a6ee86bf934f99c6086bdbd5e475be86bd86b80e2aa86b8aad79a5c486b466d8471ee86b1ae3e75e9686b0d23ea13ec86af3d47ac4f686a9dad10e4fa86a79c6d4b1b486a5a19901a9a86a4e16756d4e86a34fe804d84869fb483d9098869d61ec427c4869c75824d30a869c0325520b0869a048b8396a8698b7670cf9a869474a0b51b2869278d4442d8868c189c097308686e4241d74086847063101b28683eaab1fd30867f48686ad06867dd002024fc867bfb7506156)) else (if n < 487 then (0x870ae3391680e870a568bf626e87095de23156e87053e2da0e3e870462808a7988702ca61278828701c6f5a8c2286ff8435065d486fe7c8d5e52486fdb4f16fc8886fd7273a5bce86fc6b2eb567a86fc36e2108bc86fbc973e1afc86fbc7793158686f928ca3678886f40182b3d7086f125244ad8086edfc03e9ec286ed6a03ef73e86ed157f9212486e964e896e0e86e947656712286e5aff6700b086e19f547a25286db5250dbae486daf6987a67886d5ea01bca3e86d04c7ef6ec686cd0eaf1d4ac86cce95cb763886c9611bde790) else (0x874633956473c874239a2e7bb48741dcdc842408741a68e6cb28874159183c31a8740a554808ee873b2c8227fb087363e8004b6c87350126e338c87346aded7d68873143243296087313e6f43f54872d9ee18459e872c38d977318872b41f8df630872aeaaa0c93c87287c87754348728122b2901a8722be67625c6871f5f01ea65a871ce894ec1f2871cd892a265a871958bd57b448718d715da52c8717d489e002487170787c24188715f2aaa954687118ad4ddb2c8711786795fae870fee60adb5a870be2a4912fe870bc22d32cc8)))) else (if n < 492 then (if n < 490 then (if n < 489 then (0x87966d2614b4a879570e22fe2c8794f16b80c3e87948680ec376879395a43739a87914b8bf47b28788fb1a8dbac87860882a7558877e1dad2b764877d7da6071088778faa346f2287774717ba2348774cb349ca78877472afcbba4876dddd0b3952876dc3e07017e876d12c9716d28768b6fb99bba8765c57fa4a0487637c38b19a88760eb830178e8760005ce01dc875e3b5d6f6cc875ca58d4b0b8875a74dd3cd6c8759d4e8d8c0c8759c2bc1c35a8759b261b45188751b1d9697ba8750041dc9f08874af9f0dbf108748a7b7ac428) else (0x87e99e4d3bbb887e774a8f1a0287e34e7184f3e87e10c882331087ddb7430c40687d1144a736ea87cf245eb1f3a87cd021556aae87cce3de90a8c87c98409091c487c489e309bda87c1ab700ffec87c19321fb1bc87c125b3cc3fc87bd521f6439e87b87b68c570887b3b56fed0a087b24314546c687b1f97b997ea87acac9cb81fc87a9f21ec8efc87a8ff7fc3cb487a4e345dcce287a4a8d02645687a31bb79b7c087a0dd03acad8879ef519a61ca879dff6c9105c879dfe863145a879af80e0c5c8879a315e9e12e879758051be3a)) else (if n < 491 then (0x882b820189bf0882a31eec67448829df99edf348829b0474912c8827a4b6ea2a68825654485da088235491f7b188822fa54acd8a881ec31bfbf94881de298981a2881d9558a8ade881d6d4bc62c288192136218768817a343578d68813f58efe6dc881283004ad2e8811dd72e0d668810af8abfe98880ea58cefd06880d45ebfd5b088084be9c837a88069b26754de88061401b4eec8801c3f48d57887fd597ac4bb687f7f97ac4b8a87f69de2bedec87f691a5a127687f51212d976c87f3d36fd4c8087f327834548e87f08cec5b47e) else (0x8879cb9004ac88878c32eb7b5c88769e6d6d2e6887601243955e88731c2ab4fa688728fe669410886fc942e70a8886f148ede2cc886e1d6226452886d4c45e81ea88662f26dd838885f824304e7e885e1470022c0885c1f55e488e885b37fb5170c88570cc6d333c8854f4c1e1b288854f34795bee8853a03b4d1ce884dfbbf05bc4884c90cddc8268849b8f1d293288457ada1e54488439cb5606b4884217a0b2b54884139d73b272883c93bfbe59e88392800199f08838c384276bc883599ef3b74288317b3713c9e882c51e704272))) else (if n < 494 then (if n < 493 then (0x88b15a7fb517488ad2a0de21d888a9ea517ff6e88a47739bf91688a374740164a88a250e26b8b288a0b137518ec88a03708e3a5688a018652aaa4889e71fa85850889e5b2eba000889b14628adee88974eeabdc088896fabb95e8888964e64552de8893a8af1aa388892558cdcc58889199c5d253e88910209a52da888a293b9279c8889f157e580e8888536ac466e8888204928e348886c8b7e70e488856fa07369288846b35b9f8c88833b0c6f23e88822bc3c8c52888035e4f9210887f0c8c61b00887b6f5273fce887af43fedbe0) else (0x88f7511e8c3f688f4421e43da688f2f82bda71888eca414868e088ea48a37ee5888e8cd7c15dd488e1f654dc2aa88e131c3cf2ee88e07b9d230da88e008a05c94e88dd8fcd7f81c88dc69fd27c7688d8ceb97ebfc88d5e656c281e88d44c3f7cd0488d15ddc6746288d0d5174428488cbe2363973688cb65c3d6fda88cb21d2edb9888cad76f789a488caab5e5faf088ca218957a5c88c47443d308888bf7190b1d1288bf534b1984088be8d0bce7ac88be42787057c88bcdabf7d39888bac25dfb07088b5ce100996488b187c234fe4)) else (if n < 495 then (0x894280cce909a89411bd0aec3c894017abc50dc893cb26b30d96893caa071741a893abdcdecb2e89380ac8e14c48937c61d62e06893637979e530892e09a6b4b30892ded5aee636892a3b8b14da88929944b46e8089267cf333ffe892206f6a3b3289214d03b233e8921179499cba89200300d6534891b4f97668088916c3702d3088914af8230d86891357fef04c48912ee4a4f03e890f670a0f828890e6a4002352890b1e91cd3e289091009acc20890878d8baa6a89084ed7cd71c8906f7468b9cc89003745d5bd088fb2566ac24e) else (0x8989038dff9148988ca33eefc689861e4054da08985ce4832a8c898075eda37d0897abfde45920897a4c038034089770dc14911a8975907275ed689737e8e8f690897124621388e89708b645ae50896b7917e4966896aa3ad547c68967a01edd3bc89679c560fed8896567486b6d4896537f5c68cc8964e5a0ee0bc8961a190b1eda896181e14719e89606f382e836895eccca10e28895e08cd2a160895abb81ae5aa8957b5e0162048956540b8d14489502d4aa4e76894cffef01cac894cc7d50a958894afef424eae89462220e6eb0))))) else (if n < 504 then (if n < 500 then (if n < 498 then (if n < 497 then (0x89ef18513a6bc89eeaae30b8fc89e79fa1ca57689e708f0860ca89e6180ff0b4c89e54b7dbcdb089e52570eb90489e258538857089dff6eebbf2489db8ade978c089db1703d22e089d76edd2329889d560f47443089cfb8a1c2e6089ce705fa164689cd6c1fa481489c70625efe0689c59386ab63c89c233b123d7489b7cbce848a489b4e8e3ad77a89b0065d44a2a89aa4ec5d267289a669a44bcfe89a460be8516689a0b041c662e899ad1cfad1e289993c85f9ee889988ec30d54a8996c59b2bef6899631572eb84898dc8c3ef326) else (0x8a25a4b22f9148a24d279c00aa8a241bf6fafd28a219909e54388a20c498a0e828a1f9f4a796d08a1bb41444f288a191141591ee8a1902695f8aa8a15f4765318e8a13ed05dc4328a122fbcfd9468a10f9e28909c8a1033d85d2a68a0fb4c130d508a0c2aa67cdde8a0a2f8e618ba8a094b2ab1e268a069ad254b968a061c7526c548a04fa3fd68e68a04586c78ef68a0415af2c2f88a036c7f41a928a006e5c4370489ffd52b632cc89f9a6ad849d489f8100de1de689f7ce14edaa089f69d4a801e689f1351f26f9e89f03d4d755e2)) else (if n < 499 then (0x8a6b0e2b8cc8a8a6932cd913208a66a16132f828a669b083f3cc8a655fc6510968a642ce5a7ec48a5feb8aa69488a5e0e3d210088a5dbfa49707e8a5dba0df92888a5a1668d14748a5914df400588a58d90fafc948a562089a35988a559f9c420308a50270a2850a8a4fd5ba13f3a8a4d9ed22d6128a4cfb5cea4b68a4cc6d86afe08a47c5e354f888a408ae267ec88a39c101c813e8a38079a68fc28a3688954a4a88a361ce22bafe8a34a2b277a948a2f2352041828a2cee7940c388a2c7a0eee3b88a2c4296d0d808a27cd3b630d0) else (0x8ab077d680c828aaf06819f3b68aae91c9d5f388aa8b65871b3e8aa88e4b8f3228aa589902f5e88aa20210226dc8aa003d571f328a9c08804f6f28a9b14841cb908a968396fe3c08a952b627d19a8a94a86d241628a93c23ba3dbc8a934e1bd2d048a92e0ada3f448a910e6f1cdf88a9089b4fc6be8a8b3472145fa8a8b2b83b81108a891b709b7e28a87edc756e9e8a876ad1fde668a839a11e07988a838e6da50588a808db42b90e8a774305d47dc8a764dd683fa48a73e960455d88a701a65d22a88a6ff9ad81b2a8a6ba4dcd1136))) else (if n < 502 then (if n < 501 then (0x8aebc7a7afa7c8ae77b226964c8ae679524f5028ae3edeb4b2a48ae34a7f84da28ae346fbae7f08ae2d532b2ec28ae27ef2543268ae20ee9c9c088add11473cf968adb145b67d768adae2a22a0208ad8e74f974da8ad81a98ec2028ad6ca55b61008ad5a0fd1e9f08acf9ad790b4a8accc07a670c68acc75b6b420a8ac9e05ad171c8ac208e0973548ac140d14cb4c8abed68fe3f828ab77bb35dc008ab764e7923b08ab5f4d34807e8ab495618ca088ab3c53ed8d1c8ab34f861860c8ab111a23ad948ab107f5e22588ab0f157a9eca) else (0x8b25f8e9fae1a8b258c1c742288b21405e5b11e8b1caee1fe2108b1bb11f619528b19a7e9be2ca8b18ceae7b5e28b17adcf1ab688b17a224ef0ea8b15fb622646a8b15e7d21e2f48b134b09c91da8b11478db23048b101e677ea188b0f20d8bf5328b0bf491d82568b09fc3ae75ee8b08a92e9ebce8b06a1be27e728b0640db57fca8b0393cb1b7568b01383ddbdcc8afeb9c966c6e8afd86137bcf48af88756151ea8af81294370288af7c3babaf568af7c272159408af58bb172f728af1b5a37203c8aef94c8477b48aed72e276e7e)) else (if n < 503 then (0x8b762c902f3028b74fa544a15e8b74ca59f48f08b6f5ef4fa40a8b6f52386cb6e8b6ea0ffee13c8b6c8fd7365d68b67cdd6cc0028b67ad50cd8868b62037242f808b5ffbd85d2e88b5ca61633d548b592388fa24c8b585fc3c7c828b575c58490228b55900e8b1fa8b50803f678f28b4e25d4d99ba8b4b323dc5d0c8b4890f61a6508b46830ecdb488b3efa4b3720e8b3d1bff4fa9c8b3734b71a6528b35eea0e16848b34f692b0a8a8b30719d91e608b2c58e705a1e8b2b7f645ce3e8b2b6115540628b2a54e08e0108b2a30904ac2c) else (0x8bcad5018f6f88bca9055fda468bc5bfd9145b88bc359431057e8bc238d9c6eea8bbb145333e628bba40ffa6b028bb7218f65c5c8bb2bb2a7c4408bb1f2872683a8bb123e79a37c8bb11d1c9669a8bb10b029fdb68bad2030d25828ba705c20512a8ba699aabbeee8ba5887331ee68ba570874954e8ba221722ab608ba16be486d9c8b9fb1ad602668b9a214a16efc8b97a6af06c6c8b9568cb293f48b8f8d45d382e8b8a46165eb8a8b87777ff4eb48b8370ca7dddc8b81c464cde1e8b7a81eab0c148b79aa2710ee48b783575f5e9a)))) else (if n < 508 then (if n < 506 then (if n < 505 then (0x8c1a055f1daf28c174ae496df48c1475d5843168c14407b5c56c8c141d5bc05968c13fa05939c08c127010b51368c1177a2adc1e8c110113ddc168c0e8535b83888c0adcf13bcf08c09602ff84a88c04ad9229f5e8c0025b4d972e8bfb90b4a626e8bfb7e9fe13468bfb4930c8cc28bfa8f3dd74ce8bf963cd9e6168bf7cfc34be648bf602779811c8bf33961517b88beb40c1128328be8585c488388be4d017181fa8bde5ca8c21928bda156791f668bd3d226eef528bd0713ca961c8bcd10b8fdf648bcc68e9d618a8bcc2aeed4c9c) else (0x8c61d55f63e908c5d24a3c92ee8c5c0b6f3490c8c57cdc1801f88c513070a40268c51039f0b68a8c50b3fe418ca8c4f06b33646a8c4d78772dcdc8c4d572aa6ef28c4a4dc0084588c41e1d21594e8c3e5714af5448c3cd36eb23828c3c1a9757f268c3b0a89ff92a8c36d9b8356a88c33fd3fd8a3c8c3390a45e2168c3243102549a8c2e740e8b08a8c2cdabfb715a8c2a9aa7e4ac48c2a94e9385d08c2a00b25267c8c26aadd09d488c2493bde52a08c23fad9502688c23139f120ec8c2170cdcedb28c1cdfdc069988c1aaa5fefc50)) else (if n < 507 then (0x8ca97a09c605a8ca96431a4c188ca95df4224628ca9359ded5ce8ca87fe07586c8ca7e3a3d540e8ca7a11db71748ca6951041aa28ca641fc97ff48ca5f7c70dd1a8c9fad6b679ec8c9850b163ab48c973e0ebb07c8c9726940796e8c9643927dfa08c8c774f1d3708c8c75c6394708c8c643112e2e8c8afc6ea8ac28c8647d025d228c855b17ef4c68c8181d1f02128c7b54b3efe088c792cfffa3cc8c75511c393388c7026eba7b508c6f0b1787fd48c6c48e2929e88c69fcba68e4c8c64b1bdcce808c6476311d9028c6210bda8084) else (0x8d00febc39d908cffbe97d6e308cff28e8b4d3e8cff00dbd25228cf73997b05248cf4296efd7028cf0444d76d8e8cefeada59d008ced58b7b08888cebd28de5de08ce6fc453f8be8ce00274bca628cdfc8d8f3d488cde6d217df688cdb5c5d3fd8e8cd732c73b8ac8cd6ddb9e1e188cd215caf07e48cd1ec36f7ed08cd042ed71cb68ccef2bdfa4c08cc9be460e4d08cc8f5f92de328cbf35a8706ac8cbed1e69a4288cbc1e4cf18d68cb9d3bcc5b508cb1c085695b48cafd6a67afaa8caf92e7447dc8cae78d254bae8cad740023184))) else (if n < 510 then (if n < 509 then (0x8d4b81ea079168d4751119c1a68d45a4662dc5e8d45337fb19908d43b2270c6fa8d3ad9e3c127c8d391132022628d35218b895fe8d33ecd080cec8d32a09f938348d30319911a408d2c09481fb828d2b9f230f3708d296eb135b728d271dba9cb1a8d249cb9b64768d21f8a1fe4248d1f3cb9b644a8d1d4d96cb6b08d1baeecfbf2c8d1a1766f973c8d15fb0e05b228d144a4ab2c868d0f397cb22008d0df0a78b2fa8d0d426130f488d0a1334302d28d09a84d249d48d07b242a0b2c8d065afa2ecbc8d057e5f022488d04f2f12372a) else (0x8d8b4aa88684e8d8afc4338e648d89009043c668d880fb38ec8a8d87a4c8fa3c28d853e2f5f1c68d837b73f43788d829791375108d8264d5dced28d80751e0879c8d7be7a3b4c1c8d79ee57a4e208d79460f970c28d78522e956548d77b2ee9e31e8d77a155e029c8d6ee25a1b4548d6b55cca29b88d6ae89a5527a8d6a9cb8e18168d6a53202693a8d6a2474fe5dc8d6498f55b16c8d63b7e51fc2a8d5fead52bc2c8d5d82627eae08d5c9a4ea597c8d580c51714268d5622cf1907c8d4f941f245528d4d168a35ccc8d4c5dbb05fb4)) else (if n < 511 then (0x8ddb2182976ee8dd8baa7d45be8dd884019b2aa8dd0977d803848dd01f825b8a88dcf6421d41ee8dcee71b223608dccab8802e968dcc4c223fe748dcbb73a195bc8dc76ff9fffe88dc2d3785eca68dbbaab1798728db772cbda30a8db3df38e14468db32397e20b48daf836b0992e8daf71ea421b28daed2540ae828daeb863c76ae8da904302fc748da6a6ae02b1c8da39b91340de8da3462a574648d9f6dac9d1b28d9a72993f0808d9a45b1f7d068d975dd18c88c8d93893765eb68d910b52b0eb88d8cbe2e983148d8c7f2b779b8) else (0x8e1acf3ed23de8e19cbd35377e8e186fbd32bce8e1768784267a8e175806da1c28e13385249a928e123fa884d928e10b38fe9d028e103819d32ec8e0eac49edc6c8e0ca7d3cd4a68e0b1dcce50528e08f94d76ec28e06a389d1aba8e04623223e0e8e0444aef41228e038fcbfbccc8dffbda1d89a68dff362af7b6c8dfe37e7b71e48dfc9c9e072528df9d7cd18a3a8df6fc8e4cfa08df4840951fe68df0e74b49a3e8deb9e2c3db208deb2a51785408deaba2bb36688de9d2b08954c8ddf73a6e403c8ddbf0dffa7128ddb3d1c3ece6)))))))))
def bucketWord (n : Nat) : Nat := if n < 128 then (if n < 64 then (if n < 32 then (if n < 16 then (if n < 8 then (if n < 4 then (if n < 2 then (if n < 1 then (0x7a00f001c8038006c00d401a0030005c00b4016002b005600a401200230042007800e801d0036006400c001600280044007000c001400180020000) else (0x10001f003d007700ec01d0039007000dc01b0035006800cc0194032806200c2017802e805b00b4016002b005500a20140028004a00940118021003e)) else (if n < 3 then (0x17002dc05b00b5016602c805780af015602ac05500a70140027404d809b0132025c04b8095012a0244047808e0116022c0450088010c02140420082) else (0x1f003d807b00f501e403b807680ec01d403a407200e101bc037406d00d801a8034c06800ce0198032c06580c80188031006180c1017e02f405d80b9))) else (if n < 6 then (if n < 5 then (0x25804ac0948129024e048c091811f023a047408d81190232046008b011502280448087010d0212042008281050206040807e80fc01f603e807c80f9) else (0x2e605c00b8016d02d205a40b1816102be05740ad015802ac05500a8814f029805240a281430284050009d813a027004dc09a8135026804c80980130)) else (if n < 7 then (0x36c06d40da81b4036206bc0d681aa034c06900d0819f033a066c0cd019a032e06540c90190031606280c40186030a060c0c0017a02ee05dc0ba0174) else (0x3ec07d40f981f303e607c80f801ee03da07b00f481e803ce07880f101de03bc07680ed01d703a4073c0e601ca038e07180e181c0037e06ec0dd81b7)))) else (if n < 12 then (if n < 10 then (if n < 9 then (0x46008b81160229045208a011282220440087c10e021b0434086010b0213041c08301050208040e08141020202040007fc0ff81fc03f407e40fb81f6) else (0x4e009b0135826704c6098c130825f04bc097412c025804ae0944128024e0498092812302460488090c1208240047e08f811f023a046e08d41198232)) else (if n < 11 then (0x56e0ad015982b0055c0ab015402a605480a7c14f829d05360a6814c0296052a0a4c148028f051a0a2c145028a050e0a10141027e04f809e01398273) else (0x5d80ba817402e805ce0b9817282e105bc0b6c16c02d605a80b4c16802cf059c0b2c16502c9058c0b1416282c505860b0816002c0057c0ae815c82b8))) else (if n < 14 then (if n < 13 then (0x66e0cd01988330065e0ca01928323063c0c7418d831606280c4c189030e06180c28183830606080c0417f82fe05f80bf017c02f505e60bc417702ee) else (0x6da0da01b3836406c60d881b1036006bc0d741ad035a06b20d601ab035306a20d381a6034c06920d201a3834306840cfc19e833c06760ce419c8338)) else (if n < 15 then (0x7400e801ce839a07320e5c1cb0396072a0e4c1c9039207240e481c8838e071a0e2c1c5038607040dfc1bd837b06f60de01bc037706e80dd01b9036e) else (0x7be0f6c1eb83d507a80f441e803cf07980f281e383c607860f0c1e003be077a0ef01dc03b607600eb41d683ac07540ea41d403a7074a0e901d103a1))))) else (if n < 24 then (if n < 20 then (if n < 18 then (if n < 17 then (0x8521098211041f083e107020e041b0834106020b8411081c1028203040508040ff81fe83fc07f40fd81fa83f107de0fb81f503e807d00f9c1f183e2) else (0x8da11a8234846508ca1190230846008bc116c22c845608a61144227844d0894111c2228443088610fc21e0439086a10d421a0431086210b8216842a)) else (if n < 19 then (0x97812ec25c84b8096c12cc25784ae095a12b425404a60946128c25184a009381258249048f091a12202430485090211fc23e847b08ec11d02390470) else (0x9f413e427c04f509e613c427784ec09d213a027284e309c2138026f84dc09b4135c26b04d509a6134c26984d1099c133826584ca098e131026104be))) else (if n < 22 then (if n < 21 then (0xa6e14d429905320a6014b8296852b0a5214a429385260a4a148c29105200a3c146c28d05180a2e145028985120a20143c28605080a0e140c28104fc) else (0xade15b82b7056b0ace159c2b205630ac015782ad05580aae15442a8054f0a9c15382a6854c0a9615242a405470a88150c2a105400a7c14f029d0537)) else (if n < 23 then (0xb6c16cc2d905af0b5816a42d305a50b4616802ce05980b2c16582cb05950b2816482c7858e0b1a16202c205810afe15f02bd85790aee15d42b88570) else (0xbe817c82f905f00bd817b02f585ea0bce17902ef85dd0bb617642eb05d40ba817442e785cf0b9e17302e505c90b92171c2e285c20b7c16f02db85b7)))) else (if n < 28 then (if n < 26 then (if n < 25 then (0xc5818ac31306230c44187c30e861a0c34186430c86170c2e185c30a86140c241840307060c0c18181830206010c0018002ff85fb0bf417e42fb05f4) else (0xce219bc337066b0cd0199433206620cc2197c32e865a0cb0195832a06510c9e193c327064a0c901908320063d0c7418e031b86350c6818c8318862f)) else (if n < 27 then (0xd601abc35606ab0d501a9435206a00d341a6034b06940d221a40346868a0d121a2434486880d0a1a0034006800cfc19ec33d06780cec19d83390671) else (0xdc01b7c36f06dd0db81b6c36b06d40da61b4436786ce0d9a1b2c36506c90d8e1b1436286c50d861afc35f86bd0d761ae835b86b60d661ac435806b0))) else (if n < 30 then (if n < 29 then (0xe361c6038b07140e241c44387870c0e0e1c1838207040e081c0438006fe0df81be837c86f70dee1bc837806ec0dd81ba837386e50dc61b8837006e0) else (0xeb41d643ac87580eaa1d543a9874e0e941d203a307450e881d0439f873d0e761ce039c07360e641cc4398072e0e5a1ca439287250e481c80390071e)) else (if n < 31 then (0xf4a1e8c3cf879c0f341e683cb87920f241e403c7078b0f121e243c407870f081e003c0077d0ef41de03b9876d0ed81da83b507680eca1d883b0075c) else (0xfda1fb43f687eb0fd41f943f207e30fc21f7c3ed87d60fac1f503e887d00f9c1f243e387c50f861ef43dd07b60f681ed03d807b00f5e1eb83d507a8)))))) else (if n < 48 then (if n < 40 then (if n < 36 then (if n < 34 then (if n < 33 then (0x1044207c40f081c1038206040b881410282044406880c10162020402080310021ffc3ff87ff0ffc1fe43fb87f60fec1fd83fa07f40fe61fc83f887ef) else (0x10bc216c42d085710ac215842a885410a4213c427084b109421244230842108420f841f083c107420dc41a8835106420c0417882c105620a44130823)) else (if n < 35 then (0x1132226044a889411262248447888e1118222c4450889110e22184428884110221f043c887610ea21cc438086d10d621a4434886510c6218c4310860) else (0x11cc239047188e111be237446e88dc11ac235446988d01198232c46408c51186230845f08bd117822ec45c88b8116622c445788ac114e2294450889e))) else (if n < 38 then (if n < 37 then (0x1238246448b891412222434486890c1210242048309041208240848088fe11fa23e847c88f811f023d847b08f511e623c047708ed11d823b047408e7) else (0x12ac25584aa894f129c25344a5894a129425244a20940127c24e849d093a127024e049b8934126824c8498892d125424a849389251248248448f891e)) else (if n < 39 then (0x134026784cf099d133226584ca09911318262c4c30983130025f84be897c12f225d44ba097212e025bc4b6896b12d025984b2095e12b625644ac0958) else (0x13b827684ec89d813ac27504ea09d2139c27344e409c5138426f84de89bc137426dc4db89b6136626c84d789af135c26b04d489a9134e268c4d189a0)))) else (if n < 44 then (if n < 42 then (if n < 41 then (0x1434286450b8a13142228405078a0e141c28345058a0a141028145000a0013fa27ec4fc89f713e827c04f709eb13d227a04f409e213be277c4ee09dc) else (0x14ac29445280a4d149429285238a451488290051e8a3c147628e051b8a35146828d05198a33146028b45158a28144a28905118a20143c287450e0a1b)) else (if n < 43 then (0x153a2a6854c0a94151e2a345468a87150a2a105418a82150229fc53e0a7c14f629ec53c0a7714ec29c45378a6c14d029985320a6014b8297052d0a59) else (0x15ba2b6c56d0ada15ac2b5456a0ad315a22b405668acc15982b185610ac0157e2af455c8ab815702adc55a8ab315602ab85558aa915522a945508aa0))) else (if n < 46 then (if n < 45 then (0x164a2c905918b20163c2c6858c8b17162c2c5858b0b12161e2c345850b0916102c145810aff15f82bdc57a8af315e02bb85758ae715c82b8c5708ae1) else (0x16ca2d885ae8b5b16b22d605ab8b5516aa2d505a88b4f16962d205a20b4216802cfc59f0b3d16722cdc59b8b3416662cbc5970b2d16562ca45948b27)) else (if n < 47 then (0x175c2eb05d38ba717462e885d10b9f173a2e645cb8b9717282e505c60b8b17122e1c5c28b8317002df05bd0b7716ec2dd05b98b7216de2db45b58b68) else (0x17f22fcc5f78bef17dc2fa85f48be617c42f845ed8bda17ae2f585ea0bd1179c2f305e40bc617862f085df8bbe177a2ef05dd0bb717682ec85d80bb0))))) else (if n < 56 then (if n < 52 then (if n < 50 then (if n < 49 then (0x188030f861e8c3b187030d461a0c31185c30b46158c28184e30986118c221840306c60d0c18182c30486080c0c181230246028c04180430045fd8bf9) else (0x18ec31d863b0c7418e631c06360c6918d231a06328c6018b8316862b8c5618aa315062a0c5418a431406278c4e189831286250c48188e310c6210c42)) else (if n < 51 then (0x195c32b46550ca9195032986518ca21940327c64e8c9b1936326864b8c951928324c6490c8e191c32306458c87190832106410c8118fe31f863d8c7a) else (0x19dc33b86760cea19ce33906720ce219c2337c66e0cda19b233546690ccf1998332c6650cc9198833006600cbe197a32f065c0cb7196c32cc6580cae))) else (if n < 54 then (if n < 53 then (0x1a5e34b46948d291a4c34946928d231a42347c68f0d1c1a34346468a0d111a1e342c6848d051a08340867f0cfd19f633e867c0cf619ea33cc6788cee) else (0x1ae035ac6b50d671ac835906b10d611ac035746ae0d5a1ab2355c6aa0d541aa435446a70d4b1a9235206a18d421a8234fc69e0d391a7034d46990d30)) else (if n < 55 then (0x1b7036cc6d90daf1b5636a86d40da81b5036946d10da01b3a36646cc0d951b2836486c70d8d1b1636186c20d831b0035f86bf0d7b1af035dc6b90d70) else (0x1c0638087010dff1bf837f06fd8df51be237c06f48de81bcc37906f20dde1bbc37686eb8dd31ba2373c6e60dcb1b94371c6e28dc21b7e36f06dd8dba)))) else (if n < 60 then (if n < 58 then (if n < 57 then (0x1c7c38f071b8e361c6a38c87188e301c6038b87168e2b1c5038a07130e251c42388070e0e191c2e38447070e0d1c1438247040e081c1038147018e03) else (0x1d083a047400e7e1cee39d473a8e741ce239c07368e681cce39947310e601cbe397872d8e591cb0395872a8e501c9839247240e441c8439087208e40)) else (if n < 59 then (0x1d883b0c7608ebd1d783ae875b8eb61d663ab47558eab1d543aa47538ea41d483a907510ea01d3c3a7074d0e961d283a447478e8b1d123a1c7428e84) else (0x1e063bfc77f8efe1df83be077b0ef31de23bc07778eed1dd83bac7738ee61dc83b8476f0edc1db23b4c7698ed11da03b387668ecc1d943b207638ec5))) else (if n < 62 then (if n < 61 then (0x1e8a3d0c7a10f3f1e7a3cec79d0f381e683ccc7998f321e603cac7940f251e423c7878e0f181e2c3c4c7890f0d1e183c2c7858f091e0e3c187828f03) else (0x1f063e087c08f801ef83df07be0f781ef03dd47b80f701edc3db47b48f661eca3d887b00f5c1eb43d647ac0f541ea43d407a78f4e1e9a3d2c7a50f49)) else (if n < 63 then (0x1f923f207e20fc41f7c3ef47de0fba1f703ed87d80faf1f583eac7d40fa71f4c3e907d08fa01f383e687cc8f991f2e3e547ca0f901f183e2c7c38f84) else (0x200040007fe8ffb1ff23fe07fb0ff51fe63fc87f80fee1fda3fb07f58feb1fd43f947f18fe31fc43f847f00fde1fbc3f747ed8fd91fb03f507e88fce))))))) else (if n < 96 then (if n < 80 then (if n < 72 then (if n < 68 then (if n < 66 then (if n < 65 then (0x205e40b08141027204a408c81110222040407c80f101d203a406c80b1015202a4050809901220204038806900b201440208039005200640008001000) else (0x20f241d483a107020d841ac834906720ce4198832106020be417082d105920b0415482a105120a0412882410462088410c821103c207840e081b9032)) else (if n < 67 then (0x216c42d485990b2216242c085710ac2150429c85310a42140427884d909a212e424c84910902120422c844108821084210842108020fe41f883e907c) else (0x21f643e887c90f721ea43d487a10f321dc43b487510e821c8438886f90db21b0435486810ce219a433486610c8218c431486190c1217c42f485d90b7))) else (if n < 70 then (if n < 69 then (0x227244e089b1134226644c8898112f225a44b489391242244447c88e111a2232445488a111322224440887910d2214442088211022202440487e90fd) else (0x22f645e48bb917522e245bc8b6116a22cc45908b1116022bc45708ae115c22b2455c8ab115522aa454c8a6914a229245188a21143227e44f489e113b)) else (if n < 71 then (0x237e46f88df11bc237046dc8da11b0235646a88d411a7234a46888d091a0233c466c8cc9198232646408c7918c2316462c8c49182230045fc8be117c) else (0x23fa47ec8fc11f823f047dc8fb11f323e447bc8f491e723c847808ef91db23b447608ec11d523a647488e811d0239e47388e591ca239247108e111c0)))) else (if n < 76 then (if n < 74 then (if n < 73 then (0x248a4910920923e247648e491b1235246848c4917922d2452489891112222438487090d1218242e4840907920b240a4810902120123fc47f88fe91fd) else (0x251c4a24944128525044a08940127d24f849e893a927324e449b8936126b24d0499c931926024bc496c92c125824b0495892a9251249c49349241246)) else (if n < 75 then (0x259c4b2c96412c725884b0495f92be257a4ae095b92b525644abc95712ac25584aa495392a625484a8c950129f253c4a7094e1299252c4a549481290) else (0x261e4c34985930a26104c18982930326044bf897e12fb25ee4bd497892ef25d84b9c97312e425c44b8496f92dd25b64b6c96d12d725ae4b4c96892d0))) else (if n < 78 then (if n < 77 then (0x26a04d349a5134926904d109a1934226804d0099e1337266c4cd499a1331265c4cac993932626484c8498f931e26384c7098c931626284c489891312) else (0x270a4e089c0937f26fc4df09be137926ea4dd09b9137226dc4db49b6136b26d24d989b2936526c64d849b0135e26ba4d689ac135726ac4d4c9a91352)) else (if n < 79 then (0x277c4ef49dc93b8276c4ed89da13b227624ec09d713ac27584eb09d593aa27524e989d213a027364e609cb939727284e409c6938c27144e289c51386) else (0x280a4ffc9ff13fc27f64fdc9fb93f427e04fb89f513e827cc4f949f013de27ba4f689ec93d827aa4f4c9e913cf27984f2c9e413c527864f089e013be))))) else (if n < 88 then (if n < 84 then (if n < 82 then (if n < 81 then (0x28a05138a261449288c5110a219442288250f8a1e943a287050d0a19142f285850a8a149426284a507ca0f141a282e5058a09141128225034a039407) else (0x292a524ca48948e291a5230a451489290c5210a40147d28f651e4a3b947528e851b0a36146928d2519ca31946128bc5178a2e945928b25150a291450)) else (if n < 83 then (0x29ae535ca6a94d329a45344a6694cc29925324a6394c329845304a6014be297852e0a5a94b1295e52b0a5594ab295252a0a5394a529465278a4d9498) else (0x2a3e5474a8e15192a2a5448a88150d2a165424a82150129fc53eca7c14f729ec53cca7894ee29d453a8a7514e929ce5398a7114e029ba5370a6d94d9))) else (if n < 86 then (if n < 85 then (0x2abe556caab95572aaa5548aa8154d2a965524aa415482a8e550caa095402a7c54e8a9a15342a6654c0a97952d2a5854aca9515262a4c5494a91951f) else (0x2b4c5690ad215a02b385668acc15942b22563cac515892b105614ac295842b085604abf957e2afa55f0abd95792ae655ccab8956c2ad05598ab19560)) else (if n < 87 then (0x2bc8578caf115e02bba5770aed95d82baa574cae815cd2b9a5730ae615cb2b925720ae295c42b865700ade15bb2b7256d8adb15b32b6056bcad515a7) else (0x2c485884b10961e2c305860b0b96152c245840b0616092c0e5814b0196002c0057ecafc15f62bea57ccaf915f22be257c0af795ed2bd2579caf315e5)))) else (if n < 92 then (if n < 90 then (if n < 89 then (0x2cba5974b2c96572cae5950b2916512ca25938b26964a2c925924b2316442c865908b1f163b2c7058ccb19162e2c5858b0b1516282c4e5898b121624) else (0x2d505a9cb5296a22d385a68b4c16952d265a44b48168e2d185a2cb4396842d065a08b40167d2cf459d4b3a166f2cd859a8b3396632cc45988b301660)) else (if n < 91 then (0x2dc25b7cb6e16db2db25b58b6b16d32d9e5b38b6616cc2d925b20b6416c62d8c5b18b6116c02d785adcb5b16b62d6a5accb5916b12d565aa8b5516a8) else (0x2e305c50b8a17132e245c40b86970b2e145c28b8417082e0e5c18b8197022dfe5bf8b7e16fc2df45be0b7c16f42de65bccb7796ec2dd25b9cb7216e2))) else (if n < 94 then (if n < 93 then (0x2ebe5d6cbac97542ea25d3cba697482e8e5d14ba217432e845cf8b9e973b2e705cd4b9a17302e5a5cacb9517242e465c8cb90971f2e3a5c70b8d1719) else (0x2f3c5e74bce979b2f2e5e5cbca97932f205e34bc5978a2f0e5e10bbf977c2ef65de8bbc97772eec5dd4bba17722ee25db8bb6976c2ed65da0bb39762)) else (if n < 95 then (0x2fb45f5cbea97d42fa25f40be717cb2f965f24be317c42f845f08bdf17be2f745edcbdb17b52f645ec4bd717ac2f565ea8bd517a92f4c5e94bd117a0) else (0x301e6038c06980c30186028c05180a3012601cc01180130026004bff97fd2ff85fe0bfa97f42fe65fbcbf617ec2fd25fa0bf217e42fc45f84bef17dd)))))) else (if n < 112 then (if n < 104 then (if n < 100 then (if n < 98 then (if n < 97 then (0x30ac6148c28985030a06130c26184a308c610cc1e983b307260dcc191830305e60b0c15182a304a6084c0f981d3038606cc0b18153026604cc099811) else (0x31406278c4d9898312c6258c4a1893311a6220c43188331006200c3e187930f061dcc3b987530e461c0c37186e30d26198c33186430c26174c2d9858)) else (if n < 99 then (0x31c06380c6e18db31b6635cc6998d231a0633cc6718ca31906320c6298c3318262fcc5e18bb317462e0c5b18b2315a62acc5598a8314e629cc5318a4) else (0x32406478c8e991b32326458c8a191432206438c849909320e6418c821902320063fcc7e18fc31f863e8c7c98f431e263bcc7718ec31d463a0c7298e2))) else (if n < 102 then (if n < 101 then (0x32a0653cca6994a32926518ca2994332826504c9e993b327664ecc9c9937326c64d4c999932326264bcc96992c32546494c92192332446484c901920) else (0x331c6628cc51988330c6614cc1198033006600cbd997832ee65dccbb997632e665c0cb7996c32d465a0cb3196032b8656ccac195532a86544ca81950)) else (if n < 103 then (0x339e6738ce619cb33926720ce319c3338066f8cdc19b6336466c4cd899af335866a8cd419a633466684ccf999e3338666cccc199533246644cc7998f) else (0x3414681cd031a0534026800d0019ff33f867e8cfa19f433e467c0cf719ec33d667a4cf499e933ce679ccf319e633c66784cef19dd33b46754cea19d1)))) else (if n < 108 then (if n < 106 then (if n < 105 then (0x34926910d211a3e347668e4d1b9a37346c68d0d189a31346268bcd161a2c3454689cd129a2334426870d0c9a16342a6850d0a1a10341c6838d061a0c) else (0x351e6a2cd449a87350a6a10d409a7f34f869e0d399a7234e269b8d361a6b34d469a8d351a6834c86980d2e9a5b34b4695cd2a1a51349c6934d251a49)) else (if n < 107 then (0x358c6b10d611ac0357c6af4d5e1ab935706adcd5a9ab435666ac8d591ab135606abcd549aa8354c6a88d501a9d35386a64d4c9a9535246a48d489a90) else (0x35fc6bf4d7c9af835e86bc4d781aee35da6bb0d749ae835cc6b94d711ae035bc6b74d6d9ada35b26b5cd6b9ad535a66b48d681ace359c6b2cd649ac9))) else (if n < 110 then (if n < 109 then (0x367c6cf0d9c9b36366a6cc8d991b2f365a6cb4d969b2b36546ca4d931b2436426c80d8f9b1d36366c60d8b9b1436226c3cd869b0b36106c1cd831b04) else (0x371c6e30dc51b8537066e04dbf9b7b36f46de0db99b7136dc6da8db21b6036ba6d74dae9b5a36b06d4cda99b5236a26d34da51b48368e6d14da21b42)) else (if n < 111 then (0x37a66f48de79bcf37986f2cde59bc737886f04dde9bbd37766ee4ddb1bb337626ebcdd69baa374e6e94dd11ba0373e6e70dcd9b9b372e6e58dc99b90) else (0x383a7064e0c1c18382c7048e089c0f38167028e031c0438067008dff1bfb37f46fd8df91bef37d26fa0df31be537c86f90df09be137bc6f68deb9bd6))))) else (if n < 120 then (if n < 116 then (if n < 114 then (if n < 113 then (0x38bc7170e2d9c5938b0715ce2b1c5438a6714ce281c4a38907110e219c42388070f4e1e9c3a387270d8e1a1c31386070bce161c2b38527094e109c1e) else (0x391c7230e461c8939107220e429c85390a7204e3f1c7a38ec71d4e399c7238de71b8e371c6e38dc71b4e359c6a38d471a4e339c6638c67180e301c5f)) else (if n < 115 then (0x398e731ce629cc439867304e5f1cbd397272e0e5b9cb4396872c8e579cad395472a0e539ca6394c728ce511ca0393c7278e4e9c9c39327260e499c92) else (0x3a24743ce869d0b3a107410e821d023a0273fce7e1cfa39f273d8e7a1cf239dc73b4e761cea39ca738ce711cdd39b67360e689cd0399e7330e649cc8))) else (if n < 118 then (if n < 117 then (0x3a8e7518ea11d403a8074f8e9e9d3b3a7674ece9d1d373a6c74d4e991d313a6074b4e961d2a3a507494e911d1f3a367468e8c9d183a307458e8a1d12) else (0x3b1a7620ec21d823afc75f0ebc9d763aec75d4eb99d713ae075b4eb59d6a3ad07598eb29d633ac27584eae1d5a3ab07550ea91d503a9a7530ea49d48)) else (if n < 119 then (0x3b9a772cee49dc63b847708ee09dc03b7e76f4ede1dba3b7476d8eda1db23b6076bced49da83b50768ced11da13b3e7674ece9d993b2a7650ec81d8d) else (0x3c12781cf031e043c027804f001dfe3bf877ecefc9df83bec77d0ef91ded3bd477a0ef31de53bc87784ef01dde3bb67760eeb9dd73ba87748ee81dce)))) else (if n < 124 then (if n < 122 then (if n < 121 then (0x3c8a7914f209e403c7a78e8f1c9e363c6878c4f171e293c4c7898f111e223c3c7878f0c9e183c2e7850f099e123c207838f069e0d3c1a782cf051e0a) else (0x3d187a24f449e863d0079f4f3d9e7a3cf079d8f3a9e703cdc79acf349e663ccc7994f319e613cbe7970f2d1e563ca67944f279e4c3c96792cf251e49)) else (if n < 123 then (0x3da07b38f661ecb3d967b24f641ec63d8a7b00f5f1ebd3d767adcf5a1eb13d5e7ab0f551ea83d4c7a8cf509e9f3d3a7a5cf4b9e933d207a40f469e8c) else (0x3e0e7c18f829f043e067bf8f7e9efb3df67be0f7b9ef33de47bb8f761eeb3dd47ba0f739ee73dca7b8cf719ee13dba7b74f6c9ed73dae7b54f6a1ed0))) else (if n < 126 then (if n < 125 then (0x3e8a7d0cfa09f3f3e7a7cf0f9e1f383e6a7cd4f9a1f323e607cb4f961f283e4c7c8cf911f1f3e387c5cf8b1f143e267c48f871f0b3e147c28f841f07) else (0x3ef87decfbd1f783eec7dd4fba9f723ee27dbcfb59f6b3ed27da4fb39f653eca7d8cfb01f593eac7d54faa9f513ea27d38fa69f4b3e947d24fa41f47)) else (if n < 127 then (0x3f7c7ee8fdb1fb63f607ec0fd79fab3f547ea0fd31fa53f467e88fcf9f9e3f367e6cfcd1f983f2c7e50fc91f903f1c7e30fc51f893f0c7e10fc01f7e) else (0x3ff87fe8ffb1ff43fe47fbcff61fea3fd07f9cff29fe33fc67f88fef9fdd3fb87f5cfea9fd53fa87f4cfe91fd03f987f2cfe51fc83f8e7f10fe19fc2)))))))) else (if n < 192 then (if n < 160 then (if n < 144 then (if n < 136 then (if n < 132 then (if n < 130 then (if n < 129 then (0x407a80f101ca038406c80d501a2030405c80b5016202b405680a501220234042807900ea01d4036806500c201640288045007200c401480190022000) else (0x410081f103d207740ec81d1039207040dc81b1035206840cc8195032a06240c2817902ea05b40b4816102b205540a28141028204a40948119021203e)) else (if n < 131 then (0x417082dd05b20b5416682c9057a0af415682ad05520a74140827504da09b4132825d04ba095412a8245047a08e4116822d0452088410c82150422082) else (0x41f083d907b20f541e483b9076a0ec41d483a507220e141bc837506d20d841a8834d06820ce4198832d065a0c841888311061a0c1417e82f505da0b9))) else (if n < 134 then (if n < 133 then (0x425884ad094a129424e848d091a11f423a847508da1194232846108b211542288449087210d42128421082a1054206840907ea0fc41f683e907ca0f9) else (0x42e685c10b8216d42d285a50b1a16142be85750ad215842ac85510a8a14f429885250a2a1434284850109da13a427084dd09aa135426884c90982130)) else (if n < 135 then (0x436c86d50daa1b4436286bd0d6a1aa434c86910d0a19f433a866d0cd219a432e86550c92190431686290c42186430a860d0c0217a42ee85dd0ba2174) else (0x43ec87d50f9a1f343e687c90f821ee43da87b10f4a1e843ce87890f121de43bc87690ed21d743a4873d0e621ca438e87190e1a1c0437e86ed0dda1b7)))) else (if n < 140 then (if n < 138 then (if n < 137 then (0x446088b91162229445288a1112a2224440887d10e221b4434886110b2213441c88311052208440e88151022202440087fd0ffa1fc43f487e50fba1f6) else (0x44e089b1135a26744c6898d130a25f44bc897512c225844ae8945128224e4498892912322464488890d120a240447e88f911f223a446e88d5119a232)) else (if n < 139 then (0x456e8ad1159a2b0455c8ab115422a645488a7d14fa29d45368a6914c2296452a8a4d148228f451a8a2d145228a450e8a11141227e44f889e1139a273) else (0x45d88ba917422e845ce8b99172a2e145bc8b6d16c22d645a88b4d16822cf459c8b2d16522c9458c8b15162a2c545868b0916022c0457c8ae915ca2b8))) else (if n < 142 then (if n < 141 then (0x466e8cd1198a330465e8ca1192a323463c8c7518da31646288c4d189230e46188c29183a30646088c0517fa2fe45f88bf117c22f545e68bc517722ee) else (0x46da8da11b3a36446c68d891b1236046bc8d751ad235a46b28d611ab235346a28d391a6234c46928d211a3a34346848cfd19ea33c46768ce519ca338)) else (if n < 143 then (0x47408e811cea39a47328e5d1cb2396472a8e4d1c9239247248e491c8a38e471a8e2d1c5238647048dfd1bda37b46f68de11bc237746e88dd11b9236e) else (0x47be8f6d1eba3d547a88f451e823cf47988f291e3a3c647868f0d1e023be477a8ef11dc23b647608eb51d6a3ac47548ea51d423a7474a8e911d123a1))))) else (if n < 152 then (if n < 148 then (if n < 146 then (if n < 145 then (0x48529099211241f483e907120e241b4834906120ba411481c9029203240548048ff91fea3fc47f48fd91faa3f147de8fb91f523e847d08f9d1f1a3e2) else (0x48da91a9234a46548ca9191230a46048bc916d22ca45648a69145227a44d4894911d222a443488690fd21e2439486a90d521a2431486290b9216a42a)) else (if n < 147 then (0x497892ed25ca4b8496c92cd257a4ae495a92b525424a64946928d251a4a049389259249248f491a92212432485490291fd23ea47b48ec91d12392470) else (0x49f493e527c24f549e693c5277a4ec49d293a1272a4e349c2938126fa4dc49b4935d26b24d549a6934d269a4d1499c9339265a4ca498e931126124be))) else (if n < 150 then (if n < 149 then (0x4a6e94d529925324a6094b9296a52b4a5294a5293a5264a4a948d29125204a3c946d28d25184a2e9451289a5124a20943d28625084a0e940d28124fc) else (0x4ade95b92b7256b4ace959d2b225634ac095792ad25584aae95452a8254f4a9c95392a6a54c4a9695252a425474a88950d2a125404a7c94f129d2537)) else (if n < 151 then (0x4b6c96cd2d925af4b5896a52d325a54b4696812ce25984b2c96592cb25954b2896492c7a58e4b1a96212c225814afe95f12bda5794aee95d52b8a570) else (0x4be897c92f925f04bd897b12f5a5ea4bce97912efa5dd4bb697652eb25d44ba897452e7a5cf4b9e97312e525c94b92971d2e2a5c24b7c96f12dba5b7)))) else (if n < 156 then (if n < 154 then (if n < 153 then (0x4c5898ad31326234c44987d30ea61a4c34986530ca6174c2e985d30aa6144c249841307260c4c18981930226014c0098012ffa5fb4bf497e52fb25f4) else (0x4ce299bd337266b4cd0999533226624cc2997d32ea65a4cb0995932a26514c9e993d327264a4c909909320263d4c7498e131ba6354c6898c9318a62f)) else (if n < 155 then (0x4d609abd35626ab4d509a9535226a04d349a6134b26944d229a41346a68a4d129a25344a6884d0a9a0134026804cfc99ed33d26784cec99d93392671) else (0x4dc09b7d36f26dd4db89b6d36b26d44da69b45367a6ce4d9a9b2d36526c94d8e9b15362a6c54d869afd35fa6bd4d769ae935ba6b64d669ac535826b0))) else (if n < 158 then (if n < 157 then (0x4e369c6138b27144e249c45387a70c4e0e9c1938227044e089c0538026fe4df89be937ca6f74dee9bc937826ec4dd89ba9373a6e54dc69b8937026e0) else (0x4eb49d653aca7584eaa9d553a9a74e4e949d213a327454e889d0539fa73d4e769ce139c27364e649cc5398272e4e5a9ca5392a7254e489c81390271e)) else (if n < 159 then (0x4f4a9e8d3cfa79c4f349e693cba7924f249e413c7278b4f129e253c427874f089e013c0277d4ef49de13b9a76d4ed89da93b527684eca9d893b0275c) else (0x4fda9fb53f6a7eb4fd49f953f227e34fc29f7d3eda7d64fac9f513e8a7d04f9c9f253e3a7c54f869ef53dd27b64f689ed13d827b04f5e9eb93d527a8)))))) else (if n < 176 then (if n < 168 then (if n < 164 then (if n < 162 then (if n < 161 then (0x5044a07d40f281c5038a06140ba8145028a045406a80c5016a021402280350029ffd3ffa7ff4ffc9fe53fba7f64fec9fd93fa27f44fe69fc93f8a7ef) else (0x50bca16d42d285750aca15942aa85450a4a13d427284b5094a12542328425084a0f941f283c5074a0dd41aa8355064a0c1417a82c5056a0a54132823)) else (if n < 163 then (0x5132a26144aa8945126a249447a88e5118a22d4452889510ea219442a8845102a1f143ca87650eaa1cd438286d50d6a1a5434a86550c6a18d4312860) else (0x51cca391471a8e151bea37546ea8dc51aca355469a8d05198a32d46428c55186a30945f28bd5178a2ed45ca8b85166a2c5457a8ac514ea295450a89e))) else (if n < 166 then (if n < 165 then (0x5238a46548ba9145222a435486a90c5210a42148329045208a409480a8fe51faa3e947ca8f851f0a3d947b28f551e6a3c147728ed51d8a3b147428e7) else (0x52aca5594aaa94f529ca5354a5a94a5294a5254a22940527ca4e949d293a5270a4e149ba9345268a4c9498a92d5254a4a9493a9255248a48548fa91e)) else (if n < 167 then (0x5340a6794cf299d5332a6594ca29915318a62d4c329835300a5f94bea97c52f2a5d54ba297252e0a5bd4b6a96b52d0a5994b2295e52b6a5654ac2958) else (0x53b8a7694eca9d853aca7514ea29d2539ca7354e429c55384a6f94dea9bc5374a6dd4dba9b65366a6c94d7a9af535ca6b14d4a9a9534ea68d4d1a9a0)))) else (if n < 172 then (if n < 170 then (if n < 169 then (0x5434a86550baa135422a841507aa0e541ca835505aa0a5410a8155002a0053faa7ed4fca9f753e8a7c14f729eb53d2a7a14f429e253bea77d4ee29dc) else (0x54aca9455282a4d5494a929523aa455488a90151eaa3c5476a8e151baa355468a8d1519aa335460a8b5515aa28544aa891511aa20543ca87550e2a1b)) else (if n < 171 then (0x553aaa6954c2a94551eaa35546aa87550aaa11541aa825502a9fd53e2a7c54f6a9ed53c2a7754eca9c5537aa6c54d0a9995322a6054b8a97152d2a59) else (0x55baab6d56d2ada55acab5556a2ad355a2ab41566aacc5598ab195612ac0557eaaf555caab85570aadd55aaab35560aab9555aaa95552aa95550aaa0))) else (if n < 174 then (if n < 173 then (0x564aac91591ab20563cac6958cab17562cac5958b2b12561eac355852b095610ac155812aff55f8abdd57aaaf355e0abb9575aae755c8ab8d570aae1) else (0x56caad895aeab5b56b2ad615abab5556aaad515a8ab4f5696ad215a22b425680acfd59f2b3d5672acdd59bab345666acbd5972b2d5656aca5594ab27)) else (if n < 175 then (0x575caeb15d3aba75746ae895d12b9f573aae655cbab975728ae515c62b8b5712ae1d5c2ab835700adf15bd2b7756ecadd15b9ab7256deadb55b5ab68) else (0x57f2afcd5f7abef57dcafa95f4abe657c4af855edabda57aeaf595ea2bd1579caf315e42bc65786af095dfabbe577aaef15dd2bb75768aec95d82bb0))))) else (if n < 184 then (if n < 180 then (if n < 178 then (if n < 177 then (0x5880b0f961eac3b5870b0d561a2c31585cb0b5615ac28584eb099611ac225840b06d60d2c18582cb0496082c0c5812b025602ac045804b0055fdabf9) else (0x58ecb1d963b2c7458e6b1c16362c6958d2b1a1632ac6058b8b16962bac5658aab15162a2c5458a4b141627ac4e5898b1296252c48588eb10d6212c42)) else (if n < 179 then (0x595cb2b56552ca95950b299651aca25940b27d64eac9b5936b26964bac955928b24d6492c8e591cb231645ac875908b2116412c8158feb1f963dac7a) else (0x59dcb3b96762cea59ceb3916722ce259c2b37d66e2cda59b2b3556692ccf5998b32d6652cc95988b3016602cbe597ab2f165c2cb7596cb2cd6582cae))) else (if n < 182 then (if n < 181 then (0x5a5eb4b5694ad295a4cb495692ad235a42b47d68f2d1c5a34b46568a2d115a1eb42d684ad055a08b40967f2cfd59f6b3e967c2cf659eab3cd678acee) else (0x5ae0b5ad6b52d675ac8b5916b12d615ac0b5756ae2d5a5ab2b55d6aa2d545aa4b5456a72d4b5a92b5216a1ad425a82b4fd69e2d395a70b4d56992d30)) else (if n < 183 then (0x5b70b6cd6d92daf5b56b6a96d42da85b50b6956d12da05b3ab6656cc2d955b28b6496c72d8d5b16b6196c22d835b00b5f96bf2d7b5af0b5dd6b92d70) else (0x5c06b8097012dff5bf8b7f16fdadf55be2b7c16f4ade85bccb7916f22dde5bbcb7696ebadd35ba2b73d6e62dcb5b94b71d6e2adc25b7eb6f16ddadba)))) else (if n < 188 then (if n < 186 then (if n < 185 then (0x5c7cb8f171bae365c6ab8c9718ae305c60b8b9716ae2b5c50b8a17132e255c42b88170e2e195c2eb8457072e0d5c14b8257042e085c10b815701ae03) else (0x5d08ba057402e7e5ceeb9d573aae745ce2b9c1736ae685cceb9957312e605cbeb97972dae595cb0b95972aae505c98b9257242e445c84b909720ae40)) else (if n < 187 then (0x5d88bb0d760aebd5d78bae975baeb65d66bab5755aeab5d54baa5753aea45d48ba917512ea05d3cba7174d2e965d28ba45747ae8b5d12ba1d742ae84) else (0x5e06bbfd77faefe5df8bbe177b2ef35de2bbc1777aeed5dd8bbad773aee65dc8bb8576f2edc5db2bb4d769aed15da0bb39766aecc5d94bb21763aec5))) else (if n < 190 then (if n < 189 then (0x5e8abd0d7a12f3f5e7abced79d2f385e68bccd799af325e60bcad7942f255e42bc7978e2f185e2cbc4d7892f0d5e18bc2d785af095e0ebc19782af03) else (0x5f06be097c0af805ef8bdf17be2f785ef0bdd57b82f705edcbdb57b4af665ecabd897b02f5c5eb4bd657ac2f545ea4bd417a7af4e5e9abd2d7a52f49)) else (if n < 191 then (0x5f92bf217e22fc45f7cbef57de2fba5f70bed97d82faf5f58bead7d42fa75f4cbe917d0afa05f38be697ccaf995f2ebe557ca2f905f18be2d7c3af84) else (0x6000c0017feaffb5ff2bfe17fb2ff55fe6bfc97f82fee5fdabfb17f5afeb5fd4bf957f1afe35fc4bf857f02fde5fbcbf757edafd95fb0bf517e8afce))))))) else (if n < 224 then (if n < 208 then (if n < 200 then (if n < 196 then (if n < 194 then (if n < 193 then (0x605ec0b18143027604ac08d81130226040c07d80f301d603ac06d80b3015602ac051809b0126020c039806b00b6014c021803b0056006c0018003000) else (0x60f2c1d583a307060d8c1ad834b06760cec199832306060bec17182d305960b0c15582a305160a0c12982430466088c10d821303c6078c0e181bb032)) else (if n < 195 then (0x616cc2d5859b0b26162c2c185730ac6150c29d85330a46140c27984db09a612ec24d84930906120c22d84430886108c211842308060fec1f983eb07c) else (0x61f6c3e987cb0f761eac3d587a30f361dcc3b587530e861c8c38986fb0db61b0c35586830ce619ac33586630c8618cc315861b0c1617cc2f585db0b7))) else (if n < 198 then (if n < 197 then (0x6272c4e189b31346266c4c9898312f625ac4b5893b1246244c47d88e311a6232c45588a31136222c441887b10d6214c42188231026202c40587eb0fd) else (0x62f6c5e58bbb17562e2c5bd8b6316a62ccc5918b1316062bcc5718ae315c62b2c55d8ab315562aac54d8a6b14a6292c5198a23143627ec4f589e313b)) else (if n < 199 then (0x637ec6f98df31bc6370c6dd8da31b06356c6a98d431a7634ac6898d0b1a0633cc66d8ccb1986326c6418c7b18c6316c62d8c4b1826300c5fd8be317c) else (0x63fac7ed8fc31f863f0c7dd8fb31f363e4c7bd8f4b1e763c8c7818efb1db63b4c7618ec31d563a6c7498e831d0639ec7398e5b1ca6392c7118e131c0)))) else (if n < 204 then (if n < 202 then (if n < 201 then (0x648ac911920b23e6476c8e591b32356468c8c5917b22d6452c89991132226438c87190d3218642ec841907b20b640ac811902320163fcc7f98feb1fd) else (0x651cca2594432856504ca09940327d64f8c9e993ab27364e4c9b9936326b64d0c99d931b26064bcc96d92c325864b0c95992ab251649cc9359243246)) else (if n < 203 then (0x659ccb2d96432c76588cb0595fb2be657acae195bb2b56564cabd95732ac6558caa5953b2a66548ca8d950329f653cca7194e3299652cca559483290) else (0x661ecc35985b30a6610cc19982b3036604cbf997e32fb65eecbd5978b2ef65d8cb9d97332e465c4cb8596fb2dd65b6cb6d96d32d765aecb4d968b2d0))) else (if n < 206 then (if n < 205 then (0x66a0cd359a533496690cd119a1b3426680cd0199e3337666cccd599a3331665cccad993b3266648cc8598fb31e6638cc7198cb3166628cc499893312) else (0x670ace099c0b37f66fccdf19be337966eacdd19b9337266dccdb59b6336b66d2cd999b2b36566c6cd859b0335e66bacd699ac335766accd4d9a93352)) else (if n < 207 then (0x677ccef59dcb3b8676cced99da33b26762cec19d733ac6758ceb19d5b3aa6752ce999d233a06736ce619cbb3976728ce419c6b38c6714ce299c53386) else (0x680acffd9ff33fc67f6cfdd9fbb3f467e0cfb99f533e867cccf959f033de67bacf699ecb3d867aacf4d9e933cf6798cf2d9e433c56786cf099e033be))))) else (if n < 216 then (if n < 212 then (if n < 210 then (if n < 209 then (0x68a0d139a263449688cd111a21b4426882d0f9a1eb43a6870d0d1a19342f6858d0a9a14b426684ad07da0f341a682ed059a0934116822d035a03b407) else (0x692ad24da48b48e691ad231a453489690cd211a40347d68f6d1e5a3bb47568e8d1b1a36346968d2d19da31b46168bcd179a2eb45968b2d151a293450)) else (if n < 211 then (0x69aed35da6ab4d369a4d345a66b4cc6992d325a63b4c36984d305a6034be6978d2e1a5ab4b1695ed2b1a55b4ab6952d2a1a53b4a56946d279a4db498) else (0x6a3ed475a8e35196a2ad449a88350d6a16d425a82350169fcd3eda7c34f769ecd3cda78b4ee69d4d3a9a7534e969ced399a7134e069bad371a6db4d9))) else (if n < 214 then (if n < 213 then (0x6abed56daabb5576aaad549aa8354d6a96d525aa435486a8ed50daa0b5406a7cd4e9a9a35346a66d4c1a97b52d6a58d4ada9535266a4cd495a91b51f) else (0x6b4cd691ad235a06b38d669acc35946b22d63dac535896b10d615ac2b5846b08d605abfb57e6afad5f1abdb5796ae6d5cdab8b56c6ad0d599ab1b560)) else (if n < 215 then (0x6bc8d78daf135e06bbad771aedb5d86baad74dae835cd6b9ad731ae635cb6b92d721ae2b5c46b86d701ade35bb6b72d6d9adb35b36b60d6bdad535a7) else (0x6c48d885b10b61e6c30d861b0bb6156c24d841b0636096c0ed815b01b6006c00d7edafc35f66bead7cdaf935f26be2d7c1af7b5ed6bd2d79daf335e5)))) else (if n < 220 then (if n < 218 then (if n < 217 then (0x6cbad975b2cb6576caed951b2936516ca2d939b26b64a6c92d925b2336446c86d909b1f363b6c70d8cdb19362e6c58d8b1b1536286c4ed899b123624) else (0x6d50da9db52b6a26d38da69b4c36956d26da45b48368e6d18da2db43b6846d06da09b40367d6cf4d9d5b3a366f6cd8d9a9b33b6636cc4d989b303660)) else (if n < 219 then (0x6dc2db7db6e36db6db2db59b6b36d36d9edb39b6636cc6d92db21b6436c66d8cdb19b6136c06d78daddb5b36b66d6adacdb5936b16d56daa9b5536a8) else (0x6e30dc51b8a37136e24dc41b86b70b6e14dc29b8437086e0edc19b81b7026dfedbf9b7e36fc6df4dbe1b7c36f46de6dbcdb77b6ec6dd2db9db7236e2))) else (if n < 222 then (if n < 221 then (0x6ebedd6dbacb7546ea2dd3dba6b7486e8edd15ba237436e84dcf9b9eb73b6e70dcd5b9a37306e5adcadb9537246e46dc8db90b71f6e3adc71b8d3719) else (0x6f3cde75bceb79b6f2ede5dbcab7936f20de35bc5b78a6f0ede11bbfb77c6ef6dde9bbcb7776eecddd5bba37726ee2ddb9bb6b76c6ed6dda1bb3b762)) else (if n < 223 then (0x6fb4df5dbeab7d46fa2df41be737cb6f96df25be337c46f84df09bdf37be6f74deddbdb37b56f64dec5bd737ac6f56dea9bd537a96f4cde95bd137a0) else (0x701ee039c06b80c7018e029c05380a7012e01dc0138017002e005bffb7fd6ff8dfe1bfab7f46fe6dfbdbf637ec6fd2dfa1bf237e46fc4df85bef37dd)))))) else (if n < 240 then (if n < 232 then (if n < 228 then (if n < 226 then (if n < 225 then (0x70ace149c28b85070a0e131c26384a708ce10dc1eb83b7072e0ddc193830705ee0b1c15382a704ae085c0fb81d7038e06dc0b38157026e04dc09b811) else (0x7140e279c4db898712ce259c4a3893711ae221c4338837100e201c3e387970f0e1ddc3bb87570e4e1c1c37386e70d2e199c33386470c2e175c2db858)) else (if n < 227 then (0x71c0e381c6e38db71b6e35dc69b8d271a0e33dc6738ca7190e321c62b8c37182e2fdc5e38bb7174e2e1c5b38b2715ae2adc55b8a8714ee29dc5338a4) else (0x7240e479c8eb91b7232e459c8a39147220e439c84b909720ee419c8239027200e3fdc7e38fc71f8e3e9c7cb8f471e2e3bdc7738ec71d4e3a1c72b8e2))) else (if n < 230 then (if n < 229 then (0x72a0e53dca6b94a7292e519ca2b9437282e505c9eb93b7276e4edc9cb937726ce4d5c99b9327262e4bdc96b92c7254e495c9239237244e485c903920) else (0x731ce629cc53988730ce615cc139807300e601cbdb97872eee5ddcbbb97672e6e5c1cb7b96c72d4e5a1cb3396072b8e56dcac395572a8e545ca83950)) else (if n < 231 then (0x739ee739ce639cb7392e721ce339c37380e6f9cdc39b67364e6c5cd8b9af7358e6a9cd439a67346e685ccfb99e7338e66dccc39957324e645cc7b98f) else (0x7414e81dd033a057402e801d0039ff73f8e7e9cfa39f473e4e7c1cf739ec73d6e7a5cf4b9e973cee79dcf339e673c6e785cef39dd73b4e755cea39d1)))) else (if n < 236 then (if n < 234 then (if n < 233 then (0x7492e911d213a3e7476e8e5d1bba37746ce8d1d18ba317462e8bdd163a2c7454e89dd12ba237442e871d0cba16742ae851d0a3a10741ce839d063a0c) else (0x751eea2dd44ba87750aea11d40ba7f74f8e9e1d39ba7274e2e9b9d363a6b74d4e9a9d353a6874c8e981d2eba5b74b4e95dd2a3a51749ce935d253a49)) else (if n < 235 then (0x758ceb11d613ac0757ceaf5d5e3ab97570eaddd5abab47566eac9d593ab17560eabdd54baa8754cea89d503a9d7538ea65d4cba957524ea49d48ba90) else (0x75fcebf5d7cbaf875e8ebc5d783aee75daebb1d74bae875cceb95d713ae075bceb75d6dbada75b2eb5dd6bbad575a6eb49d683ace759ceb2dd64bac9))) else (if n < 238 then (if n < 237 then (0x767cecf1d9cbb36766aecc9d993b2f765aecb5d96bb2b7654eca5d933b247642ec81d8fbb1d7636ec61d8bbb147622ec3dd86bb0b7610ec1dd833b04) else (0x771cee31dc53b857706ee05dbfbb7b76f4ede1db9bb7176dceda9db23b6076baed75daebb5a76b0ed4dda9bb5276a2ed35da53b48768eed15da23b42)) else (if n < 239 then (0x77a6ef49de7bbcf7798ef2dde5bbc77788ef05ddebbbd7776eee5ddb3bb37762eebddd6bbaa774eee95dd13ba0773eee71dcdbb9b772eee59dc9bb90) else (0x783af065e0c3c18782cf049e08bc0f7816f029e033c047806f009dff3bfb77f4efd9df93bef77d2efa1df33be577c8ef91df0bbe177bcef69debbbd6))))) else (if n < 248 then (if n < 244 then (if n < 242 then (if n < 241 then (0x78bcf171e2dbc5978b0f15de2b3c5478a6f14de283c4a7890f111e21bc427880f0f5e1ebc3a7872f0d9e1a3c317860f0bde163c2b7852f095e10bc1e) else (0x791cf231e463c897910f221e42bc85790af205e3f3c7a78ecf1d5e39bc7278def1b9e373c6e78dcf1b5e35bc6a78d4f1a5e33bc6678c6f181e303c5f)) else (if n < 243 then (0x798ef31de62bcc47986f305e5f3cbd7972f2e1e5bbcb47968f2c9e57bcad7954f2a1e53bca6794cf28de513ca0793cf279e4ebc9c7932f261e49bc92) else (0x7a24f43de86bd0b7a10f411e823d027a02f3fde7e3cfa79f2f3d9e7a3cf279dcf3b5e763cea79caf38de713cdd79b6f361e68bcd0799ef331e64bcc8))) else (if n < 246 then (if n < 245 then (0x7a8ef519ea13d407a80f4f9e9ebd3b7a76f4ede9d3d377a6cf4d5e993d317a60f4b5e963d2a7a50f495e913d1f7a36f469e8cbd187a30f459e8a3d12) else (0x7b1af621ec23d827afcf5f1ebcbd767aecf5d5eb9bd717ae0f5b5eb5bd6a7ad0f599eb2bd637ac2f585eae3d5a7ab0f551ea93d507a9af531ea4bd48)) else (if n < 247 then (0x7b9af72dee4bdc67b84f709ee0bdc07b7ef6f5ede3dba7b74f6d9eda3db27b60f6bded4bda87b50f68ded13da17b3ef675ecebd997b2af651ec83d8d) else (0x7c12f81df033e047c02f805f003dfe7bf8f7edefcbdf87becf7d1ef93ded7bd4f7a1ef33de57bc8f785ef03dde7bb6f761eebbdd77ba8f749ee83dce)))) else (if n < 252 then (if n < 250 then (if n < 249 then (0x7c8af915f20be407c7af8e9f1cbe367c68f8c5f173e297c4cf899f113e227c3cf879f0cbe187c2ef851f09be127c20f839f06be0d7c1af82df053e0a) else (0x7d18fa25f44be867d00f9f5f3dbe7a7cf0f9d9f3abe707cdcf9adf34be667cccf995f31be617cbef971f2d3e567ca6f945f27be4c7c96f92df253e49)) else (if n < 251 then (0x7da0fb39f663ecb7d96fb25f643ec67d8afb01f5f3ebd7d76faddf5a3eb17d5efab1f553ea87d4cfa8df50be9f7d3afa5df4bbe937d20fa41f46be8c) else (0x7e0efc19f82bf047e06fbf9f7ebefb7df6fbe1f7bbef37de4fbb9f763eeb7dd4fba1f73bee77dcafb8df71bee17dbafb75f6cbed77daefb55f6a3ed0))) else (if n < 254 then (if n < 253 then (0x7e8afd0dfa0bf3f7e7afcf1f9e3f387e6afcd5f9a3f327e60fcb5f963f287e4cfc8df913f1f7e38fc5df8b3f147e26fc49f873f0b7e14fc29f843f07) else (0x7ef8fdedfbd3f787eecfdd5fbabf727ee2fdbdfb5bf6b7ed2fda5fb3bf657ecafd8dfb03f597eacfd55faabf517ea2fd39fa6bf4b7e94fd25fa43f47)) else (if n < 255 then (0x7f7cfee9fdb3fb67f60fec1fd7bfab7f54fea1fd33fa57f46fe89fcfbf9e7f36fe6dfcd3f987f2cfe51fc93f907f1cfe31fc53f897f0cfe11fc03f7e) else (0x7ff8ffe9ffb3ff47fe4ffbdff63fea7fd0ff9dff2bfe37fc6ff89fefbfdd7fb8ff5dfeabfd57fa8ff4dfe93fd07f98ff2dfe53fc87f8eff11fe1bfc2))))))))
def read (i : Nat) := (rootWord (i/32) >>> (52*(i%32))) % (2^52)
def raw (i : Nat) := (bucketWord (i/32) >>> (15*(i%32))) % (2^15)
def cut := EvenQuick.capped raw 8192 16384
end FastTable16


namespace FastTable16

def readTable : PackedEven.Table := ⟨16384,read⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem read_agrees : PackedEven.Range
    (fun i => Packed49M16CHLE15F12.t16.value i == read i) 0 16384 := by
  apply PackedEven.range_by_chunks (block := 64) (chunks := 256) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel

theorem read_valid : PackedEven.Valid 4 9 12 readTable :=
  PackedEven.transfer_valid Packed49M16CHLE15F12.v16 (by rfl) read_agrees

theorem read_sorted : EvenFast.Increasing 16384 read := read_valid.sorted

theorem read_covers_root {k : ℕ} (he : k%2 = 0) (h5 : k%5 ≠ 0)
    (digits : TwoDigitEven.goodLow 4 9 16 k) :
    ∃ i < 16384, read i = k % 2500000000000000 :=
  read_valid.covers_root he h5 digits

end FastTable16


namespace Grid49
open EvenSquareSearch EvenQuick FastTable16

/-- Piecewise tests give a pointwise fact without reducing a 16,384-term conjunction. -/
private theorem by_blocks {f : ℕ → Bool} {size block chunks : ℕ} (hb : 0 < block)
    (cap : size ≤ chunks*block)
    (checks : ∀ j < chunks, span f (j*block) (min block (size-j*block)) = true) :
    ∀ i < size, f i = true := by
  intro i hi
  have hj : i/block < chunks := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have low := Nat.div_mul_le_self i block
  have next : i < (i/block+1)*block :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at next
  exact span_sound f _ _ i low (by omega) (checks (i/block) hj)

def step (i : ℕ) := decide (cut i ≤ cut (i+1))
def item (i : ℕ) := decide (cut (read i / 305175781250) ≤ i ∧ i < cut (read i / 305175781250+1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step_pass : ∀ i < 8192, step i = true := by
  apply by_blocks (block := 64) (chunks := 128) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem item_pass : ∀ i < 16384, item i = true := by
  apply by_blocks (block := 64) (chunks := 256) (by decide) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel

theorem grid : BucketSpec read cut 16384 305175781250 := by
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < 8192
    · exact of_decide_eq_true (step_pass i hi)
    · simp [cut,capped,hi,show ¬ i+1 < 8192 by omega]
  · intro i hi
    exact of_decide_eq_true (item_pass i hi)

end Grid49


namespace Full49
open EvenSquareSearch EvenSquareDigits FastTable16

def width (L : ℕ) : ℕ :=
  if 41 ≤ L then max 3 ((L+1)/2-11) else max 3 ((L+1)/2-10)
def extra (L : ℕ) : ℕ := min 7 (width L/2)
def top (L : ℕ) : ℕ := width L-extra L
def shift (L : ℕ) : ℕ := L-width L

def Checked (L : ℕ) : Prop :=
  QuickHigh.fullLayer 4 9 (shift L) (extra L) (top L) 16 16384 305175781250
    2500000000000000 read cut = true

theorem from_words (L : ℕ)
    (h : eachWord 4 9 (fun w => w < 10^(top L-1) ||
      QuickArithmetic.coarse 4 9 (shift L) (extra L) 16 16384 305175781250
        2500000000000000 read cut w) (top L) 0 = true) : Checked L := h

private theorem layout {L : ℕ} (hl : 31 ≤ L) (hh : L ≤ 54) :
    0 < top L ∧ shift L + extra L + (top L-1) = L-1 ∧
      shift L + extra L + (top L-1+1) = L := by
  unfold top shift extra width
  split <;> omega

private theorem digitsOK_eq (a b fuel x : ℕ) :
    digitsOK a b fuel x = tailDigits a b fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ f ih => simp only [digitsOK,tailDigits,ih]

theorem one_layer {k L : ℕ} (digits : AllDigits 4 9 (k^2))
    (he : k%2=0) (h5 : k%5≠0) (hk : 3<k) (hl : 31≤L) (hh : L≤54)
    (lo : 10^(L-1) ≤ k^2) (up : k^2 < 10^L) (checked : Checked L) :
    listed k = true := by
  obtain ⟨ht, elo, eup⟩ := layout hl hh
  have lower16 : 10^(16-1) ≤ k^2 :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : 16-1 ≤ L-1)) lo
  obtain ⟨i,hi,hr⟩ := read_covers_root he h5 (goodLow_of_digits digits lower16)
  have checked' : QuickHigh.fullLayer 4 9 (shift L) (extra L) (top L-1+1) 16 16384
      305175781250 2500000000000000 read cut = true := by
    rw [show top L-1+1=top L by omega]
    exact checked
  have lo' : 10^(shift L+extra L+(top L-1)) ≤ k^2 := by rwa [elo]
  have up' : k^2 < 10^(shift L+extra L+(top L-1+1)) := by rwa [eup]
  have accept := QuickHigh.fullLayer_sound digits lo' up' Grid49.grid
    (by decide : 0 < 2500000000000000) hi hr checked'
  have ok := tailDigits_div_true digits 16 54
  simpa only [acceptsRoot,he,show ((0:ℕ) != 0) = false from rfl,beq_eq_false_iff_ne.mpr h5,
    decide_eq_false (by omega : ¬ k≤3),Bool.false_or,digitsOK_eq,ok,Bool.not_true,
    Bool.or_false] using accept

/-- A prefix of the certified length interval gives the matching bound on roots.
For `E=27` the 24 premises are exactly the square lengths 31 through 54. -/
theorem no_large_to (E : ℕ) (hE : 0 < E) (hEmax : E ≤ 27)
    (tables : ∀ L, 31 ≤ L → L ≤ 2*E → Checked L)
    {k : ℕ} (large : 10^15 < k) (bound : k ≤ 10^E)
    (h10 : k%10 ≠ 0) (he : k%2 = 0) (digits : AllDigits 4 9 (k^2)) : False := by
  have kpos : k^2 ≠ 0 := pow_ne_zero _ (by omega)
  have strict : k < 10^E := by
    rcases lt_or_eq_of_le bound with h|e
    · exact h
    · exact False.elim (h10 (e ▸ Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 (Nat.ne_of_gt hE))))
  let L := Nat.log 10 (k^2)+1
  have lower : 10^(L-1) ≤ k^2 := by simpa [L] using Nat.pow_log_le_self 10 kpos
  have upper : k^2 < 10^L := Nat.lt_pow_succ_log_self (by decide) _
  have sqLower : 10^30 ≤ k^2 := Nat.pow_le_pow_left large.le 2
  have sqUpper : k^2 < 10^(2*E) := by
    rw [Nat.mul_comm 2 E,pow_mul]
    exact Nat.pow_lt_pow_left strict (by decide)
  have hfirst : 31 ≤ L := by
    have h := Nat.le_log_of_pow_le (by decide : 1<10) sqLower
    dsimp [L]
    omega
  have hlast : L ≤ 2*E :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) kpos).mpr sqUpper
  have h5 : k%5≠0 := by omega
  have hlist := one_layer digits he h5 (by omega) hfirst (by omega) lower upper
    (tables L hfirst hlast)
  simp [listed] at hlist
  omega

end Full49

namespace H49L31
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^2 || QuickArithmetic.coarse 4 9 25 3 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 0 = true := by decide +kernel
theorem all : eachWord 4 9 ck 3 0 = true := g0
end H49L31

namespace H49L32
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^2 || QuickArithmetic.coarse 4 9 26 3 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 0 = true := by decide +kernel
theorem all : eachWord 4 9 ck 3 0 = true := g0
end H49L32

namespace H49L33
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^3 || QuickArithmetic.coarse 4 9 26 3 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 9 = true := by decide +kernel
theorem all : eachWord 4 9 ck 4 0 = true := (EvenQuick.word_join (w := 0) g0 g1)
end H49L33

namespace H49L34
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^3 || QuickArithmetic.coarse 4 9 27 3 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 9 = true := by decide +kernel
theorem all : eachWord 4 9 ck 4 0 = true := (EvenQuick.word_join (w := 0) g0 g1)
end H49L34

namespace H49L35
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^3 || QuickArithmetic.coarse 4 9 27 4 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 9 = true := by decide +kernel
theorem all : eachWord 4 9 ck 4 0 = true := (EvenQuick.word_join (w := 0) g0 g1)
end H49L35

namespace H49L36
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^3 || QuickArithmetic.coarse 4 9 28 4 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 9 = true := by decide +kernel
theorem all : eachWord 4 9 ck 4 0 = true := (EvenQuick.word_join (w := 0) g0 g1)
end H49L36

namespace H49L37
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 28 4 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L37

namespace H49L38
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 29 4 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L38

namespace H49L39
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 29 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L39

namespace H49L40
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 30 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L40

namespace H49L41
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 31 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L41

namespace H49L42
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^4 || QuickArithmetic.coarse 4 9 32 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 94 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 99 = true := by decide +kernel
theorem all : eachWord 4 9 ck 5 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) g0 g1) (EvenQuick.word_join (w := 9) g2 g3))
end H49L42

namespace H49L43
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^5 || QuickArithmetic.coarse 4 9 32 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 6 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) g0 g1) (EvenQuick.word_join (w := 49) g2 g3)) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) g4 g5) (EvenQuick.word_join (w := 99) g6 g7)))
end H49L43

namespace H49L44
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^5 || QuickArithmetic.coarse 4 9 33 5 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 6 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) g0 g1) (EvenQuick.word_join (w := 49) g2 g3)) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) g4 g5) (EvenQuick.word_join (w := 99) g6 g7)))
end H49L44

namespace H49L45
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^5 || QuickArithmetic.coarse 4 9 33 6 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 6 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) g0 g1) (EvenQuick.word_join (w := 49) g2 g3)) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) g4 g5) (EvenQuick.word_join (w := 99) g6 g7)))
end H49L45

namespace H49L46
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^5 || QuickArithmetic.coarse 4 9 34 6 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 6 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) g0 g1) (EvenQuick.word_join (w := 49) g2 g3)) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) g4 g5) (EvenQuick.word_join (w := 99) g6 g7)))
end H49L46

namespace H49L47
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^6 || QuickArithmetic.coarse 4 9 34 6 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 4449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 4494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 4499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 4944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 4949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 4994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 4999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 9444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 9449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 9494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 9499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 9944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 9949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 9994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 9999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 7 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) g0 g1) (EvenQuick.word_join (w := 449) g2 g3)) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) g4 g5) (EvenQuick.word_join (w := 499) g6 g7))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) g8 g9) (EvenQuick.word_join (w := 949) g10 g11)) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) g12 g13) (EvenQuick.word_join (w := 999) g14 g15))))
end H49L47

namespace H49L48
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^6 || QuickArithmetic.coarse 4 9 35 6 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 4449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 4494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 4499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 4944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 4949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 4994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 4999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 9444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 9449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 9494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 9499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 9944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 9949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 9994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 9999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 7 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) g0 g1) (EvenQuick.word_join (w := 449) g2 g3)) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) g4 g5) (EvenQuick.word_join (w := 499) g6 g7))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) g8 g9) (EvenQuick.word_join (w := 949) g10 g11)) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) g12 g13) (EvenQuick.word_join (w := 999) g14 g15))))
end H49L48

namespace H49L49
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^6 || QuickArithmetic.coarse 4 9 35 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 4449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 4494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 4499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 4944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 4949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 4994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 4999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 9444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 9449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 9494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 9499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 9944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 9949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 9994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 9999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 7 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) g0 g1) (EvenQuick.word_join (w := 449) g2 g3)) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) g4 g5) (EvenQuick.word_join (w := 499) g6 g7))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) g8 g9) (EvenQuick.word_join (w := 949) g10 g11)) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) g12 g13) (EvenQuick.word_join (w := 999) g14 g15))))
end H49L49

namespace H49L50
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^6 || QuickArithmetic.coarse 4 9 36 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 4444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 4449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 4494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 4499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 4944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 4949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 4994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 4999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 9444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 9449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 9494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 9499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 9944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 9949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 9994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 9999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 7 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) g0 g1) (EvenQuick.word_join (w := 449) g2 g3)) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) g4 g5) (EvenQuick.word_join (w := 499) g6 g7))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) g8 g9) (EvenQuick.word_join (w := 949) g10 g11)) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) g12 g13) (EvenQuick.word_join (w := 999) g14 g15))))
end H49L50

namespace H49L51
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^7 || QuickArithmetic.coarse 4 9 36 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 44449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 44494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 44499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 44944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 44949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 44994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 44999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 49444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 49449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 49494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 49499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 49944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 49949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 49994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 49999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g16 : eachWord 4 9 ck 3 94444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g17 : eachWord 4 9 ck 3 94449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g18 : eachWord 4 9 ck 3 94494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g19 : eachWord 4 9 ck 3 94499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g20 : eachWord 4 9 ck 3 94944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g21 : eachWord 4 9 ck 3 94949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g22 : eachWord 4 9 ck 3 94994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g23 : eachWord 4 9 ck 3 94999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g24 : eachWord 4 9 ck 3 99444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g25 : eachWord 4 9 ck 3 99449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g26 : eachWord 4 9 ck 3 99494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g27 : eachWord 4 9 ck 3 99499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g28 : eachWord 4 9 ck 3 99944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g29 : eachWord 4 9 ck 3 99949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g30 : eachWord 4 9 ck 3 99994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g31 : eachWord 4 9 ck 3 99999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 8 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) (EvenQuick.word_join (w := 4444) g0 g1) (EvenQuick.word_join (w := 4449) g2 g3)) (EvenQuick.word_join (w := 449) (EvenQuick.word_join (w := 4494) g4 g5) (EvenQuick.word_join (w := 4499) g6 g7))) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) (EvenQuick.word_join (w := 4944) g8 g9) (EvenQuick.word_join (w := 4949) g10 g11)) (EvenQuick.word_join (w := 499) (EvenQuick.word_join (w := 4994) g12 g13) (EvenQuick.word_join (w := 4999) g14 g15)))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) (EvenQuick.word_join (w := 9444) g16 g17) (EvenQuick.word_join (w := 9449) g18 g19)) (EvenQuick.word_join (w := 949) (EvenQuick.word_join (w := 9494) g20 g21) (EvenQuick.word_join (w := 9499) g22 g23))) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) (EvenQuick.word_join (w := 9944) g24 g25) (EvenQuick.word_join (w := 9949) g26 g27)) (EvenQuick.word_join (w := 999) (EvenQuick.word_join (w := 9994) g28 g29) (EvenQuick.word_join (w := 9999) g30 g31)))))
end H49L51

namespace H49L52
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^7 || QuickArithmetic.coarse 4 9 37 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 44444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 44449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 44494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 44499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 44944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 44949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 44994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 44999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 49444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 49449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 49494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 49499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 49944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 49949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 49994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 49999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g16 : eachWord 4 9 ck 3 94444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g17 : eachWord 4 9 ck 3 94449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g18 : eachWord 4 9 ck 3 94494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g19 : eachWord 4 9 ck 3 94499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g20 : eachWord 4 9 ck 3 94944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g21 : eachWord 4 9 ck 3 94949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g22 : eachWord 4 9 ck 3 94994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g23 : eachWord 4 9 ck 3 94999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g24 : eachWord 4 9 ck 3 99444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g25 : eachWord 4 9 ck 3 99449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g26 : eachWord 4 9 ck 3 99494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g27 : eachWord 4 9 ck 3 99499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g28 : eachWord 4 9 ck 3 99944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g29 : eachWord 4 9 ck 3 99949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g30 : eachWord 4 9 ck 3 99994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g31 : eachWord 4 9 ck 3 99999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 8 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) (EvenQuick.word_join (w := 4444) g0 g1) (EvenQuick.word_join (w := 4449) g2 g3)) (EvenQuick.word_join (w := 449) (EvenQuick.word_join (w := 4494) g4 g5) (EvenQuick.word_join (w := 4499) g6 g7))) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) (EvenQuick.word_join (w := 4944) g8 g9) (EvenQuick.word_join (w := 4949) g10 g11)) (EvenQuick.word_join (w := 499) (EvenQuick.word_join (w := 4994) g12 g13) (EvenQuick.word_join (w := 4999) g14 g15)))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) (EvenQuick.word_join (w := 9444) g16 g17) (EvenQuick.word_join (w := 9449) g18 g19)) (EvenQuick.word_join (w := 949) (EvenQuick.word_join (w := 9494) g20 g21) (EvenQuick.word_join (w := 9499) g22 g23))) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) (EvenQuick.word_join (w := 9944) g24 g25) (EvenQuick.word_join (w := 9949) g26 g27)) (EvenQuick.word_join (w := 999) (EvenQuick.word_join (w := 9994) g28 g29) (EvenQuick.word_join (w := 9999) g30 g31)))))
end H49L52

namespace H49L53
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^8 || QuickArithmetic.coarse 4 9 37 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 444449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 444494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 444499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 444944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 444949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 444994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 444999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 449444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 449449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 449494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 449499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 449944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 449949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 449994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 449999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g16 : eachWord 4 9 ck 3 494444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g17 : eachWord 4 9 ck 3 494449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g18 : eachWord 4 9 ck 3 494494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g19 : eachWord 4 9 ck 3 494499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g20 : eachWord 4 9 ck 3 494944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g21 : eachWord 4 9 ck 3 494949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g22 : eachWord 4 9 ck 3 494994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g23 : eachWord 4 9 ck 3 494999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g24 : eachWord 4 9 ck 3 499444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g25 : eachWord 4 9 ck 3 499449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g26 : eachWord 4 9 ck 3 499494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g27 : eachWord 4 9 ck 3 499499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g28 : eachWord 4 9 ck 3 499944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g29 : eachWord 4 9 ck 3 499949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g30 : eachWord 4 9 ck 3 499994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g31 : eachWord 4 9 ck 3 499999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g32 : eachWord 4 9 ck 3 944444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g33 : eachWord 4 9 ck 3 944449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g34 : eachWord 4 9 ck 3 944494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g35 : eachWord 4 9 ck 3 944499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g36 : eachWord 4 9 ck 3 944944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g37 : eachWord 4 9 ck 3 944949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g38 : eachWord 4 9 ck 3 944994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g39 : eachWord 4 9 ck 3 944999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g40 : eachWord 4 9 ck 3 949444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g41 : eachWord 4 9 ck 3 949449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g42 : eachWord 4 9 ck 3 949494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g43 : eachWord 4 9 ck 3 949499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g44 : eachWord 4 9 ck 3 949944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g45 : eachWord 4 9 ck 3 949949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g46 : eachWord 4 9 ck 3 949994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g47 : eachWord 4 9 ck 3 949999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g48 : eachWord 4 9 ck 3 994444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g49 : eachWord 4 9 ck 3 994449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g50 : eachWord 4 9 ck 3 994494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g51 : eachWord 4 9 ck 3 994499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g52 : eachWord 4 9 ck 3 994944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g53 : eachWord 4 9 ck 3 994949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g54 : eachWord 4 9 ck 3 994994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g55 : eachWord 4 9 ck 3 994999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g56 : eachWord 4 9 ck 3 999444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g57 : eachWord 4 9 ck 3 999449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g58 : eachWord 4 9 ck 3 999494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g59 : eachWord 4 9 ck 3 999499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g60 : eachWord 4 9 ck 3 999944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g61 : eachWord 4 9 ck 3 999949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g62 : eachWord 4 9 ck 3 999994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g63 : eachWord 4 9 ck 3 999999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 9 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) (EvenQuick.word_join (w := 4444) (EvenQuick.word_join (w := 44444) g0 g1) (EvenQuick.word_join (w := 44449) g2 g3)) (EvenQuick.word_join (w := 4449) (EvenQuick.word_join (w := 44494) g4 g5) (EvenQuick.word_join (w := 44499) g6 g7))) (EvenQuick.word_join (w := 449) (EvenQuick.word_join (w := 4494) (EvenQuick.word_join (w := 44944) g8 g9) (EvenQuick.word_join (w := 44949) g10 g11)) (EvenQuick.word_join (w := 4499) (EvenQuick.word_join (w := 44994) g12 g13) (EvenQuick.word_join (w := 44999) g14 g15)))) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) (EvenQuick.word_join (w := 4944) (EvenQuick.word_join (w := 49444) g16 g17) (EvenQuick.word_join (w := 49449) g18 g19)) (EvenQuick.word_join (w := 4949) (EvenQuick.word_join (w := 49494) g20 g21) (EvenQuick.word_join (w := 49499) g22 g23))) (EvenQuick.word_join (w := 499) (EvenQuick.word_join (w := 4994) (EvenQuick.word_join (w := 49944) g24 g25) (EvenQuick.word_join (w := 49949) g26 g27)) (EvenQuick.word_join (w := 4999) (EvenQuick.word_join (w := 49994) g28 g29) (EvenQuick.word_join (w := 49999) g30 g31))))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) (EvenQuick.word_join (w := 9444) (EvenQuick.word_join (w := 94444) g32 g33) (EvenQuick.word_join (w := 94449) g34 g35)) (EvenQuick.word_join (w := 9449) (EvenQuick.word_join (w := 94494) g36 g37) (EvenQuick.word_join (w := 94499) g38 g39))) (EvenQuick.word_join (w := 949) (EvenQuick.word_join (w := 9494) (EvenQuick.word_join (w := 94944) g40 g41) (EvenQuick.word_join (w := 94949) g42 g43)) (EvenQuick.word_join (w := 9499) (EvenQuick.word_join (w := 94994) g44 g45) (EvenQuick.word_join (w := 94999) g46 g47)))) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) (EvenQuick.word_join (w := 9944) (EvenQuick.word_join (w := 99444) g48 g49) (EvenQuick.word_join (w := 99449) g50 g51)) (EvenQuick.word_join (w := 9949) (EvenQuick.word_join (w := 99494) g52 g53) (EvenQuick.word_join (w := 99499) g54 g55))) (EvenQuick.word_join (w := 999) (EvenQuick.word_join (w := 9994) (EvenQuick.word_join (w := 99944) g56 g57) (EvenQuick.word_join (w := 99949) g58 g59)) (EvenQuick.word_join (w := 9999) (EvenQuick.word_join (w := 99994) g60 g61) (EvenQuick.word_join (w := 99999) g62 g63))))))
end H49L53

namespace H49L54
open EvenSquareSearch FastTable16
def ck (w : Nat) := w < 10^8 || QuickArithmetic.coarse 4 9 38 7 16 16384 305175781250 2500000000000000 read cut w
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g0 : eachWord 4 9 ck 3 444444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g1 : eachWord 4 9 ck 3 444449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g2 : eachWord 4 9 ck 3 444494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g3 : eachWord 4 9 ck 3 444499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g4 : eachWord 4 9 ck 3 444944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g5 : eachWord 4 9 ck 3 444949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g6 : eachWord 4 9 ck 3 444994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g7 : eachWord 4 9 ck 3 444999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g8 : eachWord 4 9 ck 3 449444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g9 : eachWord 4 9 ck 3 449449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g10 : eachWord 4 9 ck 3 449494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g11 : eachWord 4 9 ck 3 449499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g12 : eachWord 4 9 ck 3 449944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g13 : eachWord 4 9 ck 3 449949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g14 : eachWord 4 9 ck 3 449994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g15 : eachWord 4 9 ck 3 449999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g16 : eachWord 4 9 ck 3 494444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g17 : eachWord 4 9 ck 3 494449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g18 : eachWord 4 9 ck 3 494494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g19 : eachWord 4 9 ck 3 494499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g20 : eachWord 4 9 ck 3 494944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g21 : eachWord 4 9 ck 3 494949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g22 : eachWord 4 9 ck 3 494994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g23 : eachWord 4 9 ck 3 494999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g24 : eachWord 4 9 ck 3 499444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g25 : eachWord 4 9 ck 3 499449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g26 : eachWord 4 9 ck 3 499494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g27 : eachWord 4 9 ck 3 499499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g28 : eachWord 4 9 ck 3 499944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g29 : eachWord 4 9 ck 3 499949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g30 : eachWord 4 9 ck 3 499994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g31 : eachWord 4 9 ck 3 499999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g32 : eachWord 4 9 ck 3 944444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g33 : eachWord 4 9 ck 3 944449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g34 : eachWord 4 9 ck 3 944494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g35 : eachWord 4 9 ck 3 944499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g36 : eachWord 4 9 ck 3 944944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g37 : eachWord 4 9 ck 3 944949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g38 : eachWord 4 9 ck 3 944994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g39 : eachWord 4 9 ck 3 944999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g40 : eachWord 4 9 ck 3 949444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g41 : eachWord 4 9 ck 3 949449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g42 : eachWord 4 9 ck 3 949494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g43 : eachWord 4 9 ck 3 949499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g44 : eachWord 4 9 ck 3 949944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g45 : eachWord 4 9 ck 3 949949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g46 : eachWord 4 9 ck 3 949994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g47 : eachWord 4 9 ck 3 949999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g48 : eachWord 4 9 ck 3 994444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g49 : eachWord 4 9 ck 3 994449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g50 : eachWord 4 9 ck 3 994494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g51 : eachWord 4 9 ck 3 994499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g52 : eachWord 4 9 ck 3 994944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g53 : eachWord 4 9 ck 3 994949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g54 : eachWord 4 9 ck 3 994994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g55 : eachWord 4 9 ck 3 994999 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g56 : eachWord 4 9 ck 3 999444 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g57 : eachWord 4 9 ck 3 999449 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g58 : eachWord 4 9 ck 3 999494 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g59 : eachWord 4 9 ck 3 999499 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g60 : eachWord 4 9 ck 3 999944 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g61 : eachWord 4 9 ck 3 999949 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g62 : eachWord 4 9 ck 3 999994 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem g63 : eachWord 4 9 ck 3 999999 = true := by decide +kernel
theorem all : eachWord 4 9 ck 9 0 = true := (EvenQuick.word_join (w := 0) (EvenQuick.word_join (w := 4) (EvenQuick.word_join (w := 44) (EvenQuick.word_join (w := 444) (EvenQuick.word_join (w := 4444) (EvenQuick.word_join (w := 44444) g0 g1) (EvenQuick.word_join (w := 44449) g2 g3)) (EvenQuick.word_join (w := 4449) (EvenQuick.word_join (w := 44494) g4 g5) (EvenQuick.word_join (w := 44499) g6 g7))) (EvenQuick.word_join (w := 449) (EvenQuick.word_join (w := 4494) (EvenQuick.word_join (w := 44944) g8 g9) (EvenQuick.word_join (w := 44949) g10 g11)) (EvenQuick.word_join (w := 4499) (EvenQuick.word_join (w := 44994) g12 g13) (EvenQuick.word_join (w := 44999) g14 g15)))) (EvenQuick.word_join (w := 49) (EvenQuick.word_join (w := 494) (EvenQuick.word_join (w := 4944) (EvenQuick.word_join (w := 49444) g16 g17) (EvenQuick.word_join (w := 49449) g18 g19)) (EvenQuick.word_join (w := 4949) (EvenQuick.word_join (w := 49494) g20 g21) (EvenQuick.word_join (w := 49499) g22 g23))) (EvenQuick.word_join (w := 499) (EvenQuick.word_join (w := 4994) (EvenQuick.word_join (w := 49944) g24 g25) (EvenQuick.word_join (w := 49949) g26 g27)) (EvenQuick.word_join (w := 4999) (EvenQuick.word_join (w := 49994) g28 g29) (EvenQuick.word_join (w := 49999) g30 g31))))) (EvenQuick.word_join (w := 9) (EvenQuick.word_join (w := 94) (EvenQuick.word_join (w := 944) (EvenQuick.word_join (w := 9444) (EvenQuick.word_join (w := 94444) g32 g33) (EvenQuick.word_join (w := 94449) g34 g35)) (EvenQuick.word_join (w := 9449) (EvenQuick.word_join (w := 94494) g36 g37) (EvenQuick.word_join (w := 94499) g38 g39))) (EvenQuick.word_join (w := 949) (EvenQuick.word_join (w := 9494) (EvenQuick.word_join (w := 94944) g40 g41) (EvenQuick.word_join (w := 94949) g42 g43)) (EvenQuick.word_join (w := 9499) (EvenQuick.word_join (w := 94994) g44 g45) (EvenQuick.word_join (w := 94999) g46 g47)))) (EvenQuick.word_join (w := 99) (EvenQuick.word_join (w := 994) (EvenQuick.word_join (w := 9944) (EvenQuick.word_join (w := 99444) g48 g49) (EvenQuick.word_join (w := 99449) g50 g51)) (EvenQuick.word_join (w := 9949) (EvenQuick.word_join (w := 99494) g52 g53) (EvenQuick.word_join (w := 99499) g54 g55))) (EvenQuick.word_join (w := 999) (EvenQuick.word_join (w := 9994) (EvenQuick.word_join (w := 99944) g56 g57) (EvenQuick.word_join (w := 99949) g58 g59)) (EvenQuick.word_join (w := 9999) (EvenQuick.word_join (w := 99994) g60 g61) (EvenQuick.word_join (w := 99999) g62 g63))))))
end H49L54

namespace Full49
theorem all_checked : ∀ L, 31 ≤ L → L ≤ 54 → Checked L := by
  intro L lo hi
  interval_cases L
  · exact from_words 31 H49L31.all
  · exact from_words 32 H49L32.all
  · exact from_words 33 H49L33.all
  · exact from_words 34 H49L34.all
  · exact from_words 35 H49L35.all
  · exact from_words 36 H49L36.all
  · exact from_words 37 H49L37.all
  · exact from_words 38 H49L38.all
  · exact from_words 39 H49L39.all
  · exact from_words 40 H49L40.all
  · exact from_words 41 H49L41.all
  · exact from_words 42 H49L42.all
  · exact from_words 43 H49L43.all
  · exact from_words 44 H49L44.all
  · exact from_words 45 H49L45.all
  · exact from_words 46 H49L46.all
  · exact from_words 47 H49L47.all
  · exact from_words 48 H49L48.all
  · exact from_words 49 H49L49.all
  · exact from_words 50 H49L50.all
  · exact from_words 51 H49L51.all
  · exact from_words 52 H49L52.all
  · exact from_words 53 H49L53.all
  · exact from_words 54 H49L54.all
end Full49

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1_H3_R2.H4 := by
  intro k large bound unit even _ digits _
  exact Full49.no_large_to 27 (by decide) (by decide) Full49.all_checked large bound unit even digits
