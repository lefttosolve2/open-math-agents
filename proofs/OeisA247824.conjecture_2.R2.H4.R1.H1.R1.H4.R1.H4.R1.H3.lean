import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
Step `OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3`: residue of the middle
special-leaf contribution modulo `70368744177663` (`2^46 - 1`) for `x = 30110134441897`,
`y = 31110`, `r ∈ Ico 17 2343`.

Credit: `@seionwon` (step reduction), `@tharunekam` (absolute prime-count certificates),
`@tushargupta-hy` (segmented sieve, bitmask Mobius decomposition, `WordMid`, `RankMid`,
upstream PR #188865), `@VestigeClub` (endpoint reduction for the counterexample found by
Khai-Hoan Nguyen-Dang).

This proof computes the exact middle special-leaf sum (`-1412023782326`) using word-aligned
64-bit SWAR popcount and exact suffix-difference rank queries, then reduces modulo
`70368744177663`.
-/

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
namespace H2Small
open H2Seg
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
end H2Phi
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
end H2Masks
end

section
namespace Swar64
open Finset

def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card

def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d

def pop64 (t : ℕ) : ℕ :=
  let v := Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)
  let u := Nat.add (Nat.land v 0x3333333333333333) (Nat.land (Nat.shiftRight v 2) 0x3333333333333333)
  let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) 0x0f0f0f0f0f0f0f0f
  Nat.mod w 255

def swar64 (M5 M3 M0F MFF T : ℕ) : ℕ :=
  let v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
  let u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
  let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
  let w1 := Nat.add w (Nat.shiftRight w 8)
  let w2 := Nat.add w1 (Nat.shiftRight w1 16)
  Nat.land (Nat.add w2 (Nat.shiftRight w2 32)) MFF

def rank2 (D tot T t : ℕ) : ℕ :=
  let r := Nat.land t 63
  let sh := Nat.sub t r
  let base := Nat.sub tot (Nat.mod (Nat.shiftRight D sh) 0xffffffffffffffff)
  let tail := pop64 (Nat.land (Nat.shiftRight T sh) (Nat.sub (Nat.shiftLeft 1 r) 1))
  Nat.add base tail

-- Base-B packing helper
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * B ^ i

theorem pack_digits (B t n : ℕ) : pack B (fun i => t / B ^ i % B) n = t % B ^ n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl

theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n + 1) = f 0 + B * pack B (fun i => f (i + 1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_comm, mul_assoc, add_comm]

theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B ^ i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

theorem pack_lt {B n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    pack B f n < B ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ]
    have h1 := Nat.mul_le_mul_right (B ^ n) (show f n + 1 ≤ B from hf n (by omega))
    have h2 := ih (fun i hi => hf i (by omega))
    nlinarith

-- Byte extraction
def byteAt (x k : ℕ) : ℕ := (x >>> (8 * k)) % 256

theorem byteAt_eq_div_mod (x k : ℕ) : byteAt x k = x / 256 ^ k % 256 := by
  unfold byteAt
  rw [Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [pow_mul]; rfl]

theorem byteAt_lt (x k : ℕ) : byteAt x k < 256 := Nat.mod_lt _ (by decide)

theorem testBit_byteAt (x k b : ℕ) :
    (byteAt x k).testBit b = (decide (b < 8) && x.testBit (8 * k + b)) := by
  unfold byteAt
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem byteAt_eq_zero_of_lt {x N k : ℕ} (hx : x < 256 ^ N) (hk : N ≤ k) : byteAt x k = 0 := by
  rw [byteAt_eq_div_mod]
  have h1 : 256 ^ N ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx h1), Nat.zero_mod]

theorem eq_of_byteAt_eq {x y : ℕ} (h : ∀ k, byteAt x k = byteAt y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun z => z.testBit (i % 8)) (h (i / 8))
  rw [testBit_byteAt, testBit_byteAt] at h1
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdiv : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simpa [hm, hdiv] using h1

theorem byteAt_land (x y k : ℕ) : byteAt (Nat.land x y) k = Nat.land (byteAt x k) (byteAt y k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (x &&& y) k).testBit b = (byteAt x k &&& byteAt y k).testBit b
  rw [testBit_byteAt, Nat.testBit_and, Nat.testBit_and, testBit_byteAt, testBit_byteAt]
  by_cases hb : b < 8 <;> simp [hb]

theorem byteAt_shiftRight_mul (x d k : ℕ) : byteAt (Nat.shiftRight x (8 * d)) k = byteAt x (d + k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (x >>> (8 * d)) k).testBit b = (byteAt x (d + k)).testBit b
  rw [testBit_byteAt, testBit_byteAt, Nat.testBit_shiftRight]
  have : 8 * d + (8 * k + b) = 8 * (d + k) + b := by omega
  rw [this]

theorem byteAt_shiftRight_land {x M s k : ℕ} (hs : s < 8) (hM : byteAt M k < 2 ^ (8 - s)) :
    byteAt (Nat.land (Nat.shiftRight x s) M) k = Nat.land (Nat.shiftRight (byteAt x k) s) (byteAt M k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt ((x >>> s) &&& M) k).testBit b = ((byteAt x k >>> s) &&& byteAt M k).testBit b
  rw [testBit_byteAt, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_shiftRight, testBit_byteAt, testBit_byteAt]
  by_cases hb : b < 8 - s
  · have hb8 : b < 8 := by omega
    have hbs : s + b < 8 := by omega
    have hidx : s + (8 * k + b) = 8 * k + (s + b) := by omega
    simp [hb8, hbs, hidx]
  · by_cases hb8 : b < 8
    · have hMf : (byteAt M k).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
      have hM2 : M.testBit (8 * k + b) = false := by
        have := testBit_byteAt M k b
        simp [hb8, hMf] at this
        exact this
      simp [hb8, hM2]
    · simp [hb8]

theorem byteAt_add {x y : ℕ} (h : ∀ k, byteAt x k + byteAt y k < 256) (k : ℕ) :
    byteAt (Nat.add x y) k = byteAt x k + byteAt y k := by
  have hx : ∃ N, x < 256 ^ N ∧ y < 256 ^ N ∧ k < N := by
    refine ⟨max (max x y) k + 1, ?_, ?_, by omega⟩
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
  obtain ⟨N, hxN, hyN, hkN⟩ := hx
  have hpx : pack 256 (byteAt x) N = x := by
    have := pack_digits 256 x N
    simp_rw [← byteAt_eq_div_mod] at this
    rw [this, Nat.mod_eq_of_lt hxN]
  have hpy : pack 256 (byteAt y) N = y := by
    have := pack_digits 256 y N
    simp_rw [← byteAt_eq_div_mod] at this
    rw [this, Nat.mod_eq_of_lt hyN]
  have hsum : Nat.add x y = pack 256 (fun j => byteAt x j + byteAt y j) N := by
    change x + y = _
    conv_lhs => rw [← hpx, ← hpy]
    unfold pack
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _; ring
  rw [byteAt_eq_div_mod, hsum]
  exact field_of_pack (by decide) (fun j => byteAt x j + byteAt y j) (fun j _ => h j) k hkN

theorem byteAt_sub {x y : ℕ} (h : ∀ k, byteAt y k ≤ byteAt x k) (k : ℕ) :
    byteAt (Nat.sub x y) k = byteAt x k - byteAt y k := by
  have hex : ∃ N, x < 256 ^ N ∧ y < 256 ^ N ∧ k < N := by
    refine ⟨max (max x y) k + 1, ?_, ?_, by omega⟩
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
  obtain ⟨N, hxN, hyN, hkN⟩ := hex
  set z := pack 256 (fun j => byteAt x j - byteAt y j) N
  have hzb : ∀ j, byteAt z j = byteAt x j - byteAt y j := by
    intro j
    by_cases hj : j < N
    · rw [byteAt_eq_div_mod]
      exact field_of_pack (by decide) _ (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) (byteAt_lt x i)) j hj
    · have hzlt : z < 256 ^ N := pack_lt _ (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) (byteAt_lt x i))
      rw [byteAt_eq_zero_of_lt hzlt (by omega), byteAt_eq_zero_of_lt hxN (by omega), byteAt_eq_zero_of_lt hyN (by omega)]
  have hadd : Nat.add z y = x := by
    apply eq_of_byteAt_eq
    intro j
    rw [byteAt_add (fun i => by rw [hzb]; have := h i; have := byteAt_lt x i; omega), hzb]
    have := h j; omega
  have hsub : Nat.sub x y = z := by
    change x - y = z
    have : z + y = x := hadd
    omega
  rw [hsub, hzb]

-- Byte 4-bit shift helper
theorem byteAt_shiftRight_four (u k : ℕ) :
    byteAt (Nat.shiftRight u 4) k = byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (u >>> 4) k).testBit b = _
  rw [testBit_byteAt, Nat.testBit_shiftRight]
  have hlt : byteAt u k / 16 < 2 ^ 4 := by
    have := byteAt_lt u k; omega
  have heq : byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16) =
      2 ^ 4 * (byteAt u (k + 1) % 16) + byteAt u k / 16 := by ring
  rw [heq, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hb : b < 4
  · simp only [hb, ↓reduceIte, show b < 8 by omega, decide_true, Bool.true_and]
    have hdiv16 : byteAt u k / 16 = byteAt u k >>> 4 := by rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv16, Nat.testBit_shiftRight, testBit_byteAt]
    have : 4 + (8 * k + b) = 8 * k + (4 + b) := by omega
    simp [show 4 + b < 8 by omega, this]
  · simp only [hb, ↓reduceIte]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, testBit_byteAt]
    by_cases hb8 : b < 8
    · have : 4 + (8 * k + b) = 8 * (k + 1) + (b - 4) := by omega
      simp [hb8, show b - 4 < 4 by omega, show b - 4 < 8 by omega, this]
    · simp [hb8, show ¬ (b - 4 < 4) by omega]

-- Single-byte SWAR popcount verified exhaustively for all 256 bytes
def bStep1 (b : ℕ) := Nat.sub b (Nat.land (Nat.shiftRight b 1) 0x55)
def bStep2 (b : ℕ) := Nat.add (Nat.land (bStep1 b) 0x33) (Nat.land (Nat.shiftRight (bStep1 b) 2) 0x33)
def bPop (b : ℕ) := Nat.add (Nat.mod (bStep2 b) 16) (Nat.div (bStep2 b) 16)

theorem byte_swar_ok : ∀ b : Fin 256,
    Nat.land (Nat.shiftRight b.val 1) 0x55 ≤ b.val ∧
    Nat.land (bStep1 b.val) 0x33 + Nat.land (Nat.shiftRight (bStep1 b.val) 2) 0x33 < 256 ∧
    bStep2 b.val % 16 ≤ 4 ∧
    bStep2 b.val / 16 ≤ 4 ∧
    bPop b.val = cntBits b.val 8 ∧
    bPop b.val ≤ 8 := by decide +kernel

theorem periodicF_eq_pack (step d : ℕ) (hstep : 0 < step) :
    periodicF step d = pack (2 ^ step) (fun _ => 1) (2 ^ d) := by
  induction d with
  | zero => simp [periodicF, pack]
  | succ d ih =>
    change (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) = _
    have hlt : periodicF step d < 2 ^ (step * 2 ^ d) := by
      rw [ih, pow_mul]
      exact pack_lt _ (fun _ _ => Nat.one_lt_two_pow (by omega))
    have hlor : (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) =
        2 ^ (step * 2 ^ d) * periodicF step d + periodicF step d := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < step * 2 ^ d
      · simp [hi, show ¬ step * 2 ^ d ≤ i by omega]
      · have hle : step * 2 ^ d ≤ i := by omega
        have hf : (periodicF step d).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))
        simp [hi, hle, hf]
    rw [hlor, ih, add_comm]
    unfold pack
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [one_mul, pow_mul, ← pow_add]

theorem byteAt_mul_periodic64 (c W k : ℕ) (hc : c < 2 ^ 64) :
    byteAt (Nat.mul c (periodicF 64 W)) k = if k < 8 * 2 ^ W then byteAt c (k % 8) else 0 := by
  have hp : Nat.mul c (periodicF 64 W) = pack (2 ^ 64) (fun _ => c) (2 ^ W) := by
    change c * periodicF 64 W = _
    rw [periodicF_eq_pack 64 W (by decide)]
    unfold pack
    rw [mul_sum]
    apply sum_congr rfl
    intro i _; ring
  have hlt : Nat.mul c (periodicF 64 W) < 256 ^ (8 * 2 ^ W) := by
    rw [hp, show (256 : ℕ) ^ (8 * 2 ^ W) = (2 ^ 64) ^ (2 ^ W) by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_mul]; congr 1; ring]
    exact pack_lt _ (fun _ _ => hc)
  split_ifs with hk
  · set j := k / 8
    have hj : j < 2 ^ W := by omega
    have hword : (Nat.mul c (periodicF 64 W)) / (2 ^ 64) ^ j % 2 ^ 64 = c := by
      rw [hp]; exact field_of_pack (by positivity) _ (fun _ _ => hc) j hj
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_byteAt, testBit_byteAt]
    by_cases hb : b < 8
    · simp only [hb, decide_true, Bool.true_and]
      have h1 := congrArg (fun z => z.testBit (8 * (k % 8) + b)) hword
      have h2 : (Nat.mul c (periodicF 64 W) / (2 ^ 64) ^ j % 2 ^ 64).testBit (8 * (k % 8) + b) =
          (Nat.mul c (periodicF 64 W)).testBit (64 * j + (8 * (k % 8) + b)) := by
        rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        simp [show 8 * (k % 8) + b < 64 by omega]
      rw [h2] at h1
      have hidx : 64 * j + (8 * (k % 8) + b) = 8 * k + b := by omega
      rw [hidx] at h1
      exact h1
    · simp [hb]
  · exact byteAt_eq_zero_of_lt hlt (by omega)

theorem byteAt_c5 (r : ℕ) (hr : r < 8) : byteAt 0x5555555555555555 r = 0x55 :=
  (show ∀ j : Fin 8, byteAt 0x5555555555555555 j.val = 0x55 from by decide +kernel) ⟨r, hr⟩
theorem byteAt_c3 (r : ℕ) (hr : r < 8) : byteAt 0x3333333333333333 r = 0x33 :=
  (show ∀ j : Fin 8, byteAt 0x3333333333333333 j.val = 0x33 from by decide +kernel) ⟨r, hr⟩
theorem byteAt_c0f (r : ℕ) (hr : r < 8) : byteAt 0x0f0f0f0f0f0f0f0f r = 0x0f :=
  (show ∀ j : Fin 8, byteAt 0x0f0f0f0f0f0f0f0f j.val = 0x0f from by decide +kernel) ⟨r, hr⟩
theorem byteAt_cff (r : ℕ) (hr : r < 8) : byteAt 0x00000000000000ff r = if r = 0 then 0xff else 0 :=
  (show ∀ j : Fin 8, byteAt 0x00000000000000ff j.val = if j.val = 0 then 0xff else 0 from by decide +kernel) ⟨r, hr⟩

theorem swar_bytes {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) :
    let P64 := periodicF 64 W
    let M5 := Nat.mul 0x5555555555555555 P64
    let M3 := Nat.mul 0x3333333333333333 P64
    let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
    let v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
    let u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
    let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
    ∀ k, byteAt w k = if k < 8 * 2 ^ W then cntBits (byteAt T k) 8 else 0 := by
  intro P64 M5 M3 M0F v u w k
  have hT256 : T < 256 ^ (8 * 2 ^ W) := by
    rwa [show (256 : ℕ) ^ (8 * 2 ^ W) = 2 ^ (64 * 2 ^ W) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]; congr 1; ring]
  have hM5 : ∀ j, byteAt M5 j = if j < 8 * 2 ^ W then 0x55 else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c5 _ (Nat.mod_lt _ (by decide))
    · rfl
  have hM3 : ∀ j, byteAt M3 j = if j < 8 * 2 ^ W then 0x33 else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c3 _ (Nat.mod_lt _ (by decide))
    · rfl
  have hM0F : ∀ j, byteAt M0F j = if j < 8 * 2 ^ W then 0x0f else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c0f _ (Nat.mod_lt _ (by decide))
    · rfl
  have hsh1 : ∀ j, byteAt (Nat.land (Nat.shiftRight T 1) M5) j =
      if j < 8 * 2 ^ W then Nat.land (Nat.shiftRight (byteAt T j) 1) 0x55 else 0 := by
    intro j
    rw [byteAt_shiftRight_land (by decide) (by rw [hM5]; split_ifs <;> decide), hM5]
    split_ifs <;> simp
  have hv : ∀ j, byteAt v j = if j < 8 * 2 ^ W then bStep1 (byteAt T j) else 0 := by
    intro j
    have hle : ∀ i, byteAt (Nat.land (Nat.shiftRight T 1) M5) i ≤ byteAt T i := by
      intro i; rw [hsh1]
      split_ifs with hi
      · exact (byte_swar_ok ⟨byteAt T i, byteAt_lt T i⟩).1
      · exact Nat.zero_le _
    rw [byteAt_sub hle, hsh1]
    split_ifs with hj
    · rfl
    · rw [byteAt_eq_zero_of_lt hT256 (by omega)]
  have hu : ∀ j, byteAt u j = if j < 8 * 2 ^ W then bStep2 (byteAt T j) else 0 := by
    intro j
    have ha : ∀ i, byteAt (Nat.land v M3) i = if i < 8 * 2 ^ W then Nat.land (bStep1 (byteAt T i)) 0x33 else 0 := by
      intro i; rw [byteAt_land, hv, hM3]; split_ifs <;> simp
    have hb : ∀ i, byteAt (Nat.land (Nat.shiftRight v 2) M3) i =
        if i < 8 * 2 ^ W then Nat.land (Nat.shiftRight (bStep1 (byteAt T i)) 2) 0x33 else 0 := by
      intro i
      rw [byteAt_shiftRight_land (by decide) (by rw [hM3]; split_ifs <;> decide), hv, hM3]
      split_ifs <;> simp
    have hadd_lt : ∀ i, byteAt (Nat.land v M3) i + byteAt (Nat.land (Nat.shiftRight v 2) M3) i < 256 := by
      intro i; rw [ha, hb]
      split_ifs with hi
      · exact (byte_swar_ok ⟨byteAt T i, byteAt_lt T i⟩).2.1
      · decide
    rw [byteAt_add hadd_lt, ha, hb]
    split_ifs <;> rfl
  have hu_nib : ∀ j, byteAt u j % 16 ≤ 4 ∧ byteAt u j / 16 ≤ 4 := by
    intro j; rw [hu]
    split_ifs with hj
    · exact ⟨(byte_swar_ok ⟨byteAt T j, byteAt_lt T j⟩).2.2.1, (byte_swar_ok ⟨byteAt T j, byteAt_lt T j⟩).2.2.2.1⟩
    · simp
  have hu_lt : ∀ j, byteAt u j + byteAt (Nat.shiftRight u 4) j < 256 := by
    intro j
    rw [byteAt_shiftRight_four]
    have h1 := hu_nib j
    have h2 := hu_nib (j + 1)
    omega
  rw [byteAt_land, byteAt_add hu_lt, hM0F]
  split_ifs with hk
  · rw [byteAt_shiftRight_four]
    have h1 := hu_nib k
    have h2 := hu_nib (k + 1)
    have hland : ∀ z, Nat.land z 0x0f = z % 16 := fun z => Nat.and_two_pow_sub_one_eq_mod z 4
    rw [hland]
    have hmod : (byteAt u k + (byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16))) % 16 =
        byteAt u k % 16 + byteAt u k / 16 := by omega
    rw [hmod, hu, if_pos hk]
    exact (byte_swar_ok ⟨byteAt T k, byteAt_lt T k⟩).2.2.2.2.1
  · simp

theorem cntBits_le (s N : ℕ) : cntBits s N ≤ N :=
  (card_filter_le ..).trans_eq (card_range N)

theorem cntBits_split (s a b : ℕ) : cntBits s (a + b) = cntBits s a + cntBits (s >>> a) b := by
  unfold cntBits
  have hu : (range (a + b)).filter (fun i => s.testBit i) =
      (range a).filter (fun i => s.testBit i) ∪
      ((range b).filter (fun j => (s >>> a).testBit j)).map (addLeftEmbedding a) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_map, addLeftEmbedding_apply, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hi, hb⟩
      by_cases h : i < a
      · left; exact ⟨h, hb⟩
      · right; refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le (by omega)]
    · rintro (⟨h1, h2⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hd : Disjoint ((range a).filter (fun i => s.testBit i))
      (((range b).filter (fun j => (s >>> a).testBit j)).map (addLeftEmbedding a)) := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [mem_filter, mem_range, mem_map, addLeftEmbedding_apply] at h1 h2
    obtain ⟨j, _, rfl⟩ := h2
    omega
  rw [hu, card_union_of_disjoint hd, card_map]

theorem cntBits_eq_sum_bytes (s m : ℕ) :
    cntBits s (8 * m) = ∑ k ∈ range m, cntBits (byteAt s k) 8 := by
  induction m with
  | zero => simp [cntBits]
  | succ m ih =>
    rw [show 8 * (m + 1) = 8 * m + 8 by ring, cntBits_split, ih, sum_range_succ]
    congr 1
    unfold cntBits
    congr 1
    ext b
    simp only [mem_filter, mem_range, Nat.testBit_shiftRight, testBit_byteAt]
    constructor
    · rintro ⟨hb, ht⟩; exact ⟨hb, by simp [hb, ht]⟩
    · rintro ⟨hb, ht⟩; simp [hb] at ht; exact ⟨hb, ht⟩

theorem cntBits_eq_sum_words (s m : ℕ) :
    cntBits s (64 * m) = ∑ j ∈ range m, cntBits ((s >>> (64 * j)) % 2 ^ 64) 64 := by
  induction m with
  | zero => simp [cntBits]
  | succ m ih =>
    rw [show 64 * (m + 1) = 64 * m + 64 by ring, cntBits_split, ih, sum_range_succ]
    congr 1
    unfold cntBits
    congr 1
    ext b
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hb, ht⟩; exact ⟨hb, by simp [hb, ht]⟩
    · rintro ⟨hb, ht⟩; simp [hb] at ht; exact ⟨hb, ht⟩

theorem pack_modEq_sum {B M n : ℕ} (hB : B ≡ 1 [MOD M]) (f : ℕ → ℕ) :
    pack B f n ≡ ∑ i ∈ range n, f i [MOD M] := by
  induction n with
  | zero => simp [pack, Nat.ModEq]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, sum_range_succ]
    refine ih.add ?_
    simpa using (hB.pow n).mul_left (f n)

theorem pop64_eq {t : ℕ} (ht : t < 2 ^ 64) : pop64 t = cntBits t 64 := by
  have hb := swar_bytes (T := t) (W := 0) (by simpa using ht)
  have hp0 : periodicF 64 0 = 1 := rfl
  simp only [hp0, show ∀ c, Nat.mul c 1 = c from fun _ => Nat.mul_one _] at hb
  set w := Nat.land (Nat.add
    (Nat.add (Nat.land (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 0x3333333333333333)
      (Nat.land (Nat.shiftRight (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 2) 0x3333333333333333))
    (Nat.shiftRight (Nat.add (Nat.land (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 0x3333333333333333)
      (Nat.land (Nat.shiftRight (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 2) 0x3333333333333333)) 4))
    0x0f0f0f0f0f0f0f0f
  change w % 255 = cntBits t 64
  have hwlt : w < 256 ^ 8 := by
    have h1 : w ≤ 0x0f0f0f0f0f0f0f0f := Nat.and_le_right
    omega
  have hwp : w = pack 256 (fun k => cntBits (byteAt t k) 8) 8 := by
    have hd := pack_digits 256 w 8
    rw [Nat.mod_eq_of_lt hwlt] at hd
    rw [← hd]
    unfold pack
    apply sum_congr rfl
    intro k hk
    dsimp only
    rw [← byteAt_eq_div_mod, hb k, if_pos (by simpa using mem_range.mp hk)]
  have hmod : w ≡ cntBits t 64 [MOD 255] := by
    rw [hwp, show (64 : ℕ) = 8 * 8 by decide, cntBits_eq_sum_bytes]
    exact pack_modEq_sum (by decide : 256 ≡ 1 [MOD 255]) _
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt (lt_of_le_of_lt (cntBits_le t 64) (by decide))]

theorem swar64_eq_pack {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) :
    let P64 := periodicF 64 W
    swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T =
      pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) := by
  intro P64
  set M5 := Nat.mul 0x5555555555555555 P64
  set M3 := Nat.mul 0x3333333333333333 P64
  set M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  set MFF := Nat.mul 0x00000000000000ff P64
  set v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
  set u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
  set w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
  set w1 := Nat.add w (Nat.shiftRight w 8)
  set w2 := Nat.add w1 (Nat.shiftRight w1 16)
  set w3 := Nat.add w2 (Nat.shiftRight w2 32)
  have hw : ∀ k, byteAt w k = if k < 8 * 2 ^ W then cntBits (byteAt T k) 8 else 0 :=
    swar_bytes hT
  have hw_le : ∀ k, byteAt w k ≤ 8 := fun k => by
    rw [hw]; split_ifs; exact cntBits_le _ _; exact Nat.zero_le _
  have hw1 : ∀ k, byteAt w1 k = byteAt w k + byteAt w (k + 1) := fun k => by
    rw [byteAt_add (fun i => by rw [show (8 : ℕ) = 8 * 1 by rfl, byteAt_shiftRight_mul]; have := hw_le i; have := hw_le (1 + i); omega)]
    rw [show (8 : ℕ) = 8 * 1 by rfl, byteAt_shiftRight_mul, Nat.add_comm 1 k]
  have hw1_le : ∀ k, byteAt w1 k ≤ 16 := fun k => by
    rw [hw1]; have := hw_le k; have := hw_le (k + 1); omega
  have hw2 : ∀ k, byteAt w2 k = byteAt w1 k + byteAt w1 (k + 2) := fun k => by
    rw [byteAt_add (fun i => by rw [show (16 : ℕ) = 8 * 2 by rfl, byteAt_shiftRight_mul]; have := hw1_le i; have := hw1_le (2 + i); omega)]
    rw [show (16 : ℕ) = 8 * 2 by rfl, byteAt_shiftRight_mul, Nat.add_comm 2 k]
  have hw2_le : ∀ k, byteAt w2 k ≤ 32 := fun k => by
    rw [hw2]; have := hw1_le k; have := hw1_le (k + 2); omega
  have hw3 : ∀ k, byteAt w3 k = byteAt w2 k + byteAt w2 (k + 4) := fun k => by
    rw [byteAt_add (fun i => by rw [show (32 : ℕ) = 8 * 4 by rfl, byteAt_shiftRight_mul]; have := hw2_le i; have := hw2_le (4 + i); omega)]
    rw [show (32 : ℕ) = 8 * 4 by rfl, byteAt_shiftRight_mul, Nat.add_comm 4 k]
  have hw3_sum : ∀ j < 2 ^ W, byteAt w3 (8 * j) = cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 := by
    intro j hj
    have h8 : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 = ∑ i ∈ range 8, cntBits (byteAt T (8 * j + i)) 8 := by
      rw [show (64 : ℕ) = 8 * 8 by decide, cntBits_eq_sum_bytes]
      apply sum_congr rfl
      intro i hi
      have hi8 := mem_range.mp hi
      congr 1
      apply Nat.eq_of_testBit_eq
      intro b
      rw [testBit_byteAt, testBit_byteAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hb : b < 8
      · have : 64 * j + (8 * i + b) = 8 * (8 * j + i) + b := by omega
        simp [hb, show 8 * i + b < 64 by omega, this]
      · simp [hb]
    rw [h8, hw3, hw2, hw2, hw1, hw1, hw1, hw1]
    simp only [hw, show 8 * j < 8 * 2 ^ W by omega,
      show 8 * j + 1 < 8 * 2 ^ W by omega, show 8 * j + 2 < 8 * 2 ^ W by omega,
      show 8 * j + 2 + 1 < 8 * 2 ^ W by omega, show 8 * j + 4 < 8 * 2 ^ W by omega,
      show 8 * j + 4 + 1 < 8 * 2 ^ W by omega, show 8 * j + 4 + 2 < 8 * 2 ^ W by omega,
      show 8 * j + 4 + 2 + 1 < 8 * 2 ^ W by omega, ↓reduceIte]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hMFF : ∀ k, byteAt MFF k = if k < 8 * 2 ^ W ∧ k % 8 = 0 then 0xff else 0 := fun k => by
    rw [byteAt_mul_periodic64 _ W k (by decide)]
    split_ifs with h1 h2
    · rw [byteAt_cff _ (Nat.mod_lt _ (by decide)), if_pos h2.2]
    · rw [byteAt_cff _ (Nat.mod_lt _ (by decide)), if_neg (fun hm => h2 ⟨h1, hm⟩)]
    · omega
    · rfl
  apply eq_of_byteAt_eq
  intro k
  change byteAt (Nat.land w3 MFF) k = _
  rw [byteAt_land, hMFF]
  have hplt : pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) < 256 ^ (8 * 2 ^ W) := by
    rw [show (256 : ℕ) ^ (8 * 2 ^ W) = (2 ^ 64) ^ (2 ^ W) by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_mul]; congr 1; ring]
    exact pack_lt _ (fun _ _ => lt_of_le_of_lt (cntBits_le _ _) (by decide))
  by_cases hk : k < 8 * 2 ^ W
  · set j := k / 8
    have hj : j < 2 ^ W := by omega
    have hword := field_of_pack (B := 2 ^ 64) (by positivity)
      (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64)
      (fun _ _ => lt_of_le_of_lt (cntBits_le _ _) (by decide)) j hj
    have hpb : byteAt (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W)) k =
        byteAt (cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (k % 8) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [testBit_byteAt, testBit_byteAt]
      by_cases hb : b < 8
      · simp only [hb, decide_true, Bool.true_and]
        have h1 := congrArg (fun z => z.testBit (8 * (k % 8) + b)) hword
        have h2 : (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) / (2 ^ 64) ^ j % 2 ^ 64).testBit (8 * (k % 8) + b) =
            (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W)).testBit (64 * j + (8 * (k % 8) + b)) := by
          rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          simp [show 8 * (k % 8) + b < 64 by omega]
        rw [h2, show 64 * j + (8 * (k % 8) + b) = 8 * k + b by omega] at h1
        exact h1
      · simp [hb]
    rw [hpb]
    by_cases hm : k % 8 = 0
    · simp only [hk, hm, and_self, ↓reduceIte]
      have hkeq : k = 8 * j := by omega
      rw [hkeq, hw3_sum j hj]
      have hland : ∀ z, Nat.land z 0xff = z % 256 := fun z => Nat.and_two_pow_sub_one_eq_mod z 8
      have hcntlt : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 < 256 :=
        lt_of_le_of_lt (cntBits_le _ _) (by decide)
      rw [hland, Nat.mod_eq_of_lt hcntlt]
      unfold byteAt
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      exact (Nat.mod_eq_of_lt hcntlt).symm
    · simp only [hk, hm, and_false, ↓reduceIte]
      change (byteAt w3 k &&& 0) = _
      rw [Nat.and_zero]
      have hlt256 : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 < 256 ^ 1 :=
        lt_of_le_of_lt (cntBits_le _ _) (by decide)
      exact (byteAt_eq_zero_of_lt hlt256 (by omega)).symm
  · simp only [hk, false_and, ↓reduceIte]
    change (byteAt w3 k &&& 0) = _
    rw [Nat.and_zero]
    exact (byteAt_eq_zero_of_lt hplt (by omega)).symm

theorem pack_shiftRight_words {B : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < B) (n q : ℕ) (hq : q ≤ n) :
    pack B f n / B ^ q = pack B (fun j => f (q + j)) (n - q) := by
  have h1 : pack B f n = pack B f q + B ^ q * pack B (fun j => f (q + j)) (n - q) := by
    unfold pack
    conv_lhs => rw [show n = q + (n - q) by omega]
    rw [sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_add]; ring
  have hlt : pack B f q < B ^ q := pack_lt f (fun j _ => hf j)
  have hBpos : 0 < B ^ q := by
    have : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    positivity
  rw [h1, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hlt, zero_add]

theorem swar64_shift_mod {T W q : ℕ} (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hq : q ≤ 2 ^ W) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    Nat.mod (Nat.shiftRight D (64 * q)) 0xffffffffffffffff =
      ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 := by
  intro P64 D
  have hD : D = pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) :=
    swar64_eq_pack hT
  have hsh : Nat.shiftRight D (64 * q) =
      pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) (2 ^ W - q) := by
    change D >>> (64 * q) = _
    rw [Nat.shiftRight_eq_div_pow, hD, pow_mul]
    exact pack_shiftRight_words _ (fun j => lt_of_le_of_lt (cntBits_le _ _) (by decide)) (2 ^ W) q hq
  change Nat.shiftRight D (64 * q) % 0xffffffffffffffff = _
  rw [hsh]
  have hmod := pack_modEq_sum (M := 0xffffffffffffffff) (by decide : 2 ^ 64 ≡ 1 [MOD 0xffffffffffffffff])
    (fun j => cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) (n := 2 ^ W - q)
  have hsum_le : ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 < 0xffffffffffffffff := by
    calc ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64
        ≤ ∑ _j ∈ range (2 ^ W - q), 64 := sum_le_sum (fun j _ => cntBits_le _ 64)
      _ = (2 ^ W - q) * 64 := by simp
      _ ≤ 64 * 2 ^ W := by nlinarith [Nat.sub_le (2 ^ W) q]
      _ < 0xffffffffffffffff := hW
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt hsum_le]

theorem swar64_tot {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) (hW : 64 * 2 ^ W < 0xffffffffffffffff) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    Nat.mod D 0xffffffffffffffff = cntBits T (64 * 2 ^ W) := by
  intro P64 D
  have h := swar64_shift_mod (q := 0) hT hW (Nat.zero_le _)
  dsimp only at h
  rw [Nat.mul_zero, Nat.sub_zero] at h
  have hsr : Nat.shiftRight D 0 = D := rfl
  rw [hsr] at h
  rw [h, cntBits_eq_sum_words]
  simp only [Nat.zero_add]

theorem rank2_eq {T W t : ℕ} (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (ht : t ≤ 64 * 2 ^ W) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    rank2 D (Nat.mod D 0xffffffffffffffff) T t = cntBits T t := by
  intro P64 D
  unfold rank2
  have hr : Nat.land t 63 = t % 64 := Nat.and_two_pow_sub_one_eq_mod t 6
  set r := t % 64
  set q := t / 64
  have hsh : Nat.sub t (Nat.land t 63) = 64 * q := by
    rw [hr]; change t - t % 64 = 64 * (t / 64); omega
  have hq : q ≤ 2 ^ W := by omega
  have hr64 : r < 64 := Nat.mod_lt t (by decide)
  have htot : Nat.mod D 0xffffffffffffffff = cntBits T (64 * 2 ^ W) := swar64_tot hT hW
  have hsuf : Nat.mod (Nat.shiftRight D (64 * q)) 0xffffffffffffffff =
      ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 :=
    swar64_shift_mod hT hW hq
  have hbase : cntBits T (64 * 2 ^ W) - ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 =
      cntBits T (64 * q) := by
    rw [cntBits_eq_sum_words, cntBits_eq_sum_words]
    have hsplit : ∑ j ∈ range (2 ^ W), cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 =
        ∑ j ∈ range q, cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 +
        ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 := by
      conv_lhs => rw [show 2 ^ W = q + (2 ^ W - q) by omega]
      rw [sum_range_add]
    rw [hsplit]
    exact Nat.add_sub_cancel _ _
  have htail : pop64 (Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (Nat.shiftLeft 1 r) 1)) =
      cntBits (T >>> (64 * q)) r := by
    have hpow : Nat.shiftLeft 1 r = 2 ^ r := by change 1 <<< r = 2 ^ r; simp [Nat.shiftLeft_eq]
    rw [hpow]
    have hland : Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (2 ^ r) 1) = (T >>> (64 * q)) % 2 ^ r :=
      Nat.and_two_pow_sub_one_eq_mod (T >>> (64 * q)) r
    rw [hland]
    have hlt64 : (T >>> (64 * q)) % 2 ^ r < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hr64.le)
    rw [pop64_eq hlt64]
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  dsimp only
  rw [hsh, hr, htot, hsuf]
  change (cntBits T (64 * 2 ^ W) - ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) +
      pop64 (Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (Nat.shiftLeft 1 r) 1)) = cntBits T t
  rw [hbase, htail, ← cntBits_split, show 64 * q + r = t by omega]

end Swar64
end

section
open Finset
namespace H2Count
open H2Phi H2Seg Swar64
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (_hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg Swar64 H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
namespace H2Glue
open H2Phi H2Seg Swar64 H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
open H2TargetOrd
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
theorem sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end

section
namespace H2FastLog
def lgStep : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun D ih m => Bool.rec (Nat.add (Nat.pow 2 D) (ih (Nat.shiftRight m (Nat.pow 2 D))))
    (ih m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0))
theorem beq_f {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hb : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem log2_shift {m k : ℕ} (h : m / 2 ^ k ≠ 0) :
    Nat.log2 m = k + Nat.log2 (m / 2 ^ k) := by
  have hm : m ≠ 0 := by
    intro h0; apply h; simp [h0]
  have h1 := Nat.log2_self_le h
  have h2 := @Nat.lt_log2_self (m / 2 ^ k)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt hm]
    have : m < (m / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ k) (by positivity)
      nlinarith [Nat.div_add_mod m (2 ^ k), Nat.mod_lt m (show 0 < 2 ^ k by positivity)]
    calc m < (m / 2 ^ k + 1) * 2 ^ k := this
      _ ≤ 2 ^ (Nat.log2 (m / 2 ^ k) + 1) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + Nat.log2 (m / 2 ^ k) + 1) := by rw [← pow_add]; ring_nf
  · rw [Nat.le_log2 hm]
    calc 2 ^ (k + Nat.log2 (m / 2 ^ k)) = 2 ^ Nat.log2 (m / 2 ^ k) * 2 ^ k := by
          rw [pow_add, mul_comm]
      _ ≤ m / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ m := Nat.div_mul_le_self m _
theorem lgStep_eq : ∀ (D m : ℕ), m < 2 ^ 2 ^ D → lgStep D m = Nat.log2 m := by
  intro D
  induction D with
  | zero =>
    intro m hm
    have : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases this with rfl | rfl <;> rfl
  | succ D ih =>
    intro m hm
    show Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.pow 2 D) (lgStep D (Nat.shiftRight m (Nat.pow 2 D))))
      (lgStep D m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0) = _
    have hs : Nat.shiftRight m (Nat.pow 2 D) = m / 2 ^ 2 ^ D := by
      show m >>> 2 ^ D = _
      exact Nat.shiftRight_eq_div_pow m _
    rw [hs]
    by_cases h0 : m / 2 ^ 2 ^ D = 0
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = true := by rw [h0]; rfl
      rw [hb]
      apply ih
      rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
      · exact h
      · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = false := beq_f h0
      rw [hb]
      show 2 ^ D + lgStep D (m / 2 ^ 2 ^ D) = _
      rw [ih, log2_shift h0]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert hm using 2
      rw [pow_succ]; ring
theorem lgStep_shift {m : ℕ} (D : ℕ) (h0 : Nat.shiftRight m (2 ^ D) = 0) :
    lgStep D m = Nat.log2 m := by
  apply lgStep_eq
  change m >>> 2 ^ D = 0 at h0
  rw [Nat.shiftRight_eq_div_pow] at h0
  rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
  · exact h
  · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
def flogBig (m : ℕ) : ℕ :=
  Bool.rec (Nat.log2 m) (lgStep 16 m) (Nat.beq (Nat.shiftRight m 65536) 0)
theorem flogBig_eq (m : ℕ) : flogBig m = Nat.log2 m := by
  unfold flogBig
  by_cases h0 : Nat.shiftRight m 65536 = 0
  · rw [show Nat.beq (Nat.shiftRight m 65536) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 16 h0
  · rw [beq_f h0]
def flog (m : ℕ) : ℕ :=
  Bool.rec (flogBig m) (lgStep 6 m) (Nat.beq (Nat.shiftRight m 64) 0)
theorem flog_eq (m : ℕ) : flog m = Nat.log2 m := by
  unfold flog
  by_cases h0 : Nat.shiftRight m 64 = 0
  · rw [show Nat.beq (Nat.shiftRight m 64) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 6 h0
  · rw [beq_f h0]; exact flogBig_eq m
theorem flog_fun : flog = Nat.log2 := funext flog_eq
end H2FastLog
end

section
open Finset
namespace WordMid
def select (z : ℕ) := Nat.land (Nat.shiftRight 0x218868f01f892dc5a234e5595fbabc9d6fd27fd52e8b58e980805bf7b19cd47aa73cf9128d004d984e9ed03035e83c29c1000 (Nat.mul 6 (Nat.mod z 67))) 63

def wordGo (f : ℕ → ℕ) (a fuel m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih v =>
    let rest := Nat.land v (Nat.sub v 1)
    let n := select (Nat.xor v rest)
    Bool.rec (Nat.add (f (Nat.add a n)) (ih rest)) 0 (Nat.beq v 0)) fuel m

def word (f : ℕ → ℕ) (a m : ℕ) := wordGo f a 64 m

def chunks (f : ℕ → ℕ) (fuel t a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih v j => Bool.rec (Nat.add (word f j (Nat.land v 0xffffffffffffffff))
      (ih (Nat.shiftRight v 64) (Nat.add j 64))) 0 (Nat.beq v 0))
    fuel t a

def sliceBits (B a b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight B a) (Nat.sub (Nat.shiftLeft 1 (Nat.sub b a)) 1)

def sumSlice (m a len : ℕ) (f : ℕ → ℕ) : ℕ :=
  chunks f (Nat.shiftRight (Nat.add len 63) 6) m a

theorem select_pow {k : ℕ} (hk : k < 64) : select (2^k) = k :=
  (show ∀ j : Fin 64, select (2^j.val) = j.val from by decide +kernel) ⟨k,hk⟩

theorem peel {v : ℕ} (hv : v ≠ 0) (hb : v < 2^64) :
    ∃ i < 64, v.testBit i = true ∧ select (v ^^^ (v &&& (v-1))) = i ∧
      ∀ j, (v &&& (v-1)).testBit j = (decide (j ≠ i) && v.testBit j) := by
  obtain ⟨i, m, ⟨k, hk⟩, he⟩ := Nat.exists_eq_two_pow_mul_odd hv
  have e : v = 2^(i+1) * k + 2^i := by rw [he,hk,pow_succ]; ring
  have pos : 0 < 2^i := by positivity
  have cap : 2^i < 2^(i+1) := by rw [pow_succ]; omega
  have e' : v-1 = 2^(i+1) * k + (2^i-1) := by omega
  have hi : i < 64 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have bit (j : ℕ) : v.testBit j =
      (if j < i+1 then decide (i=j) else k.testBit (j-(i+1))) := by
    rw [e,Nat.testBit_two_pow_mul_add _ cap,Nat.testBit_two_pow]
  have rest (j : ℕ) : (v &&& (v-1)).testBit j = (decide (j ≠ i) && v.testBit j) := by
    rw [Nat.testBit_and,e',Nat.testBit_two_pow_mul_add _ (by omega : 2^i-1 < 2^(i+1)),
      Nat.testBit_two_pow_sub_one,bit]
    by_cases h : j < i+1
    · by_cases hj : j=i <;> simp_all [eq_comm]
    · have : j ≠ i := by omega
      simp [h,this]
  have peak : v.testBit i = true := by simp [bit]
  refine ⟨i, hi, peak, ?_, rest⟩
  have hx : v ^^^ (v &&& (v-1)) = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,rest,Nat.testBit_two_pow]
    by_cases h : j=i
    · subst j; simp [peak]
    · simp [h,Ne.symm h]
  rw [hx, select_pow hi]

def slots (m n : ℕ) := (range n).filter (m.testBit ·)

theorem wordGo_ok (f : ℕ → ℕ) (a fuel m : ℕ) (hb : m < 2^64)
    (hc : (slots m 64).card ≤ fuel) :
    wordGo f a fuel m = ∑ i ∈ slots m 64, f (a+i) := by
  induction fuel generalizing m with
  | zero =>
    have : slots m 64 = ∅ := card_eq_zero.mp (by omega)
    simp [this,wordGo]
  | succ n ih =>
    by_cases hm : m=0
    · subst m; simp [wordGo,slots]
    · obtain ⟨i, hi, hbit, hsel, hrest⟩ := peel hm hb
      let r := m &&& (m-1)
      have hr : slots r 64 = (slots m 64).erase i := by
        ext j; simp [slots,r,hrest,and_left_comm]
      have hin : i ∈ slots m 64 := by simp [slots,hi,hbit]
      have hrc : (slots r 64).card ≤ n := by
        rw [hr,card_erase_of_mem hin]; omega
      have hrb : r < 2^64 := lt_of_le_of_lt Nat.and_le_left hb
      change Bool.rec (motive := fun _ => ℕ) (f (a + select (m ^^^ r)) + wordGo f a n r)
        0 (Nat.beq m 0) = _
      rw [H2FastLog.beq_f hm, show select (m ^^^ r) = i from hsel,ih r hrb hrc,hr]
      exact add_sum_erase (slots m 64) (fun j => f (a+j)) hin


def tally (f : ℕ → ℕ) (a m n : ℕ) :=
  ∑ j ∈ range n, if m.testBit j then f (a+j) else 0

theorem chunks_ok (f : ℕ → ℕ) (fuel m a : ℕ) :
    chunks f fuel m a = tally f a m (64*fuel) := by
  induction fuel generalizing m a with
  | zero => simp [chunks,tally]
  | succ n ih =>
    by_cases hm : m=0
    · subst m; simp [chunks,tally]
    · let lo := m &&& 0xffffffffffffffff
      have hlo : lo = m % 2^64 := Nat.and_two_pow_sub_one_eq_mod m 64
      have hw : word f a lo = tally f a m 64 := by
        rw [word, wordGo_ok _ _ _ _ (hlo ▸ Nat.mod_lt _ (by positivity))
          ((card_filter_le ..).trans_eq (card_range 64))]
        simp only [slots, sum_filter, tally]
        apply sum_congr rfl
        intro j hj
        rw [hlo, Nat.testBit_mod_two_pow]; simp only [mem_range.mp hj, decide_true, Bool.true_and]
      change Bool.rec (motive := fun _ => ℕ)
        (word f a lo + chunks f n (m >>> 64) (a+64)) 0 (Nat.beq m 0) = _
      rw [H2FastLog.beq_f hm]
      change word f a lo + chunks f n (m >>> 64) (a+64) = _
      rw [hw, ih, show 64*(n+1) = 64+64*n by omega]
      simp only [tally,sum_range_add,Nat.testBit_shiftRight,add_assoc]


theorem sliceBits_eq (B a b : ℕ) : sliceBits B a b = (B >>> a) % 2 ^ (b - a) := by
  unfold sliceBits
  have h1 : Nat.shiftLeft 1 (Nat.sub b a) = 2 ^ (b - a) := by
    change 1 <<< (b - a) = 2 ^ (b - a); simp [Nat.shiftLeft_eq]
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (B >>> a) (b - a)

theorem sumSlice_eq (B a b : ℕ) (f : ℕ → ℕ) :
    sumSlice (sliceBits B a b) a (b - a) f =
      ∑ i ∈ (Ico a b).filter (fun i => B.testBit i), f i := by
  unfold sumSlice
  rw [chunks_ok, sliceBits_eq]
  have hsh : Nat.shiftRight (Nat.add (b - a) 63) 6 = (b - a + 63) / 64 := by
    change (b - a + 63) >>> 6 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [hsh]
  set d := b - a
  set m := (B >>> a) % 2 ^ d
  set N := 64 * ((d + 63) / 64)
  have hdN : d ≤ N := by dsimp [N]; omega
  unfold tally
  rw [← sum_filter]
  apply sum_bij (fun j _ => a + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico] at hj ⊢
    have hm : m.testBit j = true := hj.2
    rw [show m = (B >>> a) % 2 ^ d from rfl, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro _ _ _ _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    refine ⟨i - a, ?_, by omega⟩
    simp only [mem_filter, mem_range, m, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    simpa [Nat.add_sub_of_le hi.1.1] using hi.2
  · intro _ _; rfl

theorem sliceBits_eq_zero_iff (B a b : ℕ) :
    sliceBits B a b = 0 ↔ (Ico a b).filter (fun i => B.testBit i) = ∅ := by
  rw [sliceBits_eq, eq_empty_iff_forall_notMem]
  constructor
  · intro h0 i hi
    simp only [mem_filter, mem_Ico] at hi
    have htb : ((B >>> a) % 2 ^ (b - a)).testBit (i - a) = false := by rw [h0, Nat.zero_testBit]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at htb
    have h1 : i - a < b - a := by omega
    have h2 : a + (i - a) = i := by omega
    simp [h1, h2, hi.2] at htb
  · intro hemp
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < b - a
    · have hnm := hemp (a + j)
      simp only [mem_filter, mem_Ico, not_and] at hnm
      have hf : B.testBit (a + j) ≠ true := hnm ⟨by omega, by omega⟩
      cases hb : B.testBit (a + j)
      · simp
      · exact absurd hb hf
    · simp [hj]
end WordMid
end

section
open Finset H2Seg H2Small H2Mu H2Masks H2Count H2Demo H2TargetOrd H2FastLog Swar64 WordMid
namespace Mid64

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))

theorem periodicF_eq_periodic : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    change Nat.lor (periodicF step d) (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) = _
    rw [ih]; rfl

def cpatF (p depth len : ℕ) : ℕ := Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem cpatF_eq : cpatF = cpat := by funext p d l; simp only [cpatF, periodicF_eq_periodic]; rfl

def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1
theorem depthF_eq : depthF = depthOf := by funext S p; simp only [depthF, flog_fun]; rfl

def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1
theorem depthCF_eq : depthCF = depthC := by funext N m; simp only [depthCF, flog_fun]; rfl

def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
def nextRF (R y p : ℕ) := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
theorem nextRF_eq : nextRF = nextR := by
  funext R y p; simp only [nextRF, nextR, cEntry, cpatF_eq, depthCF_eq]

def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : H2Phi.Φ z k = Fc k ((z + 1) / 2) := phi_odd hk

theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2

def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2 * (A + j) + 1)

theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p + 1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S + p ≤ p * 2 ^ (depthOf S p) :=
    (Nat.lt_mul_div_succ (S + p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S + p) / p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h, hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩

theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (_ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬ p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab

theorem initial (A S : ℕ) : Matches (2 ^ S - 1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m; omega

theorem clr_lt {A T p d S : ℕ} (hT : T < 2 ^ S) : clr A T p d S < 2 ^ S :=
  lt_of_le_of_lt Nat.and_le_left hT

theorem Fc_step {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) :
    Fc r (A + u) = Fc r A + cntBits T u := by
  have hsplit : Fc r (A + u) = Fc r A + ((range u).filter (fun j => Surv r (2 * (A + j) + 1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hsplit]
  congr 1
  unfold cntBits
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj, hs⟩; exact ⟨hj, (ht j (by omega)).mpr hs⟩
  · rintro ⟨hj, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩

theorem Fc_clip {T A S r : ℕ} (ht : Matches T A S r) (t : ℕ) :
    Fc r (min t (A + S)) = Fc r (min t A) + cntBits T (min S (t - A)) := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show t - A = 0 by omega, min_eq_right (Nat.zero_le _)]
    simp [cntBits]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A + S) = A + min S (t - A) by omega]
    exact Fc_step ht (min_le_left _ _)

def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1))
def target (w n : ℕ) := (w / n + 1) / 2

theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega

theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)

theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (p := n) (c := t + 1) hn (by omega)
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega] at h
  unfold target cut
  change n < max a (min b (w / (2 * t + 1) + 1)) ↔ _
  omega

theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬ b ≤ n by omega, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu, sum_union hd]

theorem card_bits_eq_sub {B a b : ℕ} (hab : a ≤ b) :
    (bits B a b).card = cntBits B b - cntBits B a := by
  have h := bits_split (B := B) (Nat.zero_le a) hab (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have h0 (n : ℕ) : (bits B 0 n).card = cntBits B n := by
    unfold bits cntBits; rw [Nat.Ico_zero_eq_range]
  rw [h0 b, h0 a] at h
  omega

def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)

theorem prefixTotal_step {T B w a b A W k : ℕ}
    (ht : Matches T A (64 * 2 ^ W) k) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (ha : 0 < a) (hab : a ≤ b) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    let tot := Nat.mod D 0xffffffffffffffff
    let u := cut w a b (A + S)
    let v := cut w a b A
    prefixTotal B w a b k (A + S) = prefixTotal B w a b k A +
      ((bits B a u).card * tot +
        sumSlice (sliceBits B u v) u (v - u)
          (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))) := by
  intro S P64 D tot u v
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    change max a (min b (w / (2 * (A + S) + 1) + 1)) ≤ max a (min b (w / (2 * A + 1) + 1))
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  have hmain : prefixTotal B w a b k (A + S) =
      prefixTotal B w a b k A + ∑ n ∈ bits B a b, cntBits T (min S (target w n - A)) := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    exact Fc_clip ht (target w n)
  rw [hmain]
  congr 1
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have htot : tot = cntBits T S := swar64_tot hT hW
  have hfull : ∑ n ∈ bits B a u, cntBits T (min S (target w n - A)) = (bits B a u).card * tot := by
    rw [htot]
    trans ∑ _n ∈ bits B a u, cntBits T S
    · apply sum_congr rfl
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
      rw [show min S (target w n - A) = S by omega]
    · simp
  have hzero : ∑ n ∈ bits B v b, cntBits T (min S (target w n - A)) = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    rw [show min S (target w n - A) = 0 by omega]
    simp [cntBits]
  have hloc : ∑ n ∈ bits B u v, cntBits T (min S (target w n - A)) =
      sumSlice (sliceBits B u v) u (v - u)
        (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)) := by
    rw [sumSlice_eq]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A + S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    have hsh : Nat.shiftRight (Nat.add (Nat.div w n) 1) 1 = target w n := by
      change (w / n + 1) >>> 1 = (w / n + 1) / 2
      rw [Nat.shiftRight_eq_div_pow]
    have hmin : min S (target w n - A) = target w n - A := by omega
    rw [hmin, hsh]
    exact (rank2_eq hT hW (by omega)).symm
  rw [hfull, hzero, Nat.add_zero, hloc]

noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· ≤ r))
noncomputable def prior (y k : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· < k))

def signTotal (x y r A sg R : ℕ) := prefixTotal (sg &&& R) (x / r) (y / r + 1) (y + 1) r A
def level (x y r A P N R : ℕ) : ℤ := (signTotal x y r A P R : ℤ) - signTotal x y r A N R

theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]

theorem level_final {x y r s A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2)
    (hr : r.Prime) (h3 : 3 ≤ r) (_hry : r ≤ y) (hA : (x / (y + 1) + 1) / 2 ≤ A) :
    H2Lmo.Inner r (y + 1) y x = level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) := by
  set R := rough y r PL with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, rough, testBit_roughMask (by omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
      simp at hpr; omega
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, h3', h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3', fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3', h4⟩
      have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
      refine ⟨⟨⟨h1pos, h2⟩, h3', fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  unfold level signTotal prefixTotal
  push_cast
  have hval : ∀ n, y / r + 1 ≤ n → ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
      (Fc r (min (target (x / r) n) A) : ℤ) := by
    intro n hn
    have hnr := (Nat.div_lt_iff_lt_mul hr.pos).mp (show y / r < n by generalize y / r = Q at hn; omega)
    have hw := Nat.div_le_div_left (a := x) (show y + 1 ≤ n * r by omega) (by omega)
    have he : (x / r) / n = x / (n * r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc h3]
    simp only [target, he, min_eq_left (show (x / (n * r) + 1) / 2 ≤ A by omega)]
  congr 1
  · have hsetP : ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r)).filter
        (fun n => ArithmeticFunction.moebius n = 1) = bits (posMask y s PL &&& R) (y / r + 1) (y + 1) := by
      ext n
      rw [mem_filter, hmem, bits, mem_filter, mem_Ico, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3', h4⟩, h5⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        exact ⟨⟨h1, by omega⟩, (testBit_posMask hPL hs h2).mpr ⟨h1pos, h3', h5⟩, (hRbit n h1pos h2).mpr h4⟩
      · rintro ⟨⟨h1, h2⟩, hP, hRb⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        have hny : n ≤ y := by omega
        obtain ⟨_, h3', h5⟩ := (testBit_posMask hPL hs hny).mp hP
        exact ⟨⟨h1, hny, h3', (hRbit n h1pos hny).mp hRb⟩, h5⟩
    rw [hsetP]
    apply sum_congr rfl
    intro n hn
    exact hval n (mem_Ico.mp (mem_filter.mp hn).1).1
  · have hsetN : ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r)).filter
        (fun n => ArithmeticFunction.moebius n = -1) = bits (negMask y s PL &&& R) (y / r + 1) (y + 1) := by
      ext n
      rw [mem_filter, hmem, bits, mem_filter, mem_Ico, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3', h4⟩, h5⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        exact ⟨⟨h1, by omega⟩, (testBit_negMask hPL hs h2).mpr ⟨h1pos, h3', h5⟩, (hRbit n h1pos h2).mpr h4⟩
      · rintro ⟨⟨h1, h2⟩, hN, hRb⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        have hny : n ≤ y := by omega
        obtain ⟨_, h3', h5⟩ := (testBit_negMask hPL hs hny).mp hN
        exact ⟨⟨h1, hny, h3', (hRbit n h1pos hny).mp hRb⟩, h5⟩
    rw [hsetN]
    apply sum_congr rfl
    intro n hn
    exact hval n (mem_Ico.mp (mem_filter.mp hn).1).1

theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y + 1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y + 1) p) (y + 1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      have ⟨hm, hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm, decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, hy⟩, by simp⟩)⟩
      have ⟨hq, hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq, decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y + 1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2 ^ j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2 ^ j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬ q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]

theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p + 1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp

noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) : ℤ :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum

def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b

def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))

theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y + 1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _, fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩

noncomputable def state (x y Re s A : ℕ) : ℤ :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)

theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state, total, level_zero]

theorem finish {x y Re s A : ℕ} (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y + 1) (hs : ∀ m, m * m < y + 1 → m < s + 2)
    (hA : (x / (y + 1) + 1) / 2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y + 1) y x) = state x y Re s A := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l, primesIn, hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter, mem_Ico, List.mem_toFinset, hl]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨hp, by omega⟩, by omega, h2⟩, h1⟩
    · rintro ⟨⟨⟨hp, _⟩, _, h2⟩, h1⟩; exact ⟨⟨h1, h2⟩, hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr, hpy⟩, h3, _⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hpr h3 hpy hA
  · simp [h]

theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x / r / (2 * A + 1) ≤ r) :
    level x y r (A + S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A + S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1 * r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp, by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := le_seg (x := x / r) (p := n) (c := A + 1) (by omega) (by omega)
    rw [show 2 * (A + 1) - 1 = 2 * A + 1 by omega] at he
    have hA : target (x / r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign, hsign]

theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x / q / (2 * A + 1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A + S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr, hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2 * A + 1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]

-- Literals for x = 30110134441897, y = 31110, Re = 2343
def PL : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NL : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RL : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def ML : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]

set_option maxRecDepth 200000 in
theorem PL_eq : PL = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NL_eq : NL = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RL_eq : RL = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem ML_eq : ML = primesIn (primes 31110) 2343 := by decide +kernel

-- Prime bitvector and 12-bit rank table for p^2 >= 31110
def pbits : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
def ranks : ℕ := 0xd16d16d10d0ad05cfdcf7cf2ceace5cdfcd8cd4ccfccacc3cbdcb3cafcaaca6c9ec9ac95c8fc88c84c7fc76c71c6bc64c5bc57c51c4dc46c40c3ac34c2ac20c1ac14c0fc08c04bfebf8bf3bedbe5be0bd7bcebc8bc4bbdbb8bb1badba8ba3b9fb98b91b8ab84b7db78b6eb66b62b5db58b50b4ab43b3cb36b31b2ab23b1db16b10b0ab02afbafaaf0aebae4addad7ad1acbac5abfab9ab4aafaa9aa5a9fa9aa93a8da8ba84a7ea74a6ca67a5ea57a50a4ba43a3aa34a30a2ca25a20a19a14a0ba039fd9f69f29ea9e39dc9d59d09cb9c49bd9b99b29ab9a299c99799098998297d97496d96695d95795494d94593f93893192a92691e91891390e9089038fa8f48ee8e88df8da8d18ca8c38be8b78b18ae8a689d89488e88888087a87586f86a86586285c85585184d84683e83883182a82281a81480e8057ff7fa7f27ed7e87e07d97d27ca7c27bf7b77b17aa7a379c79779278d78477f77877276c76576175a75574c74674173873472c72671c7167107097026fa6f16eb6e46dd6d96d26cb6c56ba6b46ad6a46a069669168b68768067b67667066966165c65364b64564063863262c62662161861360b6045fc5f65ef5ea5e15da5d15ca5c35bd5b45af5a65a059a59258d58157d57757156d56555e55955254c54553e53853152a52351e51750f5095034fc4f74f04e64e14da4d14cd4c64bf4b84af4a94a049c49548b48547c47646e46746145945444c44543c43342c42442141941440b4043fe3f53ef3ea3e13db3d63cd3c73be3b43ad3a93a139c39438e38938037937136936335935434b34634233833032732131931130c3072fc2f52ee2e32de2d72ce2c42c02b92b22ad2a429b29128b28627f27726f26725f25825224c24223d23422d22521b21420d2061fe1f61eb1e21de1d41cd1c41bd1b71af1a81a119919118617d17716f16815e15614d14613e13512b12511b11610d1050fb0f20e90de0d90cf0c60be0b50ac0a209a09108707e07306906105604c04203602b01f012000

def count (n : ℕ) : ℕ :=
  let b := Nat.shiftRight n 6
  let t := Nat.land (Nat.shiftRight pbits (Nat.shiftLeft b 6)) (Nat.sub (Nat.shiftLeft 1 (Nat.land n 63)) 1)
  Nat.add (Nat.land (Nat.shiftRight ranks (Nat.mul 12 b)) 4095) (pop64 t)

def seq (f : ℕ → Bool) (n a : ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
  (fun _ => true) (fun _ ih j => (f j && ih (Nat.add j 1))) n a

theorem seq_ok {f : ℕ → Bool} {n a : ℕ} (h : seq f n a = true) {i : ℕ}
    (ha : a ≤ i) (hi : i < a + n) : f i = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    change (f a && seq f n (a + 1)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hf, hn⟩ := h
    by_cases he : i = a
    · simpa [he] using hf
    · exact ih hn (by omega) (by omega)

def inc (i : ℕ) := Nat.beq (count (Nat.add i 1)) (Nat.add (count i) (Bool.toNat (pbits.testBit i)))
def block (j : ℕ) := seq inc 64 (Nat.mul j 64)

set_option maxRecDepth 200000 in
theorem r0 : seq block 24 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r24 : seq block 24 24 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r48 : seq block 24 48 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r72 : seq block 24 72 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r96 : seq block 24 96 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r120 : seq block 24 120 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r144 : seq block 24 144 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r168 : seq block 24 168 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r192 : seq block 24 192 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r216 : seq block 24 216 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r240 : seq block 24 240 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r264 : seq block 24 264 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r288 : seq block 24 288 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r312 : seq block 24 312 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r336 : seq block 24 336 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r360 : seq block 24 360 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r384 : seq block 24 384 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r408 : seq block 24 408 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r432 : seq block 24 432 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r456 : seq block 24 456 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem r480 : seq block 7 480 = true := by decide +kernel
theorem ranks_ok (j : ℕ) (hj : j < 487) : block j = true := by
  by_cases h0 : j < 24
  · exact seq_ok r0 (by omega) (by omega)
  by_cases h24 : j < 48
  · exact seq_ok r24 (by omega) (by omega)
  by_cases h48 : j < 72
  · exact seq_ok r48 (by omega) (by omega)
  by_cases h72 : j < 96
  · exact seq_ok r72 (by omega) (by omega)
  by_cases h96 : j < 120
  · exact seq_ok r96 (by omega) (by omega)
  by_cases h120 : j < 144
  · exact seq_ok r120 (by omega) (by omega)
  by_cases h144 : j < 168
  · exact seq_ok r144 (by omega) (by omega)
  by_cases h168 : j < 192
  · exact seq_ok r168 (by omega) (by omega)
  by_cases h192 : j < 216
  · exact seq_ok r192 (by omega) (by omega)
  by_cases h216 : j < 240
  · exact seq_ok r216 (by omega) (by omega)
  by_cases h240 : j < 264
  · exact seq_ok r240 (by omega) (by omega)
  by_cases h264 : j < 288
  · exact seq_ok r264 (by omega) (by omega)
  by_cases h288 : j < 312
  · exact seq_ok r288 (by omega) (by omega)
  by_cases h312 : j < 336
  · exact seq_ok r312 (by omega) (by omega)
  by_cases h336 : j < 360
  · exact seq_ok r336 (by omega) (by omega)
  by_cases h360 : j < 384
  · exact seq_ok r360 (by omega) (by omega)
  by_cases h384 : j < 408
  · exact seq_ok r384 (by omega) (by omega)
  by_cases h408 : j < 432
  · exact seq_ok r408 (by omega) (by omega)
  by_cases h432 : j < 456
  · exact seq_ok r432 (by omega) (by omega)
  by_cases h456 : j < 480
  · exact seq_ok r456 (by omega) (by omega)
  exact seq_ok r480 (by omega) (by omega)

theorem count_prefix (n : ℕ) (hn : n ≤ 31111) : count n = (bits pbits 0 n).card := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs : inc n = true := seq_ok (ranks_ok (n / 64) (by omega))
      (by change n / 64 * 64 ≤ n; omega) (by change n < n / 64 * 64 + 64; omega)
    have he := Nat.eq_of_beq_eq_true hs
    change count (n + 1) = count n + (pbits.testBit n).toNat at he
    rw [he, ih (by omega)]
    simp only [bits, Nat.Ico_zero_eq_range, range_add_one, filter_insert]
    split <;> simp_all

theorem count_diff {a b : ℕ} (ha : a ≤ b) (hy : b ≤ 31111) :
    count b - count a = (bits pbits a b).card := by
  have h := bits_split (B := pbits) (Nat.zero_le a) ha (fun _ => (1 : ℕ))
  simp at h
  rw [count_prefix b hy, count_prefix a (by omega)]
  omega

def trim (b p : ℕ) := Nat.mod (Nat.shiftLeft (Nat.shiftRight pbits (Nat.add p 1)) (Nat.add p 1)) (Nat.pow 2 b)
def maskOk (y p P N next : ℕ) :=
  (Nat.ble 17 p && Nat.ble p y && Nat.ble (Nat.add (Nat.div y p) 1) (Nat.add p 1) &&
   Nat.ble 2 (Nat.add (Nat.div y p) 1) &&
   Nat.beq (Nat.land P next) 2 && Nat.beq (Nat.land N next) (trim (Nat.add y 1) p))
def cert (y P N : ℕ) (ps : List ℕ) (R : ℕ) :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun p _ ih m =>
    let next := nextRF m y p
    ((!Nat.ble y (Nat.mul p p) || maskOk y p P N next) && ih next)) ps R

set_option maxRecDepth 200000 in
theorem cert2 : cert 31110 PL NL ML RL = true := by decide +kernel

theorem trimmed {p b i : ℕ} (hi : i < b) :
    (trim b p).testBit i = true ↔ p + 1 ≤ i ∧ pbits.testBit i = true := by
  change (((pbits >>> (p + 1)) <<< (p + 1)) % 2 ^ b).testBit i = true ↔ _
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : p + 1 ≤ i
  · simp [hi, h]
  · simp [hi, h]

theorem trimmed_interval (p b l u : ℕ) (hu : u ≤ b) :
    bits (trim b p) l u = bits pbits (max (p + 1) l) (max (p + 1) u) := by
  ext i
  simp only [bits, mem_filter, mem_Ico]
  by_cases hi : i < b
  · rw [trimmed hi]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by omega, by omega⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨by omega, by omega⟩, by omega, h4⟩
  · constructor <;> (rintro ⟨⟨h1, h2⟩, _⟩; omega)

theorem bits_two_empty {l u : ℕ} (hl : 2 ≤ l) : bits 2 l u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hmem, ht⟩ := mem_filter.mp hi
  have h1 := (mem_Ico.mp hmem).1
  have he : (2 : ℕ).testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ i)))
  simp_all

-- Fast precomputed SWAR-64 sweep evaluator
abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def prepList (x y A0 S : ℕ) (P N : ℕ) (ps : List ℕ) (R : ℕ) : List Entry :=
  let P64_y := periodicF 64 9
  let M5y := Nat.mul 0x5555555555555555 P64_y
  let M3y := Nat.mul 0x3333333333333333 P64_y
  let M0Fy := Nat.mul 0x0f0f0f0f0f0f0f0f P64_y
  let MFFy := Nat.mul 0x00000000000000ff P64_y
  List.rec (motive := fun _ => ℕ → List Entry)
    (fun _ => [])
    (fun p _ ih mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A0) 1)) p then [] else
      let mask' := Nat.land mask (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
      let cp := cpatF p (depthF S p) (Nat.add S p)
      let entry :=
        if Nat.ble 17 p && !Nat.ble y (Nat.mul p p) then
          let a := Nat.add (Nat.div y p) 1
          let Pp := Nat.land P mask'
          let DP := swar64 M5y M3y M0Fy MFFy Pp
          let tP := Nat.mod DP 0xffffffffffffffff
          let cP := rank2 DP tP Pp a
          let Np := Nat.land N mask'
          let DN := swar64 M5y M3y M0Fy MFFy Np
          let tN := Nat.mod DN 0xffffffffffffffff
          let cN := rank2 DN tN Np a
          (p, cp, Pp, DP, tP, cP, Np, DN, tN, cN)
        else
          (p, cp, 0, 0, 0, 0, 0, 0, 0, 0)
      entry :: ih mask') ps R

def evalContrib (x y A S M5 M3 M0F MFF : ℕ) (e : Entry) (t : ℕ) : ℤ :=
  let p := e.1
  let w := Nat.div x p
  if Nat.ble y (Nat.mul p p) then
    let a' := Nat.add p 1
    let b := Nat.add y 1
    let u := cut w a' b (Nat.add A S)
    let v := cut w a' b A
    let fc := Nat.sub (count u) (count a')
    let uv := sliceBits pbits u v
    if Nat.beq uv 0 then
      if Nat.beq fc 0 then 0 else
        let tot := Nat.mod (swar64 M5 M3 M0F MFF t) 0xffffffffffffffff
        Int.neg (Int.ofNat (Nat.mul fc tot))
    else
      let D := swar64 M5 M3 M0F MFF t
      let tot := Nat.mod D 0xffffffffffffffff
      let leafSum := sumSlice uv u (Nat.sub v u)
        (fun q => rank2 D tot t (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))
      Int.neg (Int.ofNat (Nat.add (Nat.mul fc tot) leafSum))
  else if Nat.ble 17 p then
    let a := Nat.add (Nat.div y p) 1
    let b := Nat.add y 1
    let u := cut w a b (Nat.add A S)
    let v := cut w a b A
    let (_, _, Pp, DP, tP, cP, Np, DN, tN, cN) := e
    let fcP := Nat.sub (rank2 DP tP Pp u) cP
    let fcN := Nat.sub (rank2 DN tN Np u) cN
    let uvP := sliceBits Pp u v
    let uvN := sliceBits Np u v
    if Nat.beq uvP 0 && Nat.beq uvN 0 then
      let tot := Nat.mod (swar64 M5 M3 M0F MFF t) 0xffffffffffffffff
      Int.sub (Int.ofNat (Nat.mul fcP tot)) (Int.ofNat (Nat.mul fcN tot))
    else
      let D := swar64 M5 M3 M0F MFF t
      let tot := Nat.mod D 0xffffffffffffffff
      let f := fun q => rank2 D tot t (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)
      let sP := Nat.add (Nat.mul fcP tot) (sumSlice uvP u (Nat.sub v u) f)
      let sN := Nat.add (Nat.mul fcN tot) (sumSlice uvN u (Nat.sub v u) f)
      Int.sub (Int.ofNat sP) (Int.ofNat sN)
  else 0

def evalSweep64 (x y A S M5 M3 M0F MFF : ℕ) (entries : List Entry) (T : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun e _ ih t =>
      let p := e.1
      let w := Nat.div x p
      if Nat.ble (Nat.div w (Nat.add (Nat.mul 2 A) 1)) p then 0 else
      let cp := e.2.1
      let t' := Nat.land t (Nat.shiftRight cp (Nat.mod (Nat.add A (Nat.shiftRight (Nat.add p 1) 1)) p))
      Int.add (evalContrib x y A S M5 M3 M0F MFF e t) (ih t')) entries T

def run64 (x y W n A0 : ℕ) : ℤ :=
  let S := Nat.shiftLeft 64 W
  let P64 := periodicF 64 W
  let M5 := Nat.mul 0x5555555555555555 P64
  let M3 := Nat.mul 0x3333333333333333 P64
  let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  let MFF := Nat.mul 0x00000000000000ff P64
  let entries := prepList x y A0 S PL NL ML RL
  let Tinit := Nat.sub (Nat.shiftLeft 1 S) 1
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun _ ih a => Int.add (evalSweep64 x y a S M5 M3 M0F MFF entries Tinit) (ih (Nat.add a S)))
    n A0

inductive EntriesOk (x y A0 S P N : ℕ) : List ℕ → ℕ → List Entry → Prop
  | nil (R : ℕ) : EntriesOk x y A0 S P N [] R []
  | stop (p : ℕ) (ps : List ℕ) (R : ℕ) (hstop : x / p / (2 * A0 + 1) ≤ p) :
      EntriesOk x y A0 S P N (p :: ps) R []
  | cons (p : ℕ) (ps : List ℕ) (R : ℕ) (e : Entry) (es : List Entry)
      (hp : e.1 = p)
      (hcp : e.2.1 = cpat p (depthOf S p) (S + p))
      (hsmall : 17 ≤ p → ¬ (y ≤ p * p) →
        let P64_y := periodicF 64 9
        let M5y := Nat.mul 0x5555555555555555 P64_y
        let M3y := Nat.mul 0x3333333333333333 P64_y
        let M0Fy := Nat.mul 0x0f0f0f0f0f0f0f0f P64_y
        let MFFy := Nat.mul 0x00000000000000ff P64_y
        let mask' := nextR R y p
        let a := y / p + 1
        let Pp := Nat.land P mask'
        let DP := swar64 M5y M3y M0Fy MFFy Pp
        let tP := Nat.mod DP 0xffffffffffffffff
        let Np := Nat.land N mask'
        let DN := swar64 M5y M3y M0Fy MFFy Np
        let tN := Nat.mod DN 0xffffffffffffffff
        e.2.2 = (Pp, DP, tP, rank2 DP tP Pp a, Np, DN, tN, rank2 DN tN Np a))
      (htail : EntriesOk x y A0 S P N ps (nextR R y p) es) :
      EntriesOk x y A0 S P N (p :: ps) R (e :: es)

theorem prepList_ok (x y A0 S P N : ℕ) (ps : List ℕ) (R : ℕ) :
    EntriesOk x y A0 S P N ps R (prepList x y A0 S P N ps R) := by
  induction ps generalizing R with
  | nil => exact EntriesOk.nil R
  | cons p ps ih =>
    unfold prepList
    dsimp only
    by_cases hst : Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A0) 1)) p = true
    · rw [if_pos hst]
      exact EntriesOk.stop p ps R (Nat.ble_eq.mp hst)
    · rw [if_neg hst]
      have hmask : Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1)) = nextR R y p := by
        rw [← nextRF_eq]; rfl
      refine EntriesOk.cons p ps R _ _ ?_ ?_ ?_ ?_
      · split_ifs <;> rfl
      · split_ifs <;> simp only [cpatF_eq, depthF_eq] <;> rfl
      · intro h17 hlt
        have hcond : (Nat.ble 17 p && !Nat.ble y (Nat.mul p p)) = true := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
          exact ⟨h17, ble_false hlt⟩
        rw [if_pos hcond, hmask]; rfl
      · rw [hmask]
        exact ih (nextR R y p)

theorem evalContrib_eq {x y p A W P N R : ℕ} {T : ℕ} {e : Entry}
    (hy : y + 1 ≤ 31111) (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hP : P < 2 ^ (y + 1)) (hN : N < 2 ^ (y + 1))
    (ht' : Matches T A (64 * 2 ^ W) p) (hT : T < 2 ^ (64 * 2 ^ W))
    (hep : e.1 = p)
    (hmask : (!Nat.ble y (Nat.mul p p) || maskOk y p P N R) = true)
    (hsmall : 17 ≤ p → ¬ (y ≤ p * p) →
      let P64_y := periodicF 64 9
      let M5y := Nat.mul 0x5555555555555555 P64_y
      let M3y := Nat.mul 0x3333333333333333 P64_y
      let M0Fy := Nat.mul 0x0f0f0f0f0f0f0f0f P64_y
      let MFFy := Nat.mul 0x00000000000000ff P64_y
      let a := y / p + 1
      let Pp := Nat.land P R
      let DP := swar64 M5y M3y M0Fy MFFy Pp
      let tP := Nat.mod DP 0xffffffffffffffff
      let Np := Nat.land N R
      let DN := swar64 M5y M3y M0Fy MFFy Np
      let tN := Nat.mod DN 0xffffffffffffffff
      e.2.2 = (Pp, DP, tP, rank2 DP tP Pp a, Np, DN, tN, rank2 DN tN Np a)) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    (if 17 ≤ p then level x y p (A + S) P N R else 0) =
      (if 17 ≤ p then level x y p A P N R else 0) +
        evalContrib x y A S (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
          (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) e T := by
  intro S P64
  set M5 := Nat.mul 0x5555555555555555 P64
  set M3 := Nat.mul 0x3333333333333333 P64
  set M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  set MFF := Nat.mul 0x00000000000000ff P64
  unfold evalContrib
  dsimp only
  rw [hep]
  cases htest : Nat.ble y (Nat.mul p p) with
  | true =>
    simp only [htest, Bool.not_true, Bool.false_or] at hmask
    simp only [maskOk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hmask
    obtain ⟨⟨⟨⟨⟨h17, hpy⟩, ha_le⟩, ha2⟩, hPeq⟩, hNeq⟩ := hmask
    have hPeq' : P &&& R = 2 := hPeq
    have hNeq' : N &&& R = trim (y + 1) p := hNeq
    have ha_le' : y / p + 1 ≤ p + 1 := ha_le
    have ha2' : 2 ≤ y / p + 1 := ha2
    simp only [if_pos h17, ↓reduceIte]
    have hP0 (t : ℕ) : signTotal x y p t P R = 0 := by
      unfold signTotal prefixTotal
      rw [hPeq', bits_two_empty ha2']
      simp
    have hstepN := prefixTotal_step (B := N &&& R) (w := x / p) (a := y / p + 1)
      (b := y + 1) ht' hT hW (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.div_le_self y p))
    dsimp only at hstepN
    have cutle (t : ℕ) : cut (x / p) (y / p + 1) (y + 1) t ≤ y + 1 :=
      max_le (ha_le'.trans (Nat.succ_le_succ hpy)) (min_le_left ..)
    have cutmax (t : ℕ) : max (p + 1) (cut (x / p) (y / p + 1) (y + 1) t) =
        cut (x / p) (p + 1) (y + 1) t := by
      change max (p + 1) (max (y / p + 1) (min (y + 1) (x / p / (2 * t + 1) + 1))) =
        max (p + 1) (min (y + 1) (x / p / (2 * t + 1) + 1))
      omega
    have hNcard : (bits (N &&& R) (y / p + 1) (cut (x / p) (y / p + 1) (y + 1) (A + S))).card =
        count (cut (x / p) (p + 1) (y + 1) (A + S)) - count (p + 1) := by
      rw [hNeq', trimmed_interval _ _ _ _ (cutle _), max_eq_left ha_le', cutmax]
      exact (count_diff (le_max_left ..) ((max_le (Nat.succ_le_succ hpy) (min_le_left ..)).trans hy)).symm
    have hNsum : sumSlice (sliceBits (N &&& R)
        (cut (x / p) (y / p + 1) (y + 1) (A + S)) (cut (x / p) (y / p + 1) (y + 1) A))
        (cut (x / p) (y / p + 1) (y + 1) (A + S))
        (cut (x / p) (y / p + 1) (y + 1) A - cut (x / p) (y / p + 1) (y + 1) (A + S))
        (fun q => rank2 (swar64 M5 M3 M0F MFF T) (Nat.mod (swar64 M5 M3 M0F MFF T) 0xffffffffffffffff) T
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.div (x / p) q) 1) 1) A)) =
        sumSlice (sliceBits pbits (cut (x / p) (p + 1) (y + 1) (A + S)) (cut (x / p) (p + 1) (y + 1) A))
          (cut (x / p) (p + 1) (y + 1) (A + S))
          (cut (x / p) (p + 1) (y + 1) A - cut (x / p) (p + 1) (y + 1) (A + S))
          (fun q => rank2 (swar64 M5 M3 M0F MFF T) (Nat.mod (swar64 M5 M3 M0F MFF T) 0xffffffffffffffff) T
            (Nat.sub (Nat.shiftRight (Nat.add (Nat.div (x / p) q) 1) 1) A)) := by
      rw [sumSlice_eq, sumSlice_eq]
      change ∑ i ∈ bits (N &&& R) _ _, _ = ∑ i ∈ bits pbits _ _, _
      rw [hNeq', trimmed_interval _ _ _ _ (cutle _), cutmax, cutmax]
    unfold level
    rw [hP0 (A + S), hP0 A]
    change (0 : ℤ) - (prefixTotal (N &&& R) (x / p) (y / p + 1) (y + 1) p (A + S) : ℤ) =
      (0 : ℤ) - (prefixTotal (N &&& R) (x / p) (y / p + 1) (y + 1) p A : ℤ) + _
    rw [hstepN, hNcard, hNsum]
    set u' := cut (x / p) (p + 1) (y + 1) (A + S)
    set v' := cut (x / p) (p + 1) (y + 1) A
    set fc := count u' - count (p + 1)
    set tot := Nat.mod (swar64 M5 M3 M0F MFF T) 0xffffffffffffffff
    set ls := sumSlice (sliceBits pbits u' v') u' (v' - u')
      (fun q => rank2 (swar64 M5 M3 M0F MFF T) tot T
        (Nat.sub (Nat.shiftRight (Nat.add (Nat.div (x / p) q) 1) 1) A))
    change (0 : ℤ) - ((prefixTotal (N &&& R) (x / p) (y / p + 1) (y + 1) p A + (fc * tot + ls) : ℕ) : ℤ) =
      (0 : ℤ) - (prefixTotal (N &&& R) (x / p) (y / p + 1) (y + 1) p A : ℤ) +
        (if Nat.beq (sliceBits pbits u' v') 0 = true then
          if Nat.beq fc 0 = true then 0 else -((fc * tot : ℕ) : ℤ)
         else -((fc * tot + ls : ℕ) : ℤ))
    by_cases huv : Nat.beq (sliceBits pbits u' v') 0 = true
    · have hls0 : ls = 0 := by
        dsimp [ls]; rw [sumSlice_eq]
        have hemp := (sliceBits_eq_zero_iff pbits u' v').mp (Nat.eq_of_beq_eq_true huv)
        rw [hemp]; simp
      rw [if_pos huv]
      by_cases hfc : Nat.beq fc 0 = true
      · have hfc0 : fc = 0 := Nat.eq_of_beq_eq_true hfc
        rw [if_pos hfc, hfc0, hls0]; push_cast; ring
      · rw [if_neg hfc, hls0]; push_cast; ring
    · rw [if_neg huv]; push_cast; ring
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h17 : 17 ≤ p
    · have h17b : Nat.ble 17 p = true := Nat.ble_eq.mpr h17
      rw [if_pos h17, if_pos h17, if_pos h17b]
      have hnotle : ¬ (y ≤ p * p) := fun h => by
        have : Nat.ble y (Nat.mul p p) = true := Nat.ble_eq.mpr h
        rw [htest] at this; exact Bool.false_ne_true this
      have he2 := hsmall h17 hnotle
      dsimp only at he2
      rcases e with ⟨e1, e2, Pp, DP, tP, cP, Np, DN, tN, cN⟩
      dsimp only at he2
      injection he2 with hPp hrest; injection hrest with hDP hrest
      injection hrest with htP hrest; injection hrest with hcP hrest
      injection hrest with hNp hrest; injection hrest with hDN hrest
      injection hrest with htN hcN
      have hstepP := prefixTotal_step (B := P &&& R) (w := x / p) (a := y / p + 1)
        (b := y + 1) ht' hT hW (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.div_le_self y p))
      have hstepN := prefixTotal_step (B := N &&& R) (w := x / p) (a := y / p + 1)
        (b := y + 1) ht' hT hW (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.div_le_self y p))
      dsimp only at hstepP hstepN
      have hPplt : Pp < 2 ^ (64 * 2 ^ 9) := by
        rw [hPp]
        exact (Nat.and_le_left.trans_lt hP).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hNplt : Np < 2 ^ (64 * 2 ^ 9) := by
        rw [hNp]
        exact (Nat.and_le_left.trans_lt hN).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      set a' := y / p + 1
      set u := cut (x / p) a' (y + 1) (A + S)
      set v := cut (x / p) a' (y + 1) A
      have hau : a' ≤ u := le_max_left ..
      have huy : u ≤ 64 * 2 ^ 9 := by
        have : u ≤ y + 1 := max_le (Nat.succ_le_succ (Nat.div_le_self y p)) (min_le_left ..)
        omega
      have hay : a' ≤ 64 * 2 ^ 9 := le_trans hau huy
      have hfcP : rank2 DP tP Pp u - cP = (bits (P &&& R) a' u).card := by
        rw [hcP, htP, hDP, ← hPp]
        have hr1 := rank2_eq (W := 9) (t := u) hPplt (by decide) huy
        have hr2 := rank2_eq (W := 9) (t := a') hPplt (by decide) hay
        dsimp only at hr1 hr2
        rw [hr1, hr2, ← card_bits_eq_sub hau, hPp]; rfl
      have hfcN : rank2 DN tN Np u - cN = (bits (N &&& R) a' u).card := by
        rw [hcN, htN, hDN, ← hNp]
        have hr1 := rank2_eq (W := 9) (t := u) hNplt (by decide) huy
        have hr2 := rank2_eq (W := 9) (t := a') hNplt (by decide) hay
        dsimp only at hr1 hr2
        rw [hr1, hr2, ← card_bits_eq_sub hau, hNp]; rfl
      have hPp_eq : Pp = P &&& R := hPp
      have hNp_eq : Np = N &&& R := hNp
      unfold level
      change (prefixTotal (P &&& R) (x / p) a' (y + 1) p (A + S) : ℤ) -
        (prefixTotal (N &&& R) (x / p) a' (y + 1) p (A + S) : ℤ) =
        ((prefixTotal (P &&& R) (x / p) a' (y + 1) p A : ℤ) -
         (prefixTotal (N &&& R) (x / p) a' (y + 1) p A : ℤ)) + _
      rw [hstepP, hstepN, ← hfcP, ← hfcN, ← hPp_eq, ← hNp_eq]
      set fcP := rank2 DP tP Pp u - cP
      set fcN := rank2 DN tN Np u - cN
      set tot := Nat.mod (swar64 M5 M3 M0F MFF T) 0xffffffffffffffff
      set lsP := sumSlice (sliceBits Pp u v) u (v - u)
        (fun q => rank2 (swar64 M5 M3 M0F MFF T) tot T
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.div (x / p) q) 1) 1) A))
      set lsN := sumSlice (sliceBits Np u v) u (v - u)
        (fun q => rank2 (swar64 M5 M3 M0F MFF T) tot T
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.div (x / p) q) 1) 1) A))
      change ((prefixTotal Pp (x / p) a' (y + 1) p A + (fcP * tot + lsP) : ℕ) : ℤ) -
        ((prefixTotal Np (x / p) a' (y + 1) p A + (fcN * tot + lsN) : ℕ) : ℤ) =
        ((prefixTotal Pp (x / p) a' (y + 1) p A : ℤ) - (prefixTotal Np (x / p) a' (y + 1) p A : ℤ)) +
        (if (Nat.beq (sliceBits Pp u v) 0 && Nat.beq (sliceBits Np u v) 0) = true then
          ((fcP * tot : ℕ) : ℤ) - ((fcN * tot : ℕ) : ℤ)
         else
          ((fcP * tot + lsP : ℕ) : ℤ) - ((fcN * tot + lsN : ℕ) : ℤ))
      by_cases huv : (Nat.beq (sliceBits Pp u v) 0 && Nat.beq (sliceBits Np u v) 0) = true
      · rw [if_pos huv]
        rw [Bool.and_eq_true] at huv
        have hsP0 : lsP = 0 := by
          dsimp [lsP]; rw [sumSlice_eq, (sliceBits_eq_zero_iff Pp u v).mp (Nat.eq_of_beq_eq_true huv.1)]; simp
        have hsN0 : lsN = 0 := by
          dsimp [lsN]; rw [sumSlice_eq, (sliceBits_eq_zero_iff Np u v).mp (Nat.eq_of_beq_eq_true huv.2)]; simp
        rw [hsP0, hsN0]; push_cast; ring
      · rw [if_neg huv]; push_cast; ring
    · have h17b : Nat.ble 17 p = false := ble_false h17
      rw [if_neg h17, if_neg h17, if_neg (by rw [h17b]; decide)]; simp

theorem evalSweep64_eq {x y A0 A W P N b : ℕ} {PL : List ℕ}
    (hPL : PrimeList y PL) (hb : b ≤ y + 1) (hy : y + 1 ≤ 31111)
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hA0 : A0 ≤ A)
    (hP : P < 2 ^ (y + 1)) (hN : N < 2 ^ (y + 1))
    (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a) (hc : Covers a b ps)
    (ht : Matches T A (64 * 2 ^ W) a) (hT : T < 2 ^ (64 * 2 ^ W))
    (hcert : cert y P N ps (prior y a PL) = true)
    (es : List Entry) (hes : EntriesOk x y A0 (64 * 2 ^ W) P N ps (prior y a PL) es) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    total x y (A + S) P N PL ps = total x y A P N PL ps +
      evalSweep64 x y A S (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
        (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) es T := by
  intro S P64
  set M5 := Nat.mul 0x5555555555555555 P64
  set M3 := Nat.mul 0x3333333333333333 P64
  set M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  set MFF := Nat.mul 0x00000000000000ff P64
  induction ps generalizing a T es with
  | nil =>
    cases hes with
    | nil => simp [total, evalSweep64]
  | cons p ps ih =>
    have ⟨hs, he⟩ := hc
    have ⟨hp, hap, hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬ q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq, hqa, by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hbound_all : ∀ r ∈ p :: ps, p ≤ r ∧ r ≤ y := fun r hr => by
      have hry := ((he r).mp hr).2.2
      rcases List.mem_cons.mp hr with rfl | h
      · omega
      · have := hlt r h; omega
    cases hes with
    | stop _ _ _ hstop =>
      have hstopA : x / p / (2 * A + 1) ≤ p :=
        le_trans (Nat.div_le_div_left (by omega) (by omega)) hstop
      rw [frozen_total hPL hp.pos hstopA (p :: ps) hbound_all]
      simp [evalSweep64]
    | cons _ _ _ e es hep hcp hsmall htail =>
      have hc' : Covers (p + 1) b ps := by
        refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
        constructor
        · intro hq
          obtain ⟨hpr, _, hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
          exact ⟨hpr, hlt q hq, hq'⟩
        · rintro ⟨hpr, hle, hub⟩
          exact (List.mem_cons.mp ((he q).mpr ⟨hpr, by omega, hub⟩)).resolve_left (by omega)
      simp only [evalSweep64]
      rw [hep]
      by_cases hf : x / p / (2 * A + 1) ≤ p
      · have hble : Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p = true :=
          Nat.ble_eq.mpr hf
        rw [if_pos hble, frozen_total hPL hp.pos hf (p :: ps) hbound_all, add_zero]
      · have hble : Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p = false := ble_false hf
        rw [if_neg (by rw [hble]; decide)]
        have ht' : Matches T A S p := skip_spec ht (by omega) hap hgap
        have hclear : Matches (clr A T p (depthOf S p) S) A S (p + 1) := clear_spec ht' hp (by omega)
        have ht'_eq : Nat.land T (Nat.shiftRight e.2.1 (Nat.mod (Nat.add A (Nat.shiftRight (Nat.add p 1) 1)) p)) =
            clr A T p (depthOf S p) S := by
          rw [hcp]
          have hdiv2 : Nat.shiftRight (Nat.add p 1) 1 = Nat.div (Nat.add p 1) 2 := by
            change (p + 1) >>> 1 = (p + 1) / 2; rw [Nat.shiftRight_eq_div_pow]
          rw [hdiv2]; rfl
        have hprior : nextR (prior y a PL) y p = prior y (p + 1) PL := by
          rw [gap hPL hap hgap, nextR_ok hPL hp (by omega), succ_prior]
        have hrough : nextR (prior y a PL) y p = rough y p PL := by
          rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
        simp only [cert] at hcert
        change ((_ || _) && cert y P N ps (nextRF (prior y a PL) y p)) = true at hcert
        rw [Bool.and_eq_true, nextRF_eq] at hcert
        obtain ⟨hmask, hcert_next⟩ := hcert
        rw [hrough] at hmask hsmall
        rw [hprior] at hcert_next htail
        have hhead := evalContrib_eq (x := x) hy hW hP hN ht' hT hep hmask hsmall
        dsimp only at hhead
        have hrec := ih (by omega : 3 ≤ p + 1) hc' hclear (clr_lt hT) hcert_next es htail
        simp only [total, List.map_cons, List.sum_cons]
        rw [ht'_eq]
        change (if 17 ≤ p then level x y p (A + S) P N (rough y p PL) else 0) + total x y (A + S) P N PL ps =
          ((if 17 ≤ p then level x y p A P N (rough y p PL) else 0) + total x y A P N PL ps) +
          (evalContrib x y A S M5 M3 M0F MFF e T +
            evalSweep64 x y A S M5 M3 M0F MFF es (clr A T p (depthOf S p) S))
        rw [hhead, hrec]
        abel

theorem run64_eq {W : ℕ} (hW : 64 * 2 ^ W < 0xffffffffffffffff) (n A0 : ℕ) :
    state 30110134441897 31110 2343 175 (A0 + n * (Nat.shiftLeft 64 W)) =
      state 30110134441897 31110 2343 175 A0 + run64 30110134441897 31110 W n A0 := by
  have hS : Nat.shiftLeft 64 W = 64 * 2 ^ W := by
    change 64 <<< W = 64 * 2 ^ W; exact Nat.shiftLeft_eq 64 W
  have hPL := primes_ok (y := 31110) (by decide) (by decide)
  have hcov := covers hPL sorted31110 (Re := 2343) (by decide)
  have hcert : cert 31110 (posMask 31110 175 (primes 31110)) (negMask 31110 175 (primes 31110))
      (primesIn (primes 31110) 2343) (prior 31110 3 (primes 31110)) = true := by
    rw [← PL_eq, ← NL_eq, ← ML_eq, ← RL_eq]; exact cert2
  set S := 64 * 2 ^ W
  set P64 := periodicF 64 W
  set M5 := Nat.mul 0x5555555555555555 P64
  set M3 := Nat.mul 0x3333333333333333 P64
  set M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  set MFF := Nat.mul 0x00000000000000ff P64
  set entries := prepList 30110134441897 31110 A0 S PL NL ML RL
  have hes : EntriesOk 30110134441897 31110 A0 S (posMask 31110 175 (primes 31110))
      (negMask 31110 175 (primes 31110)) (primesIn (primes 31110) 2343) (prior 31110 3 (primes 31110)) entries := by
    dsimp only [entries]
    rw [← PL_eq, ← NL_eq, ← ML_eq, ← RL_eq]
    exact prepList_ok ..
  have hTinit : Nat.sub (Nat.shiftLeft 1 S) 1 = 2 ^ S - 1 := by
    change 1 <<< S - 1 = 2 ^ S - 1; simp [Nat.shiftLeft_eq]
  have hTlt : 2 ^ S - 1 < 2 ^ S := Nat.sub_lt (by positivity) (by decide)
  have hloop : ∀ k A, A0 ≤ A →
      state 30110134441897 31110 2343 175 (A + k * S) =
        state 30110134441897 31110 2343 175 A +
          Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
            (fun _ ih a => Int.add (evalSweep64 30110134441897 31110 a S M5 M3 M0F MFF entries (Nat.sub (Nat.shiftLeft 1 S) 1)) (ih (Nat.add a S)))
            k A := by
    intro k
    induction k with
    | zero => intro A _; simp
    | succ k ih =>
      intro A hA
      have hstep := evalSweep64_eq (x := 30110134441897) hPL (by decide : 2343 ≤ 31110 + 1)
        (by decide) hW hA (posMask_lt _ _ _) (negMask_lt _ _ _) _ le_rfl hcov (initial A S) hTlt hcert entries hes
      have hrec := ih (A + S) (by omega)
      have hidx : A + (k + 1) * S = (A + S) + k * S := by ring
      rw [hidx, hrec]
      change state 30110134441897 31110 2343 175 (A + S) + _ =
        state 30110134441897 31110 2343 175 A +
          (evalSweep64 30110134441897 31110 A S M5 M3 M0F MFF entries (Nat.sub (Nat.shiftLeft 1 S) 1) + _)
      rw [hTinit]
      have hst : state 30110134441897 31110 2343 175 (A + S) =
          state 30110134441897 31110 2343 175 A +
            evalSweep64 30110134441897 31110 A S M5 M3 M0F MFF entries (2 ^ S - 1) := hstep
      rw [hst, add_assoc]
      rfl
  unfold run64
  dsimp only
  rw [hS]
  exact hloop n A0 le_rfl

theorem step_chunk {W n a0 a1 : ℕ} {v0 dv v1 : ℤ}
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (ha : a0 + n * Nat.shiftLeft 64 W = a1)
    (h0 : state 30110134441897 31110 2343 175 a0 = v0)
    (hc : run64 30110134441897 31110 W n a0 = dv)
    (hsum : v0 + dv = v1) :
    state 30110134441897 31110 2343 175 a1 = v1 := by
  rw [← ha, run64_eq hW n a0, h0, hc, hsum]

set_option maxRecDepth 200000 in
theorem c0 : run64 30110134441897 31110 10 3 0 = (-37199076701 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c1 : run64 30110134441897 31110 9 2 196608 = (-11626617461 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c2 : run64 30110134441897 31110 9 2 262144 = (-11123994171 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c3 : run64 30110134441897 31110 9 2 327680 = (-10575619462 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c4 : run64 30110134441897 31110 9 2 393216 = (-10029647819 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c5 : run64 30110134441897 31110 9 2 458752 = (-9516934532 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c6 : run64 30110134441897 31110 9 2 524288 = (-9117171529 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c7 : run64 30110134441897 31110 9 2 589824 = (-8695512462 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c8 : run64 30110134441897 31110 9 2 655360 = (-8355720571 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c9 : run64 30110134441897 31110 9 2 720896 = (-8043502796 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c10 : run64 30110134441897 31110 9 2 786432 = (-7747332663 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c11 : run64 30110134441897 31110 9 2 851968 = (-7481682264 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c12 : run64 30110134441897 31110 9 2 917504 = (-7244382116 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c13 : run64 30110134441897 31110 9 2 983040 = (-7005722071 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c14 : run64 30110134441897 31110 10 2 1048576 = (-13396637735 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c15 : run64 30110134441897 31110 10 2 1179648 = (-12668729966 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c16 : run64 30110134441897 31110 10 2 1310720 = (-12024313121 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c17 : run64 30110134441897 31110 10 2 1441792 = (-11424925328 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c18 : run64 30110134441897 31110 10 2 1572864 = (-10929592016 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c19 : run64 30110134441897 31110 10 2 1703936 = (-10432887359 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c20 : run64 30110134441897 31110 10 2 1835008 = (-10041049286 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c21 : run64 30110134441897 31110 10 2 1966080 = (-9631045618 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c22 : run64 30110134441897 31110 10 2 2097152 = (-9272643457 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c23 : run64 30110134441897 31110 10 2 2228224 = (-8936129989 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c24 : run64 30110134441897 31110 10 2 2359296 = (-8642124116 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c25 : run64 30110134441897 31110 10 2 2490368 = (-8343794196 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c26 : run64 30110134441897 31110 10 2 2621440 = (-8075320759 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c27 : run64 30110134441897 31110 10 2 2752512 = (-7818710498 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c28 : run64 30110134441897 31110 10 2 2883584 = (-7597326157 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c29 : run64 30110134441897 31110 10 2 3014656 = (-7369951861 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c30 : run64 30110134441897 31110 10 2 3145728 = (-7162369022 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c31 : run64 30110134441897 31110 10 2 3276800 = (-6971881595 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c32 : run64 30110134441897 31110 10 2 3407872 = (-6801338582 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c33 : run64 30110134441897 31110 10 2 3538944 = (-6615356320 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c34 : run64 30110134441897 31110 10 2 3670016 = (-6449978582 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c35 : run64 30110134441897 31110 10 2 3801088 = (-6298764268 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c36 : run64 30110134441897 31110 10 2 3932160 = (-6147855269 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c37 : run64 30110134441897 31110 10 2 4063232 = (-6013273200 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c38 : run64 30110134441897 31110 11 4 4194304 = (-22825271260 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c39 : run64 30110134441897 31110 11 4 4718592 = (-21060126582 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c40 : run64 30110134441897 31110 11 4 5242880 = (-19569530874 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c41 : run64 30110134441897 31110 11 4 5767168 = (-18296651778 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c42 : run64 30110134441897 31110 11 4 6291456 = (-17184567169 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c43 : run64 30110134441897 31110 11 4 6815744 = (-16209233800 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c44 : run64 30110134441897 31110 11 4 7340032 = (-15339815350 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c45 : run64 30110134441897 31110 11 4 7864320 = (-14567414741 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c46 : run64 30110134441897 31110 12 8 8388608 = (-51893375216 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c47 : run64 30110134441897 31110 12 8 10485760 = (-44111594280 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c48 : run64 30110134441897 31110 12 8 12582912 = (-38356475834 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c49 : run64 30110134441897 31110 12 8 14680064 = (-33958163255 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c50 : run64 30110134441897 31110 12 8 16777216 = (-30427779876 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c51 : run64 30110134441897 31110 12 8 18874368 = (-27585245694 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c52 : run64 30110134441897 31110 12 8 20971520 = (-25233285269 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c53 : run64 30110134441897 31110 12 8 23068672 = (-23215539693 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c54 : run64 30110134441897 31110 12 8 25165824 = (-21514957298 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c55 : run64 30110134441897 31110 12 8 27262976 = (-20013985669 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c56 : run64 30110134441897 31110 12 8 29360128 = (-18686583274 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c57 : run64 30110134441897 31110 12 8 31457280 = (-17522762969 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c58 : run64 30110134441897 31110 14 8 33554432 = (-60702816131 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c59 : run64 30110134441897 31110 14 8 41943040 = (-49554791380 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c60 : run64 30110134441897 31110 14 8 50331648 = (-41719134777 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c61 : run64 30110134441897 31110 14 8 58720256 = (-35856862705 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c62 : run64 30110134441897 31110 14 16 67108864 = (-59000469715 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c63 : run64 30110134441897 31110 14 16 83886080 = (-46965818982 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c64 : run64 30110134441897 31110 14 16 100663296 = (-38438829360 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c65 : run64 30110134441897 31110 14 16 117440512 = (-32163764097 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c66 : run64 30110134441897 31110 15 8 134217728 = (-27228587807 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c67 : run64 30110134441897 31110 15 8 150994944 = (-23299518265 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c68 : run64 30110134441897 31110 15 8 167772160 = (-20124525688 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c69 : run64 30110134441897 31110 15 8 184549376 = (-17441743471 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c70 : run64 30110134441897 31110 15 8 201326592 = (-15234951957 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c71 : run64 30110134441897 31110 15 8 218103808 = (-13280587388 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c72 : run64 30110134441897 31110 15 8 234881024 = (-11546615224 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c73 : run64 30110134441897 31110 15 8 251658240 = (-10057334558 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c74 : run64 30110134441897 31110 15 16 268435456 = (-16468504957 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c75 : run64 30110134441897 31110 15 16 301989888 = (-12334122857 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c76 : run64 30110134441897 31110 15 16 335544320 = (-8835008221 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c77 : run64 30110134441897 31110 15 16 369098752 = (-6030485085 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c78 : run64 30110134441897 31110 15 16 402653184 = (-3624722806 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c79 : run64 30110134441897 31110 15 16 436207616 = (-1578218222 : ℤ) := by decide +kernel
set_option maxRecDepth 200000 in
theorem c80 : run64 30110134441897 31110 15 7 469762048 = (-135093874 : ℤ) := by decide +kernel

theorem state_end : state 30110134441897 31110 2343 175 484442112 = (-1412023782326 : ℤ) := by
  have h_init : state 30110134441897 31110 2343 175 0 = 0 := start _ _ _ _
  have h0 : state 30110134441897 31110 2343 175 196608 = (-37199076701 : ℤ) :=
    step_chunk (W := 10) (n := 3) (a0 := 0) (a1 := 196608) (v0 := 0) (dv := -37199076701) (v1 := -37199076701)
      (by decide) (by decide) h_init c0 (by decide)
  have h1 : state 30110134441897 31110 2343 175 262144 = (-48825694162 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 196608) (a1 := 262144) (v0 := -37199076701) (dv := -11626617461) (v1 := -48825694162)
      (by decide) (by decide) h0 c1 (by decide)
  have h2 : state 30110134441897 31110 2343 175 327680 = (-59949688333 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 262144) (a1 := 327680) (v0 := -48825694162) (dv := -11123994171) (v1 := -59949688333)
      (by decide) (by decide) h1 c2 (by decide)
  have h3 : state 30110134441897 31110 2343 175 393216 = (-70525307795 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 327680) (a1 := 393216) (v0 := -59949688333) (dv := -10575619462) (v1 := -70525307795)
      (by decide) (by decide) h2 c3 (by decide)
  have h4 : state 30110134441897 31110 2343 175 458752 = (-80554955614 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 393216) (a1 := 458752) (v0 := -70525307795) (dv := -10029647819) (v1 := -80554955614)
      (by decide) (by decide) h3 c4 (by decide)
  have h5 : state 30110134441897 31110 2343 175 524288 = (-90071890146 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 458752) (a1 := 524288) (v0 := -80554955614) (dv := -9516934532) (v1 := -90071890146)
      (by decide) (by decide) h4 c5 (by decide)
  have h6 : state 30110134441897 31110 2343 175 589824 = (-99189061675 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 524288) (a1 := 589824) (v0 := -90071890146) (dv := -9117171529) (v1 := -99189061675)
      (by decide) (by decide) h5 c6 (by decide)
  have h7 : state 30110134441897 31110 2343 175 655360 = (-107884574137 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 589824) (a1 := 655360) (v0 := -99189061675) (dv := -8695512462) (v1 := -107884574137)
      (by decide) (by decide) h6 c7 (by decide)
  have h8 : state 30110134441897 31110 2343 175 720896 = (-116240294708 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 655360) (a1 := 720896) (v0 := -107884574137) (dv := -8355720571) (v1 := -116240294708)
      (by decide) (by decide) h7 c8 (by decide)
  have h9 : state 30110134441897 31110 2343 175 786432 = (-124283797504 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 720896) (a1 := 786432) (v0 := -116240294708) (dv := -8043502796) (v1 := -124283797504)
      (by decide) (by decide) h8 c9 (by decide)
  have h10 : state 30110134441897 31110 2343 175 851968 = (-132031130167 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 786432) (a1 := 851968) (v0 := -124283797504) (dv := -7747332663) (v1 := -132031130167)
      (by decide) (by decide) h9 c10 (by decide)
  have h11 : state 30110134441897 31110 2343 175 917504 = (-139512812431 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 851968) (a1 := 917504) (v0 := -132031130167) (dv := -7481682264) (v1 := -139512812431)
      (by decide) (by decide) h10 c11 (by decide)
  have h12 : state 30110134441897 31110 2343 175 983040 = (-146757194547 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 917504) (a1 := 983040) (v0 := -139512812431) (dv := -7244382116) (v1 := -146757194547)
      (by decide) (by decide) h11 c12 (by decide)
  have h13 : state 30110134441897 31110 2343 175 1048576 = (-153762916618 : ℤ) :=
    step_chunk (W := 9) (n := 2) (a0 := 983040) (a1 := 1048576) (v0 := -146757194547) (dv := -7005722071) (v1 := -153762916618)
      (by decide) (by decide) h12 c13 (by decide)
  have h14 : state 30110134441897 31110 2343 175 1179648 = (-167159554353 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1048576) (a1 := 1179648) (v0 := -153762916618) (dv := -13396637735) (v1 := -167159554353)
      (by decide) (by decide) h13 c14 (by decide)
  have h15 : state 30110134441897 31110 2343 175 1310720 = (-179828284319 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1179648) (a1 := 1310720) (v0 := -167159554353) (dv := -12668729966) (v1 := -179828284319)
      (by decide) (by decide) h14 c15 (by decide)
  have h16 : state 30110134441897 31110 2343 175 1441792 = (-191852597440 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1310720) (a1 := 1441792) (v0 := -179828284319) (dv := -12024313121) (v1 := -191852597440)
      (by decide) (by decide) h15 c16 (by decide)
  have h17 : state 30110134441897 31110 2343 175 1572864 = (-203277522768 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1441792) (a1 := 1572864) (v0 := -191852597440) (dv := -11424925328) (v1 := -203277522768)
      (by decide) (by decide) h16 c17 (by decide)
  have h18 : state 30110134441897 31110 2343 175 1703936 = (-214207114784 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1572864) (a1 := 1703936) (v0 := -203277522768) (dv := -10929592016) (v1 := -214207114784)
      (by decide) (by decide) h17 c18 (by decide)
  have h19 : state 30110134441897 31110 2343 175 1835008 = (-224640002143 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1703936) (a1 := 1835008) (v0 := -214207114784) (dv := -10432887359) (v1 := -224640002143)
      (by decide) (by decide) h18 c19 (by decide)
  have h20 : state 30110134441897 31110 2343 175 1966080 = (-234681051429 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1835008) (a1 := 1966080) (v0 := -224640002143) (dv := -10041049286) (v1 := -234681051429)
      (by decide) (by decide) h19 c20 (by decide)
  have h21 : state 30110134441897 31110 2343 175 2097152 = (-244312097047 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 1966080) (a1 := 2097152) (v0 := -234681051429) (dv := -9631045618) (v1 := -244312097047)
      (by decide) (by decide) h20 c21 (by decide)
  have h22 : state 30110134441897 31110 2343 175 2228224 = (-253584740504 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2097152) (a1 := 2228224) (v0 := -244312097047) (dv := -9272643457) (v1 := -253584740504)
      (by decide) (by decide) h21 c22 (by decide)
  have h23 : state 30110134441897 31110 2343 175 2359296 = (-262520870493 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2228224) (a1 := 2359296) (v0 := -253584740504) (dv := -8936129989) (v1 := -262520870493)
      (by decide) (by decide) h22 c23 (by decide)
  have h24 : state 30110134441897 31110 2343 175 2490368 = (-271162994609 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2359296) (a1 := 2490368) (v0 := -262520870493) (dv := -8642124116) (v1 := -271162994609)
      (by decide) (by decide) h23 c24 (by decide)
  have h25 : state 30110134441897 31110 2343 175 2621440 = (-279506788805 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2490368) (a1 := 2621440) (v0 := -271162994609) (dv := -8343794196) (v1 := -279506788805)
      (by decide) (by decide) h24 c25 (by decide)
  have h26 : state 30110134441897 31110 2343 175 2752512 = (-287582109564 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2621440) (a1 := 2752512) (v0 := -279506788805) (dv := -8075320759) (v1 := -287582109564)
      (by decide) (by decide) h25 c26 (by decide)
  have h27 : state 30110134441897 31110 2343 175 2883584 = (-295400820062 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2752512) (a1 := 2883584) (v0 := -287582109564) (dv := -7818710498) (v1 := -295400820062)
      (by decide) (by decide) h26 c27 (by decide)
  have h28 : state 30110134441897 31110 2343 175 3014656 = (-302998146219 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 2883584) (a1 := 3014656) (v0 := -295400820062) (dv := -7597326157) (v1 := -302998146219)
      (by decide) (by decide) h27 c28 (by decide)
  have h29 : state 30110134441897 31110 2343 175 3145728 = (-310368098080 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3014656) (a1 := 3145728) (v0 := -302998146219) (dv := -7369951861) (v1 := -310368098080)
      (by decide) (by decide) h28 c29 (by decide)
  have h30 : state 30110134441897 31110 2343 175 3276800 = (-317530467102 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3145728) (a1 := 3276800) (v0 := -310368098080) (dv := -7162369022) (v1 := -317530467102)
      (by decide) (by decide) h29 c30 (by decide)
  have h31 : state 30110134441897 31110 2343 175 3407872 = (-324502348697 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3276800) (a1 := 3407872) (v0 := -317530467102) (dv := -6971881595) (v1 := -324502348697)
      (by decide) (by decide) h30 c31 (by decide)
  have h32 : state 30110134441897 31110 2343 175 3538944 = (-331303687279 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3407872) (a1 := 3538944) (v0 := -324502348697) (dv := -6801338582) (v1 := -331303687279)
      (by decide) (by decide) h31 c32 (by decide)
  have h33 : state 30110134441897 31110 2343 175 3670016 = (-337919043599 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3538944) (a1 := 3670016) (v0 := -331303687279) (dv := -6615356320) (v1 := -337919043599)
      (by decide) (by decide) h32 c33 (by decide)
  have h34 : state 30110134441897 31110 2343 175 3801088 = (-344369022181 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3670016) (a1 := 3801088) (v0 := -337919043599) (dv := -6449978582) (v1 := -344369022181)
      (by decide) (by decide) h33 c34 (by decide)
  have h35 : state 30110134441897 31110 2343 175 3932160 = (-350667786449 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3801088) (a1 := 3932160) (v0 := -344369022181) (dv := -6298764268) (v1 := -350667786449)
      (by decide) (by decide) h34 c35 (by decide)
  have h36 : state 30110134441897 31110 2343 175 4063232 = (-356815641718 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 3932160) (a1 := 4063232) (v0 := -350667786449) (dv := -6147855269) (v1 := -356815641718)
      (by decide) (by decide) h35 c36 (by decide)
  have h37 : state 30110134441897 31110 2343 175 4194304 = (-362828914918 : ℤ) :=
    step_chunk (W := 10) (n := 2) (a0 := 4063232) (a1 := 4194304) (v0 := -356815641718) (dv := -6013273200) (v1 := -362828914918)
      (by decide) (by decide) h36 c37 (by decide)
  have h38 : state 30110134441897 31110 2343 175 4718592 = (-385654186178 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 4194304) (a1 := 4718592) (v0 := -362828914918) (dv := -22825271260) (v1 := -385654186178)
      (by decide) (by decide) h37 c38 (by decide)
  have h39 : state 30110134441897 31110 2343 175 5242880 = (-406714312760 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 4718592) (a1 := 5242880) (v0 := -385654186178) (dv := -21060126582) (v1 := -406714312760)
      (by decide) (by decide) h38 c39 (by decide)
  have h40 : state 30110134441897 31110 2343 175 5767168 = (-426283843634 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 5242880) (a1 := 5767168) (v0 := -406714312760) (dv := -19569530874) (v1 := -426283843634)
      (by decide) (by decide) h39 c40 (by decide)
  have h41 : state 30110134441897 31110 2343 175 6291456 = (-444580495412 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 5767168) (a1 := 6291456) (v0 := -426283843634) (dv := -18296651778) (v1 := -444580495412)
      (by decide) (by decide) h40 c41 (by decide)
  have h42 : state 30110134441897 31110 2343 175 6815744 = (-461765062581 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 6291456) (a1 := 6815744) (v0 := -444580495412) (dv := -17184567169) (v1 := -461765062581)
      (by decide) (by decide) h41 c42 (by decide)
  have h43 : state 30110134441897 31110 2343 175 7340032 = (-477974296381 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 6815744) (a1 := 7340032) (v0 := -461765062581) (dv := -16209233800) (v1 := -477974296381)
      (by decide) (by decide) h42 c43 (by decide)
  have h44 : state 30110134441897 31110 2343 175 7864320 = (-493314111731 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 7340032) (a1 := 7864320) (v0 := -477974296381) (dv := -15339815350) (v1 := -493314111731)
      (by decide) (by decide) h43 c44 (by decide)
  have h45 : state 30110134441897 31110 2343 175 8388608 = (-507881526472 : ℤ) :=
    step_chunk (W := 11) (n := 4) (a0 := 7864320) (a1 := 8388608) (v0 := -493314111731) (dv := -14567414741) (v1 := -507881526472)
      (by decide) (by decide) h44 c45 (by decide)
  have h46 : state 30110134441897 31110 2343 175 10485760 = (-559774901688 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 8388608) (a1 := 10485760) (v0 := -507881526472) (dv := -51893375216) (v1 := -559774901688)
      (by decide) (by decide) h45 c46 (by decide)
  have h47 : state 30110134441897 31110 2343 175 12582912 = (-603886495968 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 10485760) (a1 := 12582912) (v0 := -559774901688) (dv := -44111594280) (v1 := -603886495968)
      (by decide) (by decide) h46 c47 (by decide)
  have h48 : state 30110134441897 31110 2343 175 14680064 = (-642242971802 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 12582912) (a1 := 14680064) (v0 := -603886495968) (dv := -38356475834) (v1 := -642242971802)
      (by decide) (by decide) h47 c48 (by decide)
  have h49 : state 30110134441897 31110 2343 175 16777216 = (-676201135057 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 14680064) (a1 := 16777216) (v0 := -642242971802) (dv := -33958163255) (v1 := -676201135057)
      (by decide) (by decide) h48 c49 (by decide)
  have h50 : state 30110134441897 31110 2343 175 18874368 = (-706628914933 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 16777216) (a1 := 18874368) (v0 := -676201135057) (dv := -30427779876) (v1 := -706628914933)
      (by decide) (by decide) h49 c50 (by decide)
  have h51 : state 30110134441897 31110 2343 175 20971520 = (-734214160627 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 18874368) (a1 := 20971520) (v0 := -706628914933) (dv := -27585245694) (v1 := -734214160627)
      (by decide) (by decide) h50 c51 (by decide)
  have h52 : state 30110134441897 31110 2343 175 23068672 = (-759447445896 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 20971520) (a1 := 23068672) (v0 := -734214160627) (dv := -25233285269) (v1 := -759447445896)
      (by decide) (by decide) h51 c52 (by decide)
  have h53 : state 30110134441897 31110 2343 175 25165824 = (-782662985589 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 23068672) (a1 := 25165824) (v0 := -759447445896) (dv := -23215539693) (v1 := -782662985589)
      (by decide) (by decide) h52 c53 (by decide)
  have h54 : state 30110134441897 31110 2343 175 27262976 = (-804177942887 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 25165824) (a1 := 27262976) (v0 := -782662985589) (dv := -21514957298) (v1 := -804177942887)
      (by decide) (by decide) h53 c54 (by decide)
  have h55 : state 30110134441897 31110 2343 175 29360128 = (-824191928556 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 27262976) (a1 := 29360128) (v0 := -804177942887) (dv := -20013985669) (v1 := -824191928556)
      (by decide) (by decide) h54 c55 (by decide)
  have h56 : state 30110134441897 31110 2343 175 31457280 = (-842878511830 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 29360128) (a1 := 31457280) (v0 := -824191928556) (dv := -18686583274) (v1 := -842878511830)
      (by decide) (by decide) h55 c56 (by decide)
  have h57 : state 30110134441897 31110 2343 175 33554432 = (-860401274799 : ℤ) :=
    step_chunk (W := 12) (n := 8) (a0 := 31457280) (a1 := 33554432) (v0 := -842878511830) (dv := -17522762969) (v1 := -860401274799)
      (by decide) (by decide) h56 c57 (by decide)
  have h58 : state 30110134441897 31110 2343 175 41943040 = (-921104090930 : ℤ) :=
    step_chunk (W := 14) (n := 8) (a0 := 33554432) (a1 := 41943040) (v0 := -860401274799) (dv := -60702816131) (v1 := -921104090930)
      (by decide) (by decide) h57 c58 (by decide)
  have h59 : state 30110134441897 31110 2343 175 50331648 = (-970658882310 : ℤ) :=
    step_chunk (W := 14) (n := 8) (a0 := 41943040) (a1 := 50331648) (v0 := -921104090930) (dv := -49554791380) (v1 := -970658882310)
      (by decide) (by decide) h58 c59 (by decide)
  have h60 : state 30110134441897 31110 2343 175 58720256 = (-1012378017087 : ℤ) :=
    step_chunk (W := 14) (n := 8) (a0 := 50331648) (a1 := 58720256) (v0 := -970658882310) (dv := -41719134777) (v1 := -1012378017087)
      (by decide) (by decide) h59 c60 (by decide)
  have h61 : state 30110134441897 31110 2343 175 67108864 = (-1048234879792 : ℤ) :=
    step_chunk (W := 14) (n := 8) (a0 := 58720256) (a1 := 67108864) (v0 := -1012378017087) (dv := -35856862705) (v1 := -1048234879792)
      (by decide) (by decide) h60 c61 (by decide)
  have h62 : state 30110134441897 31110 2343 175 83886080 = (-1107235349507 : ℤ) :=
    step_chunk (W := 14) (n := 16) (a0 := 67108864) (a1 := 83886080) (v0 := -1048234879792) (dv := -59000469715) (v1 := -1107235349507)
      (by decide) (by decide) h61 c62 (by decide)
  have h63 : state 30110134441897 31110 2343 175 100663296 = (-1154201168489 : ℤ) :=
    step_chunk (W := 14) (n := 16) (a0 := 83886080) (a1 := 100663296) (v0 := -1107235349507) (dv := -46965818982) (v1 := -1154201168489)
      (by decide) (by decide) h62 c63 (by decide)
  have h64 : state 30110134441897 31110 2343 175 117440512 = (-1192639997849 : ℤ) :=
    step_chunk (W := 14) (n := 16) (a0 := 100663296) (a1 := 117440512) (v0 := -1154201168489) (dv := -38438829360) (v1 := -1192639997849)
      (by decide) (by decide) h63 c64 (by decide)
  have h65 : state 30110134441897 31110 2343 175 134217728 = (-1224803761946 : ℤ) :=
    step_chunk (W := 14) (n := 16) (a0 := 117440512) (a1 := 134217728) (v0 := -1192639997849) (dv := -32163764097) (v1 := -1224803761946)
      (by decide) (by decide) h64 c65 (by decide)
  have h66 : state 30110134441897 31110 2343 175 150994944 = (-1252032349753 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 134217728) (a1 := 150994944) (v0 := -1224803761946) (dv := -27228587807) (v1 := -1252032349753)
      (by decide) (by decide) h65 c66 (by decide)
  have h67 : state 30110134441897 31110 2343 175 167772160 = (-1275331868018 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 150994944) (a1 := 167772160) (v0 := -1252032349753) (dv := -23299518265) (v1 := -1275331868018)
      (by decide) (by decide) h66 c67 (by decide)
  have h68 : state 30110134441897 31110 2343 175 184549376 = (-1295456393706 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 167772160) (a1 := 184549376) (v0 := -1275331868018) (dv := -20124525688) (v1 := -1295456393706)
      (by decide) (by decide) h67 c68 (by decide)
  have h69 : state 30110134441897 31110 2343 175 201326592 = (-1312898137177 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 184549376) (a1 := 201326592) (v0 := -1295456393706) (dv := -17441743471) (v1 := -1312898137177)
      (by decide) (by decide) h68 c69 (by decide)
  have h70 : state 30110134441897 31110 2343 175 218103808 = (-1328133089134 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 201326592) (a1 := 218103808) (v0 := -1312898137177) (dv := -15234951957) (v1 := -1328133089134)
      (by decide) (by decide) h69 c70 (by decide)
  have h71 : state 30110134441897 31110 2343 175 234881024 = (-1341413676522 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 218103808) (a1 := 234881024) (v0 := -1328133089134) (dv := -13280587388) (v1 := -1341413676522)
      (by decide) (by decide) h70 c71 (by decide)
  have h72 : state 30110134441897 31110 2343 175 251658240 = (-1352960291746 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 234881024) (a1 := 251658240) (v0 := -1341413676522) (dv := -11546615224) (v1 := -1352960291746)
      (by decide) (by decide) h71 c72 (by decide)
  have h73 : state 30110134441897 31110 2343 175 268435456 = (-1363017626304 : ℤ) :=
    step_chunk (W := 15) (n := 8) (a0 := 251658240) (a1 := 268435456) (v0 := -1352960291746) (dv := -10057334558) (v1 := -1363017626304)
      (by decide) (by decide) h72 c73 (by decide)
  have h74 : state 30110134441897 31110 2343 175 301989888 = (-1379486131261 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 268435456) (a1 := 301989888) (v0 := -1363017626304) (dv := -16468504957) (v1 := -1379486131261)
      (by decide) (by decide) h73 c74 (by decide)
  have h75 : state 30110134441897 31110 2343 175 335544320 = (-1391820254118 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 301989888) (a1 := 335544320) (v0 := -1379486131261) (dv := -12334122857) (v1 := -1391820254118)
      (by decide) (by decide) h74 c75 (by decide)
  have h76 : state 30110134441897 31110 2343 175 369098752 = (-1400655262339 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 335544320) (a1 := 369098752) (v0 := -1391820254118) (dv := -8835008221) (v1 := -1400655262339)
      (by decide) (by decide) h75 c76 (by decide)
  have h77 : state 30110134441897 31110 2343 175 402653184 = (-1406685747424 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 369098752) (a1 := 402653184) (v0 := -1400655262339) (dv := -6030485085) (v1 := -1406685747424)
      (by decide) (by decide) h76 c77 (by decide)
  have h78 : state 30110134441897 31110 2343 175 436207616 = (-1410310470230 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 402653184) (a1 := 436207616) (v0 := -1406685747424) (dv := -3624722806) (v1 := -1410310470230)
      (by decide) (by decide) h77 c78 (by decide)
  have h79 : state 30110134441897 31110 2343 175 469762048 = (-1411888688452 : ℤ) :=
    step_chunk (W := 15) (n := 16) (a0 := 436207616) (a1 := 469762048) (v0 := -1410310470230) (dv := -1578218222) (v1 := -1411888688452)
      (by decide) (by decide) h78 c79 (by decide)
  have h80 : state 30110134441897 31110 2343 175 484442112 = (-1412023782326 : ℤ) :=
    step_chunk (W := 15) (n := 7) (a0 := 469762048) (a1 := 484442112) (v0 := -1411888688452) (dv := -135093874) (v1 := -1412023782326)
      (by decide) (by decide) h79 c80 (by decide)
  exact h80

end Mid64
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  change (∑ r ∈ (Finset.Ico 17 2343).filter Nat.Prime,
      H2Lmo.Inner r (31110 + 1) 31110 30110134441897) % 70368744177663 = 68956720395337
  rw [Mid64.finish (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175) (A := 484442112)
    (by decide) (by decide) (by decide) (fun m hm => by nlinarith) (by decide), Mid64.state_end]
  decide

