import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2
import Mathlib
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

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
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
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
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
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
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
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
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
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
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
namespace H2Count
open H2Phi H2Seg H2Pop
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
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
open H2Phi H2Seg H2Pop H2Count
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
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
open Finset
namespace H2SegT
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
theorem Fc_seg_lo {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hkY : k ≤ Y) (hA : Y ≤ 2 * A + 1) (hend : 2 * (A + S) < k ^ 2)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    apply filter_congr
    intro i hi
    simp only [mem_Ico] at hi
    exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  rw [hsame] at hcs
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem Fc_seg_gen {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2))
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  rcases hcase with rfl | ⟨h1, h2, h3⟩
  · exact Fc_seg hPL hk ht hW hg hgM
  · exact Fc_seg_lo hPL hk h1 h2 h3 ht hW hg hgM
end H2SegT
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
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
set_option maxRecDepth 100000 in
def pos1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (posMask 22301 148 (primes 22301)) 0 []) = 39543967354768 := by decide +kernel
set_option maxRecDepth 100000 in
def neg1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (negMask 22301 148 (primes 22301)) 0 []) = 39550167198089 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord1 : H2Lmo.Ord (22301+1) 22301 11092009835083 = (-6199843321 : ℤ) := by
  rw [ord_eq (primes_ok (y := 22301) (by decide) (by decide)) (s := 148) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos1, neg1]
  decide
set_option maxRecDepth 100000 in
def pos2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (posMask 31110 175 (primes 31110)) 0 []) = 110425279507818 := by decide +kernel
set_option maxRecDepth 100000 in
def neg2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (negMask 31110 175 (primes 31110)) 0 []) = 110378178410488 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord2 : H2Lmo.Ord (31110+1) 31110 30110134441897 = (47101097330 : ℤ) := by
  rw [ord_eq (primes_ok (y := 31110) (by decide) (by decide)) (s := 175) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos2, neg2]
  decide
end H2TargetOrd
end

section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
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
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
def chunk (T g W u : ℕ) := classSum (Nat.mod T (Nat.pow 2 u)) g W g
theorem chunk_spec {T A S r g W M u : ℕ} (ht : Matches T A S r) (hu : u ≤ S)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    Fc r (A+u) ≡ Fc r A + chunk T g W u [MOD M] := by
  have h := classSum_count (s := T % 2^u) (W := W) hg hm
  have he : cntBits (T % 2^u) (g*2^W) =
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]
      simp [hj, show j < g*2^W by omega]
    · simp [hj]
  rw [he] at h
  have hc : Fc r (A+u) = Fc r A +
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  exact h.symm.add_left _
theorem chunk_clip {T A S r g W M : ℕ} (ht : Matches T A S r)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk T g W (clip A S t) [MOD M] := by
  by_cases h : t < A
  · have hz : chunk T g W 0 ≡ 0 [MOD M] := by
      have h0 := chunk_spec ht (Nat.zero_le S) hS hg hm
      simp only [Nat.add_zero] at h0
      exact Nat.ModEq.add_left_cancel' (Fc r A) (by simpa using h0.symm)
    rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simpa using hz.symm.add_left (Fc r t)
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk_spec ht (min_le_left ..) hS hg hm
end H2Middle
end

section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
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
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end

section
open Finset
namespace H2SegG
open H2Seg H2Pop H2Count
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
end H2SegG
end

section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
end

section
open Finset H2Lmo H2Phi ArithmeticFunction
namespace H2PrimeLevels
theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) :
    SFP (fun q => r < q ∧ q < y+1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hm := Nat.minFac_prime h1
    have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
    have hp : n.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self hn h
      nlinarith [Nat.mul_self_lt_mul_self hmin]
    exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega,hny⟩, hp.squarefree, ?_⟩
      intro q hq
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega
theorem inner_primes {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) (x : ℕ) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x/(p*r)) r : ℤ) := by
  classical
  unfold H2Lmo.Inner
  rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬r < 1 by omega])]
  simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, _⟩, hprime⟩ := hp
  rw [if_pos (by nlinarith), moebius_apply_prime hprime]
  ring
theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2)
    (hx : y^3 ≤ x) (hfour : x ≤ r^4) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x/(p*r)) : ℤ) - Nat.primeCounting (r-1)) := by
  rw [inner_primes hr hy hsmall]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p*r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x/(p*r) := (Nat.le_div_iff_mul_le hd).mpr (le_trans
    (show r*(p*r) ≤ y^3 by rw [show y^3 = y*(y*y) by ring]; gcongr) hx)
  have hhigh : x/(p*r) < r^2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r^4 < p*r*r^2 by
      rw [show r^4 = r*r*r^2 by ring]
      gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x/(p*r)+1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hi
  linarith
end H2PrimeLevels
end

section
open Finset
namespace H2Query
open H2Pop
theorem cnt_split {T o t C N1 N2 N3 : ℕ} (hot : o ≤ t) (htC : t ≤ o + C) (h1 : t ≤ N1) (h2 : o ≤ N2)
    (h3 : t - o ≤ N3) :
    cntBits (T % 2 ^ t) N1 = cntBits (T % 2 ^ o) N2 + cntBits ((T >>> o) % 2 ^ C % 2 ^ (t - o)) N3 := by
  unfold cntBits
  have e1 : ((range N1).filter (fun i => (T % 2 ^ t).testBit i)) =
      ((range N1).filter (fun i => i < o ∧ T.testBit i)) ∪
        ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    ext i; simp only [mem_filter, mem_union, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, hb⟩; by_cases hio : i < o
      · exact Or.inl ⟨hi, hio, hb⟩
      · exact Or.inr ⟨hi, by omega, h, hb⟩
    · rintro (⟨hi, hio, hb⟩ | ⟨hi, _, hit, hb⟩)
      · exact ⟨hi, by omega, hb⟩
      · exact ⟨hi, hit, hb⟩
  have hd : Disjoint ((range N1).filter (fun i => i < o ∧ T.testBit i))
      ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  rw [e1, card_union_of_disjoint hd]
  congr 1
  · congr 1; ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
  · apply card_bij (fun i _ => i - o)
    · intro i hi
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hi ⊢
      obtain ⟨_, hoi, hit, hb⟩ := hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show o + (i - o) = i by omega]; exact hb
    · intro a ha b hb h
      simp only [mem_filter] at ha hb; omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hj
      obtain ⟨_, hjt, hjC, hb⟩ := hj
      refine ⟨o + j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by omega, by omega, hb⟩
end H2Query
namespace H2Query
open H2Pop
def mkC (T g W w C o : ℕ) : ℕ × ℕ × ℕ :=
  (o, classSum (Nat.mod T (Nat.pow 2 o)) g W g, Nat.mod (Nat.shiftRight T o) (Nat.pow 2 C))
noncomputable def chunksD (T g W w C o0 : ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun k ih => mkC T g W w C (Nat.add o0 (Nat.mul k C)) :: ih) n
noncomputable def walkD (T g W w C : ℕ) (fuel : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ) → List ℕ → ℕ)
    (fun _ qs => List.rec (motive := fun _ => ℕ) 0
      (fun t _ ih => Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) ih) qs)
    (fun _ ih cs qs => List.rec (motive := fun _ => ℕ) 0
      (fun t qs' _ => List.rec (motive := fun _ => ℕ)
        (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
        (fun e cs' _ => Bool.rec (ih cs' qs)
          (Bool.rec (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
            (Nat.add (Nat.add e.2.1 (classSum (Nat.mod e.2.2 (Nat.pow 2 (Nat.sub t e.1))) g w g)) (ih cs qs'))
            (Nat.blt t (Nat.add e.1 C)))
          (Nat.ble e.1 t)) cs) qs) fuel
end H2Query
end

section
open Finset
namespace H2P2
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
noncomputable def primesSeg (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (segTab (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSeg_spec {S k a b d : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL)
    (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2) (hS : b / 2 - a / 2 ≤ S)
    (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesSeg S k a b d PL).Nodup ∧
      ∀ p, p ∈ primesSeg S k a b d PL ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := segTab lo S PL % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesSeg S k a b d PL = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesSeg; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), fun p => ?_⟩
  rw [List.mem_map]
  have hbit : ∀ j, j < len → (m.testBit j = true ↔ Surv k (2 * (lo + j) + 1)) := by
    intro j hj
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hj, true_and]
    unfold segTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg (by omega) _ _ primePats_valid, Nat.testBit_two_pow_sub_one]
    simp only [show j < S by omega, decide_true, true_and]
    exact surv_iff hk (by omega) (primePats_complete hPL hk)
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hjl : j < len := by
      by_contra hc
      rw [hm, Nat.testBit_mod_two_pow] at hj; simp at hj; omega
    have hs := (hbit j hjl).mp hj
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hs, by omega, by omega⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    rw [hbit _ (by omega), show 2 * (lo + (p / 2 - lo)) + 1 = p by omega]
    exact (surv_prime (by omega) (by omega) (by omega)).mpr hp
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
theorem p2_terms {x k A S W g M kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2))
    (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum ≡
      (lp.length : ℤ) * ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
        (lp.map (fun p => ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ))).sum
        [ZMOD M] := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_seg_gen (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) (W := W) (g := g)
      (M := M) hPL hkt hcase (by omega) hW hg hgM
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    have hterm : ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡
        ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
          ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ) [ZMOD M] := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at this hf' ⊢
      rw [← this]
      have := hf'.add_right ((Nat.primeCounting (k - 1) : ℤ))
      refine this.trans ?_
      unfold Int.ModEq; ring_nf
    refine (hterm.add iht).trans ?_
    unfold Int.ModEq; push_cast; ring_nf
def pLo (x Y S s : ℕ) : ℕ := max Y (x / (2 * ((s + 1) * S) - 1) + 1)
def pHi (x K S s : ℕ) : ℕ := if s = 0 then K else min K (x / (2 * (s * S) - 1) + 1)
theorem mem_seg_iff {x Y K S s p : ℕ} (hS : 1 ≤ S) (hp : 0 < p) :
    (Y ≤ p ∧ p < K ∧ ((x / p + 1) / 2) / S = s) ↔ (pLo x Y S s ≤ p ∧ p < pHi x K S s) := by
  have hdiv : ((x / p + 1) / 2) / S = s ↔ s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < (s + 1) * S := by
    constructor
    · intro h; subst h
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
        nlinarith⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv]
  have hc1 : 1 ≤ (s + 1) * S := by nlinarith
  rw [lt_seg (x := x) hp hc1]
  unfold pLo pHi
  by_cases hs : s = 0
  · subst hs; simp only [zero_mul, zero_le, true_and, if_true, ge_iff_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨max_le h1 (by omega), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨le_of_max_le_left h1, h2, by have := le_of_max_le_right h1; omega⟩
  · rw [if_neg hs, le_seg (x := x) hp (by nlinarith [Nat.pos_of_ne_zero hs])]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨max_le h1 (by omega), lt_min h2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_max_le_left h1, lt_of_lt_of_le h2 (min_le_left _ _),
        by have := le_of_max_le_right h1; omega,
        by have := lt_of_lt_of_le h2 (min_le_right _ _); omega⟩
noncomputable def p2list (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (Nat.log2 len) 1
  primesSeg (Nat.pow 2 dp) kp a b dp PLp
noncomputable def p2step (x Y K S W g M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (lsum (fun p => classSum (Nat.mod T (Nat.pow 2 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)))) g W g) ps)) M)
def P2set (Y K : ℕ) : Finset ℕ := (Ico Y K).filter Nat.Prime
def Q (x Y K S M : ℕ) (s : ℕ) (v : ℕ × ℕ) : Prop :=
  (Fc Y (s * S) : ℤ) ≡ v.1 [ZMOD M] ∧
  ∑ p ∈ (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s),
      ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M]
theorem Q_zero (x Y K S M : ℕ) : Q x Y K S M 0 (0, 0) := by
  constructor
  · simp [Fc]
  · simp
theorem sieveSeg_le (A S : ℕ) : ∀ (L : List (ℕ × ℕ)) (s : ℕ), sieveSeg A S L s ≤ s := by
  intro L; induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem segTab_lt (A S : ℕ) (PL : List ℕ) : segTab A S PL < 2 ^ S := by
  unfold segTab
  have := sieveSeg_le A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
  have h : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    show 2 ^ S - 1 < 2 ^ S
    have : 0 < 2 ^ S := by positivity
    omega
  omega
theorem lsum_cast' (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]; induction l with
  | nil => simp
  | cons a t ih => simp [ih]
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_step {x Y K S W g M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g)
    (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2step x Y K S W g M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hterms := p2_terms (x := x) (A := s * S) (S := S) (W := W) (g := g) (M := M) hPLt hY hkt hcase hW hg hgM ps
    (by
      intro p hp
      obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
      have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
      obtain ⟨hYp, hpK, hidx⟩ := hseg
      have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
      have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
      rw [hidx] at hd1 hd2
      have hpp : p * p ≤ x := by
        have : p ≤ K - 1 := by omega
        nlinarith [Nat.pow_le_pow_left this 2]
      have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
      refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
      have : x / p * p ≤ x := Nat.div_mul_le_self x p
      have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
      by_contra hc'; push Not at hc'
      nlinarith [Nat.mul_le_mul_right p hc'])
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  constructor
  · -- base
    have hf := Fc_seg_gen (A := s * S) (S := S) (t := S) (Y := Y) (W := W) (g := g) (M := M) hPLt hkt
      hcase le_rfl hW hg hgM
    rw [Nat.mod_eq_of_lt (segTab_lt _ _ _), show s * S + S = (s + 1) * S by ring] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) [ZMOD M]
    refine hf'.trans ?_
    have : ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) ≡ (v.1 : ℤ) + classSum T g W g
        [ZMOD M] := by
      show (((v.1 + classSum T g W g) % M : ℕ) : ℤ) ≡ _ [ZMOD M]
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    push_cast
    exact (hb.add_right _).trans this.symm
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    show _ ≡ (((v.2 + lsum (fun _ => 1) ps * (v.1 + c) +
      lsum (fun p => classSum (T % 2 ^ ((x / p + 1) / 2 - s * S)) g W g) ps) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    rw [lsum_one]
    push_cast
    rw [lsum_cast']
    refine (ha.add hterms).trans ?_
    have := ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have key := (this.add_right ((ps.map (fun p => ((classSum (segTab (s * S) S PLt %
      2 ^ ((x / p + 1) / 2 - s * S)) g W g : ℕ) : ℤ))).sum)).add_left (v.2 : ℤ)
    refine key.trans ?_
    rw [hT]
    unfold Int.ModEq; ring_nf
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
theorem lsum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    lsum f l ≡ lsum g l [MOD M] := by
  rw [lsum_eq, lsum_eq]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def p2stepW (x Y K S W g M kp c C nC w : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (H2Query.walkD T g W w C 1000000 (H2Query.chunksD T g W w C 0 nC)
        (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))) M)
end H2P2
end

section
open Finset
namespace H2EasyI
open H2Enum H2Glue H2P2 H2SegT H2PackedRank
theorem list_sum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    (l.map f).sum ≡ (l.map g).sum [MOD M] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def pbits (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (Nat.pow 2 p) ih) L
theorem testBit_pbits (L : List ℕ) (i : ℕ) : (pbits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pbits]
  | cons a t ih =>
    show (2 ^ a ||| pbits t).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
def tt (x r p : ℕ) : ℕ := (x / r / p + 1) / 2
theorem seg_iff {x r p D j : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (1 ≤ tt x r p ∧ (tt x r p - 1) / D = j) ↔
      (x / r / (2 * ((j + 1) * D) + 1) < p ∧ p ≤ x / r / (2 * (j * D) + 1)) := by
  unfold tt
  have e1 := lt_seg (x := x / r) (c := (j + 1) * D + 1) hp (by omega)
  have e2 := le_seg (x := x / r) (c := j * D + 1) hp (by omega)
  rw [show 2 * ((j + 1) * D + 1) - 1 = 2 * ((j + 1) * D) + 1 by ring_nf; omega] at e1
  rw [show 2 * (j * D + 1) - 1 = 2 * (j * D) + 1 by ring_nf; omega] at e2
  rw [← e1, ← e2]
  set t := (x / r / p + 1) / 2
  constructor
  · rintro ⟨h1, h2⟩
    have a := Nat.div_mul_le_self (t - 1) D
    have b := Nat.lt_mul_div_succ (t - 1) hD
    rw [h2] at a b
    have m1 : D * (j + 1) = j * D + D := by ring
    have m2 : (j + 1) * D = j * D + D := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have m2 : (j + 1) * D = j * D + D := by ring
    refine ⟨by omega, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega
def Sset (Re y : ℕ) : Finset ℕ := (Icc Re y).filter Nat.Prime
def Pset (r y : ℕ) : Finset ℕ := (Ioc r y).filter Nat.Prime
def segOf (D x r p : ℕ) : ℕ := (tt x r p - 1) / D
def QI (x y Re ke D M j : ℕ) (v : ℕ × ℕ) : Prop :=
  Fc ke (j * D) ≡ v.1 [MOD M] ∧
  ∑ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) ≡ v.2 [MOD M]
theorem QI_zero (x y Re ke D M : ℕ) : QI x y Re ke D M 0 (0, 0) := by
  constructor
  · simp [Fc]; rfl
  · simp; rfl
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
noncomputable def innerL (x y D dd PB j r : ℕ) : List ℕ :=
  ivalA PB (max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1)) (min (y + 1) (x / r / (2 * (j * D) + 1) + 1))
theorem innerL_spec {x y D dd PB j r : ℕ} (hdd : y + 1 ≤ 2 ^ dd) :
    (innerL x y D dd PB j r).Nodup ∧ ∀ p, p ∈ innerL x y D dd PB j r ↔
      max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1) ≤ p ∧
      p < min (y + 1) (x / r / (2 * (j * D) + 1) + 1) ∧ PB.testBit p = true := by
  unfold innerL
  exact ivalA_spec
noncomputable def stepI (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + atField T g (2 ^ d - 1)) % M,
   (v.2 + lsum (fun r => lsum (fun p => v.1 + atField T g (tt x r p - j * 2 ^ d - 1))
      (innerL x y (2 ^ d) dd PB j r)) (ival PB ra (rb + 1) dd)) % M)
theorem stepI_spec {x y Re ke d g M dd ra rb j : ℕ} {PLe PLy : List ℕ} {v v' : ℕ × ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hPLe : H2Masks.PrimeList (ke - 1) PLe) (hke : 3 ≤ ke)
    (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hRe : Re ≤ ra) (hrb : rb ≤ y) (hy2 : y * y ≤ x)
    (hlo : ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / (2 * ((j + 1) * 2 ^ d) + 1))
    (hhi : ∀ r ∈ Sset Re y, rb < r → x / r / (2 * (j * 2 ^ d) + 1) ≤ r)
    (hQ : QI x y Re ke (2 ^ d) M j v) (h : stepI x y d g M dd ra rb PLe PLy v j = v') :
    QI x y Re ke (2 ^ d) M (j + 1) v' := by
  subst h
  obtain ⟨hb, ha⟩ := hQ
  set D := 2 ^ d with hD
  have hD0 : 0 < D := by positivity
  set T := packed (j * D) d g PLe with hT
  set PB := pbits PLy with hPB
  have hPBb : ∀ i, PB.testBit i = true ↔ i.Prime ∧ i ≤ y := by
    intro i; rw [hPB, testBit_pbits, hPLy.mem]
  have hcp : ∀ r p, 0 < r → 0 < p → 1 ≤ tt x r p → (tt x r p - 1) / D = j →
      Fc ke (tt x r p) ≡ v.1 + atField T g (tt x r p - j * D - 1) [MOD M] := by
    intro r p _ _ h1 h2
    have a := Nat.div_mul_le_self (tt x r p - 1) D
    have b := Nat.lt_mul_div_succ (tt x r p - 1) hD0
    rw [h2] at a b
    have hm : D * (j + 1) = j * D + D := by ring
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe
      (j := tt x r p - j * D - 1) (by omega)
    rw [show j * D + (tt x r p - j * D - 1 + 1) = tt x r p by omega] at hc
    rw [hc]
    exact Nat.ModEq.add_right _ hb
  constructor
  · -- base
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe (j := D - 1) (by omega)
    rw [show j * D + (D - 1 + 1) = (j + 1) * D by rw [Nat.sub_add_cancel hD0]; ring] at hc
    show Fc ke ((j + 1) * D) ≡ (v.1 + atField T g (D - 1)) % M [MOD M]
    rw [hc]
    exact (Nat.ModEq.add_right _ hb).trans (Nat.mod_modEq _ _).symm
  · -- partial sums
    show _ ≡ (v.2 + _) % M [MOD M]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    have hsplit : ∀ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j + 1), Fc ke (tt x r p) =
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) +
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) := by
      intro r _
      rw [← sum_union]
      · congr 1; ext p; simp only [mem_filter, mem_union]
        by_cases hp : p ∈ Pset r y <;> simp [hp]; omega
      · rw [disjoint_filter]; intro p _ h1 h2; omega
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.ModEq.add ha ?_
    have hrs : (Sset Re y).filter (fun r => ra ≤ r ∧ r ≤ rb) = (ival PB ra (rb + 1) dd).toFinset := by
      ext r
      rw [mem_filter, List.mem_toFinset, (ival_spec (by omega)).2, hPBb]
      simp only [Sset, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3, h2⟩
      · rintro ⟨h4, h5, h3, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4, by omega⟩
    have hout : ∀ r ∈ Sset Re y, ¬ (ra ≤ r ∧ r ≤ rb) →
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) = 0 := by
      intro r hr hn
      apply sum_eq_zero
      intro p hp
      exfalso
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩ := hp
      have hr0 : 0 < r := by simp only [Sset, mem_filter] at hr; exact hr.2.pos
      have htt : 1 ≤ tt x r p := by
        unfold tt
        have : 1 ≤ x / r / p := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
        omega
      obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
      rcases not_and_or.mp hn with h | h
      · have := hlo r hr (by omega); omega
      · have := hhi r hr (by omega); omega
    rw [← sum_filter_add_sum_filter_not (Sset Re y) (fun r => ra ≤ r ∧ r ≤ rb)]
    rw [sum_eq_zero (fun r hr => hout r (mem_filter.mp hr).1 (mem_filter.mp hr).2), add_zero, hrs,
      List.sum_toFinset _ (ival_spec (by omega)).1, ← lsum_eq]
    rw [lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := ((ival_spec (by omega)).2 r).mp hr
    rw [hPBb] at hr3
    have hr0 : 0 < r := hr3.1.pos
    have hset : (Pset r y).filter (fun p => segOf D x r p = j) = (innerL x y D dd PB j r).toFinset := by
      ext p
      rw [mem_filter, List.mem_toFinset, (innerL_spec hdd).2, hPBb]
      simp only [Pset, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩
        have htt : 1 ≤ tt x r p := by
          unfold tt
          have : 1 ≤ x / r / p := by
            rw [Nat.div_div_eq_div_mul]
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
          omega
        obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
        exact ⟨max_le (by omega) (by omega), lt_min (by omega) (by omega), hpp, hpy⟩
      · rintro ⟨h1, h2, hpp, hpy⟩
        have a1 := le_of_max_le_left h1; have a2 := le_of_max_le_right h1
        have b1 := lt_of_lt_of_le h2 (min_le_left _ _); have b2 := lt_of_lt_of_le h2 (min_le_right _ _)
        have := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mpr ⟨by omega, by omega⟩
        exact ⟨⟨⟨by omega, hpy⟩, hpp⟩, this.2⟩
    rw [hset, List.sum_toFinset _ (innerL_spec hdd).1, ← lsum_eq, lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := ((innerL_spec hdd).2 p).mp hp
    rw [hPBb] at hp3
    have htt : 1 ≤ tt x r p := by
      unfold tt
      have : 1 ≤ x / r / p := by
        rw [Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hp3.1.pos)).mpr (by nlinarith [hr2, hp3.2])
      omega
    have hseg := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hp3.1.pos hD0).mpr
      ⟨by have := le_of_max_le_right hp1; omega, by have := lt_of_lt_of_le hp2 (min_le_right _ _); omega⟩
    exact hcp r p hr0 hp3.1.pos htt hseg.2
theorem hhi_of {x y Re rb c : ℕ} (h : x / (rb + 1) / c ≤ rb + 1) :
    ∀ r ∈ Sset Re y, rb < r → x / r / c ≤ r := by
  intro r _ hr
  have : x / r / c ≤ x / (rb + 1) / c := Nat.div_le_div_right (Nat.div_le_div_left (by omega) (by omega))
  omega
theorem hlo_of {x y Re ra c : ℕ} (h : ra ≤ Re ∨ (2 ≤ ra ∧ y ≤ x / (ra - 1) / c)) :
    ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / c := by
  intro r hr hra
  simp only [Sset, mem_filter, mem_Icc] at hr
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have : x / (ra - 1) / c ≤ x / r / c :=
      Nat.div_le_div_right (Nat.div_le_div_left (by omega) hr.2.pos)
    omega
theorem QI_final {x y Re ke D M NS : ℕ} {v : ℕ × ℕ} (hQ : QI x y Re ke D M NS v)
    (hall : ∀ r ∈ Sset Re y, ∀ p ∈ Pset r y, segOf D x r p < NS) :
    ∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, Fc ke (tt x r p) ≡ v.2 [MOD M] := by
  have := hQ.2
  rwa [sum_congr rfl (fun r hr => by rw [filter_true_of_mem (hall r hr)])] at this
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
def cutCount (B a b g W : ℕ) :=
  classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W g
theorem cutCount_ok {B a b g W M : ℕ} (hb : b-a ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) : cutCount B a b g W ≡ (bits B a b).card [MOD M] := by
  have hh := classSum_count (s := (B >>> a) % 2^(b-a)) (W := W) hg hm
  apply hh.trans
  apply congrArg (fun n => n % M)
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def piece (T B w a b A S g W V : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (chunk T g W S))
    (lsum (fun n => chunk T g W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece_ok {T B w a b A S g W V k M : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece T B w a b A S g W V [MOD M] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left .. 
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk T g W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD M] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk_clip ht hS hg hm _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk T g W S := by
    trans ∑ _n ∈ bits B a u, chunk T g W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk T g W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk T g W _ = _
    rw [hz]
    change classSum (T % 1) g W g = 0
    rw [Nat.mod_one]
    have hz0 (n : ℕ) : classSum 0 g W n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change classSum 0 g W n + ((0 &&& _) >>> n) = 0
        simp [ih]
    exact hz0 g
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk T g W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk T g W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk T g W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  exact (cutCount_ok (B := B) (a := a) (b := u) (by omega) hg hm).symm.mul_right _
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
noncomputable def increment (x y r A S g W V T P N R : ℕ) : ℤ :=
  (piece T (P &&& R) (x/r) (y/r+1) (y+1) A S g W V : ℤ) -
   piece T (N &&& R) (x/r) (y/r+1) (y+1) A S g W V
theorem level_step {x y r A S g W V T M P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    level x y r (A+S) P N R ≡ level x y r A P N R +
      increment x y r A S g W V T P N R [ZMOD M] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hg hm
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment, signTotal] <;> ring
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def sweep (x y A S g W V P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment x y p A S g W V T P N R' else 0
    val + sweep x y A S g W V P N ps (clr A T p (depthOf S p) S) R'
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
theorem sweep_step {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_step (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hg hm
    simp only [total, List.map_cons, List.sum_cons, sweep] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (M:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
end H2MiddleSweep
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
def sortedB22301 : incFrom (primes 22301) 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted22301 : (primes 22301).Pairwise (· < ·) := (incFrom_spec _ _ sortedB22301).2
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end

section
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
noncomputable def value (x y Re s A S g W V : ℕ) :=
  sweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem step {x y Re s A S g W V M : ℕ}
    (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    state x y Re s (A+S) ≡ state x y Re s A + value x y Re s A S g W V [ZMOD M] :=
  sweep_step (primes_ok hy0 hy1) hRe hy hS hg hm _ le_rfl
    (covers (primes_ok hy0 hy1) hsort hRe) (initial A S)
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
noncomputable def fastSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment x y p A S g W V t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep x y A S g W V P N ps T (prior y a PL) ≡
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_step (P := P) (N := N) (x := x) hPL hb hy hS hg hm (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
end H2MiddlePrune
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace H2MiddleRun
noncomputable def blockValue (x y Re s g V A S W : ℕ) : ℤ :=
  fastSweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run (x y Re s g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue x y Re s g V a S W) (ih (Nat.add a S))) n A
theorem chain {x y Re s g V S W M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run x y Re s g V S W n A [ZMOD M] := by
  induction n generalizing A with
  | zero => simp [run, Int.ModEq]
  | succ n ih =>
    have h := step (x := x) (A := A) (s := s) hy0 hy1 hsort hRe hy hS hg hm
    have hPL := primes_ok hy0 hy1
    have hf : blockValue x y Re s g V A S W ≡ value x y Re s A S g W V [ZMOD M] :=
      fast_ok hPL hRe hy hS hg hm _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' := h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue x y Re s g V A S W + run x y Re s g V S W n (A+S)) [ZMOD M]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H2MiddleRun
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun
namespace H2MidLit1
def PL : ℕ := 267784510865627559837990493698699850393522838910026253678093624166408339300089633111480912963758292472206001773785252811251083430147401880279894716919047493484162824325140595977062379726626383279298738076297566980062219723156019246878353519008954514438041784103323431158982629586022879795969476056615955895782067439635223721344748547667801277694876315983853138586862324375763501345587590281284076830654366942119962322317644106566032367619272758784177095733700381940336615913836967937581311202054861001005544799284338840064001722620446986797190978827354337984100994220594736559786445584205043633031741524863011726166114799307129361864630835040928064062768850759937208224254907508673549426921894319469342523851206920620840915338924170060859118372903224330513623081559691050083167190953163815903051102476524985694736351724892341288578107254540469820285096083350752316384353304301136108698581833045128425593480478728156886949013769589944213668518986163559679106897935911917813556425644102765923805258658281625765813798701932663764763506552246579280263151488870101508646490973515151026351421929375544637141994939018144632827276112215698694460224044451815989865180819498269772387841768403155349968545142787299689894839196905662103256368118392578134008441167571100726799298999370449913134138473610731644182404224968418304101358947611924011551012297663508879940586147873392484713498594939732614886288622144152724395118605271033701667598966255807366830220728355495979720386438024849501633342431799680653896343661711314893070029684330598175366102412892884260409241228230809469192475771979458995735691311595751805796355859994859040798048844371475038565915878226163522791349234372739215740991716044078760463614128161406569013126011199012338319907752550437097353114279033013410454188652318184703858694092880534081953074626686220025583424910088046606104275031578958961746691734935567129507747618710368526385322920125628359080594516923470130553896627568364567260545155299331018843478251177850345926135013961137539730517940022556862365263707077705771841405783113343773712361494023598651335678256396831206122207182647565586770907688986643228909924861825638566564411185216887451451553570599728276479989852339610618579246350146402779194902133415659451598066537467217813379316028535968830372244351478058322438920844962688689102166615741110995025690338119047270641807630816670659223684201330386217634891722712866472478097148095529163745660038027357276069691333739099613020392031829264929718177525538392996352513867224610850666607405551519058376983876381537370683469825385912286257621544641942027780487689580267799364554764595042961670147844914751077823945904005632734982946958483358781871793790036657014606254809387777903763331381337534252568793309211851303504310471578176737938130205572896484129016798767966356968894604695549861847860126926647869829197512309782048507040075181491390295683846292227276412550477790041249787284238645763799610418585674185577392339524024014781752574377796430407063297311713285173509801424205255201023987268168611049738109780215015852538687009334185558849665613720919686694143635789770353246982318572533564666490720257571822630569426701924165431490187157297231644938981424255560832841103070371289682222578380899128117857639224409233775095149480040989691776195199063266317529531117620517059975152044002128733985306197706362797387646292148885364188436368921874889301110036947752331905993610791780319268936287698582915953436555506813777188422034992389164508627914969619685753900247901722145870749515255119659545575418787679001052172641545177265482755344895064623535571182496591548477238466177797340363161512299874353459682307198990537793120228331410093209932213342812586200642551043714148067909843711270400574511950916065042881957601020377006030185523887033412886148247310016524343276825420840542360101725596283856676744566423767911244595318927662569763539306432734055779413565277997256221426522183555557391159625077268308069917482920308879488852701905284000022550266041486402612626444800262287769412258675334001115426775594784817099937638039894298048057384988301604193929388495816037899345933476165340554608656971838379326258729169637452170502526504504334438672174681636901568133346607882304021096896178083018195552732825657251351580412550386289494450604841262199001913440265097929621507441860533975790963605317541705754863280525694307699878184158035524125615126921446999553915939797964673365577949937577430657075756186880861990666330655604766479511506859448528658507259218859521039425365246708605147410513690201196983064667554177103297318029456145431061743956013356374056007053095212211625632983652981464649710136002254321234135038513806976321532981517370929292547819472320676248391849557578698401006402428115599179243501459752446398182268941236522497739460656663190575580678807707392824545280946328555403490931014958878099715094103197077351667927658076346236098051043739383504812384684163943390492051380430586109580685968758746120628500919613139429706929040604561123877770260883861997404588063782278690655475174800442641895200942220454030617850455491490778073279865879243793743748437761886221673808626545400693040109345760435280003678463943116721878433086528993804997273174282743754305943896524417396752923344092882953230290011086625837486459358000632728565909128630168427709075914418117505086283362312483284185426952773135094073651865565213329673299620521997105275853979597226911781321541741776124805980488708171448657045258269335266647065617018647603710764499426696000779929201414235676537071791932380076557974579851103630186830840791756060634572410267511940350720369841359104738976365443741500863060907563966355382557730247981332797282852742331464042145422836958804832732978987001805292593084214909435891371303183164854432528506154047663697056747217436015906700718278507862235929942263085133770485439938406244865181950090647458964581275410236085820689923671601357289419882114445789698088964519840711389378892226407964332688428136598294929136921605740851567957631256628713248192428492992796086156380054538961326541676607318143535780965065100078898126756855356868500722958307424220082927239567488138054992794858988321676824304783392861459144984992135067559791375005345393018999291523373562526934303273935230897638147400015342833507346814202689714269246968099459114870032245049186013112436956215806048704964630135141642520305230129318280088980207404489291994843591959044302991309875993972959493303940482573742539138478246157154640845496522688064310133933793657622313232172408746866529746880112857916054015620271585831451483933800750516903183875379306914879464996075354103435454308288406272967071558497220480121138931321437346029220963685651908904990240763078210165536885236225016257987269249759969353450562
def NL : ℕ := 1643329750428903471545085387935687612814142306931033322823490959845005500486118620633443595405654307332311072558993558465820478961064791662883247152138491840271315468164841542010005849888191517989511294178597575071676464718845389994843763815052716900330957561525135859001504126371535423468225019564792897974723044759701324072370683586567287011992723823093143975624974913542660079345845039313190707504871898222575631730420396260469595174584303524373817157915161058842187703109455676589722887678859047186133243924232653633768452935149461721625474937508631715676615227929905983480496181258396824830425778011516675536194036294352727188674728648762768640358243589107818230656797202176579910841240409990539883339149887207419733459700683065143332494017919281825792671616159010692963655396938281892221462733637364883076015766121685695109468784239584866784516110023081549641271992598518796905412733290186721547098130336110382964843485994317175642317669311742284689895081149000733220759612664802598550432637283020386462561730054324241981935886534318758171040549387179504273759459621503586033518962463535752279968980082052337080794945859216472015926442924861768611862201551659684717462174686860659724217928661858846508902298364952968905764840846769536415545938613548618020139350420227491994848647091880053018112053226440109186020400162660230779601432825437964670082477006141261019197660880506080009380694756567653967912191117248704721191882833193346604277200448640866086648791727546158061463036623607610312769190534918719332228276709697759139142229221842054356365170944173642382244215274492722027847617077168560547788711620394543805038687407731823985936653040047001739526636683134408744481322826204285608111612073378017576875424198671150962544604355048098649124651676317964205903190337798836854589743237394332848635832213718784197398454771098056943889714570960054179367855868319595479501985900793735878863796753394887404893112465297698780688834342972519707021548633751074105927502299030823089682092936868144536955862860249124581841481840594082469194466690905038021131010112945520936519038398048564300830826781373519399459110567591049013961755103857685815092623562200141226506270036245495869011744157268936230137365723788811975101107694495815259954612118120789719174701398759245349211068879117996237879894220579134346706791106133918882442401627384398944924663233692753118332368071858296394136785242094408490702884957534149269213931280977702523866619564245908899091312909416074147435890107287831097693167595533102980287600353426643312393323027227690818693527833194932129717235630016159664956752515095898910442779987677462342321982315908961681432759120574336736330097215476778994133690330272341404884459426319219567797594736715443003042602815050567479824982382222427162113604391173306088470556755452729730911767733551725932302251399551231695605012911888796934922504632981144907708061151019984293024929306875800455135280943596499607683679358371373504291068596750527714684484023594704072308135269464307262712088755877047318603640533838482469057450858495894172338021866655008588011955040978671129783830742191392180244460217562484673583984764275301421371627384167123946209353162661090724646122810182221012678274459296041191561601244578854017099036425863133959893967146423377563957876337136868843215540258220215630059726856842914324656559045180672789118170494479574191144416071747210033827874901533063578130662681514229827394882822416522998652255585035668504949406991742216545796859739370766398444398620252737247459549493034550067411106742665299939819912065410129778910482053300681810904017382921386548089197334575742417346378823837698654977073689927104525024677639625756724160856536871838723499190560245200827882935113509804174436676066127410640838419308610207126821258691559585246709815193700404417977891886922480555458629100337992483231065046084666383186956689372524689775646947881276617606290282014135043146883969603612961513414894876571033742462690092111936077166535416021662927979218778148561561246944348156405465051112470842523873425571825157625968480383857829558748946787018349164922422810400919411479459143123370106441727873503851057326846617882248969205742817092057554707219580874399600029163199169525036814802981442667297956696226893469648817118100562900989594633087967476262887939356403541612856948529870658073995481796069530217341256148326034286358318249163685681872200996334897456279499563108641382693316958643861957612073774878195617976691336828716301307383315254368529274734023650343226102413303265672333302131644121601660056868607701958961541521780238405475698233291086830578656554243645426500504802780746744390634653887549059719527138124916617888614676526624986583644104758509925214393310938972978069105348095103544366272781472468587352747235191424361533142457024458463528140013317620908669346843279091032111751816669447552054960461319298395186921399213743630245642803056946356428464273787573895419123564106885781441329113193662961816192089520700736430108295378534911759519807872167519786357067295107585811256435975448530695451566580527104807297621844908019795596408334715648072909660408042527935111254624810295653217040210139251853727779637490510615876754215144123492919369697902750840221999015175765945480188177041868699910560887242047193352908182470126303912615854324833256272493589055938851748776416883024071579193933658837730034619476359786086868789203075699840176956078850618288226751797263871818317995287452084197741486779370779021916935020178386195285278302412580069817904478112444478866647590783339215904432424900216374604832034663685624359166877997976257024667469418799803267513092953534287985577493962298084741317034596881416681256987314678506132711778541546950856674789687774951275308257319119503611346130995200997124624259826434066853918584544280934538885438625224808428831177526502483548337026502517820239266509610256594093079725843541135850557599553451531369121937933301882523434180413444311732152945200109349016775857197680321793477463425242167012680328824996943018701342149501050394835728411676493701670153191672054913436188106047375202400616739577626666562011194448363808679250624335846861681487004363138488749182487605299937824020011818646647757503607739696172062349494322022378464515853969184695452787823325428867111763320013771867324638442527703584066273460881339520042149622896657959267534296106928168700871023890415361508613783961467520855373637718530305912806211757078992378411468838905763546568954337455859745763791465343224132738904877800451129712456245529921784819657118937107975609968692153849926767718397293269932388232346597229296383973409938138126693321351745551792141369186831646132911511637362310323819942942854192981851304298619467204016722316572375391978829004382875775182448812
def RL : ℕ := 248240158032468219330717742099194769232921708620850883625080076274583333460594675156703969909186141647541168120298966051516692791106659712103991096938448681275428058195674696137116109496898762089157171085785643625651783976712421679215477730058922221826831117609548360067838244794148228503667776782282327953046278125110535698754881835851059184435450153491964778780925734507206382684428574580400440360626299661525319094514272272317313570998192517254443896988949934905945350496493189225332205521316053946153270156472023429826314664326195213508140764656735630214520860708456478135083392158916539455523921941249578319419282205608962684273053067870886747062559057310079380403524269853586732549975624213439823087665386025694608415796056213620399681269687202718461550956852048980699652286566307863762557872079161081933626497989304304296466079146872126173496353773457558911048603539043744041203532553798808057101346930614182952909874922879028636865617992273068660266257573436476821453164652000436344978491983142816278057610218025994782595660928287668173332762725544377168896739803733445836932304464394572166602539947380856670482047727794824509691845172246626218275422754343476918815482345288270088697114813636549688221816918729783366909296658124472123916979305982383064909363923729855548505084520212906253664381767047288266787883540724118357125682893807694322520566619216911917161004011371771955324064504845054861484932512122894986976848927777511996798045108075029521067583226703403368743537357782300914759372744558333128642083739527518231798679518659452716777999450337048499316396377629120263085008630011692658619975402213048128678370371707569821946387762415709881358258067694707916978303379399641902755147416597200699686111772341537180454083487643847303915774078908841066779558382165223078631075972414420422695669902746620696878475611803687285875848620507657260699305398058755943206670899401448587864903965735924932603605763848919105684060386567866791788914135021840646711889372164667013505896822034348854669945159650207377015880583733944234600953658478548249700482318865677555608416814415578622127001057090232523335546477642021456903657327410399059939006155235005963624861737809374611974347274560800997403381183118302407115686467399515078985101415269664928766450461251937060661645508104675998644729342546677603398480447737505458021075753505527053431048556629818798327190622721143840957316679719729902868026926735509335500413641655744717690448023682105448472971448166604641157112441629841368222382028020582885643469587386691546709174699515500706097435062491594041110322961839840430995480651698630383505790954383148333488776811588185176255793333580593437847917638275601726297611864937107968553938842149978594975072056461199599101565815825556898965140557689152987118672688297575064704717989463558758979297225860646088947172148891887396329458081657829206936041690144319515944768245051255472798744261577731242333912887210670463426583443797219247448018973821344342528050236428971158010943429900803671461865255521277067088257181244406229904692536051771997119057125167198207167555211138653942421581934022631932720913706914601980437878817164239871504873164747359534721043751148999047991146896181397101279833558018024403098772360129031670386929200862222631462207290779056242320019916260289602792192021288792679435069449026566236895058987504236313357534704083014984037133443248356485972154836398848459913655505616468515589990869623003700713788247367703308370565542529077613178308603815862741559286908461643151527444737469817510938190470047620240237165071774479386872704935975036118354975512124089229454318772700093511504488210449956245060136627353472633084768033777699742188371540560197494507773870019134694310102849910697205482187482688169654629338014356082216657625551045524417535932047645122976299210960770956216553104656238066532990340176689651070158876994345074077187599752932217970109191207040374437171678438984671010807287604662493357337550754556268076669966295364693985079423231932416913852398308993383618501518778842668576974431672993035796919540847702125299768795451774998700412321229985512943728971450171320937288653225154285561020048612198178392760243037840945240892079418942964912588709405516464243497530752676250481142497978495064163041484127660978562521168564125838572776534903374698512627329644974350499737489039949134687489996970549324866209201782658498340446716462820591044471760357618721508494531057483442470914409716461627692072248652311029236568157057550949256012174805081137002861397757257690838589948449172312311507289263234147249820207974026345042986931741163039827738425553664051390888008563543361138606370007702972280775163425951633575716886398746212089749748439811368418697011591071458118422788753203680633197890179490199791819104583499360685613831799220188650759078436321858030807955042729389929274486164377552975815166036388906229103860891575567333178410595016503948088535235298551668871827953691236895437950582286256619157208229311647143095052034996732661590940312979293099265808589148891348039313818568785169703438080017717967959406941803235175151009565762384842885644719694482046928849526327361826283035586139720545799953032895124406664000876192800414277058992617977243943596092631555912698420558348536942181171757093317925191471404256985068314511119585513878634605796657221553570075858645885158017619479578045428465256971648996893853687194754829560427216441972679429953297284538412437838397707354291308704452955059796856255034570973112945372070737048606667024025560317417868356883878437981742551284779683586611015632347535918050707390233280504448067658868102697109479721935755488676792075780085560120767841985206639848712646782785494105345936170626077862763925452349972379063783079254508340363823364551653717620462978008868975487006944447688668966287382704686343636727050489976414078797212314523777001293547686842964588442106239531024696153875983952239492972107738564138811702994519071507737173130590753346241808303141151463612137171441886864705768727423560321585468382224102523173526802905395418659964062915608029477359135694682163536369524031991502001079947719669775574796403044125784379215974423271616893324502128995628369228544056762538318617747013211437728172082760854226073976995434709133223602813691584160111264785786155082780379487834220997966550331098445063783034213739905466581342670918298977806490187289160096028552955908923991016389975293907243393709813905826390628754384922596009981757096202721607599574956156296027134231463127611744208479787850902690447355719934265971297194131057247233800187499047347301289449806389746312356814893889285905291008772020354367741856559095311502277867496649960597799221022968606352133336079919211941966253824062440003101811415848248262890938676598713002
def ML : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823]
set_option maxRecDepth 200000 in
theorem PL_eq : PL = posMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NL_eq : NL = negMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RL_eq : RL = prior 22301 3 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem ML_eq : ML = primesIn (primes 22301) 1825 := by decide +kernel
noncomputable def blockValueL (g V A S W : ℕ) : ℤ :=
  fastSweep 11092009835083 22301 A S g W V PL NL ML (Nat.sub (Nat.pow 2 S) 1) RL
noncomputable def runL (g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL g V a S W) (ih (Nat.add a S))) n A
theorem runL_eq (g V S W n A : ℕ) : runL g V S W n A = run 11092009835083 22301 1825 148 g V S W n A := by
  have hb : ∀ a, blockValueL g V a S W = blockValue 11092009835083 22301 1825 148 g V a S W := by
    intro a; unfold blockValueL blockValue; rw [PL_eq, NL_eq, ML_eq, RL_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL g V A S W) (runL g V S W n (Nat.add A S)) =
      Int.add (blockValue 11092009835083 22301 1825 148 g V A S W) (run 11092009835083 22301 1825 148 g V S W n (Nat.add A S))
    rw [hb, ih]
end H2MidLit1
end

section
namespace H2Mid1
open H2MiddleRun H2MiddleChain H2TargetOrd
abbrev Q (a : ℕ) (v : ℤ) := state 11092009835083 22301 1825 148 a ≡ v [ZMOD 9]
abbrev E (S W n a : ℕ) (v : ℤ) : Prop :=
  H2MidLit1.runL 6 13 S W n a % 9 = v
theorem q0 : Q 0 0 := by rw [Q, start]
theorem next {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 6*2^W) (he : E S W n a c)
    (hq : Q a b) (hd : (b+c)%9 = d) : Q (a+n*S) d := by
  have h := chain (x := 11092009835083) (Re := 1825) (s := 148) (V := 13)
    (by decide) (by decide) sorted22301 (by decide) (by decide) hc
    (by decide) (by decide : 2^6 ≡ 1 [MOD 9]) n a
  have hh : run 11092009835083 22301 1825 148 6 13 S W n a ≡ c [ZMOD 9] :=
    (Int.mod_modEq _ _).symm.trans (show run 11092009835083 22301 1825 148 6 13 S W n a % 9 ≡ c [ZMOD 9] from (H2MidLit1.runL_eq 6 13 S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
end H2Mid1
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
open Finset H2PrefixProduct H2Pop
namespace H2Grouped
def digit (T g W r j : ℕ) : ℕ :=
  if j < 2^W ∧ T.testBit (g*j+r) then 1 else 0
theorem partField {T g W r j : ℕ} (hg : 0 < g) :
    classPart T g W r / (2^g)^j % 2^g = digit T g W r j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,testBit_classPart hg]
  by_cases hb : b < g
  · simp only [hb,decide_true,Bool.true_and]
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero,Nat.mul_mod_right, and_true,
        Nat.mul_lt_mul_left hg]
      unfold digit
      split <;> simp_all <;> grind
    · have hmod : (g*j+b)%g = b := by simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
      have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) h0)
      simp only [hmod,h0,and_false,decide_false,Bool.and_false]
      unfold digit
      split <;> simp [hone]
  · have hn : b ≠ 0 := by omega
    have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hn)
    simp only [hb,decide_false,Bool.false_and]
    unfold digit
    split <;> simp [hone]
def counts (T g W : ℕ) (n j : ℕ) := ∑ r ∈ range n, digit T g W r j
theorem counts_le (T g W n j : ℕ) : counts T g W n j ≤ n := by
  calc
    _ ≤ ∑ _r ∈ range n, 1 := sum_le_sum (fun r _ => by unfold digit; split <;> decide)
    _ = _ := by simp
theorem groups_mod {T g W : ℕ} (hg : 0 < g) (N n : ℕ) :
    classSum T g W n ≡ pack (2^g) (counts T g W n) N [MOD (2^g)^N] := by
  induction n with
  | zero => simp [classSum, pack, counts, Nat.ModEq]
  | succ n ih =>
    have hp : classPart T g W n ≡ pack (2^g) (digit T g W n) N [MOD (2^g)^N] := by
      have h := pack_digits (2^g) (classPart T g W n) N
      simp_rw [partField hg] at h
      exact h ▸ (Nat.mod_modEq _ _).symm
    refine (ih.add hp).trans ?_
    unfold pack counts
    simp only [sum_range_succ, add_mul, sum_add_distrib]
    rfl
theorem pack_lt {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (h : ∀ j, f j < B) (n : ℕ) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,pow_succ]
    have h1 := Nat.mul_le_mul_right (B^n) (show f n + 1 ≤ B from h n)
    nlinarith
theorem aligned {T g W : ℕ} (hg : 0 < g) (k : ℕ) :
    classSum T g W g % 2^(g*k) = classSum (T % 2^(g*k)) g W g := by
  have hval (v : ℕ) (j : ℕ) : counts v g W g j < 2^g :=
    (counts_le ..).trans_lt (Nat.lt_two_pow_self)
  have h := groups_mod (T := T) (W := W) hg k g
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval T) _), ← pow_mul] at h
  rw [h]
  set U := T % 2^(g*k) with hU
  have hz {r j : ℕ} (hj : k ≤ j) : digit U g W r j = 0 := by
    have hle := Nat.mul_le_mul_left g hj
    simp [digit,hU,Nat.testBit_mod_two_pow,show ¬g*j+r < g*k by omega]
  have same {r j : ℕ} (hr : r < g) (hj : j < k) : digit U g W r j = digit T g W r j := by
    have hle := Nat.mul_le_mul_left g (show j+1 ≤ k from hj)
    rw [Nat.mul_succ] at hle
    simp [digit,hU,Nat.testBit_mod_two_pow,show g*j+r < g*k by omega]
  have hp : pack (2^g) (counts T g W g) k = pack (2^g) (counts U g W g) k := by
    apply sum_congr rfl
    intro j hj
    congr 1
    apply sum_congr rfl
    intro r hr
    exact (same (mem_range.mp hr) (mem_range.mp hj)).symm
  rw [hp]
  set L := max k (classSum U g W g+1) with hL
  have hh := groups_mod (T := U) (W := W) hg L g
  have hb : classSum U g W g < (2^g)^L := by
    have h2 : 2 ≤ 2^g := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0)
    exact (show classSum U g W g < L by omega).trans
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left h2 L))
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval U) _)] at hh
  rw [hh,show L = k+(L-k) by omega]
  unfold pack
  rw [sum_range_add]
  simp [counts,hz]
def tiny (z : ℕ) := Nat.mod (Nat.shiftRight 5266721624626081916652898579601397356032429460333936579656 (Nat.mul 3 z)) 8
theorem tiny_ok : ∀ z < 64, tiny z = cntBits z 6 := by decide +kernel
def grouped (D T t g : ℕ) :=
  let o := Nat.mul g (Nat.div t g)
  Nat.add (Nat.mod D (Nat.pow 2 o))
    (tiny (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.mod t g))))
theorem grouped_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (ht : t ≤ g*2^W) :
    grouped (classSum T g W g) T t g ≡ classSum (T % 2^t) g W g [MOD M] := by
  let o := g*(t/g)
  let r := t%g
  have he : o+r=t := Nat.div_add_mod t g
  have hr : r < g := Nat.mod_lt t hg
  have hol : o ≤ t := by omega
  have hh := H2Query.cnt_split (T := T) (C := r) (N1 := g*2^W) (N2 := g*2^W)
    (N3 := 6) hol (by omega) ht (by omega) (by omega)
  rw [show t-o=r by omega,Nat.mod_mod] at hh
  have hsmall : (T >>> o)%2^r < 64 := (Nat.mod_lt _ (by positivity)).trans_le
    (show 2^r ≤ 2^6 from Nat.pow_le_pow_right (by decide) (by omega))
  change (classSum T g W g % 2^(g*(t/g)) + tiny ((T >>> o)%2^r)) ≡ _ [MOD M]
  rw [aligned hg, tiny_ok _ hsmall]
  have h := classSum_count (s := T%2^t) (W := W) hg hm
  rw [hh] at h
  exact ((classSum_count (s := T%2^o) (W := W) hg hm).add_right _).trans h.symm
end H2Grouped
end

section
open Finset H2Glue H2EasyI
namespace H2SparseSum
noncomputable def sumTop (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (Nat.log2 m))) (ih (Nat.mod m (Nat.pow 2 (Nat.log2 m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTop_spec (f : ℕ → ℕ) (a n m : ℕ) (hm : m < 2^n) :
    sumTop f a n m = ∑ j ∈ (range n).filter (m.testBit ·), f (a+j) := by
  induction n generalizing m with
  | zero => simp [sumTop]
  | succ n ih =>
    by_cases h0 : m=0
    · simp [h0,sumTop]
    · let h := Nat.log2 m
      have h1 : 2^h ≤ m := Nat.log2_self_le h0
      have h2 : m < 2^(h+1) := Nat.lt_log2_self
      have h3 : h ≤ n := by
        by_contra! hn
        exact hm.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans h1)
      have hh : m.testBit h = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
      let v := m % 2^h
      have hv : v < 2^h := Nat.mod_lt _ (by positivity)
      have he : (range (n+1)).filter (m.testBit ·) = insert h ((range n).filter (v.testBit ·)) := by
        ext j
        simp only [mem_filter,mem_insert,mem_range,v,Nat.testBit_mod_two_pow,
          Bool.and_eq_true,decide_eq_true_eq]
        by_cases hj : j = h
        · simp [hj, hh, Nat.lt_succ_of_le h3]
        · by_cases hlt : j < h
          · simp [hj,hlt,show j<n by omega,show j<n+1 by omega]
          · have z : m.testBit j = false := Nat.testBit_lt_two_pow
                (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hj,hlt,z]
      rw [he,sum_insert (by simp [v,Nat.testBit_mod_two_pow])]
      change Bool.rec (motive := fun _ => ℕ) _ _ (Nat.beq m 0) = _
      have hne : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
      rw [hne]
      exact congrArg (fun c => f (a+h)+c) (ih v (hv.trans_le (Nat.pow_le_pow_right (by decide) h3)))
noncomputable def interval (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTop f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem interval_ok (B a b : ℕ) (f : ℕ → ℕ) :
    interval B a b f = lsum f (ivalA B a b) := by
  change sumTop f a (b-a) ((B >>> a) % 2^(b-a)) = _
  rw [sumTop_spec _ _ _ _ (Nat.mod_lt _ (by positivity))]
  have he := sum_ival (B := B) (a := a) (b := b) (le_of_lt Nat.lt_log2_self)
    (s := H2MiddleRange.bits B a b) (fun n => by simp [H2MiddleRange.bits,and_assoc]) f
  change _ = lsum f (ival B a b ((b-a).log2+1))
  rw [← he]
  apply sum_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hj.2.2⟩
  · intro i hi j hj h; omega
  · intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
    refine ⟨n-a,?_,by omega⟩
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight,Nat.add_sub_of_le hna]
    exact ⟨by omega,by omega,hbit⟩
  · intro _ _; rfl
end H2SparseSum
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI H2MiddleSweep
namespace H2GroupedMiddle
def sumClasses (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) g
theorem sumClasses_eq (T g W : ℕ) : sumClasses T g W = classSum T g W g := by
  have h (n : ℕ) : Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) n = classSum T g W n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun a => Nat.add a (classPart T g W n)) ih
  exact h g
noncomputable def evalPiece (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (grouped D T S g))
    (H2SparseSum.interval B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPiece_ok {T B w a b A S g W V M : ℕ}
    (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ha : 0 < a) :
    evalPiece T (sumClasses T g W) B w a b A S g V ≡ piece T B w a b A S g W V [MOD M] := by
  unfold evalPiece piece
  simp only [sumClasses_eq, H2SparseSum.interval_ok]
  apply Nat.ModEq.add
  · exact (grouped_ok hg h6 hm hS).mul_left _
  · apply H2P2.lsum_modEq
    intro n hn
    obtain ⟨hlo,hhi,_⟩ := ivalA_spec.2 n |>.mp hn
    have hnb : n < b := by
      unfold cut at hlo hhi
      omega
    have han : a ≤ n := (le_max_left ..).trans hlo
    have he := (before (w := w) (t := A+S) han hnb (by omega)).not.mp (not_lt.mpr hlo)
    exact grouped_ok hg h6 hm (by omega : target w n - A ≤ g*2^W)
noncomputable def evalSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextR mask y p
        let ds := sumClasses t g W
        let get := fun sg => evalPiece t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clr A t p (depthOf S p) S) mask')) ps T R
theorem evalSweep_ok {x y A S g W V P N M : ℕ} (hg : 0 < g) (h6 : g ≤ 6)
    (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ps : List ℕ) (T R : ℕ) :
    evalSweep x y A S g W V P N ps T R ≡ fastSweep x y A S g W V P N ps T R [ZMOD M] := by
  induction ps generalizing T R with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalSweep,fastSweep]
    split
    · rfl
    · apply Int.ModEq.add
      · split
        · apply Int.ModEq.sub <;> exact Int.natCast_modEq_iff.mpr (evalPiece_ok hg h6 hm hS (Nat.zero_lt_succ _))
        · rfl
      · exact ih _ _
noncomputable def runG (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweep x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
end H2GroupedMiddle
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI
open H2MiddleSweep H2Masks H2GroupedMiddle H2FastLog
namespace H2FastMid
def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d
theorem periodicF_fun : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show periodicF step (d+1) = Nat.lor (periodicF step d)
      (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) from rfl, ih, periodic]
def cpatF (p depth len : ℕ) : ℕ := Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem cpatF_fun : cpatF = cpat := by
  funext p depth len; simp only [cpatF, periodicF_fun]; rfl
def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1
theorem depthF_fun : depthF = depthOf := by
  funext S p; simp only [depthF, flog_fun]; rfl
def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1
theorem depthCF_fun : depthCF = depthC := by
  funext N m; simp only [depthCF, flog_fun]; rfl
def clrF (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpatF p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem clrF_fun : clrF = clr := by
  funext A s p depth S; simp only [clrF, cpatF_fun]; rfl
def nextRF (R y p : ℕ) := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
theorem nextRF_fun : nextRF = nextR := by
  funext R y p; simp only [nextRF, cpatF_fun, depthCF_fun]; rfl
def classPartF (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (periodicF g W) r)) r
theorem classPartF_fun : classPartF = classPart := by
  funext s g W r; simp only [classPartF, periodicF_fun]; rfl
def sumClassesF (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPartF T g W r)) g
theorem sumClassesF_fun : sumClassesF = sumClasses := by
  funext T g W; simp only [sumClassesF, classPartF_fun]; rfl
def cutCountF (B a b g W : ℕ) :=
  sumClassesF (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W
theorem cutCountF_fun : cutCountF = cutCount := by
  funext B a b g W; simp only [cutCountF, sumClassesF_fun, cutCount]; exact sumClasses_eq ..
noncomputable def sumTopF (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (flog m))) (ih (Nat.mod m (Nat.pow 2 (flog m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTopF_fun : sumTopF = H2SparseSum.sumTop := by
  funext f a fuel; simp only [sumTopF, flog_fun]; rfl
noncomputable def intervalF (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTopF f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem intervalF_fun : intervalF = H2SparseSum.interval := by
  funext B a b f; simp only [intervalF, sumTopF_fun]; rfl
noncomputable def evalPieceF (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountF B a u g V) (grouped D T S g))
    (intervalF B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPieceF_fun : evalPieceF = evalPiece := by
  funext T D B w a b A S g V; simp only [evalPieceF, cutCountF_fun, intervalF_fun]; rfl
noncomputable def evalSweepF (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextRF mask y p
        let ds := sumClassesF t g W
        let get := fun sg => evalPieceF t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clrF A t p (depthF S p) S) mask')) ps T R
theorem evalSweepF_fun : evalSweepF = evalSweep := by
  funext x y A S g W V P N ps T R
  simp only [evalSweepF, nextRF_fun, sumClassesF_fun, evalPieceF_fun, clrF_fun, depthF_fun]; rfl
noncomputable def runGF (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweepF x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
theorem runGF_eq (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) :
    runGF x y g V S W P N R ps n A = runG x y g V S W P N R ps n A := by
  simp only [runGF, evalSweepF_fun]; rfl
end H2FastMid
end

section
open H2GroupedMiddle H2FastMid H2MidLit1
namespace H2Mid1
theorem runG_ok (S W n A : ℕ) (hS : S ≤ 6*2^W) :
    runG 11092009835083 22301 6 13 S W PL NL RL ML n A ≡ runL 6 13 S W n A [ZMOD 9] := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add _ _ ≡ Int.add _ _ [ZMOD 9]
    exact Int.ModEq.add (evalSweep_ok (by decide) (by decide) (by decide) hS ML _ RL) (ih _)
theorem nextF {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 6*2^W)
    (he : runGF 11092009835083 22301 6 13 S W PL NL RL ML n a % 9 = c)
    (hq : Q a b) (hd : (b+c)%9 = d) : Q (a+n*S) d := by
  rw [runGF_eq] at he
  exact next hc (Eq.trans (runG_ok S W n a hc).symm he) hq hd
end H2Mid1
end

section
namespace H2Mid1
theorem advance (a S W n : ℕ) (b c d : ℤ) (h : Q a b)
    (hc : S ≤ 6*2^W := by decide)
    (he : H2FastMid.runGF 11092009835083 22301 6 13 S W H2MidLit1.PL H2MidLit1.NL H2MidLit1.RL H2MidLit1.ML n a % 9 = c := by set_option maxRecDepth 200000 in decide +kernel)
    (hd : (b+c)%9 = d := by decide) : Q (a+n*S) d := nextF hc he h hd
abbrev q8192 : Q 8192 1 := advance 0 4096 10 2 0 1 1 q0
abbrev q16384 : Q 16384 7 := advance 8192 4096 10 2 1 6 7 q8192
abbrev q24576 : Q 24576 2 := advance 16384 4096 10 2 7 4 2 q16384
abbrev q32768 : Q 32768 3 := advance 24576 4096 10 2 2 1 3 q24576
abbrev q40960 : Q 40960 8 := advance 32768 4096 10 2 3 5 8 q32768
abbrev q49152 : Q 49152 0 := advance 40960 4096 10 2 8 1 0 q40960
abbrev q57344 : Q 57344 1 := advance 49152 4096 10 2 0 1 1 q49152
abbrev q65536 : Q 65536 6 := advance 57344 4096 10 2 1 5 6 q57344
abbrev q73728 : Q 73728 5 := advance 65536 4096 10 2 6 8 5 q65536
abbrev q81920 : Q 81920 3 := advance 73728 4096 10 2 5 7 3 q73728
abbrev q90112 : Q 90112 4 := advance 81920 4096 10 2 3 1 4 q81920
abbrev q98304 : Q 98304 5 := advance 90112 4096 10 2 4 1 5 q90112
end H2Mid1
end

section
namespace H2Mid1
abbrev q106496 : Q 106496 7 := advance 98304 4096 10 2 5 2 7 q98304
abbrev q114688 : Q 114688 5 := advance 106496 4096 10 2 7 7 5 q106496
abbrev q122880 : Q 122880 6 := advance 114688 4096 10 2 5 1 6 q114688
abbrev q131072 : Q 131072 4 := advance 122880 4096 10 2 6 7 4 q122880
abbrev q139264 : Q 139264 8 := advance 131072 4096 10 2 4 4 8 q131072
abbrev q147456 : Q 147456 0 := advance 139264 4096 10 2 8 1 0 q139264
abbrev q155648 : Q 155648 7 := advance 147456 4096 10 2 0 7 7 q147456
abbrev q163840 : Q 163840 8 := advance 155648 4096 10 2 7 1 8 q155648
abbrev q172032 : Q 172032 3 := advance 163840 4096 10 2 8 4 3 q163840
abbrev q180224 : Q 180224 2 := advance 172032 4096 10 2 3 8 2 q172032
abbrev q188416 : Q 188416 7 := advance 180224 4096 10 2 2 5 7 q180224
abbrev q196608 : Q 196608 3 := advance 188416 4096 10 2 7 5 3 q188416
end H2Mid1
end

section
namespace H2Mid1
abbrev q204800 : Q 204800 1 := advance 196608 4096 10 2 3 7 1 q196608
abbrev q212992 : Q 212992 8 := advance 204800 4096 10 2 1 7 8 q204800
abbrev q221184 : Q 221184 0 := advance 212992 4096 10 2 8 1 0 q212992
abbrev q229376 : Q 229376 6 := advance 221184 4096 10 2 0 6 6 q221184
abbrev q237568 : Q 237568 3 := advance 229376 4096 10 2 6 6 3 q229376
abbrev q245760 : Q 245760 4 := advance 237568 4096 10 2 3 1 4 q237568
abbrev q253952 : Q 253952 3 := advance 245760 4096 10 2 4 8 3 q245760
abbrev q262144 : Q 262144 0 := advance 253952 4096 10 2 3 6 0 q253952
abbrev q270336 : Q 270336 4 := advance 262144 4096 10 2 0 4 4 q262144
abbrev q278528 : Q 278528 0 := advance 270336 4096 10 2 4 5 0 q270336
abbrev q286720 : Q 286720 1 := advance 278528 4096 10 2 0 1 1 q278528
abbrev q294912 : Q 294912 7 := advance 286720 4096 10 2 1 6 7 q286720
end H2Mid1
end

section
namespace H2Mid1
abbrev q303104 : Q 303104 2 := advance 294912 4096 10 2 7 4 2 q294912
abbrev q311296 : Q 311296 4 := advance 303104 4096 10 2 2 2 4 q303104
abbrev q319488 : Q 319488 5 := advance 311296 4096 10 2 4 1 5 q311296
abbrev q327680 : Q 327680 5 := advance 319488 4096 10 2 5 0 5 q319488
abbrev q335872 : Q 335872 1 := advance 327680 4096 10 2 5 5 1 q327680
abbrev q344064 : Q 344064 6 := advance 335872 4096 10 2 1 5 6 q335872
abbrev q352256 : Q 352256 7 := advance 344064 4096 10 2 6 1 7 q344064
abbrev q360448 : Q 360448 5 := advance 352256 4096 10 2 7 7 5 q352256
abbrev q368640 : Q 368640 3 := advance 360448 4096 10 2 5 7 3 q360448
abbrev q376832 : Q 376832 8 := advance 368640 4096 10 2 3 5 8 q368640
abbrev q385024 : Q 385024 3 := advance 376832 4096 10 2 8 4 3 q376832
abbrev q393216 : Q 393216 7 := advance 385024 4096 10 2 3 4 7 q385024
end H2Mid1
end

section
namespace H2Mid1
abbrev q401408 : Q 401408 0 := advance 393216 4096 10 2 7 2 0 q393216
abbrev q409600 : Q 409600 6 := advance 401408 4096 10 2 0 6 6 q401408
abbrev q417792 : Q 417792 1 := advance 409600 4096 10 2 6 4 1 q409600
abbrev q425984 : Q 425984 1 := advance 417792 4096 10 2 1 0 1 q417792
abbrev q434176 : Q 434176 2 := advance 425984 4096 10 2 1 1 2 q425984
abbrev q442368 : Q 442368 0 := advance 434176 4096 10 2 2 7 0 q434176
abbrev q450560 : Q 450560 8 := advance 442368 4096 10 2 0 8 8 q442368
abbrev q458752 : Q 458752 8 := advance 450560 4096 10 2 8 0 8 q450560
abbrev q466944 : Q 466944 8 := advance 458752 4096 10 2 8 0 8 q458752
abbrev q475136 : Q 475136 1 := advance 466944 4096 10 2 8 2 1 q466944
abbrev q483328 : Q 483328 5 := advance 475136 4096 10 2 1 4 5 q475136
abbrev q491520 : Q 491520 7 := advance 483328 4096 10 2 5 2 7 q483328
end H2Mid1
end

section
namespace H2Mid1
abbrev q499712 : Q 499712 8 := advance 491520 4096 10 2 7 1 8 q491520
abbrev q507904 : Q 507904 2 := advance 499712 4096 10 2 8 3 2 q499712
abbrev q516096 : Q 516096 0 := advance 507904 4096 10 2 2 7 0 q507904
abbrev q524288 : Q 524288 1 := advance 516096 4096 10 2 0 1 1 q516096
abbrev q532480 : Q 532480 6 := advance 524288 4096 10 2 1 5 6 q524288
abbrev q540672 : Q 540672 0 := advance 532480 4096 10 2 6 3 0 q532480
abbrev q548864 : Q 548864 1 := advance 540672 4096 10 2 0 1 1 q540672
abbrev q557056 : Q 557056 7 := advance 548864 4096 10 2 1 6 7 q548864
abbrev q565248 : Q 565248 7 := advance 557056 4096 10 2 7 0 7 q557056
abbrev q573440 : Q 573440 7 := advance 565248 4096 10 2 7 0 7 q565248
abbrev q581632 : Q 581632 7 := advance 573440 4096 10 2 7 0 7 q573440
abbrev q589824 : Q 589824 4 := advance 581632 4096 10 2 7 6 4 q581632
end H2Mid1
end

section
namespace H2Mid1
abbrev q598016 : Q 598016 5 := advance 589824 4096 10 2 4 1 5 q589824
abbrev q606208 : Q 606208 7 := advance 598016 4096 10 2 5 2 7 q598016
abbrev q614400 : Q 614400 1 := advance 606208 4096 10 2 7 3 1 q606208
abbrev q622592 : Q 622592 8 := advance 614400 4096 10 2 1 7 8 q614400
abbrev q630784 : Q 630784 2 := advance 622592 4096 10 2 8 3 2 q622592
abbrev q638976 : Q 638976 7 := advance 630784 4096 10 2 2 5 7 q630784
abbrev q647168 : Q 647168 0 := advance 638976 4096 10 2 7 2 0 q638976
abbrev q655360 : Q 655360 3 := advance 647168 4096 10 2 0 3 3 q647168
abbrev q663552 : Q 663552 1 := advance 655360 4096 10 2 3 7 1 q655360
abbrev q671744 : Q 671744 5 := advance 663552 4096 10 2 1 4 5 q663552
abbrev q679936 : Q 679936 7 := advance 671744 4096 10 2 5 2 7 q671744
abbrev q688128 : Q 688128 2 := advance 679936 4096 10 2 7 4 2 q679936
end H2Mid1
end

section
namespace H2Mid1
abbrev q696320 : Q 696320 6 := advance 688128 4096 10 2 2 4 6 q688128
abbrev q704512 : Q 704512 5 := advance 696320 4096 10 2 6 8 5 q696320
abbrev q712704 : Q 712704 0 := advance 704512 4096 10 2 5 4 0 q704512
abbrev q720896 : Q 720896 4 := advance 712704 4096 10 2 0 4 4 q712704
abbrev q729088 : Q 729088 1 := advance 720896 4096 10 2 4 6 1 q720896
abbrev q737280 : Q 737280 0 := advance 729088 4096 10 2 1 8 0 q729088
abbrev q745472 : Q 745472 1 := advance 737280 4096 10 2 0 1 1 q737280
abbrev q753664 : Q 753664 4 := advance 745472 4096 10 2 1 3 4 q745472
abbrev q761856 : Q 761856 1 := advance 753664 4096 10 2 4 6 1 q753664
abbrev q770048 : Q 770048 4 := advance 761856 4096 10 2 1 3 4 q761856
abbrev q778240 : Q 778240 4 := advance 770048 4096 10 2 4 0 4 q770048
abbrev q786432 : Q 786432 3 := advance 778240 4096 10 2 4 8 3 q778240
end H2Mid1
end

section
namespace H2Mid1
abbrev q794624 : Q 794624 4 := advance 786432 4096 10 2 3 1 4 q786432
abbrev q802816 : Q 802816 7 := advance 794624 4096 10 2 4 3 7 q794624
abbrev q811008 : Q 811008 1 := advance 802816 4096 10 2 7 3 1 q802816
abbrev q819200 : Q 819200 2 := advance 811008 4096 10 2 1 1 2 q811008
abbrev q827392 : Q 827392 5 := advance 819200 4096 10 2 2 3 5 q819200
abbrev q835584 : Q 835584 8 := advance 827392 4096 10 2 5 3 8 q827392
abbrev q843776 : Q 843776 4 := advance 835584 4096 10 2 8 5 4 q835584
abbrev q851968 : Q 851968 0 := advance 843776 4096 10 2 4 5 0 q843776
abbrev q860160 : Q 860160 1 := advance 851968 4096 10 2 0 1 1 q851968
abbrev q868352 : Q 868352 0 := advance 860160 4096 10 2 1 8 0 q860160
abbrev q876544 : Q 876544 5 := advance 868352 4096 10 2 0 5 5 q868352
abbrev q884736 : Q 884736 5 := advance 876544 4096 10 2 5 0 5 q876544
end H2Mid1
end

section
namespace H2Mid1
abbrev q892928 : Q 892928 2 := advance 884736 4096 10 2 5 6 2 q884736
abbrev q901120 : Q 901120 3 := advance 892928 4096 10 2 2 1 3 q892928
abbrev q909312 : Q 909312 2 := advance 901120 4096 10 2 3 8 2 q901120
abbrev q917504 : Q 917504 2 := advance 909312 4096 10 2 2 0 2 q909312
abbrev q925696 : Q 925696 8 := advance 917504 4096 10 2 2 6 8 q917504
abbrev q933888 : Q 933888 7 := advance 925696 4096 10 2 8 8 7 q925696
abbrev q942080 : Q 942080 5 := advance 933888 4096 10 2 7 7 5 q933888
abbrev q950272 : Q 950272 3 := advance 942080 4096 10 2 5 7 3 q942080
abbrev q958464 : Q 958464 0 := advance 950272 4096 10 2 3 6 0 q950272
abbrev q966656 : Q 966656 3 := advance 958464 4096 10 2 0 3 3 q958464
abbrev q974848 : Q 974848 4 := advance 966656 4096 10 2 3 1 4 q966656
abbrev q983040 : Q 983040 6 := advance 974848 4096 10 2 4 2 6 q974848
end H2Mid1
end

section
namespace H2Mid1
abbrev q991232 : Q 991232 0 := advance 983040 4096 10 2 6 3 0 q983040
abbrev q999424 : Q 999424 1 := advance 991232 4096 10 2 0 1 1 q991232
abbrev q1007616 : Q 1007616 2 := advance 999424 4096 10 2 1 1 2 q999424
abbrev q1015808 : Q 1015808 6 := advance 1007616 4096 10 2 2 4 6 q1007616
abbrev q1024000 : Q 1024000 7 := advance 1015808 4096 10 2 6 1 7 q1015808
abbrev q1032192 : Q 1032192 6 := advance 1024000 4096 10 2 7 8 6 q1024000
abbrev q1040384 : Q 1040384 0 := advance 1032192 4096 10 2 6 3 0 q1032192
abbrev q1048576 : Q 1048576 2 := advance 1040384 4096 10 2 0 2 2 q1040384
abbrev q1097728 : Q 1097728 4 := advance 1048576 16384 12 3 2 2 4 q1048576
abbrev q1146880 : Q 1146880 4 := advance 1097728 16384 12 3 4 0 4 q1097728
abbrev q1196032 : Q 1196032 0 := advance 1146880 16384 12 3 4 5 0 q1146880
abbrev q1245184 : Q 1245184 6 := advance 1196032 16384 12 3 0 6 6 q1196032
end H2Mid1
end

section
namespace H2Mid1
abbrev q1294336 : Q 1294336 7 := advance 1245184 16384 12 3 6 1 7 q1245184
abbrev q1343488 : Q 1343488 5 := advance 1294336 16384 12 3 7 7 5 q1294336
abbrev q1392640 : Q 1392640 6 := advance 1343488 16384 12 3 5 1 6 q1343488
abbrev q1441792 : Q 1441792 4 := advance 1392640 16384 12 3 6 7 4 q1392640
abbrev q1490944 : Q 1490944 8 := advance 1441792 16384 12 3 4 4 8 q1441792
abbrev q1540096 : Q 1540096 4 := advance 1490944 16384 12 3 8 5 4 q1490944
abbrev q1589248 : Q 1589248 2 := advance 1540096 16384 12 3 4 7 2 q1540096
abbrev q1638400 : Q 1638400 6 := advance 1589248 16384 12 3 2 4 6 q1589248
abbrev q1687552 : Q 1687552 3 := advance 1638400 16384 12 3 6 6 3 q1638400
abbrev q1736704 : Q 1736704 0 := advance 1687552 16384 12 3 3 6 0 q1687552
abbrev q1785856 : Q 1785856 2 := advance 1736704 16384 12 3 0 2 2 q1736704
abbrev q1835008 : Q 1835008 4 := advance 1785856 16384 12 3 2 2 4 q1785856
end H2Mid1
end

section
namespace H2Mid1
abbrev q1884160 : Q 1884160 8 := advance 1835008 16384 12 3 4 4 8 q1835008
abbrev q1933312 : Q 1933312 8 := advance 1884160 16384 12 3 8 0 8 q1884160
abbrev q1982464 : Q 1982464 3 := advance 1933312 16384 12 3 8 4 3 q1933312
abbrev q2031616 : Q 2031616 8 := advance 1982464 16384 12 3 3 5 8 q1982464
abbrev q2080768 : Q 2080768 7 := advance 2031616 16384 12 3 8 8 7 q2031616
abbrev q2129920 : Q 2129920 4 := advance 2080768 16384 12 3 7 6 4 q2080768
abbrev q2179072 : Q 2179072 3 := advance 2129920 16384 12 3 4 8 3 q2129920
abbrev q2228224 : Q 2228224 1 := advance 2179072 16384 12 3 3 7 1 q2179072
abbrev q2277376 : Q 2277376 1 := advance 2228224 16384 12 3 1 0 1 q2228224
abbrev q2326528 : Q 2326528 2 := advance 2277376 16384 12 3 1 1 2 q2277376
abbrev q2375680 : Q 2375680 2 := advance 2326528 16384 12 3 2 0 2 q2326528
abbrev q2424832 : Q 2424832 6 := advance 2375680 16384 12 3 2 4 6 q2375680
end H2Mid1
end

section
namespace H2Mid1
abbrev q2473984 : Q 2473984 4 := advance 2424832 16384 12 3 6 7 4 q2424832
abbrev q2523136 : Q 2523136 6 := advance 2473984 16384 12 3 4 2 6 q2473984
abbrev q2572288 : Q 2572288 8 := advance 2523136 16384 12 3 6 2 8 q2523136
abbrev q2621440 : Q 2621440 6 := advance 2572288 16384 12 3 8 7 6 q2572288
abbrev q2670592 : Q 2670592 2 := advance 2621440 16384 12 3 6 5 2 q2621440
abbrev q2719744 : Q 2719744 1 := advance 2670592 16384 12 3 2 8 1 q2670592
abbrev q2768896 : Q 2768896 3 := advance 2719744 16384 12 3 1 2 3 q2719744
abbrev q2818048 : Q 2818048 4 := advance 2768896 16384 12 3 3 1 4 q2768896
abbrev q2867200 : Q 2867200 8 := advance 2818048 16384 12 3 4 4 8 q2818048
abbrev q2916352 : Q 2916352 8 := advance 2867200 16384 12 3 8 0 8 q2867200
abbrev q2965504 : Q 2965504 5 := advance 2916352 16384 12 3 8 6 5 q2916352
abbrev q3014656 : Q 3014656 2 := advance 2965504 16384 12 3 5 6 2 q2965504
end H2Mid1
end

section
namespace H2Mid1
abbrev q3063808 : Q 3063808 3 := advance 3014656 16384 12 3 2 1 3 q3014656
abbrev q3112960 : Q 3112960 3 := advance 3063808 16384 12 3 3 0 3 q3063808
abbrev q3162112 : Q 3162112 2 := advance 3112960 16384 12 3 3 8 2 q3112960
abbrev q3211264 : Q 3211264 4 := advance 3162112 16384 12 3 2 2 4 q3162112
abbrev q3260416 : Q 3260416 0 := advance 3211264 16384 12 3 4 5 0 q3211264
abbrev q3309568 : Q 3309568 2 := advance 3260416 16384 12 3 0 2 2 q3260416
abbrev q3358720 : Q 3358720 2 := advance 3309568 16384 12 3 2 0 2 q3309568
abbrev q3407872 : Q 3407872 6 := advance 3358720 16384 12 3 2 4 6 q3358720
abbrev q3457024 : Q 3457024 7 := advance 3407872 16384 12 3 6 1 7 q3407872
abbrev q3506176 : Q 3506176 4 := advance 3457024 16384 12 3 7 6 4 q3457024
abbrev q3555328 : Q 3555328 4 := advance 3506176 16384 12 3 4 0 4 q3506176
abbrev q3604480 : Q 3604480 2 := advance 3555328 16384 12 3 4 7 2 q3555328
end H2Mid1
end

section
namespace H2Mid1
abbrev q3653632 : Q 3653632 6 := advance 3604480 16384 12 3 2 4 6 q3604480
abbrev q3702784 : Q 3702784 5 := advance 3653632 16384 12 3 6 8 5 q3653632
abbrev q3751936 : Q 3751936 0 := advance 3702784 16384 12 3 5 4 0 q3702784
abbrev q3801088 : Q 3801088 3 := advance 3751936 16384 12 3 0 3 3 q3751936
abbrev q3850240 : Q 3850240 0 := advance 3801088 16384 12 3 3 6 0 q3801088
abbrev q3899392 : Q 3899392 3 := advance 3850240 16384 12 3 0 3 3 q3850240
abbrev q3948544 : Q 3948544 8 := advance 3899392 16384 12 3 3 5 8 q3899392
abbrev q3997696 : Q 3997696 6 := advance 3948544 16384 12 3 8 7 6 q3948544
abbrev q4046848 : Q 4046848 5 := advance 3997696 16384 12 3 6 8 5 q3997696
abbrev q4096000 : Q 4096000 5 := advance 4046848 16384 12 3 5 0 5 q4046848
abbrev q4145152 : Q 4145152 4 := advance 4096000 16384 12 3 5 8 4 q4096000
abbrev q4194304 : Q 4194304 0 := advance 4145152 16384 12 3 4 5 0 q4145152
end H2Mid1
end

section
namespace H2Mid1
abbrev q4243456 : Q 4243456 0 := advance 4194304 16384 12 3 0 0 0 q4194304
abbrev q4292608 : Q 4292608 8 := advance 4243456 16384 12 3 0 8 8 q4243456
abbrev q4341760 : Q 4341760 2 := advance 4292608 16384 12 3 8 3 2 q4292608
abbrev q4390912 : Q 4390912 7 := advance 4341760 16384 12 3 2 5 7 q4341760
abbrev q4440064 : Q 4440064 7 := advance 4390912 16384 12 3 7 0 7 q4390912
abbrev q4489216 : Q 4489216 7 := advance 4440064 16384 12 3 7 0 7 q4440064
abbrev q4538368 : Q 4538368 6 := advance 4489216 16384 12 3 7 8 6 q4489216
abbrev q4587520 : Q 4587520 8 := advance 4538368 16384 12 3 6 2 8 q4538368
abbrev q4636672 : Q 4636672 2 := advance 4587520 16384 12 3 8 3 2 q4587520
abbrev q4685824 : Q 4685824 1 := advance 4636672 16384 12 3 2 8 1 q4636672
abbrev q4734976 : Q 4734976 3 := advance 4685824 16384 12 3 1 2 3 q4685824
abbrev q4784128 : Q 4784128 7 := advance 4734976 16384 12 3 3 4 7 q4734976
end H2Mid1
end

section
namespace H2Mid1
abbrev q4833280 : Q 4833280 7 := advance 4784128 16384 12 3 7 0 7 q4784128
abbrev q4882432 : Q 4882432 3 := advance 4833280 16384 12 3 7 5 3 q4833280
abbrev q4931584 : Q 4931584 7 := advance 4882432 16384 12 3 3 4 7 q4882432
abbrev q4980736 : Q 4980736 6 := advance 4931584 16384 12 3 7 8 6 q4931584
abbrev q5029888 : Q 5029888 5 := advance 4980736 16384 12 3 6 8 5 q4980736
abbrev q5079040 : Q 5079040 8 := advance 5029888 16384 12 3 5 3 8 q5029888
abbrev q5128192 : Q 5128192 0 := advance 5079040 16384 12 3 8 1 0 q5079040
abbrev q5177344 : Q 5177344 4 := advance 5128192 16384 12 3 0 4 4 q5128192
abbrev q5226496 : Q 5226496 3 := advance 5177344 16384 12 3 4 8 3 q5177344
abbrev q5275648 : Q 5275648 3 := advance 5226496 16384 12 3 3 0 3 q5226496
abbrev q5324800 : Q 5324800 1 := advance 5275648 16384 12 3 3 7 1 q5275648
abbrev q5373952 : Q 5373952 1 := advance 5324800 16384 12 3 1 0 1 q5324800
end H2Mid1
end

section
namespace H2Mid1
abbrev q5423104 : Q 5423104 5 := advance 5373952 16384 12 3 1 4 5 q5373952
abbrev q5472256 : Q 5472256 5 := advance 5423104 16384 12 3 5 0 5 q5423104
abbrev q5521408 : Q 5521408 7 := advance 5472256 16384 12 3 5 2 7 q5472256
abbrev q5570560 : Q 5570560 3 := advance 5521408 16384 12 3 7 5 3 q5521408
abbrev q5619712 : Q 5619712 0 := advance 5570560 16384 12 3 3 6 0 q5570560
abbrev q5668864 : Q 5668864 1 := advance 5619712 16384 12 3 0 1 1 q5619712
abbrev q5718016 : Q 5718016 5 := advance 5668864 16384 12 3 1 4 5 q5668864
abbrev q5767168 : Q 5767168 7 := advance 5718016 16384 12 3 5 2 7 q5718016
abbrev q5816320 : Q 5816320 4 := advance 5767168 16384 12 3 7 6 4 q5767168
abbrev q5865472 : Q 5865472 3 := advance 5816320 16384 12 3 4 8 3 q5816320
abbrev q5914624 : Q 5914624 6 := advance 5865472 16384 12 3 3 3 6 q5865472
abbrev q5963776 : Q 5963776 6 := advance 5914624 16384 12 3 6 0 6 q5914624
end H2Mid1
end

section
namespace H2Mid1
abbrev q6012928 : Q 6012928 5 := advance 5963776 16384 12 3 6 8 5 q5963776
abbrev q6062080 : Q 6062080 2 := advance 6012928 16384 12 3 5 6 2 q6012928
abbrev q6111232 : Q 6111232 4 := advance 6062080 16384 12 3 2 2 4 q6062080
abbrev q6160384 : Q 6160384 5 := advance 6111232 16384 12 3 4 1 5 q6111232
abbrev q6209536 : Q 6209536 4 := advance 6160384 16384 12 3 5 8 4 q6160384
abbrev q6258688 : Q 6258688 7 := advance 6209536 16384 12 3 4 3 7 q6209536
abbrev q6307840 : Q 6307840 1 := advance 6258688 16384 12 3 7 3 1 q6258688
abbrev q6356992 : Q 6356992 2 := advance 6307840 16384 12 3 1 1 2 q6307840
abbrev q6406144 : Q 6406144 3 := advance 6356992 16384 12 3 2 1 3 q6356992
abbrev q6455296 : Q 6455296 7 := advance 6406144 16384 12 3 3 4 7 q6406144
abbrev q6504448 : Q 6504448 5 := advance 6455296 16384 12 3 7 7 5 q6455296
abbrev q6553600 : Q 6553600 7 := advance 6504448 16384 12 3 5 2 7 q6504448
end H2Mid1
end

section
namespace H2Mid1
abbrev q6602752 : Q 6602752 1 := advance 6553600 16384 12 3 7 3 1 q6553600
abbrev q6651904 : Q 6651904 1 := advance 6602752 16384 12 3 1 0 1 q6602752
abbrev q6701056 : Q 6701056 0 := advance 6651904 16384 12 3 1 8 0 q6651904
abbrev q6750208 : Q 6750208 7 := advance 6701056 16384 12 3 0 7 7 q6701056
abbrev q6799360 : Q 6799360 6 := advance 6750208 16384 12 3 7 8 6 q6750208
abbrev q6848512 : Q 6848512 3 := advance 6799360 16384 12 3 6 6 3 q6799360
abbrev q6897664 : Q 6897664 7 := advance 6848512 16384 12 3 3 4 7 q6848512
abbrev q6946816 : Q 6946816 5 := advance 6897664 16384 12 3 7 7 5 q6897664
abbrev q6995968 : Q 6995968 8 := advance 6946816 16384 12 3 5 3 8 q6946816
abbrev q7045120 : Q 7045120 6 := advance 6995968 16384 12 3 8 7 6 q6995968
abbrev q7094272 : Q 7094272 3 := advance 7045120 16384 12 3 6 6 3 q7045120
abbrev q7143424 : Q 7143424 7 := advance 7094272 16384 12 3 3 4 7 q7094272
end H2Mid1
end

section
namespace H2Mid1
abbrev q7192576 : Q 7192576 4 := advance 7143424 16384 12 3 7 6 4 q7143424
abbrev q7241728 : Q 7241728 7 := advance 7192576 16384 12 3 4 3 7 q7192576
abbrev q7290880 : Q 7290880 6 := advance 7241728 16384 12 3 7 8 6 q7241728
abbrev q7340032 : Q 7340032 6 := advance 7290880 16384 12 3 6 0 6 q7290880
abbrev q7389184 : Q 7389184 3 := advance 7340032 16384 12 3 6 6 3 q7340032
abbrev q7438336 : Q 7438336 5 := advance 7389184 16384 12 3 3 2 5 q7389184
abbrev q7487488 : Q 7487488 4 := advance 7438336 16384 12 3 5 8 4 q7438336
abbrev q7536640 : Q 7536640 5 := advance 7487488 16384 12 3 4 1 5 q7487488
abbrev q7585792 : Q 7585792 7 := advance 7536640 16384 12 3 5 2 7 q7536640
abbrev q7634944 : Q 7634944 0 := advance 7585792 16384 12 3 7 2 0 q7585792
abbrev q7684096 : Q 7684096 5 := advance 7634944 16384 12 3 0 5 5 q7634944
abbrev q7733248 : Q 7733248 5 := advance 7684096 16384 12 3 5 0 5 q7684096
end H2Mid1
end

section
namespace H2Mid1
abbrev q7782400 : Q 7782400 7 := advance 7733248 16384 12 3 5 2 7 q7733248
abbrev q7831552 : Q 7831552 2 := advance 7782400 16384 12 3 7 4 2 q7782400
abbrev q7880704 : Q 7880704 6 := advance 7831552 16384 12 3 2 4 6 q7831552
abbrev q7929856 : Q 7929856 0 := advance 7880704 16384 12 3 6 3 0 q7880704
abbrev q7979008 : Q 7979008 8 := advance 7929856 16384 12 3 0 8 8 q7929856
abbrev q8028160 : Q 8028160 8 := advance 7979008 16384 12 3 8 0 8 q7979008
abbrev q8077312 : Q 8077312 8 := advance 8028160 16384 12 3 8 0 8 q8028160
abbrev q8126464 : Q 8126464 1 := advance 8077312 16384 12 3 8 2 1 q8077312
abbrev q8175616 : Q 8175616 7 := advance 8126464 16384 12 3 1 6 7 q8126464
abbrev q8224768 : Q 8224768 0 := advance 8175616 16384 12 3 7 2 0 q8175616
abbrev q8273920 : Q 8273920 3 := advance 8224768 16384 12 3 0 3 3 q8224768
abbrev q8323072 : Q 8323072 0 := advance 8273920 16384 12 3 3 6 0 q8273920
end H2Mid1
end

section
namespace H2Mid1
abbrev q8372224 : Q 8372224 3 := advance 8323072 16384 12 3 0 3 3 q8323072
abbrev q8388608 : Q 8388608 7 := advance 8372224 16384 12 1 3 4 7 q8372224
abbrev q8716288 : Q 8716288 0 := advance 8388608 65536 14 5 7 2 0 q8388608
abbrev q9043968 : Q 9043968 2 := advance 8716288 65536 14 5 0 2 2 q8716288
abbrev q9371648 : Q 9371648 0 := advance 9043968 65536 14 5 2 7 0 q9043968
abbrev q9699328 : Q 9699328 8 := advance 9371648 65536 14 5 0 8 8 q9371648
abbrev q10027008 : Q 10027008 7 := advance 9699328 65536 14 5 8 8 7 q9699328
abbrev q10354688 : Q 10354688 1 := advance 10027008 65536 14 5 7 3 1 q10027008
abbrev q10682368 : Q 10682368 6 := advance 10354688 65536 14 5 1 5 6 q10354688
abbrev q11010048 : Q 11010048 2 := advance 10682368 65536 14 5 6 5 2 q10682368
abbrev q11337728 : Q 11337728 1 := advance 11010048 65536 14 5 2 8 1 q11010048
abbrev q11665408 : Q 11665408 2 := advance 11337728 65536 14 5 1 1 2 q11337728
end H2Mid1
end

section
namespace H2Mid1
abbrev q11993088 : Q 11993088 4 := advance 11665408 65536 14 5 2 2 4 q11665408
abbrev q12320768 : Q 12320768 2 := advance 11993088 65536 14 5 4 7 2 q11993088
abbrev q12648448 : Q 12648448 4 := advance 12320768 65536 14 5 2 2 4 q12320768
abbrev q12976128 : Q 12976128 2 := advance 12648448 65536 14 5 4 7 2 q12648448
abbrev q13303808 : Q 13303808 4 := advance 12976128 65536 14 5 2 2 4 q12976128
abbrev q13631488 : Q 13631488 6 := advance 13303808 65536 14 5 4 2 6 q13303808
abbrev q13959168 : Q 13959168 0 := advance 13631488 65536 14 5 6 3 0 q13631488
abbrev q14286848 : Q 14286848 0 := advance 13959168 65536 14 5 0 0 0 q13959168
abbrev q14614528 : Q 14614528 6 := advance 14286848 65536 14 5 0 6 6 q14286848
abbrev q14942208 : Q 14942208 4 := advance 14614528 65536 14 5 6 7 4 q14614528
abbrev q15269888 : Q 15269888 2 := advance 14942208 65536 14 5 4 7 2 q14942208
abbrev q15597568 : Q 15597568 4 := advance 15269888 65536 14 5 2 2 4 q15269888
end H2Mid1
end

section
namespace H2Mid1
abbrev q15925248 : Q 15925248 8 := advance 15597568 65536 14 5 4 4 8 q15597568
abbrev q16252928 : Q 16252928 1 := advance 15925248 65536 14 5 8 2 1 q15925248
abbrev q16580608 : Q 16580608 8 := advance 16252928 65536 14 5 1 7 8 q16252928
abbrev q16908288 : Q 16908288 3 := advance 16580608 65536 14 5 8 4 3 q16580608
abbrev q17235968 : Q 17235968 0 := advance 16908288 65536 14 5 3 6 0 q16908288
abbrev q17563648 : Q 17563648 0 := advance 17235968 65536 14 5 0 0 0 q17235968
abbrev q17891328 : Q 17891328 7 := advance 17563648 65536 14 5 0 7 7 q17563648
abbrev q18219008 : Q 18219008 2 := advance 17891328 65536 14 5 7 4 2 q17891328
abbrev q18546688 : Q 18546688 5 := advance 18219008 65536 14 5 2 3 5 q18219008
abbrev q18874368 : Q 18874368 5 := advance 18546688 65536 14 5 5 0 5 q18546688
abbrev q19202048 : Q 19202048 5 := advance 18874368 65536 14 5 5 0 5 q18874368
abbrev q19529728 : Q 19529728 8 := advance 19202048 65536 14 5 5 3 8 q19202048
end H2Mid1
end

section
namespace H2Mid1
abbrev q19857408 : Q 19857408 7 := advance 19529728 65536 14 5 8 8 7 q19529728
abbrev q20185088 : Q 20185088 5 := advance 19857408 65536 14 5 7 7 5 q19857408
abbrev q20512768 : Q 20512768 1 := advance 20185088 65536 14 5 5 5 1 q20185088
abbrev q20840448 : Q 20840448 3 := advance 20512768 65536 14 5 1 2 3 q20512768
abbrev q21168128 : Q 21168128 1 := advance 20840448 65536 14 5 3 7 1 q20840448
abbrev q21495808 : Q 21495808 2 := advance 21168128 65536 14 5 1 1 2 q21168128
abbrev q21823488 : Q 21823488 1 := advance 21495808 65536 14 5 2 8 1 q21495808
abbrev q22151168 : Q 22151168 2 := advance 21823488 65536 14 5 1 1 2 q21823488
abbrev q22478848 : Q 22478848 4 := advance 22151168 65536 14 5 2 2 4 q22151168
abbrev q22806528 : Q 22806528 6 := advance 22478848 65536 14 5 4 2 6 q22478848
abbrev q23134208 : Q 23134208 1 := advance 22806528 65536 14 5 6 4 1 q22806528
abbrev q23461888 : Q 23461888 1 := advance 23134208 65536 14 5 1 0 1 q23134208
end H2Mid1
end

section
namespace H2Mid1
abbrev q23789568 : Q 23789568 5 := advance 23461888 65536 14 5 1 4 5 q23461888
abbrev q24117248 : Q 24117248 0 := advance 23789568 65536 14 5 5 4 0 q23789568
abbrev q24444928 : Q 24444928 0 := advance 24117248 65536 14 5 0 0 0 q24117248
abbrev q24772608 : Q 24772608 4 := advance 24444928 65536 14 5 0 4 4 q24444928
abbrev q25100288 : Q 25100288 2 := advance 24772608 65536 14 5 4 7 2 q24772608
abbrev q25427968 : Q 25427968 8 := advance 25100288 65536 14 5 2 6 8 q25100288
abbrev q25755648 : Q 25755648 0 := advance 25427968 65536 14 5 8 1 0 q25427968
abbrev q26083328 : Q 26083328 1 := advance 25755648 65536 14 5 0 1 1 q25755648
abbrev q26411008 : Q 26411008 5 := advance 26083328 65536 14 5 1 4 5 q26083328
abbrev q26738688 : Q 26738688 7 := advance 26411008 65536 14 5 5 2 7 q26411008
abbrev q27066368 : Q 27066368 7 := advance 26738688 65536 14 5 7 0 7 q26738688
abbrev q27394048 : Q 27394048 1 := advance 27066368 65536 14 5 7 3 1 q27066368
end H2Mid1
end

section
namespace H2Mid1
abbrev q27721728 : Q 27721728 7 := advance 27394048 65536 14 5 1 6 7 q27394048
abbrev q28049408 : Q 28049408 3 := advance 27721728 65536 14 5 7 5 3 q27721728
abbrev q28377088 : Q 28377088 5 := advance 28049408 65536 14 5 3 2 5 q28049408
abbrev q28704768 : Q 28704768 0 := advance 28377088 65536 14 5 5 4 0 q28377088
abbrev q29032448 : Q 29032448 6 := advance 28704768 65536 14 5 0 6 6 q28704768
abbrev q29360128 : Q 29360128 4 := advance 29032448 65536 14 5 6 7 4 q29032448
abbrev q29687808 : Q 29687808 4 := advance 29360128 65536 14 5 4 0 4 q29360128
abbrev q30015488 : Q 30015488 7 := advance 29687808 65536 14 5 4 3 7 q29687808
abbrev q30343168 : Q 30343168 8 := advance 30015488 65536 14 5 7 1 8 q30015488
abbrev q30670848 : Q 30670848 1 := advance 30343168 65536 14 5 8 2 1 q30343168
abbrev q30998528 : Q 30998528 1 := advance 30670848 65536 14 5 1 0 1 q30670848
abbrev q31326208 : Q 31326208 3 := advance 30998528 65536 14 5 1 2 3 q30998528
end H2Mid1
end

section
namespace H2Mid1
abbrev q31653888 : Q 31653888 5 := advance 31326208 65536 14 5 3 2 5 q31326208
abbrev q31981568 : Q 31981568 8 := advance 31653888 65536 14 5 5 3 8 q31653888
abbrev q32309248 : Q 32309248 7 := advance 31981568 65536 14 5 8 8 7 q31981568
abbrev q32636928 : Q 32636928 1 := advance 32309248 65536 14 5 7 3 1 q32309248
abbrev q32964608 : Q 32964608 4 := advance 32636928 65536 14 5 1 3 4 q32636928
abbrev q33292288 : Q 33292288 0 := advance 32964608 65536 14 5 4 5 0 q32964608
abbrev q33554432 : Q 33554432 4 := advance 33292288 65536 14 4 0 4 4 q33292288
abbrev q35651584 : Q 35651584 6 := advance 33554432 262144 16 8 4 2 6 q33554432
abbrev q37748736 : Q 37748736 3 := advance 35651584 262144 16 8 6 6 3 q35651584
abbrev q39845888 : Q 39845888 8 := advance 37748736 262144 16 8 3 5 8 q37748736
abbrev q41943040 : Q 41943040 8 := advance 39845888 262144 16 8 8 0 8 q39845888
abbrev q44040192 : Q 44040192 8 := advance 41943040 262144 16 8 8 0 8 q41943040
end H2Mid1
end

section
namespace H2Mid1
abbrev q46137344 : Q 46137344 2 := advance 44040192 262144 16 8 8 3 2 q44040192
abbrev q48234496 : Q 48234496 1 := advance 46137344 262144 16 8 2 8 1 q46137344
abbrev q50331648 : Q 50331648 4 := advance 48234496 262144 16 8 1 3 4 q48234496
abbrev q52428800 : Q 52428800 8 := advance 50331648 262144 16 8 4 4 8 q50331648
abbrev q54525952 : Q 54525952 7 := advance 52428800 262144 16 8 8 8 7 q52428800
abbrev q56623104 : Q 56623104 0 := advance 54525952 262144 16 8 7 2 0 q54525952
abbrev q58720256 : Q 58720256 1 := advance 56623104 262144 16 8 0 1 1 q56623104
abbrev q60817408 : Q 60817408 1 := advance 58720256 262144 16 8 1 0 1 q58720256
abbrev q62914560 : Q 62914560 5 := advance 60817408 262144 16 8 1 4 5 q60817408
abbrev q65011712 : Q 65011712 6 := advance 62914560 262144 16 8 5 1 6 q62914560
abbrev q67108864 : Q 67108864 6 := advance 65011712 262144 16 8 6 0 6 q65011712
abbrev q69206016 : Q 69206016 1 := advance 67108864 262144 16 8 6 4 1 q67108864
end H2Mid1
end

section
namespace H2Mid1
abbrev q71303168 : Q 71303168 2 := advance 69206016 262144 16 8 1 1 2 q69206016
abbrev q73400320 : Q 73400320 0 := advance 71303168 262144 16 8 2 7 0 q71303168
abbrev q75497472 : Q 75497472 6 := advance 73400320 262144 16 8 0 6 6 q73400320
abbrev q77594624 : Q 77594624 5 := advance 75497472 262144 16 8 6 8 5 q75497472
abbrev q79691776 : Q 79691776 0 := advance 77594624 262144 16 8 5 4 0 q77594624
abbrev q81788928 : Q 81788928 4 := advance 79691776 262144 16 8 0 4 4 q79691776
abbrev q83886080 : Q 83886080 7 := advance 81788928 262144 16 8 4 3 7 q81788928
abbrev q85983232 : Q 85983232 2 := advance 83886080 262144 16 8 7 4 2 q83886080
abbrev q88080384 : Q 88080384 8 := advance 85983232 262144 16 8 2 6 8 q85983232
abbrev q90177536 : Q 90177536 4 := advance 88080384 262144 16 8 8 5 4 q88080384
abbrev q92274688 : Q 92274688 3 := advance 90177536 262144 16 8 4 8 3 q90177536
abbrev q94371840 : Q 94371840 3 := advance 92274688 262144 16 8 3 0 3 q92274688
end H2Mid1
end

section
namespace H2Mid1
abbrev q96468992 : Q 96468992 1 := advance 94371840 262144 16 8 3 7 1 q94371840
abbrev q98566144 : Q 98566144 1 := advance 96468992 262144 16 8 1 0 1 q96468992
abbrev q100663296 : Q 100663296 4 := advance 98566144 262144 16 8 1 3 4 q98566144
abbrev q102760448 : Q 102760448 1 := advance 100663296 262144 16 8 4 6 1 q100663296
abbrev q104857600 : Q 104857600 0 := advance 102760448 262144 16 8 1 8 0 q102760448
abbrev q106954752 : Q 106954752 3 := advance 104857600 262144 16 8 0 3 3 q104857600
abbrev q109051904 : Q 109051904 0 := advance 106954752 262144 16 8 3 6 0 q106954752
abbrev q111149056 : Q 111149056 6 := advance 109051904 262144 16 8 0 6 6 q109051904
abbrev q113246208 : Q 113246208 2 := advance 111149056 262144 16 8 6 5 2 q111149056
abbrev q115343360 : Q 115343360 2 := advance 113246208 262144 16 8 2 0 2 q113246208
abbrev q117440512 : Q 117440512 8 := advance 115343360 262144 16 8 2 6 8 q115343360
abbrev q119537664 : Q 119537664 7 := advance 117440512 262144 16 8 8 8 7 q117440512
end H2Mid1
end

section
namespace H2Mid1
abbrev q121634816 : Q 121634816 8 := advance 119537664 262144 16 8 7 1 8 q119537664
abbrev q123731968 : Q 123731968 2 := advance 121634816 262144 16 8 8 3 2 q121634816
abbrev q125829120 : Q 125829120 6 := advance 123731968 262144 16 8 2 4 6 q123731968
abbrev q127926272 : Q 127926272 2 := advance 125829120 262144 16 8 6 5 2 q125829120
abbrev q130023424 : Q 130023424 2 := advance 127926272 262144 16 8 2 0 2 q127926272
abbrev q132120576 : Q 132120576 4 := advance 130023424 262144 16 8 2 2 4 q130023424
abbrev q134217728 : Q 134217728 3 := advance 132120576 262144 16 8 4 8 3 q132120576
abbrev q136314880 : Q 136314880 1 := advance 134217728 262144 16 8 3 7 1 q134217728
abbrev q138412032 : Q 138412032 3 := advance 136314880 262144 16 8 1 2 3 q136314880
abbrev q140509184 : Q 140509184 1 := advance 138412032 262144 16 8 3 7 1 q138412032
abbrev q142606336 : Q 142606336 6 := advance 140509184 262144 16 8 1 5 6 q140509184
abbrev q144703488 : Q 144703488 4 := advance 142606336 262144 16 8 6 7 4 q142606336
end H2Mid1
end

section
namespace H2Mid1
abbrev q146800640 : Q 146800640 1 := advance 144703488 262144 16 8 4 6 1 q144703488
abbrev q148897792 : Q 148897792 6 := advance 146800640 262144 16 8 1 5 6 q146800640
abbrev q150994944 : Q 150994944 4 := advance 148897792 262144 16 8 6 7 4 q148897792
abbrev q153092096 : Q 153092096 6 := advance 150994944 262144 16 8 4 2 6 q150994944
abbrev q155189248 : Q 155189248 4 := advance 153092096 262144 16 8 6 7 4 q153092096
abbrev q157286400 : Q 157286400 0 := advance 155189248 262144 16 8 4 5 0 q155189248
abbrev q159383552 : Q 159383552 3 := advance 157286400 262144 16 8 0 3 3 q157286400
abbrev q161480704 : Q 161480704 3 := advance 159383552 262144 16 8 3 0 3 q159383552
abbrev q163577856 : Q 163577856 6 := advance 161480704 262144 16 8 3 3 6 q161480704
abbrev q165675008 : Q 165675008 5 := advance 163577856 262144 16 8 6 8 5 q163577856
abbrev q167772160 : Q 167772160 6 := advance 165675008 262144 16 8 5 1 6 q165675008
abbrev q169869312 : Q 169869312 0 := advance 167772160 262144 16 8 6 3 0 q167772160
end H2Mid1
end

section
namespace H2Mid1
abbrev q171966464 : Q 171966464 5 := advance 169869312 262144 16 8 0 5 5 q169869312
abbrev q174063616 : Q 174063616 0 := advance 171966464 262144 16 8 5 4 0 q171966464
abbrev q176160768 : Q 176160768 6 := advance 174063616 262144 16 8 0 6 6 q174063616
abbrev q178257920 : Q 178257920 4 := advance 176160768 262144 16 8 6 7 4 q176160768
abbrev q180355072 : Q 180355072 2 := advance 178257920 262144 16 8 4 7 2 q178257920
abbrev q182452224 : Q 182452224 4 := advance 180355072 262144 16 8 2 2 4 q180355072
abbrev q184549376 : Q 184549376 0 := advance 182452224 262144 16 8 4 5 0 q182452224
abbrev q186646528 : Q 186646528 5 := advance 184549376 262144 16 8 0 5 5 q184549376
abbrev q188743680 : Q 188743680 6 := advance 186646528 262144 16 8 5 1 6 q186646528
abbrev q190840832 : Q 190840832 6 := advance 188743680 262144 16 8 6 0 6 q188743680
abbrev q192937984 : Q 192937984 2 := advance 190840832 262144 16 8 6 5 2 q190840832
abbrev q195035136 : Q 195035136 3 := advance 192937984 262144 16 8 2 1 3 q192937984
end H2Mid1
end

section
namespace H2Mid1
abbrev q197132288 : Q 197132288 4 := advance 195035136 262144 16 8 3 1 4 q195035136
abbrev q199229440 : Q 199229440 1 := advance 197132288 262144 16 8 4 6 1 q197132288
abbrev q201326592 : Q 201326592 2 := advance 199229440 262144 16 8 1 1 2 q199229440
abbrev q203423744 : Q 203423744 4 := advance 201326592 262144 16 8 2 2 4 q201326592
abbrev q205520896 : Q 205520896 0 := advance 203423744 262144 16 8 4 5 0 q203423744
abbrev q207618048 : Q 207618048 3 := advance 205520896 262144 16 8 0 3 3 q205520896
abbrev q209715200 : Q 209715200 1 := advance 207618048 262144 16 8 3 7 1 q207618048
abbrev q211812352 : Q 211812352 5 := advance 209715200 262144 16 8 1 4 5 q209715200
abbrev q213909504 : Q 213909504 6 := advance 211812352 262144 16 8 5 1 6 q211812352
abbrev q216006656 : Q 216006656 5 := advance 213909504 262144 16 8 6 8 5 q213909504
abbrev q218103808 : Q 218103808 0 := advance 216006656 262144 16 8 5 4 0 q216006656
abbrev q220200960 : Q 220200960 4 := advance 218103808 262144 16 8 0 4 4 q218103808
end H2Mid1
end

section
namespace H2Mid1
abbrev q222298112 : Q 222298112 2 := advance 220200960 262144 16 8 4 7 2 q220200960
abbrev q224395264 : Q 224395264 7 := advance 222298112 262144 16 8 2 5 7 q222298112
abbrev q226492416 : Q 226492416 2 := advance 224395264 262144 16 8 7 4 2 q224395264
abbrev q228589568 : Q 228589568 1 := advance 226492416 262144 16 8 2 8 1 q226492416
abbrev q230686720 : Q 230686720 3 := advance 228589568 262144 16 8 1 2 3 q228589568
abbrev q232783872 : Q 232783872 8 := advance 230686720 262144 16 8 3 5 8 q230686720
abbrev q234881024 : Q 234881024 4 := advance 232783872 262144 16 8 8 5 4 q232783872
abbrev q236978176 : Q 236978176 0 := advance 234881024 262144 16 8 4 5 0 q234881024
abbrev q239075328 : Q 239075328 8 := advance 236978176 262144 16 8 0 8 8 q236978176
abbrev q241172480 : Q 241172480 5 := advance 239075328 262144 16 8 8 6 5 q239075328
abbrev q243269632 : Q 243269632 1 := advance 241172480 262144 16 8 5 5 1 q241172480
abbrev q245366784 : Q 245366784 1 := advance 243269632 262144 16 8 1 0 1 q243269632
end H2Mid1
end

section
namespace H2Mid1
abbrev q247463936 : Q 247463936 1 := advance 245366784 262144 16 8 1 0 1 q245366784
abbrev q248774656 : Q 248774656 1 := advance 247463936 262144 16 5 1 0 1 q247463936
end H2Mid1
end

section
open Finset
namespace H2Cursor
open H2Glue H2EasyI
noncomputable def dropLT (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p t ih => Bool.rec (p :: t) ih (Nat.blt p a)) l
noncomputable def sumLT (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec 0 (Nat.add (f p) ih) (Nat.blt p b)) l
theorem dropLT_eq {a : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → dropLT a l = l.filter (fun p => a ≤ p) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => List ℕ) (p :: t) (dropLT a t) (Nat.blt p a) = _
    by_cases hpa : p < a
    · rw [Nat.blt_eq.mpr hpa, List.filter_cons, if_neg (by simp; omega)]; exact ih ht
    · rw [Bool.eq_false_iff.mpr (fun h' => hpa (Nat.blt_eq.mp h')), List.filter_cons,
        if_pos (by simp; omega)]
      show p :: t = _
      congr 1
      symm; rw [List.filter_eq_self]; intro q hq; have := hp q hq; simp; omega
theorem sumLT_eq {f : ℕ → ℕ} {b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    sumLT f b l = ((l.filter (fun p => p < b)).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add (f p) (sumLT f b t)) (Nat.blt p b) = _
    by_cases hpb : p < b
    · rw [Nat.blt_eq.mpr hpb, List.filter_cons, if_pos (by simp; omega), List.map_cons, List.sum_cons]
      show f p + sumLT f b t = _
      rw [ih ht]
    · rw [Bool.eq_false_iff.mpr (fun h' => hpb (Nat.blt_eq.mp h')), List.filter_cons,
        if_neg (by simp; omega)]
      have : t.filter (fun q => q < b) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      rw [this]; rfl
noncomputable def loopC (L : List ℕ) (A B : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (levels : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun r _ ih cur a0 =>
      let cur' := Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L) (dropLT (A r) cur) (Nat.ble a0 (A r))
      Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) cur')) (ih cur' (A r))) levels
theorem loopC_eq {L : List ℕ} (hL : L.Pairwise (· < ·)) {A B : ℕ → ℕ} {F : ℕ → ℕ → ℕ} :
    ∀ (levels : List ℕ) (a0 : ℕ), loopC L A B F levels (L.filter (fun p => a0 ≤ p)) a0 =
      (levels.map (fun r => ((L.filter (fun p => max (r + 1) (A r) ≤ p ∧ p < B r)).map (F r)).sum)).sum := by
  intro levels
  induction levels with
  | nil => intro _; rfl
  | cons r t ih =>
    intro a0
    have hcur : Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)) = L.filter (fun p => A r ≤ p) := by
      cases h : Nat.ble a0 (A r)
      · exact dropLT_eq hL
      · show dropLT (A r) (L.filter (fun p => a0 ≤ p)) = _
        rw [dropLT_eq (hL.filter _), List.filter_filter]
        have := Nat.le_of_ble_eq_true h
        congr 1; funext p; simp; omega
    show Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)))))
      (loopC L A B F t (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r))) (A r)) = _
    rw [hcur, ih, List.map_cons, List.sum_cons]
    show (_ : ℕ) + _ = _ + _
    congr 1
    rw [dropLT_eq (hL.filter _), sumLT_eq ((hL.filter _).filter _), List.filter_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Nat.add_eq]
    by_cases h1 : p < B r <;> by_cases h2 : r + 1 ≤ p <;> by_cases h3 : A r ≤ p <;> simp [h1, h2, h3] <;> omega
noncomputable def stepC (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := H2PackedRank.packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + H2PackedRank.atField T g (2 ^ d - 1)) % M,
   (v.2 + loopC PLy (fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
      (fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
      (fun r p => v.1 + H2PackedRank.atField T g (tt x r p - j * 2 ^ d - 1))
      (ival PB ra (rb + 1) dd).reverse PLy 0) % M)
theorem lsum_ivalA {PLy : List ℕ} (hnd : PLy.Nodup) {a b : ℕ} (f : ℕ → ℕ) :
    lsum f (ivalA (pbits PLy) a b) = ((PLy.filter (fun p => a ≤ p ∧ p < b)).map f).sum := by
  obtain ⟨h1, h2⟩ := ivalA_spec (B := pbits PLy) (a := a) (b := b)
  rw [lsum_eq, ← List.sum_toFinset f h1, ← List.sum_toFinset f (hnd.filter _)]
  congr 1; ext p
  rw [List.mem_toFinset, List.mem_toFinset, h2, testBit_pbits, List.mem_filter]
  simp only [decide_eq_true_eq]; tauto
theorem stepC_eq {x y d g M dd ra rb : ℕ} {PLe PLy : List ℕ} (hs : PLy.Pairwise (· < ·)) (v : ℕ × ℕ) (j : ℕ) :
    stepC x y d g M dd ra rb PLe PLy v j = stepI x y d g M dd ra rb PLe PLy v j := by
  have hnd : PLy.Nodup := hs.imp (fun h => ne_of_lt h)
  unfold stepC stepI
  dsimp only
  have h0 : PLy.filter (fun p => 0 ≤ p) = PLy := by rw [List.filter_eq_self]; intro p _; simp
  have key := loopC_eq hs (A := fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
    (B := fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
    (F := fun r p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))
    (ival (pbits PLy) ra (rb + 1) dd).reverse 0
  rw [h0] at key
  rw [key, List.map_reverse, List.sum_reverse, lsum_eq]
  have hm : ∀ r, lsum (fun p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g
      (tt x r p - j * 2 ^ d - 1)) (innerL x y (2 ^ d) dd (pbits PLy) j r) =
      ((PLy.filter (fun p => max (r + 1) (x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1) ≤ p ∧
        p < min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))).map (fun p => v.1 +
        H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))).sum := by
    intro r; unfold innerL; rw [lsum_ivalA hnd]
  simp only [hm]
noncomputable def stepCK (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let D := Nat.pow 2 d
  let T := H2PackedRank.packed (Nat.mul j D) d g PLe
  let jD := Nat.mul j D
  let c1 := Nat.add (Nat.mul 2 (Nat.mul (Nat.add j 1) D)) 1
  let c0 := Nat.add (Nat.mul 2 jD) 1
  (Nat.mod (Nat.add v.1 (H2PackedRank.atField T g (Nat.sub D 1))) M,
   Nat.mod (Nat.add v.2 (loopC PLy (fun r => Nat.add (Nat.div (Nat.div x r) c1) 1)
      (fun r => min (Nat.add y 1) (Nat.add (Nat.div (Nat.div x r) c0) 1))
      (fun r p => Nat.add v.1 (H2PackedRank.atField T g
        (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div (Nat.div x r) p) 1) 2) jD) 1)))
      (ival (pbits PLy) ra (Nat.add rb 1) dd).reverse PLy 0)) M)
theorem stepCK_eq (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) :
    stepCK x y d g M dd ra rb PLe PLy v j = stepC x y d g M dd ra rb PLe PLy v j := rfl
def okI (x y Re d : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (Re ≤ e.2.1) && decide (e.2.2 ≤ y) &&
  (decide (e.2.1 ≤ Re) || (decide (2 ≤ e.2.1) &&
    decide (y ≤ x / (e.2.1 - 1) / (2 * ((e.1 + 1) * 2 ^ d) + 1)))) &&
  (decide (e.2.2 = y) || decide (x / (e.2.2 + 1) / (2 * (e.1 * 2 ^ d) + 1) ≤ e.2.2 + 1))
def allOk (x y Re d : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | j0, e :: t => decide (e.1 = j0) && okI x y Re d e && allOk x y Re d (j0 + 1) t
noncomputable def runI (x y d g M dd : ℕ) (PLe PLy : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun v => v)
    (fun e _ ih v => ih (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1)) l
theorem blockI {x y Re ke d g M dd : ℕ} {PLe PLy : List ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hs : PLy.Pairwise (· < ·)) (hPLe : H2Masks.PrimeList (ke - 1) PLe)
    (hke : 3 ≤ ke) (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hy2 : y * y ≤ x) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (j0 : ℕ) (v : ℕ × ℕ), allOk x y Re d j0 l = true →
      QI x y Re ke (2 ^ d) M j0 v → QI x y Re ke (2 ^ d) M (j0 + l.length) (runI x y d g M dd PLe PLy l v) := by
  intro l
  induction l with
  | nil => intro j0 v _ h; exact h
  | cons e t ih =>
    intro j0 v hok hQ
    simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, hk⟩, ht⟩ := hok
    simp only [okI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    have hQ' : QI x y Re ke (2 ^ d) M (j0 + 1) (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1) := by
      rw [stepCK_eq, stepC_eq hs]
      subst he
      have hhi : ∀ r ∈ Sset Re y, e.2.2 < r → x / r / (2 * (e.1 * 2 ^ d) + 1) ≤ r := by
        rcases h4 with h | h
        · intro r hr hlt; simp only [Sset, mem_filter, mem_Icc] at hr; omega
        · exact hhi_of h
      exact stepI_spec hPLy hPLe hke hdg hdd h1 h2 hy2 (hlo_of h3) hhi hQ rfl
    have := ih (j0 + 1) _ ht hQ'
    rw [List.length_cons, show j0 + (t.length + 1) = j0 + 1 + t.length by omega]
    exact this
end H2Cursor
end

section
open H2Seg H2SegT H2Demo H2Masks
namespace H2FastTable
def period (p d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul p (Nat.pow 2 k)))) d
theorem period_eq (p d : ℕ) : period p d = periodic p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (period p d ||| (period p d <<< _)) = (periodic p d ||| (periodic p d <<< _))
    rw [ih]
def pattern (p S : ℕ) := Nat.xor (period p (depthOf S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def update (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (pattern p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def fold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (update A S p m) (Nat.beq (Nat.mod p 2) 1))) l
theorem fold_eq (A S : ℕ) (l : List ℕ) (m : ℕ) :
    fold A S l m = sieveSeg A S (primePats S l) m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    unfold primePats
    rw [List.filter_cons]
    cases h : Nat.beq (Nat.mod p 2) 1 with
    | false =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      exact ih _
    | true =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      change fold A S l (update A S p m) = sieveSeg A S (primePats S l) (clr A m p (depthOf S p) S)
      rw [ih]
      unfold update pattern clr cpat
      rw [period_eq]
noncomputable def table (A S : ℕ) (l : List ℕ) := fold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem table_eq (A S : ℕ) (l : List ℕ) : table A S l = segTab A S l := fold_eq .. 
end H2FastTable
end

section
open Finset
namespace H2Rank
theorem sum_rank (s : Finset ℕ) :
    2 * ∑ p ∈ s, (s.filter (· < p)).card = s.card * (s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 : ((insert a s).filter (· < a)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ p ∈ s, ((insert a s).filter (· < p)).card = (s.filter (· < p)).card := by
      intro p hp
      rw [filter_insert, if_neg (by have := hlt p hp; omega)]
    rw [sum_congr rfl h2, h1, mul_add, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h]
    · cases hc : s.card with
      | zero => omega
      | succ m => simp [Nat.succ_sub_one]; ring
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
theorem sum_pi_sub_one (y K : ℕ) :
    2 * ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      2 * ((Ico (y + 1) K).filter Nat.Prime).card * Nat.primeCounting y +
        ((Ico (y + 1) K).filter Nat.Prime).card * (((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  set s := (Ico (y + 1) K).filter Nat.Prime with hs
  have h : ∀ p ∈ s, Nat.primeCounting (p - 1) = Nat.primeCounting y + (s.filter (· < p)).card := by
    intro p hp
    simp only [hs, mem_filter, mem_Ico] at hp
    rw [pi_sub_one hp.1.1]
    congr 1
    congr 1; ext q; simp only [hs, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h, sum_add_distrib, mul_add, ← sum_rank s, sum_const, smul_eq_mul]
  ring
end H2Rank
end

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
set_option maxRecDepth 100000 in
def size2399 : (primes 2399).length = 357 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi2399 : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2399
set_option maxRecDepth 100000 in
def size22301 : (primes 22301).length = 2498 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi22301 : Nat.primeCounting 22301 = 2498 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size22301
set_option maxRecDepth 100000 in
def size31110 : (primes 31110).length = 3350 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi31110 : Nat.primeCounting 31110 = 3350 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size31110
set_option maxRecDepth 100000 in
theorem step {a t c d : ℕ} (ha : Fc 2400 a = c) (ht : t ≤ 131072)
    (hn : a+t < 16777215) (hd : d < 16777215)
    (h : (c + classSum (segTab a 131072 (primes 2399) % 2^t) 24 13 24) % 16777215 = d) :
    Fc 2400 (a+t) = d := by
  have he := Fc_seg (A := a) (k := 2400) (W := 13) (g := 24) (M := 16777215)
    (primes_ok (y := 2399) (by decide) (by decide)) (by decide) ht
    (by decide) (by decide) (by decide)
  have hb : Fc 2400 (a+t) ≤ a+t := by
    unfold Fc
    exact (card_filter_le _ _).trans_eq (card_range _)
  unfold Nat.ModEq at he
  rw [ha, Nat.mod_eq_of_lt (lt_of_le_of_lt hb hn), h] at he
  exact he
set_option maxRecDepth 100000 in
theorem fc0 : Fc 2400 0 = 0 := by simp [Fc]
set_option maxRecDepth 100000 in
def seg131072 : (0 + classSum (segTab 0 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 22644 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc131072 : Fc 2400 131072 = 22644 :=
  step (t := 131072) fc0 (by decide) (by decide) (by decide) seg131072
set_option maxRecDepth 100000 in
def seg262144 : (22644 + classSum (segTab 131072 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 43034 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc262144 : Fc 2400 262144 = 43034 :=
  step (t := 131072) fc131072 (by decide) (by decide) (by decide) seg262144
set_option maxRecDepth 100000 in
def seg393216 : (43034 + classSum (segTab 262144 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 62590 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc393216 : Fc 2400 393216 = 62590 :=
  step (t := 131072) fc262144 (by decide) (by decide) (by decide) seg393216
set_option maxRecDepth 100000 in
def seg524288 : (62590 + classSum (segTab 393216 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 81669 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc524288 : Fc 2400 524288 = 81669 :=
  step (t := 131072) fc393216 (by decide) (by decide) (by decide) seg524288
set_option maxRecDepth 100000 in
def seg655360 : (81669 + classSum (segTab 524288 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 100430 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc655360 : Fc 2400 655360 = 100430 :=
  step (t := 131072) fc524288 (by decide) (by decide) (by decide) seg655360
set_option maxRecDepth 100000 in
def seg786432 : (100430 + classSum (segTab 655360 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 118912 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc786432 : Fc 2400 786432 = 118912 :=
  step (t := 131072) fc655360 (by decide) (by decide) (by decide) seg786432
set_option maxRecDepth 100000 in
def seg917504 : (118912 + classSum (segTab 786432 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 137168 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc917504 : Fc 2400 917504 = 137168 :=
  step (t := 131072) fc786432 (by decide) (by decide) (by decide) seg917504
set_option maxRecDepth 100000 in
def seg1048576 : (137168 + classSum (segTab 917504 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 155255 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1048576 : Fc 2400 1048576 = 155255 :=
  step (t := 131072) fc917504 (by decide) (by decide) (by decide) seg1048576
set_option maxRecDepth 100000 in
def seg1179648 : (155255 + classSum (segTab 1048576 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 173158 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1179648 : Fc 2400 1179648 = 173158 :=
  step (t := 131072) fc1048576 (by decide) (by decide) (by decide) seg1179648
set_option maxRecDepth 100000 in
def seg1310720 : (173158 + classSum (segTab 1179648 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 190952 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1310720 : Fc 2400 1310720 = 190952 :=
  step (t := 131072) fc1179648 (by decide) (by decide) (by decide) seg1310720
set_option maxRecDepth 100000 in
def seg1441792 : (190952 + classSum (segTab 1310720 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 208658 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1441792 : Fc 2400 1441792 = 208658 :=
  step (t := 131072) fc1310720 (by decide) (by decide) (by decide) seg1441792
set_option maxRecDepth 100000 in
def seg1572864 : (208658 + classSum (segTab 1441792 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 226193 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1572864 : Fc 2400 1572864 = 226193 :=
  step (t := 131072) fc1441792 (by decide) (by decide) (by decide) seg1572864
set_option maxRecDepth 100000 in
def seg1665233 : (226193 + classSum (segTab 1572864 131072 (primes 2399) % 2^92369) 24 13 24) % 16777215 = 238579 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1665233 : Fc 2400 1665233 = 238579 :=
  step (t := 92369) fc1572864 (by decide) (by decide) (by decide) seg1665233
set_option maxRecDepth 100000 in
def seg1703936 : (238579 + classSum (segTab 1665233 131072 (primes 2399) % 2^38703) 24 13 24) % 16777215 = 243713 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1703936 : Fc 2400 1703936 = 243713 :=
  step (t := 38703) fc1665233 (by decide) (by decide) (by decide) seg1703936
set_option maxRecDepth 100000 in
def seg1835008 : (243713 + classSum (segTab 1703936 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 261022 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1835008 : Fc 2400 1835008 = 261022 :=
  step (t := 131072) fc1703936 (by decide) (by decide) (by decide) seg1835008
set_option maxRecDepth 100000 in
def seg1966080 : (261022 + classSum (segTab 1835008 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 278381 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1966080 : Fc 2400 1966080 = 278381 :=
  step (t := 131072) fc1835008 (by decide) (by decide) (by decide) seg1966080
set_option maxRecDepth 100000 in
def seg2097152 : (278381 + classSum (segTab 1966080 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 295591 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2097152 : Fc 2400 2097152 = 295591 :=
  step (t := 131072) fc1966080 (by decide) (by decide) (by decide) seg2097152
set_option maxRecDepth 100000 in
def seg2228224 : (295591 + classSum (segTab 2097152 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 312729 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2228224 : Fc 2400 2228224 = 312729 :=
  step (t := 131072) fc2097152 (by decide) (by decide) (by decide) seg2228224
set_option maxRecDepth 100000 in
def seg2359296 : (312729 + classSum (segTab 2228224 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 329821 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2359296 : Fc 2400 2359296 = 329821 :=
  step (t := 131072) fc2228224 (by decide) (by decide) (by decide) seg2359296
set_option maxRecDepth 100000 in
def seg2490368 : (329821 + classSum (segTab 2359296 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 346903 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2490368 : Fc 2400 2490368 = 346903 :=
  step (t := 131072) fc2359296 (by decide) (by decide) (by decide) seg2490368
set_option maxRecDepth 100000 in
def seg2621440 : (346903 + classSum (segTab 2490368 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 363839 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2621440 : Fc 2400 2621440 = 363839 :=
  step (t := 131072) fc2490368 (by decide) (by decide) (by decide) seg2621440
set_option maxRecDepth 100000 in
def seg2743635 : (363839 + classSum (segTab 2621440 131072 (primes 2399) % 2^122195) 24 13 24) % 16777215 = 379618 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2743635 : Fc 2400 2743635 = 379618 :=
  step (t := 122195) fc2621440 (by decide) (by decide) (by decide) seg2743635
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi3330466 : Nat.primeCounting 3330466 = 238935 :=
  pi_from_fc (z := 3330466) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc1665233 pi2399
set_option maxRecDepth 100000 in
theorem pi5487270 : Nat.primeCounting 5487270 = 379974 :=
  pi_from_fc (z := 5487270) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc2743635 pi2399
end H2TargetRank
end

section
open H2P2 H2TargetOrd H2TargetRank H2Primes H2Masks
namespace H2Blocks
abbrev V := ℕ × ℕ
def run (f : V → ℕ → V) (s : ℕ) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (run f s v n) (Nat.add s n)
theorem run_ind {f : V → ℕ → V} {I : ℕ → V → Prop} {s n : ℕ} {v : V}
    (h : I s v) (hf : ∀ j, j < n → ∀ u, I (s+j) u → I (s+j+1) (f u (s+j))) :
    I (s+n) (run f s v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hf n (by omega) _ (ih (fun j hj => hf j (by omega)))
noncomputable def trans (x Y K M g c kt : ℕ) : V → ℕ → V :=
  p2stepW x Y K 262144 16 g M 2400 c 512 512 7 (primes (kt-1)) (primes 2399)
end H2Blocks
end

section
open H2Grouped H2GroupedMiddle H2Pop H2P2 H2Blocks H2SegT H2Glue H2Masks
namespace H2GroupedP2
def bounded (D T t g W : ℕ) :=
  if Nat.ble t (Nat.mul g (Nat.pow 2 W)) then grouped D T t g
  else classSum (Nat.mod T (Nat.pow 2 t)) g W g
theorem bounded_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) :
    bounded (sumClasses T g W) T t g W ≡ classSum (T%2^t) g W g [MOD M] := by
  unfold bounded
  split
  · rw [sumClasses_eq]
    exact grouped_ok hg h6 hm (Nat.ble_eq.mp ‹_›)
  · rfl
noncomputable def step (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let T := H2FastTable.table A 262144 lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) A) g 16) ps)) M)
end H2GroupedP2
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo
namespace H2Wheel
def compress (t : ℕ) := Nat.sub t (Nat.div (Nat.add t 1) 3)
def val (i : ℕ) := 3*i+1+i%2
def seed (p : ℕ) :=
  Nat.lor (Nat.pow 2 (compress (Nat.div p 2))) (Nat.pow 2 (compress (Nat.div (Nat.mul 5 p) 2)))
def tile (P d base : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) base
  (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul P (Nat.pow 2 k)))) d
def pattern (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthOf C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
noncomputable def wheelTable (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
noncomputable def eval (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTable a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
end H2Wheel
end

section
open Finset hiding val
open H2Wheel H2Count H2Pop H2SegT H2Masks
namespace H2WheelProof
theorem val_eq (c : ℕ) : val c = 3 * c + 1 + c % 2 := rfl
theorem compress_eq (t : ℕ) : compress t = t - (t + 1) / 3 := rfl
theorem val_odd (c : ℕ) : val c % 2 = 1 := by rw [val_eq]; omega
theorem val_three (c : ℕ) : val c % 3 ≠ 0 := by rw [val_eq]; omega
theorem val_inj {a b : ℕ} (h : val a = val b) : a = b := by rw [val_eq, val_eq] at h; omega
theorem val_shift (r q p : ℕ) : val (r + 2 * p * q) = val r + 6 * p * q := by
  rw [val_eq, val_eq]
  have : (r + 2 * p * q) % 2 = r % 2 := by
    rw [show r + 2 * p * q = r + 2 * (p * q) by ring]; omega
  rw [this]; ring
theorem val_compress {i : ℕ} (h : i % 3 ≠ 1) : val (compress i) = 2 * i + 1 := by
  rw [val_eq, compress_eq]; omega
theorem compress_val (c : ℕ) : compress ((val c - 1) / 2) = c ∧ ((val c - 1) / 2) % 3 ≠ 1 ∧
    2 * ((val c - 1) / 2) + 1 = val c := by
  rw [val_eq, compress_eq]; omega
theorem compress_mono {a b : ℕ} (h : a ≤ b) : compress a ≤ compress b := by
  rw [compress_eq, compress_eq]; omega
theorem compress_lt_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress i < compress j ↔ i < j := by
  rw [compress_eq, compress_eq]; omega
theorem le_compress_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress j ≤ compress i ↔ j ≤ i := by
  rw [compress_eq, compress_eq]; omega
theorem seed_pos (p : ℕ) (hp : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    val (compress (p / 2)) = p ∧ val (compress (5 * p / 2)) = 5 * p := by
  constructor
  · rw [val_compress (by omega)]; omega
  · rw [val_compress (by omega)]; omega
theorem seeds_lt (p : ℕ) (h5 : 5 ≤ p) : compress (p / 2) < 2 * p ∧ compress (5 * p / 2) < 2 * p := by
  rw [compress_eq, compress_eq]; omega
theorem dvd_val_iff {p c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p ∣ val c ↔ (c % (2 * p) = compress (p / 2) ∨ c % (2 * p) = compress (5 * p / 2)) := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨e1, e5⟩ := seed_pos p hodd h3
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  set r := c % (2 * p)
  have hc : c = r + 2 * p * (c / (2 * p)) := (Nat.mod_add_div c (2 * p)).symm
  have hr : r < 2 * p := Nat.mod_lt _ (by omega)
  have hv : val c = val r + 6 * p * (c / (2 * p)) := by
    have := val_shift r (c / (2 * p)) p; rw [← hc] at this; exact this
  rw [hv]
  have hdvd : p ∣ val r + 6 * p * (c / (2 * p)) ↔ p ∣ val r :=
    Nat.dvd_add_left (Dvd.intro (6 * (c / (2 * p))) (by ring))
  rw [hdvd]
  constructor
  · rintro ⟨m, hm⟩
    have hvr : val r < 6 * p + 2 := by rw [val_eq]; omega
    have hm6 : m < 7 := by nlinarith
    have hmo : m % 2 = 1 := by
      have := val_odd r; rw [hm] at this
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk; exfalso; rw [show p * (k + k) = 2 * (p * k) by ring] at this; omega
      · omega
    have hm3 : m % 3 ≠ 0 := by
      intro h0
      have := val_three r; rw [hm] at this
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [show p * (3 * k) = 3 * (p * k) by ring] at this; omega
    have : m = 1 ∨ m = 5 := by omega
    rcases this with rfl | rfl
    · left; apply val_inj; rw [e1, hm]; ring
    · right; apply val_inj; rw [e5, hm]; ring
  · rintro (h | h)
    · rw [h, e1]
    · rw [h, e5]; exact Dvd.intro_left 5 rfl
theorem testBit_tile {P base : ℕ} (hP : 0 < P) (hb : base < 2 ^ P) (d k : ℕ) :
    (tile P d base).testBit k = (decide (k < P * 2 ^ d) && base.testBit (k % P)) := by
  induction d generalizing k with
  | zero =>
    show base.testBit k = _
    simp only [pow_zero, Nat.mul_one]
    by_cases h : k < P
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, decide_false, Bool.false_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | succ d ih =>
    show (tile P d base ||| (tile P d base <<< (P * 2 ^ d))).testBit k = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have hdouble : P * 2 ^ (d + 1) = P * 2 ^ d + P * 2 ^ d := by rw [pow_succ]; ring
    have hdv : (P * 2 ^ d) % P = 0 := by simp
    by_cases hk : k < P * 2 ^ d
    · have : ¬ P * 2 ^ d ≤ k := by omega
      simp [hk, this, show k < P * 2 ^ (d + 1) by omega]
    · have hle : P * 2 ^ d ≤ k := by omega
      have hmod : (k - P * 2 ^ d) % P = k % P := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_mod, hdv, Nat.add_zero, Nat.mod_mod]
      have hiff : (k - P * 2 ^ d < P * 2 ^ d) ↔ k < P * 2 ^ (d + 1) := by omega
      simp [hk, hle, hmod, hiff]
theorem testBit_seed {p j : ℕ} : (seed p).testBit j = (decide (j = compress (p / 2)) || decide (j = compress (5 * p / 2))) := by
  show (2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]
theorem seed_lt {p : ℕ} (h5 : 5 ≤ p) : seed p < 2 ^ (2 * p) := by
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  show 2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2) < _
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) l1) (Nat.pow_lt_pow_right (by norm_num) l5)
theorem testBit_pattern {p C k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : k < C + 2 * p) :
    (pattern p C).testBit k = decide (¬ p ∣ val k) := by
  have hP : 0 < 2 * p := by omega
  have hdep : C + 2 * p ≤ 2 * p * 2 ^ H2Demo.depthOf C (2 * p) :=
    (Nat.lt_mul_div_succ (C + 2 * p) hP).le.trans
      (Nat.mul_le_mul_left _ (@Nat.lt_log2_self ((C + 2 * p) / (2 * p))))
  show (tile (2 * p) (H2Demo.depthOf C (2 * p)) (seed p) ^^^ (2 ^ (C + 2 * p) - 1)).testBit k = _
  rw [Nat.testBit_xor, testBit_tile hP (seed_lt h5), Nat.testBit_two_pow_sub_one, testBit_seed]
  simp only [dvd_val_iff hp h5]
  simp only [show k < 2 * p * 2 ^ H2Demo.depthOf C (2 * p) by omega, hk, decide_true, Bool.true_and]
  cases h1 : decide (k % (2 * p) = compress (p / 2)) <;> cases h2 : decide (k % (2 * p) = compress (5 * p / 2)) <;>
    simp_all
noncomputable def wfold (a C : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p))) l
theorem wheelTable_eq (a C len : ℕ) (l : List ℕ) :
    wheelTable a C len l = wfold a C l (Nat.sub (Nat.pow 2 len) 1) := rfl
theorem testBit_wfold {a C j : ℕ} (hj : j < C) : ∀ (l : List ℕ) (T : ℕ), (∀ p ∈ l, p.Prime) →
    ((wfold a C l T).testBit j = true ↔ (T.testBit j = true ∧ ∀ p ∈ l, 5 ≤ p → ¬ p ∣ val (a + j))) := by
  intro l
  induction l with
  | nil => intro T _; simp [wfold]
  | cons p t ih =>
    intro T hl
    have hp := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    show (wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p))).testBit j = true ↔ _
    by_cases h5 : 5 ≤ p
    · rw [Nat.ble_eq.mpr h5, ih _ ht]
      have hb : (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))).testBit j =
          (T.testBit j && decide (¬ p ∣ val (a + j))) := by
        show (T &&& (pattern p C >>> (a % (2 * p)))).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_shiftRight,
          testBit_pattern hp h5 (by have := Nat.mod_lt a (show 0 < 2 * p by omega); omega)]
        congr 2
        apply propext
        rw [dvd_val_iff hp h5, dvd_val_iff hp h5]
        rw [show (a % (2 * p) + j) % (2 * p) = (a + j) % (2 * p) by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
      rw [hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun _ => h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2 h5⟩, h3⟩
    · rw [Bool.eq_false_iff.mpr (fun h => h5 (Nat.ble_eq.mp h)), ih _ ht]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => absurd h h5, h3⟩
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
theorem surv_iff_wheel {kt n : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    Surv kt n ↔ ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ n := by
  constructor
  · intro h p hp _ hd
    obtain ⟨hpr, hpk⟩ := (hPL.mem p).mp hp
    exact h p (by omega) hpr.two_le hd
  · intro h m hm hm2 hd
    have hq := Nat.minFac_prime (show m ≠ 1 by omega)
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hd
    have hq2 : m.minFac ≠ 2 := by intro he; rw [he] at hqn; omega
    have hq3 : m.minFac ≠ 3 := by intro he; rw [he] at hqn; omega
    have hq5 : 5 ≤ m.minFac := by
      have := hq.two_le
      rcases (show m.minFac = 4 ∨ 5 ≤ m.minFac by omega) with h4 | h4
      · exact absurd (h4 ▸ hq) (by decide)
      · exact h4
    exact h _ ((hPL.mem _).mpr ⟨hq, by omega⟩) hq5 hqn
theorem wfold_le (a C : ℕ) : ∀ (l : List ℕ) (T : ℕ), wfold a C l T ≤ T := by
  intro l; induction l with
  | nil => intro T; exact le_rfl
  | cons p t ih =>
    intro T
    show wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p)) ≤ T
    cases Nat.ble 5 p
    · exact ih T
    · exact le_trans (ih _) Nat.and_le_left
theorem wheel_count {A t len C kt N : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hlen : compress (A + t) - compress A ≤ len) (hC : len ≤ C) :
    cntBits (wheelTable (compress A) C len lt % 2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card ∨
    N < compress (A + t) - compress A := by
  by_cases hN : N < compress (A + t) - compress A
  · exact Or.inr hN
  left
  set a := compress A
  set t' := compress (A + t) - a
  have hprime : ∀ p ∈ lt, p.Prime := fun p hp => ((hPL.mem p).mp hp).1
  have hbit : ∀ j, j < t' → ((wheelTable a C len lt).testBit j = true ↔
      ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ val (a + j)) := by
    intro j hj
    rw [wheelTable_eq, testBit_wfold (by omega) lt _ hprime]
    show (2 ^ len - 1).testBit j = true ∧ _ ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq, show j < len by omega, true_and]
  symm
  unfold cntBits
  apply card_bij (fun i _ => compress i - a)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, hs⟩ := hi
    have hi3 : i % 3 ≠ 1 := by
      intro h; exact hs 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have hca : a ≤ compress i := compress_mono h1
    have hlt : compress i < compress (A + t) := (compress_lt_iff hi3).mpr h2
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, (hbit _ (by omega)).mpr ?_⟩
    rw [show a + (compress i - a) = compress i by omega, val_compress hi3]
    exact (surv_iff_wheel hPL hk (by omega) (by omega)).mp hs
  · intro i1 h1 i2 h2 h
    simp only [mem_filter, mem_Ico] at h1 h2
    have e1 : i1 % 3 ≠ 1 := by
      intro h; exact h1.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have e2 : i2 % 3 ≠ 1 := by
      intro h; exact h2.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have m1 := compress_mono h1.1.1; have m2 := compress_mono h2.1.1
    have : compress i1 = compress i2 := by omega
    have v := congrArg val this
    rw [val_compress e1, val_compress e2] at v
    omega
  · intro j hj
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨_, hjt, hb⟩ := hj
    obtain ⟨hc, hi3, hv⟩ := compress_val (a + j)
    set i := (val (a + j) - 1) / 2
    refine ⟨i, ?_, by rw [hc]; omega⟩
    simp only [mem_filter, mem_Ico]
    have hlo : A ≤ i := (le_compress_iff hi3).mp (by rw [hc]; omega)
    have hhi : i < A + t := (compress_lt_iff hi3).mp (by rw [hc]; omega)
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [hv]
    exact (surv_iff_wheel hPL hk (val_odd _) (val_three _)).mpr ((hbit j hjt).mp hb)
theorem wheelTable_lt (a C len : ℕ) (l : List ℕ) : wheelTable a C len l < 2 ^ len := by
  rw [wheelTable_eq]
  have := wfold_le a C l (Nat.sub (Nat.pow 2 len) 1)
  have h : Nat.sub (Nat.pow 2 len) 1 < 2 ^ len := by
    show 2 ^ len - 1 < 2 ^ len; have : 0 < 2 ^ len := by positivity
    omega
  omega
theorem cnt_mod_big {s n m N : ℕ} (hs : s < 2 ^ n) (hm : n ≤ m) : cntBits (s % 2 ^ m) N = cntBits s N := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hm))]
theorem prefix_same {A kt N S C : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hN : S ≤ N) (hlen : compress (A + S) - compress A ≤ C) (hNl : compress (A + S) - compress A ≤ N) (tg : ℕ) :
    cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress tg - compress A)) N =
      cntBits (segTab A S lt % 2 ^ (tg - A)) N := by
  have hseg (t : ℕ) (ht : t ≤ S) : cntBits (segTab A S lt % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card :=
    seg_count (by omega) ht primePats_valid (primePats_complete hPL (by omega)) N (by omega)
  have hwh (t : ℕ) (ht : t ≤ S) :
      cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card := by
    have hl : compress (A + t) - compress A ≤ compress (A + S) - compress A := by
      have := compress_mono (show A + t ≤ A + S by omega); omega
    rcases wheel_count (N := N) hPL hk hl hlen with h | h
    · exact h
    · exfalso; have := compress_mono (show A + t ≤ A + S by omega); omega
  by_cases h1 : tg ≤ A
  · have : compress tg - compress A = 0 := by have := compress_mono h1; omega
    rw [this, show tg - A = 0 by omega]
    simp [cntBits, Nat.mod_one]
  · by_cases h2 : tg ≤ A + S
    · have := hwh (tg - A) (by omega)
      rw [show A + (tg - A) = tg by omega] at this
      rw [this, hseg _ (by omega), show A + (tg - A) = tg by omega]
    · have hw := hwh S le_rfl
      have hs := hseg S le_rfl
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) (by have := compress_mono (show A + S ≤ tg by omega); omega)]
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) (by omega)]
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) le_rfl] at hw
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) le_rfl] at hs
      rw [hw, hs]
theorem eval_eq {x Y K M g c kt : ℕ} {lt lp : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2 ^ g ≡ 1 [MOD M]) (v : H2Blocks.V) (s : ℕ) :
    eval x Y K M g c lt lp v s = H2P2.p2step x Y K 262144 16 g M 2400 c lt lp v s := by
  have hN : 262144 ≤ g * 2 ^ 16 := by norm_num; omega
  set A := s * 262144
  have hcs : ∀ T, classSum T g 16 g ≡ cntBits T (g * 2 ^ 16) [MOD M] := fun T =>
    classSum_count (by omega) hm
  have key : ∀ tg, classSum (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt %
      2 ^ (compress tg - compress A)) g 16 g ≡ classSum (segTab A 262144 lt % 2 ^ (tg - A)) g 16 g [MOD M] := by
    intro tg
    refine (hcs _).trans ?_
    rw [prefix_same hPL hk hN (by rw [compress_eq, compress_eq]; omega) (by rw [compress_eq, compress_eq]; omega) tg]
    exact (hcs _).symm
  have hfull : H2GroupedMiddle.sumClasses (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt) g 16 ≡
      classSum (segTab A 262144 lt) g 16 g [MOD M] := by
    rw [H2GroupedMiddle.sumClasses_eq]
    have := key (A + 262144)
    rw [Nat.mod_eq_of_lt (wheelTable_lt _ _ _ _), show A + 262144 - A = 262144 by omega,
      Nat.mod_eq_of_lt (H2P2.segTab_lt _ _ _)] at this
    exact this
  unfold eval H2P2.p2step
  apply Prod.ext
  · exact Nat.ModEq.add_left _ hfull
  · show (_ + _ + _) % M = (_ + _ + _) % M
    have h1 := hfull
    refine Nat.ModEq.add (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.ModEq.add_right _ ?_))) ?_
    · exact Nat.ModEq.refl _
    · apply H2P2.lsum_modEq
      intro p _
      refine (H2GroupedP2.bounded_ok (by omega) h6 hm).trans ?_
      exact key _
end H2WheelProof
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo H2Wheel H2FastMid H2FastLog
open H2Primes H2Enum H2Masks
namespace H2WheelF
def patternF (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthF C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
theorem patternF_fun : patternF = pattern := by
  funext p C; simp only [patternF, depthF_fun]; rfl
noncomputable def wheelTableF (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (patternF p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
theorem wheelTableF_fun : wheelTableF = wheelTable := by
  funext a C len l; simp only [wheelTableF, patternF_fun]; rfl
def tpat (p S : ℕ) := Nat.xor (periodicF p (depthF S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def tupdate (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (tpat p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def tfold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (tupdate A S p m) (Nat.beq (Nat.mod p 2) 1))) l
noncomputable def ttable (A S : ℕ) (l : List ℕ) := tfold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem period_fun : H2FastTable.period = H2Seg.periodic := by
  funext p d; exact H2FastTable.period_eq p d
theorem ttable_fun : ttable = H2FastTable.table := by
  funext A S l
  simp only [ttable, tfold, tupdate, tpat, periodicF_fun, depthF_fun, H2FastTable.table,
    H2FastTable.fold, H2FastTable.update, H2FastTable.pattern, period_fun]
noncomputable def primesSegF (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (ttable (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSegF_fun : primesSegF = primesSeg := by
  funext S k a b d PL
  simp only [primesSegF, ttable_fun, H2FastTable.table_eq]; rfl
noncomputable def p2listF (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (flog len) 1
  primesSegF (Nat.pow 2 dp) kp a b dp PLp
theorem p2listF_fun : p2listF = p2list := by
  funext x Y K S kp s PLp z; simp only [p2listF, flog_fun, primesSegF_fun]; rfl
noncomputable def evalF (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTableF a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClassesF T g 16
  let ps := p2listF x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
theorem evalF_fun : evalF = eval := by
  funext x Y K M g c lt lp v s
  simp only [evalF, eval, wheelTableF_fun, sumClassesF_fun, p2listF_fun]
theorem run_okFL {x Y K M g c kt s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList 2399 lp)
    (hk : 5 ≤ kt) (hY : 2400 ≤ Y) (hK : K ≤ 2400^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M])
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (evalF x Y K M g c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [evalF_fun] at hv
  rw [← hv]
  apply run_ind hu
  intro j hj w hw
  rw [H2WheelProof.eval_eq ht hk hg h6 hm]
  apply p2_step (kt := kt) ht (by omega) (by omega) (by decide) (by omega) (by omega) hm hp (by decide)
    hY hK hc hx hxK hw _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
def filt (k : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p _ ih => Bool.rec ih (p :: ih) (Nat.blt p k)) l
theorem filt_eq (k : ℕ) (l : List ℕ) : filt k l = l.filter (fun p => decide (p < k)) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    show Bool.rec (motive := fun _ => List ℕ) (filt k t) (p :: filt k t) (Nat.blt p k) = _
    rw [ih, List.filter_cons]
    by_cases h : p < k
    · simp [h, Nat.blt_eq.mpr h]
    · have : Nat.blt p k = false := by
        cases hb : Nat.blt p k
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h
      simp [h, this]
theorem filt_ok {y k : ℕ} {l : List ℕ} (hl : PrimeList y l) (hk : k - 1 ≤ y) (k1 : 1 ≤ k) :
    PrimeList (k-1) (filt k l) := by
  rw [filt_eq]
  refine ⟨hl.nodup.filter _, fun p => ?_⟩
  rw [List.mem_filter, hl.mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
end H2WheelF
end

section
open H2WheelF H2Masks H2TargetOrd
namespace H2FL
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 31110 := by decide +kernel
theorem FLok : PrimeList 31110 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq, FL_eq]; exact sorted31110.filter _
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev C := QI 11092009835083 22301 1825 2400 (2^10) 9
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advance (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : C a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 11092009835083 22301 1825 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 11092009835083 22301 10 11 9 15 (filt 2400 FL) (filt 22302 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : C b v := by
  have hh := blockI (Re := 1825) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 22302) (by decide) (by decide)) (sortedF 22302) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
abbrev q12 : C 12 (2,5) := advance 0 12 (0,0) (2,5) [(0,22302,22301),(1,22302,22301),(2,22302,22301),(3,22302,22301),(4,22302,22301),(5,22302,22301),(6,22302,22301),(7,22302,22301),(8,22302,22301),(9,22302,22301),(10,22078,22301),(11,20238,22188)] q0
abbrev q13 : C 13 (6,6) := advance 12 13 (2,5) (6,6) [(12,18681,21243)] q12
abbrev q14 : C 14 (5,6) := advance 13 14 (6,6) (5,6) [(13,17347,20410)] q13
abbrev q15 : C 15 (6,4) := advance 14 15 (5,6) (6,4) [(14,16191,19667)] q14
abbrev q16 : C 16 (6,6) := advance 15 16 (6,4) (6,6) [(15,15179,19000)] q15
abbrev q17 : C 17 (3,1) := advance 16 17 (6,6) (3,1) [(16,14286,18397)] q16
abbrev q18 : C 18 (6,2) := advance 17 18 (3,1) (6,2) [(17,13492,17848)] q17
abbrev q19 : C 19 (7,7) := advance 18 19 (6,2) (7,7) [(18,12782,17345)] q18
abbrev q20 : C 20 (8,2) := advance 19 20 (7,7) (8,2) [(19,12143,16882)] q19
abbrev q21 : C 21 (8,6) := advance 20 21 (8,2) (8,6) [(20,11565,16455)] q20
abbrev q22 : C 22 (2,4) := advance 21 22 (8,6) (2,4) [(21,11039,16058)] q21
abbrev q23 : C 23 (2,6) := advance 22 23 (2,4) (2,6) [(22,10559,15689)] q22
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q24 : C 24 (6,2) := advance 23 24 (2,6) (6,2) [(23,10119,15344)] q23
abbrev q25 : C 25 (5,3) := advance 24 25 (6,2) (5,3) [(24,9715,15021)] q24
abbrev q26 : C 26 (0,4) := advance 25 26 (5,3) (0,4) [(25,9341,14718)] q25
abbrev q27 : C 27 (4,3) := advance 26 27 (0,4) (4,3) [(26,8995,14432)] q26
abbrev q28 : C 28 (4,4) := advance 27 28 (4,3) (4,4) [(27,8674,14162)] q27
abbrev q29 : C 29 (4,1) := advance 28 29 (4,4) (4,1) [(28,8375,13907)] q28
abbrev q30 : C 30 (0,2) := advance 29 30 (4,1) (0,2) [(29,8096,13665)] q29
abbrev q31 : C 31 (4,6) := advance 30 31 (0,2) (4,6) [(30,7835,13435)] q30
abbrev q32 : C 32 (3,7) := advance 31 32 (4,6) (3,7) [(31,7590,13217)] q31
abbrev q33 : C 33 (6,2) := advance 32 33 (3,7) (6,2) [(32,7360,13009)] q32
abbrev q34 : C 34 (7,5) := advance 33 34 (6,2) (7,5) [(33,7143,12810)] q33
abbrev q35 : C 35 (7,0) := advance 34 35 (7,5) (7,0) [(34,6939,12620)] q34
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q36 : C 36 (4,6) := advance 35 36 (7,0) (4,6) [(35,6747,12439)] q35
abbrev q37 : C 37 (8,2) := advance 36 37 (4,6) (8,2) [(36,6564,12265)] q36
abbrev q38 : C 38 (3,2) := advance 37 38 (8,2) (3,2) [(37,6391,12098)] q37
abbrev q39 : C 39 (7,7) := advance 38 39 (3,2) (7,7) [(38,6228,11937)] q38
abbrev q40 : C 40 (3,3) := advance 39 40 (7,7) (3,3) [(39,6072,11783)] q39
abbrev q41 : C 41 (1,3) := advance 40 41 (3,3) (1,3) [(40,5924,11635)] q40
abbrev q42 : C 42 (6,3) := advance 41 42 (1,3) (6,3) [(41,5783,11492)] q41
abbrev q43 : C 43 (2,0) := advance 42 43 (6,3) (2,0) [(42,5648,11355)] q42
abbrev q44 : C 44 (1,0) := advance 43 44 (2,0) (1,0) [(43,5520,11222)] q43
abbrev q45 : C 45 (2,6) := advance 44 45 (1,0) (2,6) [(44,5397,11094)] q44
abbrev q46 : C 46 (1,2) := advance 45 46 (2,6) (1,2) [(45,5280,10970)] q45
abbrev q47 : C 47 (5,6) := advance 46 47 (1,2) (5,6) [(46,5168,10850)] q46
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q48 : C 48 (2,0) := advance 47 48 (5,6) (2,0) [(47,5060,10734)] q47
abbrev q49 : C 49 (1,3) := advance 48 49 (2,0) (1,3) [(48,4957,10621)] q48
abbrev q50 : C 50 (8,5) := advance 49 50 (1,3) (8,5) [(49,4858,10512)] q49
abbrev q51 : C 51 (3,7) := advance 50 51 (8,5) (3,7) [(50,4762,10407)] q50
abbrev q52 : C 52 (3,8) := advance 51 52 (3,7) (3,8) [(51,4671,10304)] q51
abbrev q53 : C 53 (5,3) := advance 52 53 (3,8) (5,3) [(52,4583,10205)] q52
abbrev q54 : C 54 (0,1) := advance 53 54 (5,3) (0,1) [(53,4498,10108)] q53
abbrev q55 : C 55 (4,3) := advance 54 55 (0,1) (4,3) [(54,4416,10014)] q54
abbrev q56 : C 56 (5,2) := advance 55 56 (4,3) (5,2) [(55,4337,9922)] q55
abbrev q57 : C 57 (0,6) := advance 56 57 (5,2) (0,6) [(56,4261,9833)] q56
abbrev q58 : C 58 (4,7) := advance 57 58 (0,6) (4,7) [(57,4188,9747)] q57
abbrev q59 : C 59 (8,0) := advance 58 59 (4,7) (8,0) [(58,4117,9662)] q58
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q60 : C 60 (2,7) := advance 59 60 (8,0) (2,7) [(59,4048,9580)] q59
abbrev q62 : C 62 (6,2) := advance 60 62 (2,7) (6,2) [(60,3982,9500),(61,3918,9422)] q60
abbrev q64 : C 64 (6,1) := advance 62 64 (6,2) (6,1) [(62,3855,9345),(63,3795,9271)] q62
abbrev q66 : C 66 (2,5) := advance 64 66 (6,1) (2,5) [(64,3737,9198),(65,3680,9127)] q64
abbrev q68 : C 68 (3,4) := advance 66 68 (2,5) (3,4) [(66,3625,9058),(67,3572,8990)] q66
abbrev q70 : C 70 (0,6) := advance 68 70 (3,4) (0,6) [(68,3520,8924),(69,3470,8859)] q68
abbrev q72 : C 72 (0,5) := advance 70 72 (0,6) (0,5) [(70,3421,8795),(71,3374,8733)] q70
abbrev q74 : C 74 (0,1) := advance 72 74 (0,5) (0,1) [(72,3327,8672),(73,3282,8612)] q72
abbrev q76 : C 76 (3,8) := advance 74 76 (0,1) (3,8) [(74,3239,8554),(75,3196,8497)] q74
abbrev q78 : C 78 (5,8) := advance 76 78 (3,8) (5,8) [(76,3155,8441),(77,3114,8386)] q76
abbrev q80 : C 80 (0,6) := advance 78 80 (5,8) (0,6) [(78,3075,8332),(79,3036,8279)] q78
abbrev q83 : C 83 (1,3) := advance 80 83 (0,6) (1,3) [(80,2999,8227),(81,2962,8176),(82,2927,8126)] q80
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q86 : C 86 (5,7) := advance 83 86 (1,3) (5,7) [(83,2892,8077),(84,2858,8029),(85,2824,7981)] q83
abbrev q89 : C 89 (8,7) := advance 86 89 (5,7) (8,7) [(86,2792,7935),(87,2760,7889),(88,2729,7844)] q86
abbrev q92 : C 92 (8,4) := advance 89 92 (8,7) (8,4) [(89,2699,7800),(90,2669,7756),(91,2640,7714)] q89
abbrev q95 : C 95 (8,3) := advance 92 95 (8,4) (8,3) [(92,2612,7672),(93,2584,7630),(94,2557,7590)] q92
abbrev q98 : C 98 (6,6) := advance 95 98 (8,3) (6,6) [(95,2530,7550),(96,2504,7510),(97,2479,7471)] q95
abbrev q102 : C 102 (3,7) := advance 98 102 (6,6) (3,7) [(98,2454,7433),(99,2429,7395),(100,2405,7358),(101,2381,7322)] q98
abbrev q106 : C 106 (6,1) := advance 102 106 (3,7) (6,1) [(102,2358,7286),(103,2336,7250),(104,2313,7215),(105,2292,7181)] q102
abbrev q110 : C 110 (4,0) := advance 106 110 (6,1) (4,0) [(106,2270,7147),(107,2249,7114),(108,2229,7081),(109,2208,7048)] q106
abbrev q114 : C 114 (4,2) := advance 110 114 (4,0) (4,2) [(110,2188,7016),(111,2169,6984),(112,2150,6953),(113,2131,6922)] q110
abbrev q118 : C 118 (6,4) := advance 114 118 (4,2) (6,4) [(114,2112,6892),(115,2094,6862),(116,2076,6832),(117,2059,6803)] q114
abbrev q123 : C 123 (6,8) := advance 118 123 (6,4) (6,8) [(118,2041,6774),(119,2024,6745),(120,2008,6717),(121,1991,6689),(122,1975,6662)] q118
abbrev q128 : C 128 (0,7) := advance 123 128 (6,8) (0,7) [(123,1959,6635),(124,1943,6608),(125,1928,6581),(126,1913,6555),(127,1898,6529)] q123
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q133 : C 133 (4,5) := advance 128 133 (0,7) (4,5) [(128,1883,6504),(129,1869,6479),(130,1854,6454),(131,1840,6429),(132,1827,6404)] q128
abbrev q139 : C 139 (3,1) := advance 133 139 (4,5) (3,1) [(133,1825,6380),(134,1825,6357),(135,1825,6333),(136,1825,6310),(137,1825,6287),(138,1825,6264)] q133
abbrev q146 : C 146 (3,0) := advance 139 146 (3,1) (3,0) [(139,1825,6241),(140,1825,6219),(141,1825,6197),(142,1825,6175),(143,1825,6153),(144,1825,6132),(145,1825,6111)] q139
abbrev q154 : C 154 (2,0) := advance 146 154 (3,0) (2,0) [(146,1825,6090),(147,1825,6069),(148,1825,6048),(149,1825,6028),(150,1825,6008),(151,1825,5988),(152,1825,5968),(153,1825,5949)] q146
abbrev q163 : C 163 (3,3) := advance 154 163 (2,0) (3,3) [(154,1825,5929),(155,1825,5910),(156,1825,5891),(157,1825,5872),(158,1825,5854),(159,1825,5835),(160,1825,5817),(161,1825,5799),(162,1825,5781)] q154
abbrev q173 : C 173 (0,2) := advance 163 173 (3,3) (0,2) [(163,1825,5763),(164,1825,5746),(165,1825,5728),(166,1825,5711),(167,1825,5694),(168,1825,5677),(169,1825,5660),(170,1825,5643),(171,1825,5627),(172,1825,5610)] q163
abbrev q185 : C 185 (8,5) := advance 173 185 (0,2) (8,5) [(173,1825,5594),(174,1825,5578),(175,1825,5562),(176,1825,5546),(177,1825,5531),(178,1825,5515),(179,1825,5500),(180,1825,5484),(181,1825,5469),(182,1825,5454),(183,1825,5439),(184,1825,5424)] q173
abbrev q199 : C 199 (2,7) := advance 185 199 (8,5) (2,7) [(185,1825,5410),(186,1825,5395),(187,1825,5381),(188,1825,5366),(189,1825,5352),(190,1825,5338),(191,1825,5324),(192,1825,5310),(193,1825,5296),(194,1825,5283),(195,1825,5269),(196,1825,5256),(197,1825,5242),(198,1825,5229)] q185
abbrev q216 : C 216 (5,7) := advance 199 216 (2,7) (5,7) [(199,1825,5216),(200,1825,5203),(201,1825,5190),(202,1825,5177),(203,1825,5164),(204,1825,5152),(205,1825,5139),(206,1825,5127),(207,1825,5114),(208,1825,5102),(209,1825,5090),(210,1825,5077),(211,1825,5065),(212,1825,5053),(213,1825,5042),(214,1825,5030),(215,1825,5018)] q199
abbrev q237 : C 237 (0,0) := advance 216 237 (5,7) (0,0) [(216,1825,5006),(217,1825,4995),(218,1825,4983),(219,1825,4972),(220,1825,4961),(221,1825,4949),(222,1825,4938),(223,1825,4927),(224,1825,4916),(225,1825,4905),(226,1825,4894),(227,1825,4884),(228,1825,4873),(229,1825,4862),(230,1825,4852),(231,1825,4841),(232,1825,4831),(233,1825,4820),(234,1825,4810),(235,1825,4800),(236,1825,4790)] q216
abbrev q263 : C 263 (0,4) := advance 237 263 (0,0) (0,4) [(237,1825,4779),(238,1825,4769),(239,1825,4759),(240,1825,4749),(241,1825,4740),(242,1825,4730),(243,1825,4720),(244,1825,4710),(245,1825,4701),(246,1825,4691),(247,1825,4682),(248,1825,4672),(249,1825,4663),(250,1825,4653),(251,1825,4644),(252,1825,4635),(253,1825,4626),(254,1825,4617),(255,1825,4608),(256,1825,4599),(257,1825,4590),(258,1825,4581),(259,1825,4572),(260,1825,4563),(261,1825,4554),(262,1825,4546)] q237
abbrev q298 : C 298 (4,8) := advance 263 298 (0,4) (4,8) [(263,1825,4537),(264,1825,4528),(265,1825,4520),(266,1825,4511),(267,1825,4503),(268,1825,4494),(269,1825,4486),(270,1825,4478),(271,1825,4469),(272,1825,4461),(273,1825,4453),(274,1825,4445),(275,1825,4437),(276,1825,4429),(277,1825,4421),(278,1825,4413),(279,1825,4405),(280,1825,4397),(281,1825,4389),(282,1825,4381),(283,1825,4374),(284,1825,4366),(285,1825,4358),(286,1825,4351),(287,1825,4343),(288,1825,4336),(289,1825,4328),(290,1825,4321),(291,1825,4313),(292,1825,4306),(293,1825,4298),(294,1825,4291),(295,1825,4284),(296,1825,4277),(297,1825,4269)] q263
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q346 : C 346 (5,4) := advance 298 346 (4,8) (5,4) [(298,1825,4262),(299,1825,4255),(300,1825,4248),(301,1825,4241),(302,1825,4234),(303,1825,4227),(304,1825,4220),(305,1825,4213),(306,1825,4206),(307,1825,4199),(308,1825,4192),(309,1825,4186),(310,1825,4179),(311,1825,4172),(312,1825,4165),(313,1825,4159),(314,1825,4152),(315,1825,4146),(316,1825,4139),(317,1825,4132),(318,1825,4126),(319,1825,4119),(320,1825,4113),(321,1825,4107),(322,1825,4100),(323,1825,4094),(324,1825,4088),(325,1825,4081),(326,1825,4075),(327,1825,4069),(328,1825,4063),(329,1825,4056),(330,1825,4050),(331,1825,4044),(332,1825,4038),(333,1825,4032),(334,1825,4026),(335,1825,4020),(336,1825,4014),(337,1825,4008),(338,1825,4002),(339,1825,3996),(340,1825,3990),(341,1825,3984),(342,1825,3978),(343,1825,3973),(344,1825,3967),(345,1825,3961)] q298
abbrev q394 : C 394 (5,5) := advance 346 394 (5,4) (5,5) [(346,1825,3955),(347,1825,3950),(348,1825,3944),(349,1825,3938),(350,1825,3933),(351,1825,3927),(352,1825,3922),(353,1825,3916),(354,1825,3910),(355,1825,3905),(356,1825,3899),(357,1825,3894),(358,1825,3889),(359,1825,3883),(360,1825,3878),(361,1825,3872),(362,1825,3867),(363,1825,3862),(364,1825,3856),(365,1825,3851),(366,1825,3846),(367,1825,3841),(368,1825,3835),(369,1825,3830),(370,1825,3825),(371,1825,3820),(372,1825,3815),(373,1825,3810),(374,1825,3804),(375,1825,3799),(376,1825,3794),(377,1825,3789),(378,1825,3784),(379,1825,3779),(380,1825,3774),(381,1825,3769),(382,1825,3764),(383,1825,3759),(384,1825,3755),(385,1825,3750),(386,1825,3745),(387,1825,3740),(388,1825,3735),(389,1825,3730),(390,1825,3726),(391,1825,3721),(392,1825,3716),(393,1825,3711)] q346
abbrev q442 : C 442 (0,3) := advance 394 442 (5,5) (0,3) [(394,1825,3707),(395,1825,3702),(396,1825,3697),(397,1825,3693),(398,1825,3688),(399,1825,3683),(400,1825,3679),(401,1825,3674),(402,1825,3670),(403,1825,3665),(404,1825,3660),(405,1825,3656),(406,1825,3651),(407,1825,3647),(408,1825,3642),(409,1825,3638),(410,1825,3634),(411,1825,3629),(412,1825,3625),(413,1825,3620),(414,1825,3616),(415,1825,3612),(416,1825,3607),(417,1825,3603),(418,1825,3599),(419,1825,3594),(420,1825,3590),(421,1825,3586),(422,1825,3581),(423,1825,3577),(424,1825,3573),(425,1825,3569),(426,1825,3565),(427,1825,3560),(428,1825,3556),(429,1825,3552),(430,1825,3548),(431,1825,3544),(432,1825,3540),(433,1825,3536),(434,1825,3532),(435,1825,3528),(436,1825,3523),(437,1825,3519),(438,1825,3515),(439,1825,3511),(440,1825,3507),(441,1825,3503)] q394
abbrev q490 : C 490 (5,4) := advance 442 490 (0,3) (5,4) [(442,1825,3499),(443,1825,3496),(444,1825,3492),(445,1825,3488),(446,1825,3484),(447,1825,3480),(448,1825,3476),(449,1825,3472),(450,1825,3468),(451,1825,3464),(452,1825,3461),(453,1825,3457),(454,1825,3453),(455,1825,3449),(456,1825,3445),(457,1825,3442),(458,1825,3438),(459,1825,3434),(460,1825,3430),(461,1825,3427),(462,1825,3423),(463,1825,3419),(464,1825,3415),(465,1825,3412),(466,1825,3408),(467,1825,3405),(468,1825,3401),(469,1825,3397),(470,1825,3394),(471,1825,3390),(472,1825,3386),(473,1825,3383),(474,1825,3379),(475,1825,3376),(476,1825,3372),(477,1825,3369),(478,1825,3365),(479,1825,3362),(480,1825,3358),(481,1825,3355),(482,1825,3351),(483,1825,3348),(484,1825,3344),(485,1825,3341),(486,1825,3337),(487,1825,3334),(488,1825,3330),(489,1825,3327)] q442
abbrev q538 : C 538 (8,8) := advance 490 538 (5,4) (8,8) [(490,1825,3324),(491,1825,3320),(492,1825,3317),(493,1825,3313),(494,1825,3310),(495,1825,3307),(496,1825,3303),(497,1825,3300),(498,1825,3297),(499,1825,3294),(500,1825,3290),(501,1825,3287),(502,1825,3284),(503,1825,3280),(504,1825,3277),(505,1825,3274),(506,1825,3271),(507,1825,3267),(508,1825,3264),(509,1825,3261),(510,1825,3258),(511,1825,3255),(512,1825,3251),(513,1825,3248),(514,1825,3245),(515,1825,3242),(516,1825,3239),(517,1825,3236),(518,1825,3233),(519,1825,3229),(520,1825,3226),(521,1825,3223),(522,1825,3220),(523,1825,3217),(524,1825,3214),(525,1825,3211),(526,1825,3208),(527,1825,3205),(528,1825,3202),(529,1825,3199),(530,1825,3196),(531,1825,3193),(532,1825,3190),(533,1825,3187),(534,1825,3184),(535,1825,3181),(536,1825,3178),(537,1825,3175)] q490
abbrev q586 : C 586 (4,8) := advance 538 586 (8,8) (4,8) [(538,1825,3172),(539,1825,3169),(540,1825,3166),(541,1825,3163),(542,1825,3160),(543,1825,3157),(544,1825,3154),(545,1825,3151),(546,1825,3149),(547,1825,3146),(548,1825,3143),(549,1825,3140),(550,1825,3137),(551,1825,3134),(552,1825,3131),(553,1825,3129),(554,1825,3126),(555,1825,3123),(556,1825,3120),(557,1825,3117),(558,1825,3114),(559,1825,3112),(560,1825,3109),(561,1825,3106),(562,1825,3103),(563,1825,3101),(564,1825,3098),(565,1825,3095),(566,1825,3092),(567,1825,3090),(568,1825,3087),(569,1825,3084),(570,1825,3081),(571,1825,3079),(572,1825,3076),(573,1825,3073),(574,1825,3071),(575,1825,3068),(576,1825,3065),(577,1825,3063),(578,1825,3060),(579,1825,3057),(580,1825,3055),(581,1825,3052),(582,1825,3050),(583,1825,3047),(584,1825,3044),(585,1825,3042)] q538
abbrev q634 : C 634 (1,4) := advance 586 634 (4,8) (1,4) [(586,1825,3039),(587,1825,3037),(588,1825,3034),(589,1825,3031),(590,1825,3029),(591,1825,3026),(592,1825,3024),(593,1825,3021),(594,1825,3019),(595,1825,3016),(596,1825,3014),(597,1825,3011),(598,1825,3008),(599,1825,3006),(600,1825,3003),(601,1825,3001),(602,1825,2998),(603,1825,2996),(604,1825,2993),(605,1825,2991),(606,1825,2989),(607,1825,2986),(608,1825,2984),(609,1825,2981),(610,1825,2979),(611,1825,2976),(612,1825,2974),(613,1825,2971),(614,1825,2969),(615,1825,2967),(616,1825,2964),(617,1825,2962),(618,1825,2959),(619,1825,2957),(620,1825,2955),(621,1825,2952),(622,1825,2950),(623,1825,2947),(624,1825,2945),(625,1825,2943),(626,1825,2940),(627,1825,2938),(628,1825,2936),(629,1825,2933),(630,1825,2931),(631,1825,2929),(632,1825,2926),(633,1825,2924)] q586
abbrev q682 : C 682 (8,2) := advance 634 682 (1,4) (8,2) [(634,1825,2922),(635,1825,2919),(636,1825,2917),(637,1825,2915),(638,1825,2913),(639,1825,2910),(640,1825,2908),(641,1825,2906),(642,1825,2904),(643,1825,2901),(644,1825,2899),(645,1825,2897),(646,1825,2895),(647,1825,2892),(648,1825,2890),(649,1825,2888),(650,1825,2886),(651,1825,2883),(652,1825,2881),(653,1825,2879),(654,1825,2877),(655,1825,2875),(656,1825,2872),(657,1825,2870),(658,1825,2868),(659,1825,2866),(660,1825,2864),(661,1825,2861),(662,1825,2859),(663,1825,2857),(664,1825,2855),(665,1825,2853),(666,1825,2851),(667,1825,2849),(668,1825,2846),(669,1825,2844),(670,1825,2842),(671,1825,2840),(672,1825,2838),(673,1825,2836),(674,1825,2834),(675,1825,2832),(676,1825,2830),(677,1825,2827),(678,1825,2825),(679,1825,2823),(680,1825,2821),(681,1825,2819)] q634
abbrev q730 : C 730 (8,5) := advance 682 730 (8,2) (8,5) [(682,1825,2817),(683,1825,2815),(684,1825,2813),(685,1825,2811),(686,1825,2809),(687,1825,2807),(688,1825,2805),(689,1825,2803),(690,1825,2801),(691,1825,2799),(692,1825,2797),(693,1825,2795),(694,1825,2793),(695,1825,2791),(696,1825,2789),(697,1825,2787),(698,1825,2785),(699,1825,2783),(700,1825,2781),(701,1825,2779),(702,1825,2777),(703,1825,2775),(704,1825,2773),(705,1825,2771),(706,1825,2769),(707,1825,2767),(708,1825,2765),(709,1825,2763),(710,1825,2761),(711,1825,2759),(712,1825,2757),(713,1825,2755),(714,1825,2753),(715,1825,2751),(716,1825,2749),(717,1825,2747),(718,1825,2745),(719,1825,2744),(720,1825,2742),(721,1825,2740),(722,1825,2738),(723,1825,2736),(724,1825,2734),(725,1825,2732),(726,1825,2730),(727,1825,2728),(728,1825,2727),(729,1825,2725)] q682
abbrev q778 : C 778 (1,6) := advance 730 778 (8,5) (1,6) [(730,1825,2723),(731,1825,2721),(732,1825,2719),(733,1825,2717),(734,1825,2715),(735,1825,2714),(736,1825,2712),(737,1825,2710),(738,1825,2708),(739,1825,2706),(740,1825,2704),(741,1825,2703),(742,1825,2701),(743,1825,2699),(744,1825,2697),(745,1825,2695),(746,1825,2693),(747,1825,2692),(748,1825,2690),(749,1825,2688),(750,1825,2686),(751,1825,2684),(752,1825,2683),(753,1825,2681),(754,1825,2679),(755,1825,2677),(756,1825,2676),(757,1825,2674),(758,1825,2672),(759,1825,2670),(760,1825,2669),(761,1825,2667),(762,1825,2665),(763,1825,2663),(764,1825,2662),(765,1825,2660),(766,1825,2658),(767,1825,2656),(768,1825,2655),(769,1825,2653),(770,1825,2651),(771,1825,2649),(772,1825,2648),(773,1825,2646),(774,1825,2644),(775,1825,2643),(776,1825,2641),(777,1825,2639)] q730
abbrev q826 : C 826 (2,4) := advance 778 826 (1,6) (2,4) [(778,1825,2637),(779,1825,2636),(780,1825,2634),(781,1825,2632),(782,1825,2631),(783,1825,2629),(784,1825,2627),(785,1825,2626),(786,1825,2624),(787,1825,2622),(788,1825,2621),(789,1825,2619),(790,1825,2617),(791,1825,2616),(792,1825,2614),(793,1825,2612),(794,1825,2611),(795,1825,2609),(796,1825,2607),(797,1825,2606),(798,1825,2604),(799,1825,2603),(800,1825,2601),(801,1825,2599),(802,1825,2598),(803,1825,2596),(804,1825,2594),(805,1825,2593),(806,1825,2591),(807,1825,2590),(808,1825,2588),(809,1825,2586),(810,1825,2585),(811,1825,2583),(812,1825,2582),(813,1825,2580),(814,1825,2578),(815,1825,2577),(816,1825,2575),(817,1825,2574),(818,1825,2572),(819,1825,2571),(820,1825,2569),(821,1825,2567),(822,1825,2566),(823,1825,2564),(824,1825,2563),(825,1825,2561)] q778
abbrev q874 : C 874 (6,0) := advance 826 874 (2,4) (6,0) [(826,1825,2560),(827,1825,2558),(828,1825,2557),(829,1825,2555),(830,1825,2553),(831,1825,2552),(832,1825,2550),(833,1825,2549),(834,1825,2547),(835,1825,2546),(836,1825,2544),(837,1825,2543),(838,1825,2541),(839,1825,2540),(840,1825,2538),(841,1825,2537),(842,1825,2535),(843,1825,2534),(844,1825,2532),(845,1825,2531),(846,1825,2529),(847,1825,2528),(848,1825,2526),(849,1825,2525),(850,1825,2523),(851,1825,2522),(852,1825,2520),(853,1825,2519),(854,1825,2517),(855,1825,2516),(856,1825,2514),(857,1825,2513),(858,1825,2511),(859,1825,2510),(860,1825,2509),(861,1825,2507),(862,1825,2506),(863,1825,2504),(864,1825,2503),(865,1825,2501),(866,1825,2500),(867,1825,2498),(868,1825,2497),(869,1825,2495),(870,1825,2494),(871,1825,2493),(872,1825,2491),(873,1825,2490)] q826
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q922 : C 922 (3,7) := advance 874 922 (6,0) (3,7) [(874,1825,2488),(875,1825,2487),(876,1825,2485),(877,1825,2484),(878,1825,2483),(879,1825,2481),(880,1825,2480),(881,1825,2478),(882,1825,2477),(883,1825,2476),(884,1825,2474),(885,1825,2473),(886,1825,2471),(887,1825,2470),(888,1825,2469),(889,1825,2467),(890,1825,2466),(891,1825,2464),(892,1825,2463),(893,1825,2462),(894,1825,2460),(895,1825,2459),(896,1825,2458),(897,1825,2456),(898,1825,2455),(899,1825,2453),(900,1825,2452),(901,1825,2451),(902,1825,2449),(903,1825,2448),(904,1825,2447),(905,1825,2445),(906,1825,2444),(907,1825,2443),(908,1825,2441),(909,1825,2440),(910,1825,2439),(911,1825,2437),(912,1825,2436),(913,1825,2435),(914,1825,2433),(915,1825,2432),(916,1825,2431),(917,1825,2429),(918,1825,2428),(919,1825,2427),(920,1825,2425),(921,1825,2424)] q874
abbrev q970 : C 970 (6,8) := advance 922 970 (3,7) (6,8) [(922,1825,2423),(923,1825,2421),(924,1825,2420),(925,1825,2419),(926,1825,2417),(927,1825,2416),(928,1825,2415),(929,1825,2414),(930,1825,2412),(931,1825,2411),(932,1825,2410),(933,1825,2408),(934,1825,2407),(935,1825,2406),(936,1825,2404),(937,1825,2403),(938,1825,2402),(939,1825,2401),(940,1825,2399),(941,1825,2398),(942,1825,2397),(943,1825,2396),(944,1825,2394),(945,1825,2393),(946,1825,2392),(947,1825,2390),(948,1825,2389),(949,1825,2388),(950,1825,2387),(951,1825,2385),(952,1825,2384),(953,1825,2383),(954,1825,2382),(955,1825,2380),(956,1825,2379),(957,1825,2378),(958,1825,2377),(959,1825,2375),(960,1825,2374),(961,1825,2373),(962,1825,2372),(963,1825,2371),(964,1825,2369),(965,1825,2368),(966,1825,2367),(967,1825,2366),(968,1825,2364),(969,1825,2363)] q922
abbrev q1018 : C 1018 (5,8) := advance 970 1018 (6,8) (5,8) [(970,1825,2362),(971,1825,2361),(972,1825,2360),(973,1825,2358),(974,1825,2357),(975,1825,2356),(976,1825,2355),(977,1825,2353),(978,1825,2352),(979,1825,2351),(980,1825,2350),(981,1825,2349),(982,1825,2347),(983,1825,2346),(984,1825,2345),(985,1825,2344),(986,1825,2343),(987,1825,2342),(988,1825,2340),(989,1825,2339),(990,1825,2338),(991,1825,2337),(992,1825,2336),(993,1825,2334),(994,1825,2333),(995,1825,2332),(996,1825,2331),(997,1825,2330),(998,1825,2329),(999,1825,2327),(1000,1825,2326),(1001,1825,2325),(1002,1825,2324),(1003,1825,2323),(1004,1825,2322),(1005,1825,2320),(1006,1825,2319),(1007,1825,2318),(1008,1825,2317),(1009,1825,2316),(1010,1825,2315),(1011,1825,2314),(1012,1825,2312),(1013,1825,2311),(1014,1825,2310),(1015,1825,2309),(1016,1825,2308),(1017,1825,2307)] q970
abbrev q1066 : C 1066 (3,7) := advance 1018 1066 (5,8) (3,7) [(1018,1825,2306),(1019,1825,2304),(1020,1825,2303),(1021,1825,2302),(1022,1825,2301),(1023,1825,2300),(1024,1825,2299),(1025,1825,2298),(1026,1825,2297),(1027,1825,2295),(1028,1825,2294),(1029,1825,2293),(1030,1825,2292),(1031,1825,2291),(1032,1825,2290),(1033,1825,2289),(1034,1825,2288),(1035,1825,2287),(1036,1825,2285),(1037,1825,2284),(1038,1825,2283),(1039,1825,2282),(1040,1825,2281),(1041,1825,2280),(1042,1825,2279),(1043,1825,2278),(1044,1825,2277),(1045,1825,2276),(1046,1825,2274),(1047,1825,2273),(1048,1825,2272),(1049,1825,2271),(1050,1825,2270),(1051,1825,2269),(1052,1825,2268),(1053,1825,2267),(1054,1825,2266),(1055,1825,2265),(1056,1825,2264),(1057,1825,2263),(1058,1825,2262),(1059,1825,2260),(1060,1825,2259),(1061,1825,2258),(1062,1825,2257),(1063,1825,2256),(1064,1825,2255),(1065,1825,2254)] q1018
abbrev q1114 : C 1114 (2,8) := advance 1066 1114 (3,7) (2,8) [(1066,1825,2253),(1067,1825,2252),(1068,1825,2251),(1069,1825,2250),(1070,1825,2249),(1071,1825,2248),(1072,1825,2247),(1073,1825,2246),(1074,1825,2245),(1075,1825,2244),(1076,1825,2243),(1077,1825,2241),(1078,1825,2240),(1079,1825,2239),(1080,1825,2238),(1081,1825,2237),(1082,1825,2236),(1083,1825,2235),(1084,1825,2234),(1085,1825,2233),(1086,1825,2232),(1087,1825,2231),(1088,1825,2230),(1089,1825,2229),(1090,1825,2228),(1091,1825,2227),(1092,1825,2226),(1093,1825,2225),(1094,1825,2224),(1095,1825,2223),(1096,1825,2222),(1097,1825,2221),(1098,1825,2220),(1099,1825,2219),(1100,1825,2218),(1101,1825,2217),(1102,1825,2216),(1103,1825,2215),(1104,1825,2214),(1105,1825,2213),(1106,1825,2212),(1107,1825,2211),(1108,1825,2210),(1109,1825,2209),(1110,1825,2208),(1111,1825,2207),(1112,1825,2206),(1113,1825,2205)] q1066
abbrev q1162 : C 1162 (1,5) := advance 1114 1162 (2,8) (1,5) [(1114,1825,2204),(1115,1825,2203),(1116,1825,2202),(1117,1825,2201),(1118,1825,2200),(1119,1825,2199),(1120,1825,2198),(1121,1825,2197),(1122,1825,2196),(1123,1825,2195),(1124,1825,2194),(1125,1825,2193),(1126,1825,2192),(1127,1825,2191),(1128,1825,2190),(1129,1825,2189),(1130,1825,2188),(1131,1825,2187),(1132,1825,2186),(1133,1825,2185),(1134,1825,2184),(1135,1825,2183),(1136,1825,2182),(1137,1825,2182),(1138,1825,2181),(1139,1825,2180),(1140,1825,2179),(1141,1825,2178),(1142,1825,2177),(1143,1825,2176),(1144,1825,2175),(1145,1825,2174),(1146,1825,2173),(1147,1825,2172),(1148,1825,2171),(1149,1825,2170),(1150,1825,2169),(1151,1825,2168),(1152,1825,2167),(1153,1825,2166),(1154,1825,2165),(1155,1825,2164),(1156,1825,2164),(1157,1825,2163),(1158,1825,2162),(1159,1825,2161),(1160,1825,2160),(1161,1825,2159)] q1114
abbrev q1210 : C 1210 (3,0) := advance 1162 1210 (1,5) (3,0) [(1162,1825,2158),(1163,1825,2157),(1164,1825,2156),(1165,1825,2155),(1166,1825,2154),(1167,1825,2153),(1168,1825,2152),(1169,1825,2151),(1170,1825,2151),(1171,1825,2150),(1172,1825,2149),(1173,1825,2148),(1174,1825,2147),(1175,1825,2146),(1176,1825,2145),(1177,1825,2144),(1178,1825,2143),(1179,1825,2142),(1180,1825,2141),(1181,1825,2140),(1182,1825,2140),(1183,1825,2139),(1184,1825,2138),(1185,1825,2137),(1186,1825,2136),(1187,1825,2135),(1188,1825,2134),(1189,1825,2133),(1190,1825,2132),(1191,1825,2131),(1192,1825,2131),(1193,1825,2130),(1194,1825,2129),(1195,1825,2128),(1196,1825,2127),(1197,1825,2126),(1198,1825,2125),(1199,1825,2124),(1200,1825,2123),(1201,1825,2123),(1202,1825,2122),(1203,1825,2121),(1204,1825,2120),(1205,1825,2119),(1206,1825,2118),(1207,1825,2117),(1208,1825,2116),(1209,1825,2116)] q1162
abbrev q1258 : C 1258 (8,1) := advance 1210 1258 (3,0) (8,1) [(1210,1825,2115),(1211,1825,2114),(1212,1825,2113),(1213,1825,2112),(1214,1825,2111),(1215,1825,2110),(1216,1825,2109),(1217,1825,2109),(1218,1825,2108),(1219,1825,2107),(1220,1825,2106),(1221,1825,2105),(1222,1825,2104),(1223,1825,2103),(1224,1825,2103),(1225,1825,2102),(1226,1825,2101),(1227,1825,2100),(1228,1825,2099),(1229,1825,2098),(1230,1825,2097),(1231,1825,2097),(1232,1825,2096),(1233,1825,2095),(1234,1825,2094),(1235,1825,2093),(1236,1825,2092),(1237,1825,2091),(1238,1825,2091),(1239,1825,2090),(1240,1825,2089),(1241,1825,2088),(1242,1825,2087),(1243,1825,2086),(1244,1825,2086),(1245,1825,2085),(1246,1825,2084),(1247,1825,2083),(1248,1825,2082),(1249,1825,2081),(1250,1825,2081),(1251,1825,2080),(1252,1825,2079),(1253,1825,2078),(1254,1825,2077),(1255,1825,2076),(1256,1825,2076),(1257,1825,2075)] q1210
abbrev q1306 : C 1306 (6,8) := advance 1258 1306 (8,1) (6,8) [(1258,1825,2074),(1259,1825,2073),(1260,1825,2072),(1261,1825,2071),(1262,1825,2071),(1263,1825,2070),(1264,1825,2069),(1265,1825,2068),(1266,1825,2067),(1267,1825,2067),(1268,1825,2066),(1269,1825,2065),(1270,1825,2064),(1271,1825,2063),(1272,1825,2062),(1273,1825,2062),(1274,1825,2061),(1275,1825,2060),(1276,1825,2059),(1277,1825,2058),(1278,1825,2058),(1279,1825,2057),(1280,1825,2056),(1281,1825,2055),(1282,1825,2054),(1283,1825,2054),(1284,1825,2053),(1285,1825,2052),(1286,1825,2051),(1287,1825,2050),(1288,1825,2050),(1289,1825,2049),(1290,1825,2048),(1291,1825,2047),(1292,1825,2046),(1293,1825,2046),(1294,1825,2045),(1295,1825,2044),(1296,1825,2043),(1297,1825,2042),(1298,1825,2042),(1299,1825,2041),(1300,1825,2040),(1301,1825,2039),(1302,1825,2039),(1303,1825,2038),(1304,1825,2037),(1305,1825,2036)] q1258
abbrev q1354 : C 1354 (2,1) := advance 1306 1354 (6,8) (2,1) [(1306,1825,2035),(1307,1825,2035),(1308,1825,2034),(1309,1825,2033),(1310,1825,2032),(1311,1825,2032),(1312,1825,2031),(1313,1825,2030),(1314,1825,2029),(1315,1825,2028),(1316,1825,2028),(1317,1825,2027),(1318,1825,2026),(1319,1825,2025),(1320,1825,2025),(1321,1825,2024),(1322,1825,2023),(1323,1825,2022),(1324,1825,2022),(1325,1825,2021),(1326,1825,2020),(1327,1825,2019),(1328,1825,2018),(1329,1825,2018),(1330,1825,2017),(1331,1825,2016),(1332,1825,2015),(1333,1825,2015),(1334,1825,2014),(1335,1825,2013),(1336,1825,2012),(1337,1825,2012),(1338,1825,2011),(1339,1825,2010),(1340,1825,2009),(1341,1825,2009),(1342,1825,2008),(1343,1825,2007),(1344,1825,2006),(1345,1825,2006),(1346,1825,2005),(1347,1825,2004),(1348,1825,2003),(1349,1825,2003),(1350,1825,2002),(1351,1825,2001),(1352,1825,2000),(1353,1825,2000)] q1306
abbrev q1402 : C 1402 (1,0) := advance 1354 1402 (2,1) (1,0) [(1354,1825,1999),(1355,1825,1998),(1356,1825,1998),(1357,1825,1997),(1358,1825,1996),(1359,1825,1995),(1360,1825,1995),(1361,1825,1994),(1362,1825,1993),(1363,1825,1992),(1364,1825,1992),(1365,1825,1991),(1366,1825,1990),(1367,1825,1989),(1368,1825,1989),(1369,1825,1988),(1370,1825,1987),(1371,1825,1987),(1372,1825,1986),(1373,1825,1985),(1374,1825,1984),(1375,1825,1984),(1376,1825,1983),(1377,1825,1982),(1378,1825,1982),(1379,1825,1981),(1380,1825,1980),(1381,1825,1979),(1382,1825,1979),(1383,1825,1978),(1384,1825,1977),(1385,1825,1976),(1386,1825,1976),(1387,1825,1975),(1388,1825,1974),(1389,1825,1974),(1390,1825,1973),(1391,1825,1972),(1392,1825,1972),(1393,1825,1971),(1394,1825,1970),(1395,1825,1969),(1396,1825,1969),(1397,1825,1968),(1398,1825,1967),(1399,1825,1967),(1400,1825,1966),(1401,1825,1965)] q1354
abbrev q1450 : C 1450 (7,1) := advance 1402 1450 (1,0) (7,1) [(1402,1825,1964),(1403,1825,1964),(1404,1825,1963),(1405,1825,1962),(1406,1825,1962),(1407,1825,1961),(1408,1825,1960),(1409,1825,1960),(1410,1825,1959),(1411,1825,1958),(1412,1825,1957),(1413,1825,1957),(1414,1825,1956),(1415,1825,1955),(1416,1825,1955),(1417,1825,1954),(1418,1825,1953),(1419,1825,1953),(1420,1825,1952),(1421,1825,1951),(1422,1825,1951),(1423,1825,1950),(1424,1825,1949),(1425,1825,1949),(1426,1825,1948),(1427,1825,1947),(1428,1825,1946),(1429,1825,1946),(1430,1825,1945),(1431,1825,1944),(1432,1825,1944),(1433,1825,1943),(1434,1825,1942),(1435,1825,1942),(1436,1825,1941),(1437,1825,1940),(1438,1825,1940),(1439,1825,1939),(1440,1825,1938),(1441,1825,1938),(1442,1825,1937),(1443,1825,1936),(1444,1825,1936),(1445,1825,1935),(1446,1825,1934),(1447,1825,1934),(1448,1825,1933),(1449,1825,1932)] q1402
end H2EI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev q1498 : C 1498 (6,7) := advance 1450 1498 (7,1) (6,7) [(1450,1825,1932),(1451,1825,1931),(1452,1825,1930),(1453,1825,1930),(1454,1825,1929),(1455,1825,1928),(1456,1825,1928),(1457,1825,1927),(1458,1825,1926),(1459,1825,1926),(1460,1825,1925),(1461,1825,1924),(1462,1825,1924),(1463,1825,1923),(1464,1825,1922),(1465,1825,1922),(1466,1825,1921),(1467,1825,1920),(1468,1825,1920),(1469,1825,1919),(1470,1825,1918),(1471,1825,1918),(1472,1825,1917),(1473,1825,1917),(1474,1825,1916),(1475,1825,1915),(1476,1825,1915),(1477,1825,1914),(1478,1825,1913),(1479,1825,1913),(1480,1825,1912),(1481,1825,1911),(1482,1825,1911),(1483,1825,1910),(1484,1825,1909),(1485,1825,1909),(1486,1825,1908),(1487,1825,1907),(1488,1825,1907),(1489,1825,1906),(1490,1825,1906),(1491,1825,1905),(1492,1825,1904),(1493,1825,1904),(1494,1825,1903),(1495,1825,1902),(1496,1825,1902),(1497,1825,1901)] q1450
abbrev q1546 : C 1546 (8,2) := advance 1498 1546 (6,7) (8,2) [(1498,1825,1900),(1499,1825,1900),(1500,1825,1899),(1501,1825,1899),(1502,1825,1898),(1503,1825,1897),(1504,1825,1897),(1505,1825,1896),(1506,1825,1895),(1507,1825,1895),(1508,1825,1894),(1509,1825,1894),(1510,1825,1893),(1511,1825,1892),(1512,1825,1892),(1513,1825,1891),(1514,1825,1890),(1515,1825,1890),(1516,1825,1889),(1517,1825,1889),(1518,1825,1888),(1519,1825,1887),(1520,1825,1887),(1521,1825,1886),(1522,1825,1885),(1523,1825,1885),(1524,1825,1884),(1525,1825,1884),(1526,1825,1883),(1527,1825,1882),(1528,1825,1882),(1529,1825,1881),(1530,1825,1880),(1531,1825,1880),(1532,1825,1879),(1533,1825,1879),(1534,1825,1878),(1535,1825,1877),(1536,1825,1877),(1537,1825,1876),(1538,1825,1876),(1539,1825,1875),(1540,1825,1874),(1541,1825,1874),(1542,1825,1873),(1543,1825,1873),(1544,1825,1872),(1545,1825,1871)] q1498
abbrev q1594 : C 1594 (7,2) := advance 1546 1594 (8,2) (7,2) [(1546,1825,1871),(1547,1825,1870),(1548,1825,1869),(1549,1825,1869),(1550,1825,1868),(1551,1825,1868),(1552,1825,1867),(1553,1825,1866),(1554,1825,1866),(1555,1825,1865),(1556,1825,1865),(1557,1825,1864),(1558,1825,1863),(1559,1825,1863),(1560,1825,1862),(1561,1825,1862),(1562,1825,1861),(1563,1825,1860),(1564,1825,1860),(1565,1825,1859),(1566,1825,1859),(1567,1825,1858),(1568,1825,1858),(1569,1825,1857),(1570,1825,1856),(1571,1825,1856),(1572,1825,1855),(1573,1825,1855),(1574,1825,1854),(1575,1825,1853),(1576,1825,1853),(1577,1825,1852),(1578,1825,1852),(1579,1825,1851),(1580,1825,1850),(1581,1825,1850),(1582,1825,1849),(1583,1825,1849),(1584,1825,1848),(1585,1825,1848),(1586,1825,1847),(1587,1825,1846),(1588,1825,1846),(1589,1825,1845),(1590,1825,1845),(1591,1825,1844),(1592,1825,1843),(1593,1825,1843)] q1546
abbrev q1627 : C 1627 (3,0) := advance 1594 1627 (7,2) (3,0) [(1594,1825,1842),(1595,1825,1842),(1596,1825,1841),(1597,1825,1841),(1598,1825,1840),(1599,1825,1839),(1600,1825,1839),(1601,1825,1838),(1602,1825,1838),(1603,1825,1837),(1604,1825,1837),(1605,1825,1836),(1606,1825,1835),(1607,1825,1835),(1608,1825,1834),(1609,1825,1834),(1610,1825,1833),(1611,1825,1833),(1612,1825,1832),(1613,1825,1831),(1614,1825,1831),(1615,1825,1830),(1616,1825,1830),(1617,1825,1829),(1618,1825,1829),(1619,1825,1828),(1620,1825,1827),(1621,1825,1827),(1622,1825,1826),(1623,1825,1826),(1624,1825,1825),(1625,1825,1825),(1626,1825,1824)] q1594
end H2EI1
end

section
open Finset
namespace H2EasyIFinal
open H2EasyI H2Phi H2SegT H2Lmo
theorem rank_sum (f : ℕ → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, f ((S.filter (fun q => r < q)).card) = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    have h1 : ((insert a s).filter (fun q => a < q)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ r ∈ s, ((insert a s).filter (fun q => r < q)).card = (s.filter (fun q => r < q)).card := by
      intro r hr; rw [filter_insert, if_neg (by have := hlt r hr; omega)]
    rw [sum_congr rfl (fun r hr => by rw [h2 r hr]), ih, h1]
theorem catI {x y Re ke : ℕ} (hRe2 : 2 ≤ Re) (hRey : Re ≤ y) (hsmall : y ≤ Re ^ 2) (hx3 : y ^ 3 ≤ x)
    (hx4 : x ≤ Re ^ 4) (hke : 3 ≤ ke) (hkey : ke ≤ y) (hw : x / Re / Re < ke ^ 2) :
    ∑ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
      ∑ k ∈ range (Sset Re y).card,
        (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y) := by
  have hlev : ∀ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
        ((Pset r y).card : ℤ) * (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    rw [H2PrimeLevels.inner_easy hrp.two_le h2 (le_trans hsmall (Nat.pow_le_pow_left h1 2)) hx3
      (le_trans hx4 (Nat.pow_le_pow_left h1 4))]
    have hterm : ∀ p ∈ Pset r y, (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) =
        (Fc ke (tt x r p) : ℤ) + (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
      intro p hp
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨hrp', hpy⟩, hpp⟩ := hp
      have hwd : x / (p * r) = x / r / p := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlow : ke ≤ x / (p * r) + 1 := by
        have : y ≤ x / (p * r) := (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hrp.pos)).mpr (by
          calc y * (p * r) ≤ y * (y * y) := by gcongr <;> omega
            _ = y ^ 3 := by ring
            _ ≤ x := hx3)
        omega
      have hhigh : x / (p * r) < ke ^ 2 := by
        rw [hwd]
        exact lt_of_le_of_lt (le_trans (Nat.div_le_div_right (Nat.div_le_div_left h1 (by omega)))
          (Nat.div_le_div_left (by omega : Re ≤ p) (by omega))) hw
      have he := phi_easy (by omega : 2 ≤ ke) hhigh hlow
      rw [phi_Fc hke, hwd] at he
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at he'
      unfold tt
      rw [hwd]
      linarith
    show -∑ p ∈ Pset r y, _ = _
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hlev, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  have hrank : ∀ r ∈ Sset Re y, (Pset r y).card = ((Sset Re y).filter (fun q => r < q)).card ∧
      Nat.primeCounting (r - 1) + 1 + (Pset r y).card = Nat.primeCounting y := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    constructor
    · congr 1; ext q; simp only [Pset, Sset, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨by omega, b⟩, c⟩, a⟩
      · rintro ⟨⟨⟨_, b⟩, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    · have h3 := H2Rank.pi_sub_one (y := r) (p := y + 1) (by omega)
      have h4 := H2Rank.pi_sub_one (y := r - 1) (p := r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h3 h4
      rw [show r - 1 + 1 = r by omega] at h4
      have h5' : (Ico r (r + 1)).filter Nat.Prime = {r} := by
        ext q; simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨h, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, hrp⟩
      have h5 : ((Ico r (r + 1)).filter Nat.Prime).card = 1 := by rw [h5']; simp
      have h6 : (Pset r y).card = ((Ico (r + 1) (y + 1)).filter Nat.Prime).card := by
        congr 1; ext q; simp [Pset, mem_Ioc, mem_Ico]
      omega
  have := rank_sum (fun k => (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y))
    (Sset Re y)
  rw [← this]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hc, hp⟩ := hrank r hr
  rw [← hc]
  have : (Nat.primeCounting (r - 1) : ℤ) = Nat.primeCounting y - 1 - (Pset r y).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hp; push_cast at this; linarith
  rw [this]; ring
end H2EasyIFinal
end

section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI1
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size1824 : (primes 1824).length = 281 := by decide +kernel
theorem pi1824 : Nat.primeCounting 1824 = 281 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size1824
theorem card_S : (Sset 1825 22301).card = 2217 := by
  have h1 : Sset 1825 22301 = Nat.primesLE 22301 \ Nat.primesLE 1824 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 1824 ⊆ Nat.primesLE 22301 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi22301, pi1824]
theorem catI_res : (∑ r ∈ Sset 1825 22301, Inner r (22301 + 1) 22301 11092009835083) % 9 = 7 := by
  have hU := QI_final H2EI1.q1627 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 11092009835083 / r / p ≤ 11092009835083 / 1825 / 1825 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (11092009835083 / r / p + 1) / 2 ≤ 1665154 := by
      have h2 : 11092009835083 / 1825 / 1825 = 3330308 := by decide
      omega
    omega)
  have hc := catI (x := 11092009835083) (y := 22301) (Re := 1825) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi22301] at hc
  have hq := sq_sum 2217 357 2498
  have hU' := (Int.natCast_modEq_iff (n := 9)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 2217, (k : ℤ) * ((k : ℤ) + 357 + 1 - 2498)) = Q at hc hq
  generalize (∑ r ∈ Sset 1825 22301, ∑ p ∈ Pset r 22301, (Fc 2400 (tt 11092009835083 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI1
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev C := QI 30110134441897 31110 2343 2400 (2^10) 5
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advance (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : C a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 30110134441897 31110 2343 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 30110134441897 31110 10 11 5 15 (filt 2400 FL) (filt 31111 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : C b v := by
  have hh := blockI (Re := 2343) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 31111) (by decide) (by decide)) (sortedF 31111) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
abbrev q17 : C 17 (0,0) := advance 0 17 (0,0) (0,0) [(0,31111,31110),(1,31111,31110),(2,31111,31110),(3,31111,31110),(4,31111,31110),(5,31111,31110),(6,31111,31110),(7,31111,31110),(8,31111,31110),(9,31111,31110),(10,31111,31110),(11,31111,31110),(12,31111,31110),(13,31111,31110),(14,31111,31110),(15,29536,31110),(16,27799,30312)] q0
abbrev q18 : C 18 (2,1) := advance 17 18 (0,0) (2,1) [(17,26255,29407)] q17
abbrev q19 : C 19 (2,1) := advance 18 19 (2,1) (2,1) [(18,24873,28578)] q18
abbrev q20 : C 20 (2,4) := advance 19 20 (2,1) (2,4) [(19,23629,27816)] q19
abbrev q21 : C 21 (4,2) := advance 20 21 (2,4) (4,2) [(20,22504,27112)] q20
abbrev q22 : C 22 (2,3) := advance 21 22 (4,2) (2,3) [(21,21481,26458)] q21
abbrev q23 : C 23 (2,1) := advance 22 23 (2,3) (2,1) [(22,20547,25850)] q22
abbrev q24 : C 24 (0,2) := advance 23 24 (2,1) (0,2) [(23,19691,25282)] q23
abbrev q25 : C 25 (3,1) := advance 24 25 (0,2) (3,1) [(24,18904,24749)] q24
abbrev q26 : C 26 (1,4) := advance 25 26 (3,1) (1,4) [(25,18177,24249)] q25
abbrev q27 : C 27 (0,3) := advance 26 27 (1,4) (0,3) [(26,17503,23778)] q26
abbrev q28 : C 28 (3,0) := advance 27 28 (0,3) (3,0) [(27,16878,23334)] q27
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q29 : C 29 (2,3) := advance 28 29 (3,0) (2,3) [(28,16296,22913)] q28
abbrev q30 : C 30 (3,1) := advance 29 30 (2,3) (3,1) [(29,15753,22515)] q29
abbrev q31 : C 31 (2,0) := advance 30 31 (3,1) (2,0) [(30,15245,22136)] q30
abbrev q32 : C 32 (1,0) := advance 31 32 (2,0) (1,0) [(31,14769,21776)] q31
abbrev q33 : C 33 (3,1) := advance 32 33 (1,0) (3,1) [(32,14321,21433)] q32
abbrev q34 : C 34 (0,4) := advance 33 34 (3,1) (0,4) [(33,13900,21106)] q33
abbrev q35 : C 35 (4,1) := advance 34 35 (0,4) (4,1) [(34,13503,20794)] q34
abbrev q36 : C 36 (0,3) := advance 35 36 (4,1) (0,3) [(35,13128,20494)] q35
abbrev q37 : C 37 (4,1) := advance 36 37 (0,3) (4,1) [(36,12773,20208)] q36
abbrev q38 : C 38 (3,0) := advance 37 38 (4,1) (3,0) [(37,12437,19933)] q37
abbrev q39 : C 39 (3,2) := advance 38 39 (3,0) (3,2) [(38,12118,19669)] q38
abbrev q40 : C 40 (3,2) := advance 39 40 (3,2) (3,2) [(39,11815,19415)] q39
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q41 : C 41 (1,3) := advance 40 41 (3,2) (1,3) [(40,11527,19171)] q40
abbrev q42 : C 42 (2,3) := advance 41 42 (1,3) (2,3) [(41,11252,18935)] q41
abbrev q43 : C 43 (2,2) := advance 42 43 (2,3) (2,2) [(42,10991,18709)] q42
abbrev q44 : C 44 (1,3) := advance 43 44 (2,2) (1,3) [(43,10741,18490)] q43
abbrev q45 : C 45 (3,2) := advance 44 45 (1,3) (3,2) [(44,10502,18278)] q44
abbrev q46 : C 46 (1,0) := advance 45 46 (3,2) (1,0) [(45,10274,18074)] q45
abbrev q47 : C 47 (0,3) := advance 46 47 (1,0) (0,3) [(46,10055,17877)] q46
abbrev q48 : C 48 (3,1) := advance 47 48 (0,3) (3,1) [(47,9846,17685)] q47
abbrev q49 : C 49 (2,0) := advance 48 49 (3,1) (2,0) [(48,9645,17500)] q48
abbrev q50 : C 50 (4,0) := advance 49 50 (2,0) (4,0) [(49,9452,17321)] q49
abbrev q51 : C 51 (0,3) := advance 50 51 (4,0) (0,3) [(50,9267,17147)] q50
abbrev q52 : C 52 (0,2) := advance 51 52 (0,3) (0,2) [(51,9089,16978)] q51
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q53 : C 53 (3,4) := advance 52 53 (0,2) (3,4) [(52,8917,16814)] q52
abbrev q54 : C 54 (3,3) := advance 53 54 (3,4) (3,3) [(53,8752,16654)] q53
abbrev q55 : C 55 (3,2) := advance 54 55 (3,3) (3,2) [(54,8593,16499)] q54
abbrev q56 : C 56 (0,2) := advance 55 56 (3,2) (0,2) [(55,8439,16349)] q55
abbrev q57 : C 57 (0,3) := advance 56 57 (0,2) (0,3) [(56,8291,16202)] q56
abbrev q58 : C 58 (0,4) := advance 57 58 (0,3) (0,4) [(57,8149,16059)] q57
abbrev q59 : C 59 (0,4) := advance 58 59 (0,4) (0,4) [(58,8010,15920)] q58
abbrev q60 : C 60 (3,0) := advance 59 60 (0,4) (3,0) [(59,7877,15785)] q59
abbrev q61 : C 61 (3,4) := advance 60 61 (3,0) (3,4) [(60,7748,15653)] q60
abbrev q62 : C 62 (4,1) := advance 61 62 (3,4) (4,1) [(61,7623,15524)] q61
abbrev q63 : C 63 (3,3) := advance 62 63 (4,1) (3,3) [(62,7502,15398)] q62
abbrev q64 : C 64 (0,3) := advance 63 64 (3,3) (0,3) [(63,7385,15275)] q63
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q65 : C 65 (4,1) := advance 64 65 (0,3) (4,1) [(64,7271,15156)] q64
abbrev q66 : C 66 (3,1) := advance 65 66 (4,1) (3,1) [(65,7161,15038)] q65
abbrev q67 : C 67 (1,2) := advance 66 67 (3,1) (1,2) [(66,7054,14924)] q66
abbrev q68 : C 68 (0,0) := advance 67 68 (1,2) (0,0) [(67,6950,14812)] q67
abbrev q69 : C 69 (4,3) := advance 68 69 (0,0) (4,3) [(68,6850,14703)] q68
abbrev q70 : C 70 (3,3) := advance 69 70 (4,3) (3,3) [(69,6752,14596)] q69
abbrev q71 : C 71 (1,2) := advance 70 71 (3,3) (1,2) [(70,6657,14491)] q70
abbrev q72 : C 72 (0,2) := advance 71 72 (1,2) (0,2) [(71,6564,14389)] q71
abbrev q73 : C 73 (1,3) := advance 72 73 (0,2) (1,3) [(72,6474,14289)] q72
abbrev q74 : C 74 (1,4) := advance 73 74 (1,3) (1,4) [(73,6387,14191)] q73
abbrev q75 : C 75 (3,2) := advance 74 75 (1,4) (3,2) [(74,6302,14094)] q74
abbrev q76 : C 76 (1,2) := advance 75 76 (3,2) (1,2) [(75,6219,14000)] q75
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q77 : C 77 (1,1) := advance 76 77 (1,2) (1,1) [(76,6138,13908)] q76
abbrev q78 : C 78 (1,2) := advance 77 78 (1,1) (1,2) [(77,6059,13817)] q77
abbrev q79 : C 79 (4,2) := advance 78 79 (1,2) (4,2) [(78,5983,13728)] q78
abbrev q80 : C 80 (3,4) := advance 79 80 (4,2) (3,4) [(79,5908,13641)] q79
abbrev q81 : C 81 (1,0) := advance 80 81 (3,4) (1,0) [(80,5835,13555)] q80
abbrev q82 : C 82 (3,2) := advance 81 82 (1,0) (3,2) [(81,5764,13471)] q81
abbrev q83 : C 83 (4,1) := advance 82 83 (3,2) (4,1) [(82,5694,13389)] q82
abbrev q84 : C 84 (4,2) := advance 83 84 (4,1) (4,2) [(83,5627,13308)] q83
abbrev q85 : C 85 (2,3) := advance 84 85 (4,2) (2,3) [(84,5560,13229)] q84
abbrev q86 : C 86 (2,3) := advance 85 86 (2,3) (2,3) [(85,5496,13151)] q85
abbrev q87 : C 87 (2,2) := advance 86 87 (2,3) (2,2) [(86,5433,13074)] q86
abbrev q88 : C 88 (1,0) := advance 87 88 (2,2) (1,0) [(87,5371,12999)] q87
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q89 : C 89 (3,0) := advance 88 89 (1,0) (3,0) [(88,5310,12925)] q88
abbrev q90 : C 90 (4,2) := advance 89 90 (3,0) (4,2) [(89,5251,12852)] q89
abbrev q91 : C 91 (3,3) := advance 90 91 (4,2) (3,3) [(90,5194,12780)] q90
abbrev q92 : C 92 (1,0) := advance 91 92 (3,3) (1,0) [(91,5137,12710)] q91
abbrev q93 : C 93 (4,0) := advance 92 93 (1,0) (4,0) [(92,5082,12640)] q92
abbrev q94 : C 94 (3,4) := advance 93 94 (4,0) (3,4) [(93,5028,12572)] q93
abbrev q95 : C 95 (0,1) := advance 94 95 (3,4) (0,1) [(94,4975,12505)] q94
abbrev q96 : C 96 (3,1) := advance 95 96 (0,1) (3,1) [(95,4923,12439)] q95
abbrev q97 : C 97 (1,0) := advance 96 97 (3,1) (1,0) [(96,4873,12374)] q96
abbrev q98 : C 98 (2,3) := advance 97 98 (1,0) (2,3) [(97,4823,12310)] q97
abbrev q99 : C 99 (4,2) := advance 98 99 (2,3) (4,2) [(98,4774,12247)] q98
abbrev q100 : C 100 (1,4) := advance 99 100 (4,2) (1,4) [(99,4726,12185)] q99
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q101 : C 101 (4,4) := advance 100 101 (1,4) (4,4) [(100,4680,12124)] q100
abbrev q102 : C 102 (4,4) := advance 101 102 (4,4) (4,4) [(101,4634,12064)] q101
abbrev q104 : C 104 (4,4) := advance 102 104 (4,4) (4,4) [(102,4589,12005),(103,4545,11946)] q102
abbrev q106 : C 106 (4,2) := advance 104 106 (4,4) (4,2) [(104,4501,11889),(105,4459,11832)] q104
abbrev q108 : C 108 (3,2) := advance 106 108 (4,2) (3,2) [(106,4417,11776),(107,4376,11721)] q106
abbrev q110 : C 110 (2,3) := advance 108 110 (3,2) (2,3) [(108,4336,11667),(109,4297,11613)] q108
abbrev q112 : C 112 (3,1) := advance 110 112 (2,3) (3,1) [(110,4258,11560),(111,4220,11508)] q110
abbrev q114 : C 114 (3,3) := advance 112 114 (3,1) (3,3) [(112,4183,11456),(113,4146,11405)] q112
abbrev q116 : C 116 (1,1) := advance 114 116 (3,3) (1,1) [(114,4110,11355),(115,4075,11306)] q114
abbrev q118 : C 118 (3,3) := advance 116 118 (1,1) (3,3) [(116,4040,11257),(117,4005,11209)] q116
abbrev q120 : C 120 (4,3) := advance 118 120 (3,3) (4,3) [(118,3972,11161),(119,3939,11114)] q118
abbrev q122 : C 122 (0,2) := advance 120 122 (4,3) (0,2) [(120,3906,11068),(121,3874,11022)] q120
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q124 : C 124 (2,1) := advance 122 124 (0,2) (2,1) [(122,3843,10977),(123,3812,10932)] q122
abbrev q126 : C 126 (2,2) := advance 124 126 (2,1) (2,2) [(124,3781,10888),(125,3751,10844)] q124
abbrev q128 : C 128 (4,4) := advance 126 128 (2,2) (4,4) [(126,3722,10801),(127,3693,10758)] q126
abbrev q130 : C 130 (1,2) := advance 128 130 (4,4) (1,2) [(128,3664,10716),(129,3636,10675)] q128
abbrev q132 : C 132 (1,0) := advance 130 132 (1,2) (1,0) [(130,3608,10634),(131,3581,10593)] q130
abbrev q134 : C 134 (1,2) := advance 132 134 (1,0) (1,2) [(132,3554,10553),(133,3527,10513)] q132
abbrev q136 : C 136 (2,4) := advance 134 136 (1,2) (2,4) [(134,3501,10474),(135,3475,10435)] q134
abbrev q139 : C 139 (1,2) := advance 136 139 (2,4) (1,2) [(136,3450,10396),(137,3425,10358),(138,3400,10321)] q136
abbrev q142 : C 142 (2,4) := advance 139 142 (1,2) (2,4) [(139,3376,10284),(140,3352,10247),(141,3329,10210)] q139
abbrev q145 : C 145 (2,4) := advance 142 145 (2,4) (2,4) [(142,3305,10174),(143,3282,10139),(144,3260,10103)] q142
abbrev q148 : C 148 (2,4) := advance 145 148 (2,4) (2,4) [(145,3237,10068),(146,3215,10034),(147,3194,10000)] q145
abbrev q151 : C 151 (0,2) := advance 148 151 (2,4) (0,2) [(148,3172,9966),(149,3151,9932),(150,3130,9899)] q148
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q154 : C 154 (2,2) := advance 151 154 (0,2) (2,2) [(151,3110,9866),(152,3089,9834),(153,3069,9802)] q151
abbrev q157 : C 157 (4,1) := advance 154 157 (2,2) (4,1) [(154,3049,9770),(155,3030,9738),(156,3011,9707)] q154
abbrev q160 : C 160 (2,0) := advance 157 160 (4,1) (2,0) [(157,2992,9676),(158,2973,9645),(159,2954,9615)] q157
abbrev q163 : C 163 (3,3) := advance 160 163 (2,0) (3,3) [(160,2936,9585),(161,2918,9555),(162,2900,9525)] q160
abbrev q166 : C 166 (0,0) := advance 163 166 (3,3) (0,0) [(163,2882,9496),(164,2865,9467),(165,2847,9438)] q163
abbrev q170 : C 170 (2,4) := advance 166 170 (0,0) (2,4) [(166,2830,9410),(167,2814,9382),(168,2797,9354),(169,2780,9326)] q166
abbrev q174 : C 174 (4,4) := advance 170 174 (2,4) (4,4) [(170,2764,9299),(171,2748,9271),(172,2732,9244),(173,2717,9218)] q170
abbrev q178 : C 178 (1,0) := advance 174 178 (4,4) (1,0) [(174,2701,9191),(175,2686,9165),(176,2670,9139),(177,2655,9113)] q174
abbrev q182 : C 182 (4,0) := advance 178 182 (1,0) (4,0) [(178,2641,9087),(179,2626,9062),(180,2611,9037),(181,2597,9012)] q178
abbrev q186 : C 186 (0,3) := advance 182 186 (4,0) (0,3) [(182,2583,8987),(183,2569,8962),(184,2555,8938),(185,2541,8914)] q182
abbrev q190 : C 190 (4,1) := advance 186 190 (0,3) (4,1) [(186,2528,8890),(187,2514,8866),(188,2501,8842),(189,2488,8819)] q186
abbrev q194 : C 194 (1,4) := advance 190 194 (4,1) (1,4) [(190,2475,8796),(191,2462,8773),(192,2449,8750),(193,2437,8727)] q190
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q199 : C 199 (3,0) := advance 194 199 (1,4) (3,0) [(194,2424,8704),(195,2412,8682),(196,2399,8660),(197,2387,8638),(198,2375,8616)] q194
abbrev q204 : C 204 (2,2) := advance 199 204 (3,0) (2,2) [(199,2363,8594),(200,2352,8573),(201,2343,8551),(202,2343,8530),(203,2343,8509)] q199
abbrev q209 : C 209 (4,1) := advance 204 209 (2,2) (4,1) [(204,2343,8488),(205,2343,8468),(206,2343,8447),(207,2343,8427),(208,2343,8406)] q204
abbrev q214 : C 214 (3,1) := advance 209 214 (4,1) (3,1) [(209,2343,8386),(210,2343,8366),(211,2343,8346),(212,2343,8327),(213,2343,8307)] q209
abbrev q220 : C 220 (1,2) := advance 214 220 (3,1) (1,2) [(214,2343,8288),(215,2343,8268),(216,2343,8249),(217,2343,8230),(218,2343,8211),(219,2343,8192)] q214
abbrev q226 : C 226 (0,0) := advance 220 226 (1,2) (0,0) [(220,2343,8174),(221,2343,8155),(222,2343,8137),(223,2343,8119),(224,2343,8101),(225,2343,8083)] q220
abbrev q233 : C 233 (1,3) := advance 226 233 (0,0) (1,3) [(226,2343,8065),(227,2343,8047),(228,2343,8029),(229,2343,8012),(230,2343,7994),(231,2343,7977),(232,2343,7960)] q226
abbrev q240 : C 240 (2,2) := advance 233 240 (1,3) (2,2) [(233,2343,7943),(234,2343,7926),(235,2343,7909),(236,2343,7892),(237,2343,7875),(238,2343,7859),(239,2343,7842)] q233
abbrev q248 : C 248 (1,2) := advance 240 248 (2,2) (1,2) [(240,2343,7826),(241,2343,7810),(242,2343,7793),(243,2343,7777),(244,2343,7761),(245,2343,7746),(246,2343,7730),(247,2343,7714)] q240
abbrev q256 : C 256 (4,4) := advance 248 256 (1,2) (4,4) [(248,2343,7699),(249,2343,7683),(250,2343,7668),(251,2343,7652),(252,2343,7637),(253,2343,7622),(254,2343,7607),(255,2343,7592)] q248
abbrev q265 : C 265 (2,4) := advance 256 265 (4,4) (2,4) [(256,2343,7577),(257,2343,7563),(258,2343,7548),(259,2343,7533),(260,2343,7519),(261,2343,7504),(262,2343,7490),(263,2343,7476),(264,2343,7462)] q256
abbrev q275 : C 275 (4,4) := advance 265 275 (2,4) (4,4) [(265,2343,7447),(266,2343,7433),(267,2343,7420),(268,2343,7406),(269,2343,7392),(270,2343,7378),(271,2343,7365),(272,2343,7351),(273,2343,7338),(274,2343,7324)] q265
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q286 : C 286 (2,0) := advance 275 286 (4,4) (2,0) [(275,2343,7311),(276,2343,7298),(277,2343,7284),(278,2343,7271),(279,2343,7258),(280,2343,7245),(281,2343,7232),(282,2343,7219),(283,2343,7207),(284,2343,7194),(285,2343,7181)] q275
abbrev q298 : C 298 (2,1) := advance 286 298 (2,0) (2,1) [(286,2343,7169),(287,2343,7156),(288,2343,7144),(289,2343,7132),(290,2343,7119),(291,2343,7107),(292,2343,7095),(293,2343,7083),(294,2343,7071),(295,2343,7059),(296,2343,7047),(297,2343,7035)] q286
abbrev q311 : C 311 (2,4) := advance 298 311 (2,1) (2,4) [(298,2343,7023),(299,2343,7011),(300,2343,7000),(301,2343,6988),(302,2343,6976),(303,2343,6965),(304,2343,6953),(305,2343,6942),(306,2343,6931),(307,2343,6919),(308,2343,6908),(309,2343,6897),(310,2343,6886)] q298
abbrev q326 : C 326 (0,4) := advance 311 326 (2,4) (0,4) [(311,2343,6875),(312,2343,6864),(313,2343,6853),(314,2343,6842),(315,2343,6831),(316,2343,6820),(317,2343,6809),(318,2343,6799),(319,2343,6788),(320,2343,6777),(321,2343,6767),(322,2343,6756),(323,2343,6746),(324,2343,6735),(325,2343,6725)] q311
abbrev q343 : C 343 (2,3) := advance 326 343 (0,4) (2,3) [(326,2343,6715),(327,2343,6704),(328,2343,6694),(329,2343,6684),(330,2343,6674),(331,2343,6664),(332,2343,6654),(333,2343,6644),(334,2343,6634),(335,2343,6624),(336,2343,6614),(337,2343,6604),(338,2343,6594),(339,2343,6585),(340,2343,6575),(341,2343,6565),(342,2343,6556)] q326
abbrev q362 : C 362 (1,0) := advance 343 362 (2,3) (1,0) [(343,2343,6546),(344,2343,6537),(345,2343,6527),(346,2343,6518),(347,2343,6508),(348,2343,6499),(349,2343,6490),(350,2343,6480),(351,2343,6471),(352,2343,6462),(353,2343,6453),(354,2343,6444),(355,2343,6434),(356,2343,6425),(357,2343,6416),(358,2343,6407),(359,2343,6398),(360,2343,6390),(361,2343,6381)] q343
abbrev q384 : C 384 (0,1) := advance 362 384 (1,0) (0,1) [(362,2343,6372),(363,2343,6363),(364,2343,6354),(365,2343,6346),(366,2343,6337),(367,2343,6328),(368,2343,6320),(369,2343,6311),(370,2343,6303),(371,2343,6294),(372,2343,6286),(373,2343,6277),(374,2343,6269),(375,2343,6260),(376,2343,6252),(377,2343,6244),(378,2343,6236),(379,2343,6227),(380,2343,6219),(381,2343,6211),(382,2343,6203),(383,2343,6195)] q362
abbrev q409 : C 409 (3,2) := advance 384 409 (0,1) (3,2) [(384,2343,6187),(385,2343,6179),(386,2343,6171),(387,2343,6163),(388,2343,6155),(389,2343,6147),(390,2343,6139),(391,2343,6131),(392,2343,6123),(393,2343,6115),(394,2343,6108),(395,2343,6100),(396,2343,6092),(397,2343,6084),(398,2343,6077),(399,2343,6069),(400,2343,6062),(401,2343,6054),(402,2343,6047),(403,2343,6039),(404,2343,6032),(405,2343,6024),(406,2343,6017),(407,2343,6009),(408,2343,6002)] q384
abbrev q439 : C 439 (1,0) := advance 409 439 (3,2) (1,0) [(409,2343,5995),(410,2343,5987),(411,2343,5980),(412,2343,5973),(413,2343,5965),(414,2343,5958),(415,2343,5951),(416,2343,5944),(417,2343,5937),(418,2343,5930),(419,2343,5923),(420,2343,5916),(421,2343,5908),(422,2343,5901),(423,2343,5895),(424,2343,5888),(425,2343,5881),(426,2343,5874),(427,2343,5867),(428,2343,5860),(429,2343,5853),(430,2343,5846),(431,2343,5840),(432,2343,5833),(433,2343,5826),(434,2343,5819),(435,2343,5813),(436,2343,5806),(437,2343,5799),(438,2343,5793)] q409
abbrev q475 : C 475 (4,2) := advance 439 475 (1,0) (4,2) [(439,2343,5786),(440,2343,5779),(441,2343,5773),(442,2343,5766),(443,2343,5760),(444,2343,5753),(445,2343,5747),(446,2343,5740),(447,2343,5734),(448,2343,5728),(449,2343,5721),(450,2343,5715),(451,2343,5709),(452,2343,5702),(453,2343,5696),(454,2343,5690),(455,2343,5683),(456,2343,5677),(457,2343,5671),(458,2343,5665),(459,2343,5659),(460,2343,5652),(461,2343,5646),(462,2343,5640),(463,2343,5634),(464,2343,5628),(465,2343,5622),(466,2343,5616),(467,2343,5610),(468,2343,5604),(469,2343,5598),(470,2343,5592),(471,2343,5586),(472,2343,5580),(473,2343,5574),(474,2343,5568)] q439
abbrev q519 : C 519 (0,2) := advance 475 519 (4,2) (0,2) [(475,2343,5562),(476,2343,5557),(477,2343,5551),(478,2343,5545),(479,2343,5539),(480,2343,5533),(481,2343,5528),(482,2343,5522),(483,2343,5516),(484,2343,5510),(485,2343,5505),(486,2343,5499),(487,2343,5493),(488,2343,5488),(489,2343,5482),(490,2343,5477),(491,2343,5471),(492,2343,5465),(493,2343,5460),(494,2343,5454),(495,2343,5449),(496,2343,5443),(497,2343,5438),(498,2343,5432),(499,2343,5427),(500,2343,5422),(501,2343,5416),(502,2343,5411),(503,2343,5405),(504,2343,5400),(505,2343,5395),(506,2343,5389),(507,2343,5384),(508,2343,5379),(509,2343,5373),(510,2343,5368),(511,2343,5363),(512,2343,5358),(513,2343,5352),(514,2343,5347),(515,2343,5342),(516,2343,5337),(517,2343,5332),(518,2343,5327)] q475
abbrev q567 : C 567 (1,2) := advance 519 567 (0,2) (1,2) [(519,2343,5321),(520,2343,5316),(521,2343,5311),(522,2343,5306),(523,2343,5301),(524,2343,5296),(525,2343,5291),(526,2343,5286),(527,2343,5281),(528,2343,5276),(529,2343,5271),(530,2343,5266),(531,2343,5261),(532,2343,5256),(533,2343,5251),(534,2343,5246),(535,2343,5241),(536,2343,5236),(537,2343,5231),(538,2343,5227),(539,2343,5222),(540,2343,5217),(541,2343,5212),(542,2343,5207),(543,2343,5202),(544,2343,5198),(545,2343,5193),(546,2343,5188),(547,2343,5183),(548,2343,5179),(549,2343,5174),(550,2343,5169),(551,2343,5165),(552,2343,5160),(553,2343,5155),(554,2343,5151),(555,2343,5146),(556,2343,5141),(557,2343,5137),(558,2343,5132),(559,2343,5127),(560,2343,5123),(561,2343,5118),(562,2343,5114),(563,2343,5109),(564,2343,5105),(565,2343,5100),(566,2343,5096)] q519
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q615 : C 615 (1,3) := advance 567 615 (1,2) (1,3) [(567,2343,5091),(568,2343,5087),(569,2343,5082),(570,2343,5078),(571,2343,5073),(572,2343,5069),(573,2343,5064),(574,2343,5060),(575,2343,5056),(576,2343,5051),(577,2343,5047),(578,2343,5042),(579,2343,5038),(580,2343,5034),(581,2343,5029),(582,2343,5025),(583,2343,5021),(584,2343,5016),(585,2343,5012),(586,2343,5008),(587,2343,5004),(588,2343,4999),(589,2343,4995),(590,2343,4991),(591,2343,4987),(592,2343,4982),(593,2343,4978),(594,2343,4974),(595,2343,4970),(596,2343,4966),(597,2343,4962),(598,2343,4957),(599,2343,4953),(600,2343,4949),(601,2343,4945),(602,2343,4941),(603,2343,4937),(604,2343,4933),(605,2343,4929),(606,2343,4925),(607,2343,4920),(608,2343,4916),(609,2343,4912),(610,2343,4908),(611,2343,4904),(612,2343,4900),(613,2343,4896),(614,2343,4892)] q567
abbrev q663 : C 663 (3,4) := advance 615 663 (1,3) (3,4) [(615,2343,4888),(616,2343,4884),(617,2343,4880),(618,2343,4876),(619,2343,4873),(620,2343,4869),(621,2343,4865),(622,2343,4861),(623,2343,4857),(624,2343,4853),(625,2343,4849),(626,2343,4845),(627,2343,4841),(628,2343,4838),(629,2343,4834),(630,2343,4830),(631,2343,4826),(632,2343,4822),(633,2343,4818),(634,2343,4815),(635,2343,4811),(636,2343,4807),(637,2343,4803),(638,2343,4799),(639,2343,4796),(640,2343,4792),(641,2343,4788),(642,2343,4784),(643,2343,4781),(644,2343,4777),(645,2343,4773),(646,2343,4770),(647,2343,4766),(648,2343,4762),(649,2343,4759),(650,2343,4755),(651,2343,4751),(652,2343,4748),(653,2343,4744),(654,2343,4740),(655,2343,4737),(656,2343,4733),(657,2343,4730),(658,2343,4726),(659,2343,4722),(660,2343,4719),(661,2343,4715),(662,2343,4712)] q615
abbrev q711 : C 711 (2,2) := advance 663 711 (3,4) (2,2) [(663,2343,4708),(664,2343,4705),(665,2343,4701),(666,2343,4697),(667,2343,4694),(668,2343,4690),(669,2343,4687),(670,2343,4683),(671,2343,4680),(672,2343,4676),(673,2343,4673),(674,2343,4669),(675,2343,4666),(676,2343,4663),(677,2343,4659),(678,2343,4656),(679,2343,4652),(680,2343,4649),(681,2343,4645),(682,2343,4642),(683,2343,4639),(684,2343,4635),(685,2343,4632),(686,2343,4628),(687,2343,4625),(688,2343,4622),(689,2343,4618),(690,2343,4615),(691,2343,4612),(692,2343,4608),(693,2343,4605),(694,2343,4602),(695,2343,4598),(696,2343,4595),(697,2343,4592),(698,2343,4588),(699,2343,4585),(700,2343,4582),(701,2343,4579),(702,2343,4575),(703,2343,4572),(704,2343,4569),(705,2343,4566),(706,2343,4562),(707,2343,4559),(708,2343,4556),(709,2343,4553),(710,2343,4550)] q663
abbrev q759 : C 759 (1,2) := advance 711 759 (2,2) (1,2) [(711,2343,4546),(712,2343,4543),(713,2343,4540),(714,2343,4537),(715,2343,4534),(716,2343,4530),(717,2343,4527),(718,2343,4524),(719,2343,4521),(720,2343,4518),(721,2343,4515),(722,2343,4512),(723,2343,4508),(724,2343,4505),(725,2343,4502),(726,2343,4499),(727,2343,4496),(728,2343,4493),(729,2343,4490),(730,2343,4487),(731,2343,4484),(732,2343,4481),(733,2343,4478),(734,2343,4475),(735,2343,4471),(736,2343,4468),(737,2343,4465),(738,2343,4462),(739,2343,4459),(740,2343,4456),(741,2343,4453),(742,2343,4450),(743,2343,4447),(744,2343,4444),(745,2343,4441),(746,2343,4438),(747,2343,4435),(748,2343,4432),(749,2343,4429),(750,2343,4427),(751,2343,4424),(752,2343,4421),(753,2343,4418),(754,2343,4415),(755,2343,4412),(756,2343,4409),(757,2343,4406),(758,2343,4403)] q711
abbrev q807 : C 807 (2,1) := advance 759 807 (1,2) (2,1) [(759,2343,4400),(760,2343,4397),(761,2343,4394),(762,2343,4392),(763,2343,4389),(764,2343,4386),(765,2343,4383),(766,2343,4380),(767,2343,4377),(768,2343,4374),(769,2343,4371),(770,2343,4369),(771,2343,4366),(772,2343,4363),(773,2343,4360),(774,2343,4357),(775,2343,4355),(776,2343,4352),(777,2343,4349),(778,2343,4346),(779,2343,4343),(780,2343,4341),(781,2343,4338),(782,2343,4335),(783,2343,4332),(784,2343,4329),(785,2343,4327),(786,2343,4324),(787,2343,4321),(788,2343,4318),(789,2343,4316),(790,2343,4313),(791,2343,4310),(792,2343,4308),(793,2343,4305),(794,2343,4302),(795,2343,4299),(796,2343,4297),(797,2343,4294),(798,2343,4291),(799,2343,4289),(800,2343,4286),(801,2343,4283),(802,2343,4281),(803,2343,4278),(804,2343,4275),(805,2343,4273),(806,2343,4270)] q759
abbrev q855 : C 855 (3,2) := advance 807 855 (2,1) (3,2) [(807,2343,4267),(808,2343,4265),(809,2343,4262),(810,2343,4259),(811,2343,4257),(812,2343,4254),(813,2343,4252),(814,2343,4249),(815,2343,4246),(816,2343,4244),(817,2343,4241),(818,2343,4238),(819,2343,4236),(820,2343,4233),(821,2343,4231),(822,2343,4228),(823,2343,4226),(824,2343,4223),(825,2343,4220),(826,2343,4218),(827,2343,4215),(828,2343,4213),(829,2343,4210),(830,2343,4208),(831,2343,4205),(832,2343,4203),(833,2343,4200),(834,2343,4198),(835,2343,4195),(836,2343,4193),(837,2343,4190),(838,2343,4188),(839,2343,4185),(840,2343,4183),(841,2343,4180),(842,2343,4178),(843,2343,4175),(844,2343,4173),(845,2343,4170),(846,2343,4168),(847,2343,4165),(848,2343,4163),(849,2343,4160),(850,2343,4158),(851,2343,4155),(852,2343,4153),(853,2343,4151),(854,2343,4148)] q807
abbrev q903 : C 903 (4,2) := advance 855 903 (3,2) (4,2) [(855,2343,4146),(856,2343,4143),(857,2343,4141),(858,2343,4138),(859,2343,4136),(860,2343,4134),(861,2343,4131),(862,2343,4129),(863,2343,4126),(864,2343,4124),(865,2343,4122),(866,2343,4119),(867,2343,4117),(868,2343,4115),(869,2343,4112),(870,2343,4110),(871,2343,4107),(872,2343,4105),(873,2343,4103),(874,2343,4100),(875,2343,4098),(876,2343,4096),(877,2343,4093),(878,2343,4091),(879,2343,4089),(880,2343,4086),(881,2343,4084),(882,2343,4082),(883,2343,4079),(884,2343,4077),(885,2343,4075),(886,2343,4073),(887,2343,4070),(888,2343,4068),(889,2343,4066),(890,2343,4063),(891,2343,4061),(892,2343,4059),(893,2343,4057),(894,2343,4054),(895,2343,4052),(896,2343,4050),(897,2343,4048),(898,2343,4045),(899,2343,4043),(900,2343,4041),(901,2343,4039),(902,2343,4036)] q855
abbrev q951 : C 951 (4,3) := advance 903 951 (4,2) (4,3) [(903,2343,4034),(904,2343,4032),(905,2343,4030),(906,2343,4027),(907,2343,4025),(908,2343,4023),(909,2343,4021),(910,2343,4018),(911,2343,4016),(912,2343,4014),(913,2343,4012),(914,2343,4010),(915,2343,4007),(916,2343,4005),(917,2343,4003),(918,2343,4001),(919,2343,3999),(920,2343,3997),(921,2343,3994),(922,2343,3992),(923,2343,3990),(924,2343,3988),(925,2343,3986),(926,2343,3984),(927,2343,3981),(928,2343,3979),(929,2343,3977),(930,2343,3975),(931,2343,3973),(932,2343,3971),(933,2343,3969),(934,2343,3967),(935,2343,3964),(936,2343,3962),(937,2343,3960),(938,2343,3958),(939,2343,3956),(940,2343,3954),(941,2343,3952),(942,2343,3950),(943,2343,3948),(944,2343,3945),(945,2343,3943),(946,2343,3941),(947,2343,3939),(948,2343,3937),(949,2343,3935),(950,2343,3933)] q903
abbrev q999 : C 999 (4,1) := advance 951 999 (4,3) (4,1) [(951,2343,3931),(952,2343,3929),(953,2343,3927),(954,2343,3925),(955,2343,3923),(956,2343,3921),(957,2343,3919),(958,2343,3916),(959,2343,3914),(960,2343,3912),(961,2343,3910),(962,2343,3908),(963,2343,3906),(964,2343,3904),(965,2343,3902),(966,2343,3900),(967,2343,3898),(968,2343,3896),(969,2343,3894),(970,2343,3892),(971,2343,3890),(972,2343,3888),(973,2343,3886),(974,2343,3884),(975,2343,3882),(976,2343,3880),(977,2343,3878),(978,2343,3876),(979,2343,3874),(980,2343,3872),(981,2343,3870),(982,2343,3868),(983,2343,3866),(984,2343,3864),(985,2343,3862),(986,2343,3860),(987,2343,3859),(988,2343,3857),(989,2343,3855),(990,2343,3853),(991,2343,3851),(992,2343,3849),(993,2343,3847),(994,2343,3845),(995,2343,3843),(996,2343,3841),(997,2343,3839),(998,2343,3837)] q951
abbrev q1047 : C 1047 (3,4) := advance 999 1047 (4,1) (3,4) [(999,2343,3835),(1000,2343,3833),(1001,2343,3831),(1002,2343,3830),(1003,2343,3828),(1004,2343,3826),(1005,2343,3824),(1006,2343,3822),(1007,2343,3820),(1008,2343,3818),(1009,2343,3816),(1010,2343,3814),(1011,2343,3812),(1012,2343,3811),(1013,2343,3809),(1014,2343,3807),(1015,2343,3805),(1016,2343,3803),(1017,2343,3801),(1018,2343,3799),(1019,2343,3797),(1020,2343,3796),(1021,2343,3794),(1022,2343,3792),(1023,2343,3790),(1024,2343,3788),(1025,2343,3786),(1026,2343,3784),(1027,2343,3783),(1028,2343,3781),(1029,2343,3779),(1030,2343,3777),(1031,2343,3775),(1032,2343,3773),(1033,2343,3772),(1034,2343,3770),(1035,2343,3768),(1036,2343,3766),(1037,2343,3764),(1038,2343,3763),(1039,2343,3761),(1040,2343,3759),(1041,2343,3757),(1042,2343,3755),(1043,2343,3753),(1044,2343,3752),(1045,2343,3750),(1046,2343,3748)] q999
abbrev q1095 : C 1095 (3,1) := advance 1047 1095 (3,4) (3,1) [(1047,2343,3746),(1048,2343,3745),(1049,2343,3743),(1050,2343,3741),(1051,2343,3739),(1052,2343,3737),(1053,2343,3736),(1054,2343,3734),(1055,2343,3732),(1056,2343,3730),(1057,2343,3729),(1058,2343,3727),(1059,2343,3725),(1060,2343,3723),(1061,2343,3721),(1062,2343,3720),(1063,2343,3718),(1064,2343,3716),(1065,2343,3714),(1066,2343,3713),(1067,2343,3711),(1068,2343,3709),(1069,2343,3708),(1070,2343,3706),(1071,2343,3704),(1072,2343,3702),(1073,2343,3701),(1074,2343,3699),(1075,2343,3697),(1076,2343,3695),(1077,2343,3694),(1078,2343,3692),(1079,2343,3690),(1080,2343,3689),(1081,2343,3687),(1082,2343,3685),(1083,2343,3683),(1084,2343,3682),(1085,2343,3680),(1086,2343,3678),(1087,2343,3677),(1088,2343,3675),(1089,2343,3673),(1090,2343,3672),(1091,2343,3670),(1092,2343,3668),(1093,2343,3667),(1094,2343,3665)] q1047
abbrev q1143 : C 1143 (4,0) := advance 1095 1143 (3,1) (4,0) [(1095,2343,3663),(1096,2343,3662),(1097,2343,3660),(1098,2343,3658),(1099,2343,3657),(1100,2343,3655),(1101,2343,3653),(1102,2343,3652),(1103,2343,3650),(1104,2343,3648),(1105,2343,3647),(1106,2343,3645),(1107,2343,3643),(1108,2343,3642),(1109,2343,3640),(1110,2343,3638),(1111,2343,3637),(1112,2343,3635),(1113,2343,3633),(1114,2343,3632),(1115,2343,3630),(1116,2343,3629),(1117,2343,3627),(1118,2343,3625),(1119,2343,3624),(1120,2343,3622),(1121,2343,3620),(1122,2343,3619),(1123,2343,3617),(1124,2343,3616),(1125,2343,3614),(1126,2343,3612),(1127,2343,3611),(1128,2343,3609),(1129,2343,3608),(1130,2343,3606),(1131,2343,3604),(1132,2343,3603),(1133,2343,3601),(1134,2343,3600),(1135,2343,3598),(1136,2343,3597),(1137,2343,3595),(1138,2343,3593),(1139,2343,3592),(1140,2343,3590),(1141,2343,3589),(1142,2343,3587)] q1095
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q1191 : C 1191 (0,2) := advance 1143 1191 (4,0) (0,2) [(1143,2343,3585),(1144,2343,3584),(1145,2343,3582),(1146,2343,3581),(1147,2343,3579),(1148,2343,3578),(1149,2343,3576),(1150,2343,3575),(1151,2343,3573),(1152,2343,3571),(1153,2343,3570),(1154,2343,3568),(1155,2343,3567),(1156,2343,3565),(1157,2343,3564),(1158,2343,3562),(1159,2343,3561),(1160,2343,3559),(1161,2343,3558),(1162,2343,3556),(1163,2343,3555),(1164,2343,3553),(1165,2343,3551),(1166,2343,3550),(1167,2343,3548),(1168,2343,3547),(1169,2343,3545),(1170,2343,3544),(1171,2343,3542),(1172,2343,3541),(1173,2343,3539),(1174,2343,3538),(1175,2343,3536),(1176,2343,3535),(1177,2343,3533),(1178,2343,3532),(1179,2343,3530),(1180,2343,3529),(1181,2343,3527),(1182,2343,3526),(1183,2343,3524),(1184,2343,3523),(1185,2343,3521),(1186,2343,3520),(1187,2343,3518),(1188,2343,3517),(1189,2343,3515),(1190,2343,3514)] q1143
abbrev q1239 : C 1239 (3,3) := advance 1191 1239 (0,2) (3,3) [(1191,2343,3512),(1192,2343,3511),(1193,2343,3510),(1194,2343,3508),(1195,2343,3507),(1196,2343,3505),(1197,2343,3504),(1198,2343,3502),(1199,2343,3501),(1200,2343,3499),(1201,2343,3498),(1202,2343,3496),(1203,2343,3495),(1204,2343,3493),(1205,2343,3492),(1206,2343,3491),(1207,2343,3489),(1208,2343,3488),(1209,2343,3486),(1210,2343,3485),(1211,2343,3483),(1212,2343,3482),(1213,2343,3480),(1214,2343,3479),(1215,2343,3478),(1216,2343,3476),(1217,2343,3475),(1218,2343,3473),(1219,2343,3472),(1220,2343,3470),(1221,2343,3469),(1222,2343,3468),(1223,2343,3466),(1224,2343,3465),(1225,2343,3463),(1226,2343,3462),(1227,2343,3461),(1228,2343,3459),(1229,2343,3458),(1230,2343,3456),(1231,2343,3455),(1232,2343,3454),(1233,2343,3452),(1234,2343,3451),(1235,2343,3449),(1236,2343,3448),(1237,2343,3447),(1238,2343,3445)] q1191
abbrev q1287 : C 1287 (0,3) := advance 1239 1287 (3,3) (0,3) [(1239,2343,3444),(1240,2343,3442),(1241,2343,3441),(1242,2343,3440),(1243,2343,3438),(1244,2343,3437),(1245,2343,3435),(1246,2343,3434),(1247,2343,3433),(1248,2343,3431),(1249,2343,3430),(1250,2343,3429),(1251,2343,3427),(1252,2343,3426),(1253,2343,3424),(1254,2343,3423),(1255,2343,3422),(1256,2343,3420),(1257,2343,3419),(1258,2343,3418),(1259,2343,3416),(1260,2343,3415),(1261,2343,3414),(1262,2343,3412),(1263,2343,3411),(1264,2343,3409),(1265,2343,3408),(1266,2343,3407),(1267,2343,3405),(1268,2343,3404),(1269,2343,3403),(1270,2343,3401),(1271,2343,3400),(1272,2343,3399),(1273,2343,3397),(1274,2343,3396),(1275,2343,3395),(1276,2343,3393),(1277,2343,3392),(1278,2343,3391),(1279,2343,3389),(1280,2343,3388),(1281,2343,3387),(1282,2343,3385),(1283,2343,3384),(1284,2343,3383),(1285,2343,3382),(1286,2343,3380)] q1239
abbrev q1335 : C 1335 (4,0) := advance 1287 1335 (0,3) (4,0) [(1287,2343,3379),(1288,2343,3378),(1289,2343,3376),(1290,2343,3375),(1291,2343,3374),(1292,2343,3372),(1293,2343,3371),(1294,2343,3370),(1295,2343,3368),(1296,2343,3367),(1297,2343,3366),(1298,2343,3365),(1299,2343,3363),(1300,2343,3362),(1301,2343,3361),(1302,2343,3359),(1303,2343,3358),(1304,2343,3357),(1305,2343,3355),(1306,2343,3354),(1307,2343,3353),(1308,2343,3352),(1309,2343,3350),(1310,2343,3349),(1311,2343,3348),(1312,2343,3347),(1313,2343,3345),(1314,2343,3344),(1315,2343,3343),(1316,2343,3341),(1317,2343,3340),(1318,2343,3339),(1319,2343,3338),(1320,2343,3336),(1321,2343,3335),(1322,2343,3334),(1323,2343,3333),(1324,2343,3331),(1325,2343,3330),(1326,2343,3329),(1327,2343,3328),(1328,2343,3326),(1329,2343,3325),(1330,2343,3324),(1331,2343,3323),(1332,2343,3321),(1333,2343,3320),(1334,2343,3319)] q1287
abbrev q1383 : C 1383 (1,4) := advance 1335 1383 (4,0) (1,4) [(1335,2343,3318),(1336,2343,3316),(1337,2343,3315),(1338,2343,3314),(1339,2343,3313),(1340,2343,3311),(1341,2343,3310),(1342,2343,3309),(1343,2343,3308),(1344,2343,3306),(1345,2343,3305),(1346,2343,3304),(1347,2343,3303),(1348,2343,3302),(1349,2343,3300),(1350,2343,3299),(1351,2343,3298),(1352,2343,3297),(1353,2343,3295),(1354,2343,3294),(1355,2343,3293),(1356,2343,3292),(1357,2343,3291),(1358,2343,3289),(1359,2343,3288),(1360,2343,3287),(1361,2343,3286),(1362,2343,3285),(1363,2343,3283),(1364,2343,3282),(1365,2343,3281),(1366,2343,3280),(1367,2343,3278),(1368,2343,3277),(1369,2343,3276),(1370,2343,3275),(1371,2343,3274),(1372,2343,3273),(1373,2343,3271),(1374,2343,3270),(1375,2343,3269),(1376,2343,3268),(1377,2343,3267),(1378,2343,3265),(1379,2343,3264),(1380,2343,3263),(1381,2343,3262),(1382,2343,3261)] q1335
abbrev q1431 : C 1431 (4,0) := advance 1383 1431 (1,4) (4,0) [(1383,2343,3259),(1384,2343,3258),(1385,2343,3257),(1386,2343,3256),(1387,2343,3255),(1388,2343,3254),(1389,2343,3252),(1390,2343,3251),(1391,2343,3250),(1392,2343,3249),(1393,2343,3248),(1394,2343,3247),(1395,2343,3245),(1396,2343,3244),(1397,2343,3243),(1398,2343,3242),(1399,2343,3241),(1400,2343,3240),(1401,2343,3238),(1402,2343,3237),(1403,2343,3236),(1404,2343,3235),(1405,2343,3234),(1406,2343,3233),(1407,2343,3232),(1408,2343,3230),(1409,2343,3229),(1410,2343,3228),(1411,2343,3227),(1412,2343,3226),(1413,2343,3225),(1414,2343,3224),(1415,2343,3222),(1416,2343,3221),(1417,2343,3220),(1418,2343,3219),(1419,2343,3218),(1420,2343,3217),(1421,2343,3216),(1422,2343,3214),(1423,2343,3213),(1424,2343,3212),(1425,2343,3211),(1426,2343,3210),(1427,2343,3209),(1428,2343,3208),(1429,2343,3207),(1430,2343,3205)] q1383
abbrev q1479 : C 1479 (2,4) := advance 1431 1479 (4,0) (2,4) [(1431,2343,3204),(1432,2343,3203),(1433,2343,3202),(1434,2343,3201),(1435,2343,3200),(1436,2343,3199),(1437,2343,3198),(1438,2343,3197),(1439,2343,3195),(1440,2343,3194),(1441,2343,3193),(1442,2343,3192),(1443,2343,3191),(1444,2343,3190),(1445,2343,3189),(1446,2343,3188),(1447,2343,3187),(1448,2343,3185),(1449,2343,3184),(1450,2343,3183),(1451,2343,3182),(1452,2343,3181),(1453,2343,3180),(1454,2343,3179),(1455,2343,3178),(1456,2343,3177),(1457,2343,3176),(1458,2343,3175),(1459,2343,3173),(1460,2343,3172),(1461,2343,3171),(1462,2343,3170),(1463,2343,3169),(1464,2343,3168),(1465,2343,3167),(1466,2343,3166),(1467,2343,3165),(1468,2343,3164),(1469,2343,3163),(1470,2343,3162),(1471,2343,3160),(1472,2343,3159),(1473,2343,3158),(1474,2343,3157),(1475,2343,3156),(1476,2343,3155),(1477,2343,3154),(1478,2343,3153)] q1431
abbrev q1527 : C 1527 (2,1) := advance 1479 1527 (2,4) (2,1) [(1479,2343,3152),(1480,2343,3151),(1481,2343,3150),(1482,2343,3149),(1483,2343,3148),(1484,2343,3147),(1485,2343,3146),(1486,2343,3144),(1487,2343,3143),(1488,2343,3142),(1489,2343,3141),(1490,2343,3140),(1491,2343,3139),(1492,2343,3138),(1493,2343,3137),(1494,2343,3136),(1495,2343,3135),(1496,2343,3134),(1497,2343,3133),(1498,2343,3132),(1499,2343,3131),(1500,2343,3130),(1501,2343,3129),(1502,2343,3128),(1503,2343,3127),(1504,2343,3126),(1505,2343,3125),(1506,2343,3123),(1507,2343,3122),(1508,2343,3121),(1509,2343,3120),(1510,2343,3119),(1511,2343,3118),(1512,2343,3117),(1513,2343,3116),(1514,2343,3115),(1515,2343,3114),(1516,2343,3113),(1517,2343,3112),(1518,2343,3111),(1519,2343,3110),(1520,2343,3109),(1521,2343,3108),(1522,2343,3107),(1523,2343,3106),(1524,2343,3105),(1525,2343,3104),(1526,2343,3103)] q1479
abbrev q1575 : C 1575 (1,2) := advance 1527 1575 (2,1) (1,2) [(1527,2343,3102),(1528,2343,3101),(1529,2343,3100),(1530,2343,3099),(1531,2343,3098),(1532,2343,3097),(1533,2343,3096),(1534,2343,3095),(1535,2343,3094),(1536,2343,3093),(1537,2343,3092),(1538,2343,3091),(1539,2343,3090),(1540,2343,3089),(1541,2343,3088),(1542,2343,3087),(1543,2343,3086),(1544,2343,3085),(1545,2343,3084),(1546,2343,3083),(1547,2343,3082),(1548,2343,3081),(1549,2343,3080),(1550,2343,3079),(1551,2343,3078),(1552,2343,3077),(1553,2343,3076),(1554,2343,3075),(1555,2343,3074),(1556,2343,3073),(1557,2343,3072),(1558,2343,3071),(1559,2343,3070),(1560,2343,3069),(1561,2343,3068),(1562,2343,3067),(1563,2343,3066),(1564,2343,3065),(1565,2343,3064),(1566,2343,3063),(1567,2343,3062),(1568,2343,3061),(1569,2343,3060),(1570,2343,3059),(1571,2343,3058),(1572,2343,3057),(1573,2343,3056),(1574,2343,3055)] q1527
abbrev q1623 : C 1623 (3,3) := advance 1575 1623 (1,2) (3,3) [(1575,2343,3054),(1576,2343,3053),(1577,2343,3052),(1578,2343,3051),(1579,2343,3050),(1580,2343,3049),(1581,2343,3048),(1582,2343,3048),(1583,2343,3047),(1584,2343,3046),(1585,2343,3045),(1586,2343,3044),(1587,2343,3043),(1588,2343,3042),(1589,2343,3041),(1590,2343,3040),(1591,2343,3039),(1592,2343,3038),(1593,2343,3037),(1594,2343,3036),(1595,2343,3035),(1596,2343,3034),(1597,2343,3033),(1598,2343,3032),(1599,2343,3031),(1600,2343,3030),(1601,2343,3029),(1602,2343,3028),(1603,2343,3027),(1604,2343,3027),(1605,2343,3026),(1606,2343,3025),(1607,2343,3024),(1608,2343,3023),(1609,2343,3022),(1610,2343,3021),(1611,2343,3020),(1612,2343,3019),(1613,2343,3018),(1614,2343,3017),(1615,2343,3016),(1616,2343,3015),(1617,2343,3014),(1618,2343,3013),(1619,2343,3012),(1620,2343,3012),(1621,2343,3011),(1622,2343,3010)] q1575
abbrev q1671 : C 1671 (3,1) := advance 1623 1671 (3,3) (3,1) [(1623,2343,3009),(1624,2343,3008),(1625,2343,3007),(1626,2343,3006),(1627,2343,3005),(1628,2343,3004),(1629,2343,3003),(1630,2343,3002),(1631,2343,3001),(1632,2343,3000),(1633,2343,3000),(1634,2343,2999),(1635,2343,2998),(1636,2343,2997),(1637,2343,2996),(1638,2343,2995),(1639,2343,2994),(1640,2343,2993),(1641,2343,2992),(1642,2343,2991),(1643,2343,2990),(1644,2343,2989),(1645,2343,2989),(1646,2343,2988),(1647,2343,2987),(1648,2343,2986),(1649,2343,2985),(1650,2343,2984),(1651,2343,2983),(1652,2343,2982),(1653,2343,2981),(1654,2343,2980),(1655,2343,2980),(1656,2343,2979),(1657,2343,2978),(1658,2343,2977),(1659,2343,2976),(1660,2343,2975),(1661,2343,2974),(1662,2343,2973),(1663,2343,2972),(1664,2343,2971),(1665,2343,2971),(1666,2343,2970),(1667,2343,2969),(1668,2343,2968),(1669,2343,2967),(1670,2343,2966)] q1623
abbrev q1719 : C 1719 (4,1) := advance 1671 1719 (3,1) (4,1) [(1671,2343,2965),(1672,2343,2964),(1673,2343,2963),(1674,2343,2963),(1675,2343,2962),(1676,2343,2961),(1677,2343,2960),(1678,2343,2959),(1679,2343,2958),(1680,2343,2957),(1681,2343,2956),(1682,2343,2956),(1683,2343,2955),(1684,2343,2954),(1685,2343,2953),(1686,2343,2952),(1687,2343,2951),(1688,2343,2950),(1689,2343,2949),(1690,2343,2948),(1691,2343,2948),(1692,2343,2947),(1693,2343,2946),(1694,2343,2945),(1695,2343,2944),(1696,2343,2943),(1697,2343,2942),(1698,2343,2942),(1699,2343,2941),(1700,2343,2940),(1701,2343,2939),(1702,2343,2938),(1703,2343,2937),(1704,2343,2936),(1705,2343,2935),(1706,2343,2935),(1707,2343,2934),(1708,2343,2933),(1709,2343,2932),(1710,2343,2931),(1711,2343,2930),(1712,2343,2929),(1713,2343,2929),(1714,2343,2928),(1715,2343,2927),(1716,2343,2926),(1717,2343,2925),(1718,2343,2924)] q1671
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q1767 : C 1767 (1,1) := advance 1719 1767 (4,1) (1,1) [(1719,2343,2924),(1720,2343,2923),(1721,2343,2922),(1722,2343,2921),(1723,2343,2920),(1724,2343,2919),(1725,2343,2918),(1726,2343,2918),(1727,2343,2917),(1728,2343,2916),(1729,2343,2915),(1730,2343,2914),(1731,2343,2913),(1732,2343,2913),(1733,2343,2912),(1734,2343,2911),(1735,2343,2910),(1736,2343,2909),(1737,2343,2908),(1738,2343,2907),(1739,2343,2907),(1740,2343,2906),(1741,2343,2905),(1742,2343,2904),(1743,2343,2903),(1744,2343,2902),(1745,2343,2902),(1746,2343,2901),(1747,2343,2900),(1748,2343,2899),(1749,2343,2898),(1750,2343,2897),(1751,2343,2897),(1752,2343,2896),(1753,2343,2895),(1754,2343,2894),(1755,2343,2893),(1756,2343,2893),(1757,2343,2892),(1758,2343,2891),(1759,2343,2890),(1760,2343,2889),(1761,2343,2888),(1762,2343,2888),(1763,2343,2887),(1764,2343,2886),(1765,2343,2885),(1766,2343,2884)] q1719
abbrev q1815 : C 1815 (1,0) := advance 1767 1815 (1,1) (1,0) [(1767,2343,2884),(1768,2343,2883),(1769,2343,2882),(1770,2343,2881),(1771,2343,2880),(1772,2343,2879),(1773,2343,2879),(1774,2343,2878),(1775,2343,2877),(1776,2343,2876),(1777,2343,2875),(1778,2343,2875),(1779,2343,2874),(1780,2343,2873),(1781,2343,2872),(1782,2343,2871),(1783,2343,2871),(1784,2343,2870),(1785,2343,2869),(1786,2343,2868),(1787,2343,2867),(1788,2343,2867),(1789,2343,2866),(1790,2343,2865),(1791,2343,2864),(1792,2343,2863),(1793,2343,2863),(1794,2343,2862),(1795,2343,2861),(1796,2343,2860),(1797,2343,2859),(1798,2343,2859),(1799,2343,2858),(1800,2343,2857),(1801,2343,2856),(1802,2343,2855),(1803,2343,2855),(1804,2343,2854),(1805,2343,2853),(1806,2343,2852),(1807,2343,2851),(1808,2343,2851),(1809,2343,2850),(1810,2343,2849),(1811,2343,2848),(1812,2343,2847),(1813,2343,2847),(1814,2343,2846)] q1767
abbrev q1863 : C 1863 (4,0) := advance 1815 1863 (1,0) (4,0) [(1815,2343,2845),(1816,2343,2844),(1817,2343,2844),(1818,2343,2843),(1819,2343,2842),(1820,2343,2841),(1821,2343,2840),(1822,2343,2840),(1823,2343,2839),(1824,2343,2838),(1825,2343,2837),(1826,2343,2837),(1827,2343,2836),(1828,2343,2835),(1829,2343,2834),(1830,2343,2833),(1831,2343,2833),(1832,2343,2832),(1833,2343,2831),(1834,2343,2830),(1835,2343,2830),(1836,2343,2829),(1837,2343,2828),(1838,2343,2827),(1839,2343,2826),(1840,2343,2826),(1841,2343,2825),(1842,2343,2824),(1843,2343,2823),(1844,2343,2823),(1845,2343,2822),(1846,2343,2821),(1847,2343,2820),(1848,2343,2820),(1849,2343,2819),(1850,2343,2818),(1851,2343,2817),(1852,2343,2817),(1853,2343,2816),(1854,2343,2815),(1855,2343,2814),(1856,2343,2814),(1857,2343,2813),(1858,2343,2812),(1859,2343,2811),(1860,2343,2810),(1861,2343,2810),(1862,2343,2809)] q1815
abbrev q1911 : C 1911 (0,2) := advance 1863 1911 (4,0) (0,2) [(1863,2343,2808),(1864,2343,2807),(1865,2343,2807),(1866,2343,2806),(1867,2343,2805),(1868,2343,2804),(1869,2343,2804),(1870,2343,2803),(1871,2343,2802),(1872,2343,2801),(1873,2343,2801),(1874,2343,2800),(1875,2343,2799),(1876,2343,2798),(1877,2343,2798),(1878,2343,2797),(1879,2343,2796),(1880,2343,2795),(1881,2343,2795),(1882,2343,2794),(1883,2343,2793),(1884,2343,2793),(1885,2343,2792),(1886,2343,2791),(1887,2343,2790),(1888,2343,2790),(1889,2343,2789),(1890,2343,2788),(1891,2343,2787),(1892,2343,2787),(1893,2343,2786),(1894,2343,2785),(1895,2343,2784),(1896,2343,2784),(1897,2343,2783),(1898,2343,2782),(1899,2343,2781),(1900,2343,2781),(1901,2343,2780),(1902,2343,2779),(1903,2343,2779),(1904,2343,2778),(1905,2343,2777),(1906,2343,2776),(1907,2343,2776),(1908,2343,2775),(1909,2343,2774),(1910,2343,2773)] q1863
abbrev q1959 : C 1959 (0,2) := advance 1911 1959 (0,2) (0,2) [(1911,2343,2773),(1912,2343,2772),(1913,2343,2771),(1914,2343,2771),(1915,2343,2770),(1916,2343,2769),(1917,2343,2768),(1918,2343,2768),(1919,2343,2767),(1920,2343,2766),(1921,2343,2765),(1922,2343,2765),(1923,2343,2764),(1924,2343,2763),(1925,2343,2763),(1926,2343,2762),(1927,2343,2761),(1928,2343,2760),(1929,2343,2760),(1930,2343,2759),(1931,2343,2758),(1932,2343,2758),(1933,2343,2757),(1934,2343,2756),(1935,2343,2755),(1936,2343,2755),(1937,2343,2754),(1938,2343,2753),(1939,2343,2753),(1940,2343,2752),(1941,2343,2751),(1942,2343,2750),(1943,2343,2750),(1944,2343,2749),(1945,2343,2748),(1946,2343,2748),(1947,2343,2747),(1948,2343,2746),(1949,2343,2746),(1950,2343,2745),(1951,2343,2744),(1952,2343,2743),(1953,2343,2743),(1954,2343,2742),(1955,2343,2741),(1956,2343,2741),(1957,2343,2740),(1958,2343,2739)] q1911
abbrev q2007 : C 2007 (4,2) := advance 1959 2007 (0,2) (4,2) [(1959,2343,2739),(1960,2343,2738),(1961,2343,2737),(1962,2343,2736),(1963,2343,2736),(1964,2343,2735),(1965,2343,2734),(1966,2343,2734),(1967,2343,2733),(1968,2343,2732),(1969,2343,2732),(1970,2343,2731),(1971,2343,2730),(1972,2343,2729),(1973,2343,2729),(1974,2343,2728),(1975,2343,2727),(1976,2343,2727),(1977,2343,2726),(1978,2343,2725),(1979,2343,2725),(1980,2343,2724),(1981,2343,2723),(1982,2343,2723),(1983,2343,2722),(1984,2343,2721),(1985,2343,2721),(1986,2343,2720),(1987,2343,2719),(1988,2343,2718),(1989,2343,2718),(1990,2343,2717),(1991,2343,2716),(1992,2343,2716),(1993,2343,2715),(1994,2343,2714),(1995,2343,2714),(1996,2343,2713),(1997,2343,2712),(1998,2343,2712),(1999,2343,2711),(2000,2343,2710),(2001,2343,2710),(2002,2343,2709),(2003,2343,2708),(2004,2343,2708),(2005,2343,2707),(2006,2343,2706)] q1959
abbrev q2055 : C 2055 (0,4) := advance 2007 2055 (4,2) (0,4) [(2007,2343,2706),(2008,2343,2705),(2009,2343,2704),(2010,2343,2704),(2011,2343,2703),(2012,2343,2702),(2013,2343,2702),(2014,2343,2701),(2015,2343,2700),(2016,2343,2700),(2017,2343,2699),(2018,2343,2698),(2019,2343,2698),(2020,2343,2697),(2021,2343,2696),(2022,2343,2696),(2023,2343,2695),(2024,2343,2694),(2025,2343,2694),(2026,2343,2693),(2027,2343,2692),(2028,2343,2692),(2029,2343,2691),(2030,2343,2690),(2031,2343,2690),(2032,2343,2689),(2033,2343,2688),(2034,2343,2688),(2035,2343,2687),(2036,2343,2686),(2037,2343,2686),(2038,2343,2685),(2039,2343,2684),(2040,2343,2684),(2041,2343,2683),(2042,2343,2682),(2043,2343,2682),(2044,2343,2681),(2045,2343,2680),(2046,2343,2680),(2047,2343,2679),(2048,2343,2678),(2049,2343,2678),(2050,2343,2677),(2051,2343,2676),(2052,2343,2676),(2053,2343,2675),(2054,2343,2674)] q2007
abbrev q2103 : C 2103 (4,4) := advance 2055 2103 (0,4) (4,4) [(2055,2343,2674),(2056,2343,2673),(2057,2343,2672),(2058,2343,2672),(2059,2343,2671),(2060,2343,2671),(2061,2343,2670),(2062,2343,2669),(2063,2343,2669),(2064,2343,2668),(2065,2343,2667),(2066,2343,2667),(2067,2343,2666),(2068,2343,2665),(2069,2343,2665),(2070,2343,2664),(2071,2343,2663),(2072,2343,2663),(2073,2343,2662),(2074,2343,2661),(2075,2343,2661),(2076,2343,2660),(2077,2343,2660),(2078,2343,2659),(2079,2343,2658),(2080,2343,2658),(2081,2343,2657),(2082,2343,2656),(2083,2343,2656),(2084,2343,2655),(2085,2343,2654),(2086,2343,2654),(2087,2343,2653),(2088,2343,2653),(2089,2343,2652),(2090,2343,2651),(2091,2343,2651),(2092,2343,2650),(2093,2343,2649),(2094,2343,2649),(2095,2343,2648),(2096,2343,2647),(2097,2343,2647),(2098,2343,2646),(2099,2343,2646),(2100,2343,2645),(2101,2343,2644),(2102,2343,2644)] q2055
abbrev q2151 : C 2151 (2,3) := advance 2103 2151 (4,4) (2,3) [(2103,2343,2643),(2104,2343,2642),(2105,2343,2642),(2106,2343,2641),(2107,2343,2641),(2108,2343,2640),(2109,2343,2639),(2110,2343,2639),(2111,2343,2638),(2112,2343,2637),(2113,2343,2637),(2114,2343,2636),(2115,2343,2636),(2116,2343,2635),(2117,2343,2634),(2118,2343,2634),(2119,2343,2633),(2120,2343,2632),(2121,2343,2632),(2122,2343,2631),(2123,2343,2631),(2124,2343,2630),(2125,2343,2629),(2126,2343,2629),(2127,2343,2628),(2128,2343,2627),(2129,2343,2627),(2130,2343,2626),(2131,2343,2626),(2132,2343,2625),(2133,2343,2624),(2134,2343,2624),(2135,2343,2623),(2136,2343,2623),(2137,2343,2622),(2138,2343,2621),(2139,2343,2621),(2140,2343,2620),(2141,2343,2619),(2142,2343,2619),(2143,2343,2618),(2144,2343,2618),(2145,2343,2617),(2146,2343,2616),(2147,2343,2616),(2148,2343,2615),(2149,2343,2615),(2150,2343,2614)] q2103
abbrev q2199 : C 2199 (2,1) := advance 2151 2199 (2,3) (2,1) [(2151,2343,2613),(2152,2343,2613),(2153,2343,2612),(2154,2343,2612),(2155,2343,2611),(2156,2343,2610),(2157,2343,2610),(2158,2343,2609),(2159,2343,2609),(2160,2343,2608),(2161,2343,2607),(2162,2343,2607),(2163,2343,2606),(2164,2343,2606),(2165,2343,2605),(2166,2343,2604),(2167,2343,2604),(2168,2343,2603),(2169,2343,2603),(2170,2343,2602),(2171,2343,2601),(2172,2343,2601),(2173,2343,2600),(2174,2343,2600),(2175,2343,2599),(2176,2343,2598),(2177,2343,2598),(2178,2343,2597),(2179,2343,2597),(2180,2343,2596),(2181,2343,2595),(2182,2343,2595),(2183,2343,2594),(2184,2343,2594),(2185,2343,2593),(2186,2343,2592),(2187,2343,2592),(2188,2343,2591),(2189,2343,2591),(2190,2343,2590),(2191,2343,2589),(2192,2343,2589),(2193,2343,2588),(2194,2343,2588),(2195,2343,2587),(2196,2343,2586),(2197,2343,2586),(2198,2343,2585)] q2151
abbrev q2247 : C 2247 (1,4) := advance 2199 2247 (2,1) (1,4) [(2199,2343,2585),(2200,2343,2584),(2201,2343,2584),(2202,2343,2583),(2203,2343,2582),(2204,2343,2582),(2205,2343,2581),(2206,2343,2581),(2207,2343,2580),(2208,2343,2579),(2209,2343,2579),(2210,2343,2578),(2211,2343,2578),(2212,2343,2577),(2213,2343,2577),(2214,2343,2576),(2215,2343,2575),(2216,2343,2575),(2217,2343,2574),(2218,2343,2574),(2219,2343,2573),(2220,2343,2572),(2221,2343,2572),(2222,2343,2571),(2223,2343,2571),(2224,2343,2570),(2225,2343,2570),(2226,2343,2569),(2227,2343,2568),(2228,2343,2568),(2229,2343,2567),(2230,2343,2567),(2231,2343,2566),(2232,2343,2566),(2233,2343,2565),(2234,2343,2564),(2235,2343,2564),(2236,2343,2563),(2237,2343,2563),(2238,2343,2562),(2239,2343,2562),(2240,2343,2561),(2241,2343,2560),(2242,2343,2560),(2243,2343,2559),(2244,2343,2559),(2245,2343,2558),(2246,2343,2558)] q2199
abbrev q2295 : C 2295 (1,3) := advance 2247 2295 (1,4) (1,3) [(2247,2343,2557),(2248,2343,2556),(2249,2343,2556),(2250,2343,2555),(2251,2343,2555),(2252,2343,2554),(2253,2343,2554),(2254,2343,2553),(2255,2343,2552),(2256,2343,2552),(2257,2343,2551),(2258,2343,2551),(2259,2343,2550),(2260,2343,2550),(2261,2343,2549),(2262,2343,2548),(2263,2343,2548),(2264,2343,2547),(2265,2343,2547),(2266,2343,2546),(2267,2343,2546),(2268,2343,2545),(2269,2343,2545),(2270,2343,2544),(2271,2343,2543),(2272,2343,2543),(2273,2343,2542),(2274,2343,2542),(2275,2343,2541),(2276,2343,2541),(2277,2343,2540),(2278,2343,2539),(2279,2343,2539),(2280,2343,2538),(2281,2343,2538),(2282,2343,2537),(2283,2343,2537),(2284,2343,2536),(2285,2343,2536),(2286,2343,2535),(2287,2343,2534),(2288,2343,2534),(2289,2343,2533),(2290,2343,2533),(2291,2343,2532),(2292,2343,2532),(2293,2343,2531),(2294,2343,2531)] q2247
end H2EI2
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev q2343 : C 2343 (3,2) := advance 2295 2343 (1,3) (3,2) [(2295,2343,2530),(2296,2343,2529),(2297,2343,2529),(2298,2343,2528),(2299,2343,2528),(2300,2343,2527),(2301,2343,2527),(2302,2343,2526),(2303,2343,2526),(2304,2343,2525),(2305,2343,2525),(2306,2343,2524),(2307,2343,2523),(2308,2343,2523),(2309,2343,2522),(2310,2343,2522),(2311,2343,2521),(2312,2343,2521),(2313,2343,2520),(2314,2343,2520),(2315,2343,2519),(2316,2343,2519),(2317,2343,2518),(2318,2343,2517),(2319,2343,2517),(2320,2343,2516),(2321,2343,2516),(2322,2343,2515),(2323,2343,2515),(2324,2343,2514),(2325,2343,2514),(2326,2343,2513),(2327,2343,2513),(2328,2343,2512),(2329,2343,2512),(2330,2343,2511),(2331,2343,2510),(2332,2343,2510),(2333,2343,2509),(2334,2343,2509),(2335,2343,2508),(2336,2343,2508),(2337,2343,2507),(2338,2343,2507),(2339,2343,2506),(2340,2343,2506),(2341,2343,2505),(2342,2343,2505)] q2295
abbrev q2391 : C 2391 (3,0) := advance 2343 2391 (3,2) (3,0) [(2343,2343,2504),(2344,2343,2503),(2345,2343,2503),(2346,2343,2502),(2347,2343,2502),(2348,2343,2501),(2349,2343,2501),(2350,2343,2500),(2351,2343,2500),(2352,2343,2499),(2353,2343,2499),(2354,2343,2498),(2355,2343,2498),(2356,2343,2497),(2357,2343,2497),(2358,2343,2496),(2359,2343,2495),(2360,2343,2495),(2361,2343,2494),(2362,2343,2494),(2363,2343,2493),(2364,2343,2493),(2365,2343,2492),(2366,2343,2492),(2367,2343,2491),(2368,2343,2491),(2369,2343,2490),(2370,2343,2490),(2371,2343,2489),(2372,2343,2489),(2373,2343,2488),(2374,2343,2488),(2375,2343,2487),(2376,2343,2487),(2377,2343,2486),(2378,2343,2485),(2379,2343,2485),(2380,2343,2484),(2381,2343,2484),(2382,2343,2483),(2383,2343,2483),(2384,2343,2482),(2385,2343,2482),(2386,2343,2481),(2387,2343,2481),(2388,2343,2480),(2389,2343,2480),(2390,2343,2479)] q2343
abbrev q2439 : C 2439 (3,4) := advance 2391 2439 (3,0) (3,4) [(2391,2343,2479),(2392,2343,2478),(2393,2343,2478),(2394,2343,2477),(2395,2343,2477),(2396,2343,2476),(2397,2343,2476),(2398,2343,2475),(2399,2343,2475),(2400,2343,2474),(2401,2343,2474),(2402,2343,2473),(2403,2343,2473),(2404,2343,2472),(2405,2343,2471),(2406,2343,2471),(2407,2343,2470),(2408,2343,2470),(2409,2343,2469),(2410,2343,2469),(2411,2343,2468),(2412,2343,2468),(2413,2343,2467),(2414,2343,2467),(2415,2343,2466),(2416,2343,2466),(2417,2343,2465),(2418,2343,2465),(2419,2343,2464),(2420,2343,2464),(2421,2343,2463),(2422,2343,2463),(2423,2343,2462),(2424,2343,2462),(2425,2343,2461),(2426,2343,2461),(2427,2343,2460),(2428,2343,2460),(2429,2343,2459),(2430,2343,2459),(2431,2343,2458),(2432,2343,2458),(2433,2343,2457),(2434,2343,2457),(2435,2343,2456),(2436,2343,2456),(2437,2343,2455),(2438,2343,2455)] q2391
abbrev q2487 : C 2487 (3,3) := advance 2439 2487 (3,4) (3,3) [(2439,2343,2454),(2440,2343,2454),(2441,2343,2453),(2442,2343,2453),(2443,2343,2452),(2444,2343,2452),(2445,2343,2451),(2446,2343,2451),(2447,2343,2450),(2448,2343,2450),(2449,2343,2449),(2450,2343,2449),(2451,2343,2448),(2452,2343,2448),(2453,2343,2447),(2454,2343,2447),(2455,2343,2446),(2456,2343,2446),(2457,2343,2445),(2458,2343,2445),(2459,2343,2444),(2460,2343,2444),(2461,2343,2443),(2462,2343,2443),(2463,2343,2442),(2464,2343,2442),(2465,2343,2441),(2466,2343,2441),(2467,2343,2440),(2468,2343,2440),(2469,2343,2439),(2470,2343,2439),(2471,2343,2438),(2472,2343,2438),(2473,2343,2437),(2474,2343,2437),(2475,2343,2436),(2476,2343,2436),(2477,2343,2435),(2478,2343,2435),(2479,2343,2434),(2480,2343,2434),(2481,2343,2433),(2482,2343,2433),(2483,2343,2432),(2484,2343,2432),(2485,2343,2431),(2486,2343,2431)] q2439
abbrev q2535 : C 2535 (3,0) := advance 2487 2535 (3,3) (3,0) [(2487,2343,2430),(2488,2343,2430),(2489,2343,2429),(2490,2343,2429),(2491,2343,2428),(2492,2343,2428),(2493,2343,2427),(2494,2343,2427),(2495,2343,2426),(2496,2343,2426),(2497,2343,2426),(2498,2343,2425),(2499,2343,2425),(2500,2343,2424),(2501,2343,2424),(2502,2343,2423),(2503,2343,2423),(2504,2343,2422),(2505,2343,2422),(2506,2343,2421),(2507,2343,2421),(2508,2343,2420),(2509,2343,2420),(2510,2343,2419),(2511,2343,2419),(2512,2343,2418),(2513,2343,2418),(2514,2343,2417),(2515,2343,2417),(2516,2343,2416),(2517,2343,2416),(2518,2343,2415),(2519,2343,2415),(2520,2343,2414),(2521,2343,2414),(2522,2343,2413),(2523,2343,2413),(2524,2343,2412),(2525,2343,2412),(2526,2343,2412),(2527,2343,2411),(2528,2343,2411),(2529,2343,2410),(2530,2343,2410),(2531,2343,2409),(2532,2343,2409),(2533,2343,2408),(2534,2343,2408)] q2487
abbrev q2583 : C 2583 (0,3) := advance 2535 2583 (3,0) (0,3) [(2535,2343,2407),(2536,2343,2407),(2537,2343,2406),(2538,2343,2406),(2539,2343,2405),(2540,2343,2405),(2541,2343,2404),(2542,2343,2404),(2543,2343,2403),(2544,2343,2403),(2545,2343,2403),(2546,2343,2402),(2547,2343,2402),(2548,2343,2401),(2549,2343,2401),(2550,2343,2400),(2551,2343,2400),(2552,2343,2399),(2553,2343,2399),(2554,2343,2398),(2555,2343,2398),(2556,2343,2397),(2557,2343,2397),(2558,2343,2396),(2559,2343,2396),(2560,2343,2395),(2561,2343,2395),(2562,2343,2395),(2563,2343,2394),(2564,2343,2394),(2565,2343,2393),(2566,2343,2393),(2567,2343,2392),(2568,2343,2392),(2569,2343,2391),(2570,2343,2391),(2571,2343,2390),(2572,2343,2390),(2573,2343,2389),(2574,2343,2389),(2575,2343,2388),(2576,2343,2388),(2577,2343,2388),(2578,2343,2387),(2579,2343,2387),(2580,2343,2386),(2581,2343,2386),(2582,2343,2385)] q2535
abbrev q2631 : C 2631 (0,3) := advance 2583 2631 (0,3) (0,3) [(2583,2343,2385),(2584,2343,2384),(2585,2343,2384),(2586,2343,2383),(2587,2343,2383),(2588,2343,2382),(2589,2343,2382),(2590,2343,2382),(2591,2343,2381),(2592,2343,2381),(2593,2343,2380),(2594,2343,2380),(2595,2343,2379),(2596,2343,2379),(2597,2343,2378),(2598,2343,2378),(2599,2343,2377),(2600,2343,2377),(2601,2343,2377),(2602,2343,2376),(2603,2343,2376),(2604,2343,2375),(2605,2343,2375),(2606,2343,2374),(2607,2343,2374),(2608,2343,2373),(2609,2343,2373),(2610,2343,2372),(2611,2343,2372),(2612,2343,2371),(2613,2343,2371),(2614,2343,2371),(2615,2343,2370),(2616,2343,2370),(2617,2343,2369),(2618,2343,2369),(2619,2343,2368),(2620,2343,2368),(2621,2343,2367),(2622,2343,2367),(2623,2343,2367),(2624,2343,2366),(2625,2343,2366),(2626,2343,2365),(2627,2343,2365),(2628,2343,2364),(2629,2343,2364),(2630,2343,2363)] q2583
abbrev q2679 : C 2679 (2,0) := advance 2631 2679 (0,3) (2,0) [(2631,2343,2363),(2632,2343,2362),(2633,2343,2362),(2634,2343,2362),(2635,2343,2361),(2636,2343,2361),(2637,2343,2360),(2638,2343,2360),(2639,2343,2359),(2640,2343,2359),(2641,2343,2358),(2642,2343,2358),(2643,2343,2358),(2644,2343,2357),(2645,2343,2357),(2646,2343,2356),(2647,2343,2356),(2648,2343,2355),(2649,2343,2355),(2650,2343,2354),(2651,2343,2354),(2652,2343,2354),(2653,2343,2353),(2654,2343,2353),(2655,2343,2352),(2656,2343,2352),(2657,2343,2351),(2658,2343,2351),(2659,2343,2350),(2660,2343,2350),(2661,2343,2350),(2662,2343,2349),(2663,2343,2349),(2664,2343,2348),(2665,2343,2348),(2666,2343,2347),(2667,2343,2347),(2668,2343,2346),(2669,2343,2346),(2670,2343,2346),(2671,2343,2345),(2672,2343,2345),(2673,2343,2344),(2674,2343,2344),(2675,2343,2343),(2676,2343,2343),(2677,2343,2343),(2678,2343,2342)] q2631
end H2EI2
end

section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI2
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size2342 : (primes 2342).length = 347 := by decide +kernel
theorem pi2342 : Nat.primeCounting 2342 = 347 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2342
theorem card_S : (Sset 2343 31110).card = 3003 := by
  have h1 : Sset 2343 31110 = Nat.primesLE 31110 \ Nat.primesLE 2342 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 2342 ⊆ Nat.primesLE 31110 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi31110, pi2342]
theorem catI_res : (∑ r ∈ Sset 2343 31110, Inner r (31110 + 1) 31110 30110134441897) % 5 = 1 := by
  have hU := QI_final H2EI2.q2679 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 30110134441897 / r / p ≤ 30110134441897 / 2343 / 2343 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (30110134441897 / r / p + 1) / 2 ≤ 2742446 := by
      have h2 : 30110134441897 / 2343 / 2343 = 5484892 := by decide
      omega
    omega)
  have hc := catI (x := 30110134441897) (y := 31110) (Re := 2343) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi31110] at hc
  have hq := sq_sum 3003 357 3350
  have hU' := (Int.natCast_modEq_iff (n := 5)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 3003, (k : ℤ) * ((k : ℤ) + 357 + 1 - 3350)) = Q at hc hq
  generalize (∑ r ∈ Sset 2343 31110, ∑ p ∈ Pset r 31110, (Fc 2400 (tt 30110134441897 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI2
end

section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
set_option maxRecDepth 100000 in
def v1P2 : leafSum 11092009835083 22301 148 2 f2 (posMask 22301 148 (primes 22301)) = 777224482725 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N2 : leafSum 11092009835083 22301 148 2 f2 (negMask 22301 148 (primes 22301)) = 780416430091 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_2 : Inner 2 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 9
  rw [v1P2, v1N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P3 : leafSum 11092009835083 22301 148 3 f3 (posMask 22301 148 (primes 22301)) = 305908348014 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N3 : leafSum 11092009835083 22301 148 3 f3 (negMask 22301 148 (primes 22301)) = 312130305688 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_3 : Inner 3 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 9
  rw [v1P3, v1N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P5 : leafSum 11092009835083 22301 148 5 f5 (posMask 22301 148 (primes 22301)) = 146390138117 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N5 : leafSum 11092009835083 22301 148 5 f5 (negMask 22301 148 (primes 22301)) = 154914850101 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_5 : Inner 5 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 9
  rw [v1P5, v1N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P7 : leafSum 11092009835083 22301 148 7 f7 (posMask 22301 148 (primes 22301)) = 83935607814 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N7 : leafSum 11092009835083 22301 148 7 f7 (negMask 22301 148 (primes 22301)) = 98178476116 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_7 : Inner 7 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 9
  rw [v1P7, v1N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P11 : leafSum 11092009835083 22301 148 11 f11 (posMask 22301 148 (primes 22301)) = 48109583085 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N11 : leafSum 11092009835083 22301 148 11 f11 (negMask 22301 148 (primes 22301)) = 64239195508 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_11 : Inner 11 (22301+1) 22301 11092009835083 ≡ 8 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 9
  rw [v1P11, v1N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P13 : leafSum 11092009835083 22301 148 13 f13 (posMask 22301 148 (primes 22301)) = 33640418430 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N13 : leafSum 11092009835083 22301 148 13 f13 (negMask 22301 148 (primes 22301)) = 52345184690 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_13 : Inner 13 (22301+1) 22301 11092009835083 ≡ 7 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 9
  rw [v1P13, v1N13] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P2 : leafSum 30110134441897 31110 175 2 f2 (posMask 31110 175 (primes 31110)) = 2130071573672 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N2 : leafSum 30110134441897 31110 175 2 f2 (negMask 31110 175 (primes 31110)) = 2100768481309 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_2 : Inner 2 (31110+1) 31110 30110134441897 ≡ 3 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 5
  rw [v2P2, v2N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P3 : leafSum 30110134441897 31110 175 3 f3 (posMask 31110 175 (primes 31110)) = 839147010056 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N3 : leafSum 30110134441897 31110 175 3 f3 (negMask 31110 175 (primes 31110)) = 836658260140 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_3 : Inner 3 (31110+1) 31110 30110134441897 ≡ 1 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 5
  rw [v2P3, v2N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P5 : leafSum 30110134441897 31110 175 5 f5 (posMask 31110 175 (primes 31110)) = 400871524750 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N5 : leafSum 30110134441897 31110 175 5 f5 (negMask 31110 175 (primes 31110)) = 417337049747 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_5 : Inner 5 (31110+1) 31110 30110134441897 ≡ 3 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 5
  rw [v2P5, v2N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P7 : leafSum 30110134441897 31110 175 7 f7 (posMask 31110 175 (primes 31110)) = 232818124934 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N7 : leafSum 30110134441897 31110 175 7 f7 (negMask 31110 175 (primes 31110)) = 261284915806 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_7 : Inner 7 (31110+1) 31110 30110134441897 ≡ 3 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 5
  rw [v2P7, v2N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P11 : leafSum 30110134441897 31110 175 11 f11 (posMask 31110 175 (primes 31110)) = 135317555420 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N11 : leafSum 30110134441897 31110 175 11 f11 (negMask 31110 175 (primes 31110)) = 169784252949 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_11 : Inner 11 (31110+1) 31110 30110134441897 ≡ 1 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 5
  rw [v2P11, v2N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P13 : leafSum 30110134441897 31110 175 13 f13 (posMask 31110 175 (primes 31110)) = 95701765408 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N13 : leafSum 30110134441897 31110 175 13 f13 (negMask 31110 175 (primes 31110)) = 137458830122 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_13 : Inner 13 (31110+1) 31110 30110134441897 ≡ 1 [ZMOD 5] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 5
  rw [v2P13, v2N13] at h
  exact h.trans (by decide)
end H2Levels
end

section
open H2Blocks H2P2 H2TargetRank H2WheelF H2FL
namespace H2P2Target1
abbrev C := Q 11092009835083 22302 3330467 262144 9
theorem q0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (5:ℤ) ≡ (Nat.primeCounting 22301 : ℤ) [ZMOD 9] := by rw [pi22301]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 5 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 22302 ∨ (t ≤ 22302 ∧ 22302 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (evalF 11092009835083 22302 3330467 9 6 5 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  run_okFL (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) ht
    (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
abbrev q1 : C 1 (6,0) := advance 0 1 22302 (0,0) (6,0) q0
abbrev q17 : C 17 (6,1) := advance 1 16 3072 (6,0) (6,1) q1
abbrev q33 : C 33 (5,4) := advance 17 16 4352 (6,1) (5,4) q17
abbrev q49 : C 49 (4,5) := advance 33 16 5120 (5,4) (4,5) q33
abbrev q65 : C 65 (8,7) := advance 49 16 5888 (4,5) (8,7) q49
abbrev q81 : C 81 (5,8) := advance 65 16 6656 (8,7) (5,8) q65
abbrev q97 : C 97 (5,2) := advance 81 16 7168 (5,8) (5,2) q81
abbrev q113 : C 113 (3,5) := advance 97 16 7936 (5,2) (3,5) q97
abbrev q129 : C 129 (1,8) := advance 113 16 8448 (3,5) (1,8) q113
abbrev q145 : C 145 (3,5) := advance 129 16 8960 (1,8) (3,5) q129
abbrev q161 : C 161 (3,0) := advance 145 16 9216 (3,5) (3,0) q145
abbrev q177 : C 177 (0,7) := advance 161 16 9728 (3,0) (0,7) q161
abbrev q193 : C 193 (5,3) := advance 177 16 10240 (0,7) (5,3) q177
abbrev q209 : C 209 (0,6) := advance 193 16 10496 (5,3) (0,6) q193
abbrev q225 : C 225 (8,0) := advance 209 16 11008 (0,6) (8,0) q209
abbrev q241 : C 241 (5,5) := advance 225 16 11264 (8,0) (5,5) q225
abbrev q257 : C 257 (1,1) := advance 241 16 11776 (5,5) (1,1) q241
abbrev q273 : C 273 (0,1) := advance 257 16 12032 (1,1) (0,1) q257
abbrev q289 : C 289 (5,7) := advance 273 16 12544 (0,1) (5,7) q273
abbrev q305 : C 305 (4,1) := advance 289 16 12800 (5,7) (4,1) q289
abbrev q321 : C 321 (6,8) := advance 305 16 13056 (4,1) (6,8) q305
abbrev q337 : C 337 (1,7) := advance 321 16 13312 (6,8) (1,7) q321
abbrev q353 : C 353 (6,7) := advance 337 16 13824 (1,7) (6,7) q337
abbrev q369 : C 369 (6,0) := advance 353 16 14080 (6,7) (6,0) q353
abbrev q385 : C 385 (2,2) := advance 369 16 14336 (6,0) (2,2) q369
abbrev q401 : C 401 (4,0) := advance 385 16 14592 (2,2) (4,0) q385
abbrev q417 : C 417 (3,7) := advance 401 16 14848 (4,0) (3,7) q401
abbrev q433 : C 433 (1,6) := advance 417 16 15104 (3,7) (1,6) q417
abbrev q449 : C 449 (3,5) := advance 433 16 15360 (1,6) (3,5) q433
abbrev q465 : C 465 (3,0) := advance 449 16 15616 (3,5) (3,0) q449
abbrev q481 : C 481 (8,2) := advance 465 16 16128 (3,0) (8,2) q465
abbrev q497 : C 497 (5,8) := advance 481 16 16384 (8,2) (5,8) q481
abbrev q513 : C 513 (0,6) := advance 497 16 16640 (5,8) (0,6) q497
abbrev q529 : C 529 (2,3) := advance 513 16 16896 (0,6) (2,3) q513
abbrev q545 : C 545 (1,0) := advance 529 16 17152 (2,3) (1,0) q529
abbrev q561 : C 561 (3,2) := advance 545 16 17152 (1,0) (3,2) q545
abbrev q577 : C 577 (1,8) := advance 561 16 17408 (3,2) (1,8) q561
abbrev q593 : C 593 (5,0) := advance 577 16 17664 (1,8) (5,0) q577
abbrev q609 : C 609 (0,8) := advance 593 16 17920 (5,0) (0,8) q593
abbrev q625 : C 625 (8,1) := advance 609 16 18176 (0,8) (8,1) q609
abbrev q641 : C 641 (5,1) := advance 625 16 18432 (8,1) (5,1) q625
abbrev q657 : C 657 (5,8) := advance 641 16 18688 (5,1) (5,8) q641
abbrev q673 : C 673 (0,3) := advance 657 16 18944 (5,8) (0,3) q657
abbrev q689 : C 689 (3,4) := advance 673 16 19200 (0,3) (3,4) q673
abbrev q705 : C 705 (4,2) := advance 689 16 19456 (3,4) (4,2) q689
abbrev q721 : C 721 (5,7) := advance 705 16 19456 (4,2) (5,7) q705
abbrev q737 : C 737 (2,1) := advance 721 16 19712 (5,7) (2,1) q721
abbrev q753 : C 753 (7,2) := advance 737 16 19968 (2,1) (7,2) q737
abbrev q769 : C 769 (1,5) := advance 753 16 20224 (7,2) (1,5) q753
abbrev q785 : C 785 (5,4) := advance 769 16 20480 (1,5) (5,4) q769
abbrev q801 : C 801 (0,8) := advance 785 16 20736 (5,4) (0,8) q785
abbrev q817 : C 817 (3,6) := advance 801 16 20736 (0,8) (3,6) q801
abbrev q833 : C 833 (5,0) := advance 817 16 20992 (3,6) (5,0) q817
abbrev q849 : C 849 (3,7) := advance 833 16 21248 (5,0) (3,7) q833
abbrev q865 : C 865 (6,4) := advance 849 16 21504 (3,7) (6,4) q849
abbrev q881 : C 881 (4,0) := advance 865 16 21504 (6,4) (4,0) q865
abbrev q897 : C 897 (2,7) := advance 881 16 21760 (4,0) (2,7) q881
abbrev q913 : C 913 (1,4) := advance 897 16 22016 (2,7) (1,4) q897
abbrev q929 : C 929 (1,6) := advance 913 16 22272 (1,4) (1,6) q913
abbrev q945 : C 945 (2,3) := advance 929 16 22272 (1,6) (2,3) q929
abbrev q949 : C 949 (4,7) := advance 945 4 22302 (2,3) (4,7) q945
end H2P2Target1
end

section
open Finset
namespace H2Phi
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end

section
open Finset
namespace H2Assemble
open H2Phi H2Lmo H2Masks H2Enum H2Primes
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
end

section
open Finset H2TargetOrd H2TargetRank H2Rank H2Assemble H2Lmo
namespace H2Target
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
theorem identity1 : (Nat.primeCounting 11092009835083 : ℤ) + remaining 11092009835083 22301 3330467 = 22341888068 := by
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  have hr := sum_pi_sub_one 22301 3330467
  rw [hn, pi22301] at hr
  have hr' : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, Nat.primeCounting (p-1)) = 28541728892 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord1, hr', hn]
  change _ + _ + (Nat.primeCounting 3330466 : ℤ) - _ - _ = _
  rw [pi3330466]
  decide
theorem finish1 (h : remaining 11092009835083 22301 3330467 % 9 = 7) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  have := identity1
  omega
theorem identity2 : (Nat.primeCounting 30110134441897 : ℤ) + remaining 30110134441897 31110 5487271 = 119285421455 := by
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  have hr := sum_pi_sub_one 31110 5487271
  rw [hn, pi31110] at hr
  have hr' : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, Nat.primeCounting (p-1)) = 72184320776 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord2, hr', hn]
  change _ + _ + (Nat.primeCounting 5487270 : ℤ) - _ - _ = _
  rw [pi5487270]
  decide
theorem finish2 (h : remaining 30110134441897 31110 5487271 % 5 = 2) :
    Nat.primeCounting 30110134441897 % 5 = 3 := by
  have := identity2
  omega
end H2Target
end

section
open Finset H2P2 H2Rank H2Target H2TargetRank H2Lmo
namespace H2P2Target1
theorem quotient : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime,
    (Nat.primeCounting (11092009835083/p) : ℤ)) % 9 = 0 := by
  have h := p2_final q949 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 11092009835083) hp.1.1 (by decide : 0 < 22302)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (236437+w) % 9 = 7) : w % 9 = 0 := by omega
  exact drop _ h
theorem finish_spec (h : Spec (22301+1) 22301 11092009835083 % 9 = 7) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  apply finish1
  unfold remaining
  have := quotient
  omega
end H2P2Target1
end

section
open H2Blocks H2P2 H2TargetRank H2WheelF H2FL
namespace H2P2Target2
abbrev C := Q 30110134441897 31111 5487271 262144 5
theorem q0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (0:ℤ) ≡ (Nat.primeCounting 31110 : ℤ) [ZMOD 5] := by rw [pi31110]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 5 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 31111 ∨ (t ≤ 31111 ∧ 31111 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (evalF 30110134441897 31111 5487271 5 4 0 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  run_okFL (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) ht
    (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
abbrev q1 : C 1 (1,0) := advance 0 1 31111 (0,0) (1,0) q0
abbrev q17 : C 17 (2,0) := advance 1 16 3072 (1,0) (2,0) q1
abbrev q33 : C 33 (2,2) := advance 17 16 4352 (2,0) (2,2) q17
abbrev q49 : C 49 (1,4) := advance 33 16 5120 (2,2) (1,4) q33
abbrev q65 : C 65 (3,2) := advance 49 16 5888 (1,4) (3,2) q49
abbrev q81 : C 81 (3,1) := advance 65 16 6656 (3,2) (3,1) q65
abbrev q97 : C 97 (1,1) := advance 81 16 7168 (3,1) (1,1) q81
abbrev q113 : C 113 (2,4) := advance 97 16 7936 (1,1) (2,4) q97
abbrev q129 : C 129 (3,2) := advance 113 16 8448 (2,4) (3,2) q113
abbrev q145 : C 145 (3,4) := advance 129 16 8960 (3,2) (3,4) q129
abbrev q161 : C 161 (0,0) := advance 145 16 9216 (3,4) (0,0) q145
abbrev q177 : C 177 (3,2) := advance 161 16 9728 (0,0) (3,2) q161
abbrev q193 : C 193 (4,2) := advance 177 16 10240 (3,2) (4,2) q177
abbrev q209 : C 209 (4,4) := advance 193 16 10496 (4,2) (4,4) q193
abbrev q225 : C 225 (4,1) := advance 209 16 11008 (4,4) (4,1) q209
abbrev q241 : C 241 (4,0) := advance 225 16 11264 (4,1) (4,0) q225
abbrev q257 : C 257 (3,3) := advance 241 16 11776 (4,0) (3,3) q241
abbrev q273 : C 273 (4,0) := advance 257 16 12032 (3,3) (4,0) q257
abbrev q289 : C 289 (4,1) := advance 273 16 12544 (4,0) (4,1) q273
abbrev q305 : C 305 (1,4) := advance 289 16 12800 (4,1) (1,4) q289
abbrev q321 : C 321 (1,0) := advance 305 16 13056 (1,4) (1,0) q305
abbrev q337 : C 337 (0,1) := advance 321 16 13312 (1,0) (0,1) q321
abbrev q353 : C 353 (4,1) := advance 337 16 13824 (0,1) (4,1) q337
abbrev q369 : C 369 (2,1) := advance 353 16 14080 (4,1) (2,1) q353
abbrev q385 : C 385 (3,2) := advance 369 16 14336 (2,1) (3,2) q369
abbrev q401 : C 401 (1,4) := advance 385 16 14592 (3,2) (1,4) q385
abbrev q417 : C 417 (2,2) := advance 401 16 14848 (1,4) (2,2) q401
abbrev q433 : C 433 (2,2) := advance 417 16 15104 (2,2) (2,2) q417
abbrev q449 : C 449 (0,0) := advance 433 16 15360 (2,2) (0,0) q433
abbrev q465 : C 465 (0,1) := advance 449 16 15616 (0,0) (0,1) q449
abbrev q481 : C 481 (2,3) := advance 465 16 16128 (0,1) (2,3) q465
abbrev q497 : C 497 (3,0) := advance 481 16 16384 (2,3) (3,0) q481
abbrev q513 : C 513 (0,0) := advance 497 16 16640 (3,0) (0,0) q497
abbrev q529 : C 529 (3,0) := advance 513 16 16896 (0,0) (3,0) q513
abbrev q545 : C 545 (4,4) := advance 529 16 17152 (3,0) (4,4) q529
abbrev q561 : C 561 (3,4) := advance 545 16 17152 (4,4) (3,4) q545
abbrev q577 : C 577 (2,0) := advance 561 16 17408 (3,4) (2,0) q561
abbrev q593 : C 593 (1,3) := advance 577 16 17664 (2,0) (1,3) q577
abbrev q609 : C 609 (3,3) := advance 593 16 17920 (1,3) (3,3) q593
abbrev q625 : C 625 (2,1) := advance 609 16 18176 (3,3) (2,1) q609
abbrev q641 : C 641 (2,3) := advance 625 16 18432 (2,1) (2,3) q625
abbrev q657 : C 657 (0,2) := advance 641 16 18688 (2,3) (0,2) q641
abbrev q673 : C 673 (0,4) := advance 657 16 18944 (0,2) (0,4) q657
abbrev q689 : C 689 (1,0) := advance 673 16 19200 (0,4) (1,0) q673
abbrev q705 : C 705 (3,2) := advance 689 16 19456 (1,0) (3,2) q689
abbrev q721 : C 721 (2,1) := advance 705 16 19456 (3,2) (2,1) q705
abbrev q737 : C 737 (1,4) := advance 721 16 19712 (2,1) (1,4) q721
abbrev q753 : C 753 (2,4) := advance 737 16 19968 (1,4) (2,4) q737
abbrev q769 : C 769 (1,1) := advance 753 16 20224 (2,4) (1,1) q753
abbrev q785 : C 785 (1,4) := advance 769 16 20480 (1,1) (1,4) q769
abbrev q801 : C 801 (2,0) := advance 785 16 20736 (1,4) (2,0) q785
abbrev q817 : C 817 (1,2) := advance 801 16 20736 (2,0) (1,2) q801
abbrev q833 : C 833 (0,0) := advance 817 16 20992 (1,2) (0,0) q817
abbrev q849 : C 849 (2,0) := advance 833 16 21248 (0,0) (2,0) q833
abbrev q865 : C 865 (1,2) := advance 849 16 21504 (2,0) (1,2) q849
abbrev q881 : C 881 (4,3) := advance 865 16 21504 (1,2) (4,3) q865
abbrev q897 : C 897 (0,4) := advance 881 16 21760 (4,3) (0,4) q881
abbrev q913 : C 913 (2,2) := advance 897 16 22016 (0,4) (2,2) q897
abbrev q929 : C 929 (2,2) := advance 913 16 22272 (2,2) (2,2) q913
abbrev q945 : C 945 (1,0) := advance 929 16 22272 (2,2) (1,0) q929
abbrev q961 : C 961 (2,3) := advance 945 16 22528 (1,0) (2,3) q945
abbrev q977 : C 977 (1,4) := advance 961 16 22784 (2,3) (1,4) q961
abbrev q993 : C 993 (4,3) := advance 977 16 23040 (1,4) (4,3) q977
abbrev q1009 : C 1009 (2,0) := advance 993 16 23040 (4,3) (2,0) q993
abbrev q1025 : C 1025 (3,3) := advance 1009 16 23296 (2,0) (3,3) q1009
abbrev q1041 : C 1041 (2,4) := advance 1025 16 23552 (3,3) (2,4) q1025
abbrev q1057 : C 1057 (3,3) := advance 1041 16 23552 (2,4) (3,3) q1041
abbrev q1073 : C 1073 (3,3) := advance 1057 16 23808 (3,3) (3,3) q1057
abbrev q1089 : C 1089 (1,1) := advance 1073 16 24064 (3,3) (1,1) q1073
abbrev q1105 : C 1105 (0,1) := advance 1089 16 24320 (1,1) (0,1) q1089
abbrev q1121 : C 1121 (1,1) := advance 1105 16 24320 (0,1) (1,1) q1105
abbrev q1137 : C 1137 (1,4) := advance 1121 16 24576 (1,1) (1,4) q1121
abbrev q1153 : C 1153 (4,1) := advance 1137 16 24832 (1,4) (4,1) q1137
abbrev q1169 : C 1169 (3,1) := advance 1153 16 24832 (4,1) (3,1) q1153
abbrev q1185 : C 1185 (1,1) := advance 1169 16 25088 (3,1) (1,1) q1169
abbrev q1201 : C 1201 (4,2) := advance 1185 16 25344 (1,1) (4,2) q1185
abbrev q1217 : C 1217 (0,2) := advance 1201 16 25344 (4,2) (0,2) q1201
abbrev q1233 : C 1233 (1,4) := advance 1217 16 25600 (0,2) (1,4) q1217
abbrev q1249 : C 1249 (4,0) := advance 1233 16 25600 (1,4) (4,0) q1233
abbrev q1265 : C 1265 (1,0) := advance 1249 16 25856 (4,0) (1,0) q1249
abbrev q1281 : C 1281 (3,1) := advance 1265 16 26112 (1,0) (3,1) q1265
abbrev q1297 : C 1297 (1,3) := advance 1281 16 26112 (3,1) (1,3) q1281
abbrev q1313 : C 1313 (0,4) := advance 1297 16 26368 (1,3) (0,4) q1297
abbrev q1329 : C 1329 (1,4) := advance 1313 16 26624 (0,4) (1,4) q1313
abbrev q1345 : C 1345 (4,2) := advance 1329 16 26624 (1,4) (4,2) q1329
abbrev q1361 : C 1361 (2,1) := advance 1345 16 26880 (4,2) (2,1) q1345
abbrev q1377 : C 1377 (0,3) := advance 1361 16 26880 (2,1) (0,3) q1361
abbrev q1393 : C 1393 (0,1) := advance 1377 16 27136 (0,3) (0,1) q1377
abbrev q1409 : C 1409 (4,3) := advance 1393 16 27392 (0,1) (4,3) q1393
abbrev q1425 : C 1425 (0,3) := advance 1409 16 27392 (4,3) (0,3) q1409
abbrev q1441 : C 1441 (2,4) := advance 1425 16 27648 (0,3) (2,4) q1425
abbrev q1457 : C 1457 (4,1) := advance 1441 16 27648 (2,4) (4,1) q1441
abbrev q1473 : C 1473 (1,2) := advance 1457 16 27904 (4,1) (1,2) q1457
abbrev q1489 : C 1489 (2,2) := advance 1473 16 28160 (1,2) (2,2) q1473
abbrev q1505 : C 1505 (1,0) := advance 1489 16 28160 (2,2) (1,0) q1489
abbrev q1521 : C 1521 (4,1) := advance 1505 16 28416 (1,0) (4,1) q1505
abbrev q1537 : C 1537 (4,1) := advance 1521 16 28416 (4,1) (4,1) q1521
abbrev q1553 : C 1553 (4,3) := advance 1537 16 28672 (4,1) (4,3) q1537
abbrev q1569 : C 1569 (3,4) := advance 1553 16 28928 (4,3) (3,4) q1553
abbrev q1585 : C 1585 (3,0) := advance 1569 16 28928 (3,4) (3,0) q1569
abbrev q1601 : C 1601 (3,1) := advance 1585 16 29184 (3,0) (3,1) q1585
abbrev q1617 : C 1617 (1,2) := advance 1601 16 29184 (3,1) (1,2) q1601
abbrev q1633 : C 1633 (3,0) := advance 1617 16 29440 (1,2) (3,0) q1617
abbrev q1649 : C 1649 (4,3) := advance 1633 16 29440 (3,0) (4,3) q1633
abbrev q1665 : C 1665 (0,2) := advance 1649 16 29696 (4,3) (0,2) q1649
abbrev q1681 : C 1681 (0,2) := advance 1665 16 29696 (0,2) (0,2) q1665
abbrev q1697 : C 1697 (0,0) := advance 1681 16 29952 (0,2) (0,0) q1681
abbrev q1713 : C 1713 (1,1) := advance 1697 16 30208 (0,0) (1,1) q1697
abbrev q1729 : C 1729 (1,4) := advance 1713 16 30208 (1,1) (1,4) q1713
abbrev q1745 : C 1745 (3,4) := advance 1729 16 30464 (1,4) (3,4) q1729
abbrev q1761 : C 1761 (3,3) := advance 1745 16 30464 (3,4) (3,3) q1745
abbrev q1777 : C 1777 (1,2) := advance 1761 16 30720 (3,3) (1,2) q1761
abbrev q1793 : C 1793 (3,4) := advance 1777 16 30720 (1,2) (3,4) q1777
abbrev q1809 : C 1809 (4,2) := advance 1793 16 30976 (3,4) (4,2) q1793
abbrev q1825 : C 1825 (2,2) := advance 1809 16 30976 (4,2) (2,2) q1809
abbrev q1841 : C 1841 (0,0) := advance 1825 16 31111 (2,2) (0,0) q1825
abbrev q1846 : C 1846 (0,4) := advance 1841 5 31111 (0,0) (0,4) q1841
end H2P2Target2
end

section
open Finset H2P2 H2Rank H2Target H2TargetRank H2Lmo
namespace H2P2Target2
theorem quotient : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime,
    (Nat.primeCounting (30110134441897/p) : ℤ)) % 5 = 0 := by
  have h := p2_final q1846 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 30110134441897) hp.1.1 (by decide : 0 < 31111)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (376624+w) % 5 = 4) : w % 5 = 0 := by omega
  exact drop _ h
theorem finish_spec (h : Spec (31110+1) 31110 30110134441897 % 5 = 2) :
    Nat.primeCounting 30110134441897 % 5 = 3 := by
  apply finish2
  unfold remaining
  have := quotient
  omega
end H2P2Target2
end

section
open Finset H2Lmo H2EasyI H2Levels
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
theorem finish1 (hm : mid 11092009835083 22301 1825 % 9 = 1) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  apply H2P2Target1.finish_spec
  have hi := H2CatI1.catI_res
  have hs := (((((inner1_2.add inner1_3).add inner1_5).add inner1_7).add inner1_11).add inner1_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (22301+1) 22301 11092009835083) ≡ 35 [ZMOD 9] :=
    (small (fun r => H2Lmo.Inner r (22301+1) 22301 11092009835083)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 35 [ZMOD 9]) (h2 : b % 9 = 1) (h3 : c % 9 = 7) :
      (a+b+c) % 9 = 7 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 11092009835083) (y := 22301) (Re := 1825) (by decide) (by decide)]
  exact combine _ _ _ hsm hm hi
theorem finish2 (hm : mid 30110134441897 31110 2343 % 5 = 4) :
    Nat.primeCounting 30110134441897 % 5 = 3 := by
  apply H2P2Target2.finish_spec
  have hi := H2CatI2.catI_res
  have hs := (((((inner2_2.add inner2_3).add inner2_5).add inner2_7).add inner2_11).add inner2_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (31110+1) 31110 30110134441897) ≡ 12 [ZMOD 5] :=
    (small (fun r => H2Lmo.Inner r (31110+1) 31110 30110134441897)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 12 [ZMOD 5]) (h2 : b % 5 = 4) (h3 : c % 5 = 1) :
      (a+b+c) % 5 = 2 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 30110134441897) (y := 31110) (Re := 2343) (by decide) (by decide)]
  exact combine _ _ _ hsm hm hi
end H2Finish
end

section
open H2MiddleChain H2MiddleTotal H2Finish
namespace H2Mid1
theorem middle : mid 11092009835083 22301 1825 % 9 = 1 := by
  have h := finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 9)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans q248774656
theorem endpoint : Nat.primeCounting 11092009835083 % 9 = 7 := H2Finish.finish1 middle
end H2Mid1
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun
namespace H2MidLit2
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
noncomputable def blockValueL (g V A S W : ℕ) : ℤ :=
  fastSweep 30110134441897 31110 A S g W V PL NL ML (Nat.sub (Nat.pow 2 S) 1) RL
noncomputable def runL (g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL g V a S W) (ih (Nat.add a S))) n A
theorem runL_eq (g V S W n A : ℕ) : runL g V S W n A = run 30110134441897 31110 2343 175 g V S W n A := by
  have hb : ∀ a, blockValueL g V a S W = blockValue 30110134441897 31110 2343 175 g V a S W := by
    intro a; unfold blockValueL blockValue; rw [PL_eq, NL_eq, ML_eq, RL_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL g V A S W) (runL g V S W n (Nat.add A S)) =
      Int.add (blockValue 30110134441897 31110 2343 175 g V A S W) (run 30110134441897 31110 2343 175 g V S W n (Nat.add A S))
    rw [hb, ih]
end H2MidLit2
end

section
namespace H2Mid2
open H2MiddleRun H2MiddleChain H2TargetOrd
abbrev Q (a : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 a ≡ v [ZMOD 5]
abbrev E (S W n a : ℕ) (v : ℤ) : Prop :=
  H2MidLit2.runL 4 13 S W n a % 5 = v
theorem q0 : Q 0 0 := by rw [Q, start]
theorem next {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 4*2^W) (he : E S W n a c)
    (hq : Q a b) (hd : (b+c)%5 = d) : Q (a+n*S) d := by
  have h := chain (x := 30110134441897) (Re := 2343) (s := 175) (V := 13)
    (by decide) (by decide) sorted31110 (by decide) (by decide) hc
    (by decide) (by decide : 2^4 ≡ 1 [MOD 5]) n a
  have hh : run 30110134441897 31110 2343 175 4 13 S W n a ≡ c [ZMOD 5] :=
    (Int.mod_modEq _ _).symm.trans (show run 30110134441897 31110 2343 175 4 13 S W n a % 5 ≡ c [ZMOD 5] from (H2MidLit2.runL_eq 4 13 S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
end H2Mid2
end

section
open H2GroupedMiddle H2FastMid H2MidLit2
namespace H2Mid2
theorem runG_ok (S W n A : ℕ) (hS : S ≤ 4*2^W) :
    runG 30110134441897 31110 4 13 S W PL NL RL ML n A ≡ runL 4 13 S W n A [ZMOD 5] := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add _ _ ≡ Int.add _ _ [ZMOD 5]
    exact Int.ModEq.add (evalSweep_ok (by decide) (by decide) (by decide) hS ML _ RL) (ih _)
theorem nextF {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 4*2^W)
    (he : runGF 30110134441897 31110 4 13 S W PL NL RL ML n a % 5 = c)
    (hq : Q a b) (hd : (b+c)%5 = d) : Q (a+n*S) d := by
  rw [runGF_eq] at he
  exact next hc (Eq.trans (runG_ok S W n a hc).symm he) hq hd
end H2Mid2
end

section
namespace H2Mid2
theorem advance (a S W n : ℕ) (b c d : ℤ) (h : Q a b)
    (hc : S ≤ 4*2^W := by decide)
    (he : H2FastMid.runGF 30110134441897 31110 4 13 S W H2MidLit2.PL H2MidLit2.NL H2MidLit2.RL H2MidLit2.ML n a % 5 = c := by set_option maxRecDepth 200000 in decide +kernel)
    (hd : (b+c)%5 = d := by decide) : Q (a+n*S) d := nextF hc he h hd
abbrev q8192 : Q 8192 4 := advance 0 4096 10 2 0 4 4 q0
abbrev q16384 : Q 16384 3 := advance 8192 4096 10 2 4 4 3 q8192
abbrev q24576 : Q 24576 2 := advance 16384 4096 10 2 3 4 2 q16384
abbrev q32768 : Q 32768 0 := advance 24576 4096 10 2 2 3 0 q24576
abbrev q40960 : Q 40960 2 := advance 32768 4096 10 2 0 2 2 q32768
abbrev q49152 : Q 49152 1 := advance 40960 4096 10 2 2 4 1 q40960
abbrev q57344 : Q 57344 0 := advance 49152 4096 10 2 1 4 0 q49152
abbrev q65536 : Q 65536 0 := advance 57344 4096 10 2 0 0 0 q57344
abbrev q73728 : Q 73728 2 := advance 65536 4096 10 2 0 2 2 q65536
abbrev q81920 : Q 81920 0 := advance 73728 4096 10 2 2 3 0 q73728
abbrev q90112 : Q 90112 4 := advance 81920 4096 10 2 0 4 4 q81920
abbrev q98304 : Q 98304 3 := advance 90112 4096 10 2 4 4 3 q90112
end H2Mid2
end

section
namespace H2Mid2
abbrev q106496 : Q 106496 0 := advance 98304 4096 10 2 3 2 0 q98304
abbrev q114688 : Q 114688 0 := advance 106496 4096 10 2 0 0 0 q106496
abbrev q122880 : Q 122880 4 := advance 114688 4096 10 2 0 4 4 q114688
abbrev q131072 : Q 131072 2 := advance 122880 4096 10 2 4 3 2 q122880
abbrev q139264 : Q 139264 0 := advance 131072 4096 10 2 2 3 0 q131072
abbrev q147456 : Q 147456 0 := advance 139264 4096 10 2 0 0 0 q139264
abbrev q155648 : Q 155648 1 := advance 147456 4096 10 2 0 1 1 q147456
abbrev q163840 : Q 163840 0 := advance 155648 4096 10 2 1 4 0 q155648
abbrev q172032 : Q 172032 3 := advance 163840 4096 10 2 0 3 3 q163840
abbrev q180224 : Q 180224 2 := advance 172032 4096 10 2 3 4 2 q172032
abbrev q188416 : Q 188416 1 := advance 180224 4096 10 2 2 4 1 q180224
abbrev q196608 : Q 196608 4 := advance 188416 4096 10 2 1 3 4 q188416
end H2Mid2
end

section
namespace H2Mid2
abbrev q204800 : Q 204800 2 := advance 196608 4096 10 2 4 3 2 q196608
abbrev q212992 : Q 212992 3 := advance 204800 4096 10 2 2 1 3 q204800
abbrev q221184 : Q 221184 1 := advance 212992 4096 10 2 3 3 1 q212992
abbrev q229376 : Q 229376 4 := advance 221184 4096 10 2 1 3 4 q221184
abbrev q237568 : Q 237568 3 := advance 229376 4096 10 2 4 4 3 q229376
abbrev q245760 : Q 245760 3 := advance 237568 4096 10 2 3 0 3 q237568
abbrev q253952 : Q 253952 0 := advance 245760 4096 10 2 3 2 0 q245760
abbrev q262144 : Q 262144 3 := advance 253952 4096 10 2 0 3 3 q253952
abbrev q270336 : Q 270336 3 := advance 262144 4096 10 2 3 0 3 q262144
abbrev q278528 : Q 278528 2 := advance 270336 4096 10 2 3 4 2 q270336
abbrev q286720 : Q 286720 0 := advance 278528 4096 10 2 2 3 0 q278528
abbrev q294912 : Q 294912 0 := advance 286720 4096 10 2 0 0 0 q286720
end H2Mid2
end

section
namespace H2Mid2
abbrev q303104 : Q 303104 4 := advance 294912 4096 10 2 0 4 4 q294912
abbrev q311296 : Q 311296 3 := advance 303104 4096 10 2 4 4 3 q303104
abbrev q319488 : Q 319488 4 := advance 311296 4096 10 2 3 1 4 q311296
abbrev q327680 : Q 327680 2 := advance 319488 4096 10 2 4 3 2 q319488
abbrev q335872 : Q 335872 3 := advance 327680 4096 10 2 2 1 3 q327680
abbrev q344064 : Q 344064 4 := advance 335872 4096 10 2 3 1 4 q335872
abbrev q352256 : Q 352256 1 := advance 344064 4096 10 2 4 2 1 q344064
abbrev q360448 : Q 360448 2 := advance 352256 4096 10 2 1 1 2 q352256
abbrev q368640 : Q 368640 2 := advance 360448 4096 10 2 2 0 2 q360448
abbrev q376832 : Q 376832 0 := advance 368640 4096 10 2 2 3 0 q368640
abbrev q385024 : Q 385024 0 := advance 376832 4096 10 2 0 0 0 q376832
abbrev q393216 : Q 393216 0 := advance 385024 4096 10 2 0 0 0 q385024
end H2Mid2
end

section
namespace H2Mid2
abbrev q401408 : Q 401408 4 := advance 393216 4096 10 2 0 4 4 q393216
abbrev q409600 : Q 409600 4 := advance 401408 4096 10 2 4 0 4 q401408
abbrev q417792 : Q 417792 2 := advance 409600 4096 10 2 4 3 2 q409600
abbrev q425984 : Q 425984 4 := advance 417792 4096 10 2 2 2 4 q417792
abbrev q434176 : Q 434176 4 := advance 425984 4096 10 2 4 0 4 q425984
abbrev q442368 : Q 442368 4 := advance 434176 4096 10 2 4 0 4 q434176
abbrev q450560 : Q 450560 0 := advance 442368 4096 10 2 4 1 0 q442368
abbrev q458752 : Q 458752 1 := advance 450560 4096 10 2 0 1 1 q450560
abbrev q466944 : Q 466944 2 := advance 458752 4096 10 2 1 1 2 q458752
abbrev q475136 : Q 475136 4 := advance 466944 4096 10 2 2 2 4 q466944
abbrev q483328 : Q 483328 2 := advance 475136 4096 10 2 4 3 2 q475136
abbrev q491520 : Q 491520 4 := advance 483328 4096 10 2 2 2 4 q483328
end H2Mid2
end

section
namespace H2Mid2
abbrev q499712 : Q 499712 1 := advance 491520 4096 10 2 4 2 1 q491520
abbrev q507904 : Q 507904 3 := advance 499712 4096 10 2 1 2 3 q499712
abbrev q516096 : Q 516096 1 := advance 507904 4096 10 2 3 3 1 q507904
abbrev q524288 : Q 524288 4 := advance 516096 4096 10 2 1 3 4 q516096
abbrev q532480 : Q 532480 3 := advance 524288 4096 10 2 4 4 3 q524288
abbrev q540672 : Q 540672 1 := advance 532480 4096 10 2 3 3 1 q532480
abbrev q548864 : Q 548864 3 := advance 540672 4096 10 2 1 2 3 q540672
abbrev q557056 : Q 557056 1 := advance 548864 4096 10 2 3 3 1 q548864
abbrev q565248 : Q 565248 3 := advance 557056 4096 10 2 1 2 3 q557056
abbrev q573440 : Q 573440 3 := advance 565248 4096 10 2 3 0 3 q565248
abbrev q581632 : Q 581632 4 := advance 573440 4096 10 2 3 1 4 q573440
abbrev q589824 : Q 589824 0 := advance 581632 4096 10 2 4 1 0 q581632
end H2Mid2
end

section
namespace H2Mid2
abbrev q598016 : Q 598016 3 := advance 589824 4096 10 2 0 3 3 q589824
abbrev q606208 : Q 606208 0 := advance 598016 4096 10 2 3 2 0 q598016
abbrev q614400 : Q 614400 4 := advance 606208 4096 10 2 0 4 4 q606208
abbrev q622592 : Q 622592 1 := advance 614400 4096 10 2 4 2 1 q614400
abbrev q630784 : Q 630784 0 := advance 622592 4096 10 2 1 4 0 q622592
abbrev q638976 : Q 638976 3 := advance 630784 4096 10 2 0 3 3 q630784
abbrev q647168 : Q 647168 3 := advance 638976 4096 10 2 3 0 3 q638976
abbrev q655360 : Q 655360 3 := advance 647168 4096 10 2 3 0 3 q647168
abbrev q663552 : Q 663552 3 := advance 655360 4096 10 2 3 0 3 q655360
abbrev q671744 : Q 671744 1 := advance 663552 4096 10 2 3 3 1 q663552
abbrev q679936 : Q 679936 3 := advance 671744 4096 10 2 1 2 3 q671744
abbrev q688128 : Q 688128 2 := advance 679936 4096 10 2 3 4 2 q679936
end H2Mid2
end

section
namespace H2Mid2
abbrev q696320 : Q 696320 2 := advance 688128 4096 10 2 2 0 2 q688128
abbrev q704512 : Q 704512 1 := advance 696320 4096 10 2 2 4 1 q696320
abbrev q712704 : Q 712704 2 := advance 704512 4096 10 2 1 1 2 q704512
abbrev q720896 : Q 720896 2 := advance 712704 4096 10 2 2 0 2 q712704
abbrev q729088 : Q 729088 1 := advance 720896 4096 10 2 2 4 1 q720896
abbrev q737280 : Q 737280 2 := advance 729088 4096 10 2 1 1 2 q729088
abbrev q745472 : Q 745472 0 := advance 737280 4096 10 2 2 3 0 q737280
abbrev q753664 : Q 753664 4 := advance 745472 4096 10 2 0 4 4 q745472
abbrev q761856 : Q 761856 1 := advance 753664 4096 10 2 4 2 1 q753664
abbrev q770048 : Q 770048 1 := advance 761856 4096 10 2 1 0 1 q761856
abbrev q778240 : Q 778240 1 := advance 770048 4096 10 2 1 0 1 q770048
abbrev q786432 : Q 786432 1 := advance 778240 4096 10 2 1 0 1 q778240
end H2Mid2
end

section
namespace H2Mid2
abbrev q794624 : Q 794624 4 := advance 786432 4096 10 2 1 3 4 q786432
abbrev q802816 : Q 802816 3 := advance 794624 4096 10 2 4 4 3 q794624
abbrev q811008 : Q 811008 3 := advance 802816 4096 10 2 3 0 3 q802816
abbrev q819200 : Q 819200 1 := advance 811008 4096 10 2 3 3 1 q811008
abbrev q827392 : Q 827392 4 := advance 819200 4096 10 2 1 3 4 q819200
abbrev q835584 : Q 835584 4 := advance 827392 4096 10 2 4 0 4 q827392
abbrev q843776 : Q 843776 0 := advance 835584 4096 10 2 4 1 0 q835584
abbrev q851968 : Q 851968 3 := advance 843776 4096 10 2 0 3 3 q843776
abbrev q860160 : Q 860160 0 := advance 851968 4096 10 2 3 2 0 q851968
abbrev q868352 : Q 868352 1 := advance 860160 4096 10 2 0 1 1 q860160
abbrev q876544 : Q 876544 1 := advance 868352 4096 10 2 1 0 1 q868352
abbrev q884736 : Q 884736 0 := advance 876544 4096 10 2 1 4 0 q876544
end H2Mid2
end

section
namespace H2Mid2
abbrev q892928 : Q 892928 0 := advance 884736 4096 10 2 0 0 0 q884736
abbrev q901120 : Q 901120 0 := advance 892928 4096 10 2 0 0 0 q892928
abbrev q909312 : Q 909312 2 := advance 901120 4096 10 2 0 2 2 q901120
abbrev q917504 : Q 917504 4 := advance 909312 4096 10 2 2 2 4 q909312
abbrev q925696 : Q 925696 3 := advance 917504 4096 10 2 4 4 3 q917504
abbrev q933888 : Q 933888 0 := advance 925696 4096 10 2 3 2 0 q925696
abbrev q942080 : Q 942080 3 := advance 933888 4096 10 2 0 3 3 q933888
abbrev q950272 : Q 950272 4 := advance 942080 4096 10 2 3 1 4 q942080
abbrev q958464 : Q 958464 1 := advance 950272 4096 10 2 4 2 1 q950272
abbrev q966656 : Q 966656 1 := advance 958464 4096 10 2 1 0 1 q958464
abbrev q974848 : Q 974848 2 := advance 966656 4096 10 2 1 1 2 q966656
abbrev q983040 : Q 983040 3 := advance 974848 4096 10 2 2 1 3 q974848
end H2Mid2
end

section
namespace H2Mid2
abbrev q991232 : Q 991232 3 := advance 983040 4096 10 2 3 0 3 q983040
abbrev q999424 : Q 999424 3 := advance 991232 4096 10 2 3 0 3 q991232
abbrev q1007616 : Q 1007616 3 := advance 999424 4096 10 2 3 0 3 q999424
abbrev q1015808 : Q 1015808 1 := advance 1007616 4096 10 2 3 3 1 q1007616
abbrev q1024000 : Q 1024000 2 := advance 1015808 4096 10 2 1 1 2 q1015808
abbrev q1032192 : Q 1032192 2 := advance 1024000 4096 10 2 2 0 2 q1024000
abbrev q1040384 : Q 1040384 3 := advance 1032192 4096 10 2 2 1 3 q1032192
abbrev q1048576 : Q 1048576 2 := advance 1040384 4096 10 2 3 4 2 q1040384
abbrev q1097728 : Q 1097728 1 := advance 1048576 16384 12 3 2 4 1 q1048576
abbrev q1146880 : Q 1146880 4 := advance 1097728 16384 12 3 1 3 4 q1097728
abbrev q1196032 : Q 1196032 1 := advance 1146880 16384 12 3 4 2 1 q1146880
abbrev q1245184 : Q 1245184 0 := advance 1196032 16384 12 3 1 4 0 q1196032
end H2Mid2
end

section
namespace H2Mid2
abbrev q1294336 : Q 1294336 2 := advance 1245184 16384 12 3 0 2 2 q1245184
abbrev q1343488 : Q 1343488 0 := advance 1294336 16384 12 3 2 3 0 q1294336
abbrev q1392640 : Q 1392640 1 := advance 1343488 16384 12 3 0 1 1 q1343488
abbrev q1441792 : Q 1441792 0 := advance 1392640 16384 12 3 1 4 0 q1392640
abbrev q1490944 : Q 1490944 4 := advance 1441792 16384 12 3 0 4 4 q1441792
abbrev q1540096 : Q 1540096 0 := advance 1490944 16384 12 3 4 1 0 q1490944
abbrev q1589248 : Q 1589248 2 := advance 1540096 16384 12 3 0 2 2 q1540096
abbrev q1638400 : Q 1638400 4 := advance 1589248 16384 12 3 2 2 4 q1589248
abbrev q1687552 : Q 1687552 2 := advance 1638400 16384 12 3 4 3 2 q1638400
abbrev q1736704 : Q 1736704 1 := advance 1687552 16384 12 3 2 4 1 q1687552
abbrev q1785856 : Q 1785856 4 := advance 1736704 16384 12 3 1 3 4 q1736704
abbrev q1835008 : Q 1835008 2 := advance 1785856 16384 12 3 4 3 2 q1785856
end H2Mid2
end

section
namespace H2Mid2
abbrev q1884160 : Q 1884160 1 := advance 1835008 16384 12 3 2 4 1 q1835008
abbrev q1933312 : Q 1933312 0 := advance 1884160 16384 12 3 1 4 0 q1884160
abbrev q1982464 : Q 1982464 0 := advance 1933312 16384 12 3 0 0 0 q1933312
abbrev q2031616 : Q 2031616 0 := advance 1982464 16384 12 3 0 0 0 q1982464
abbrev q2080768 : Q 2080768 4 := advance 2031616 16384 12 3 0 4 4 q2031616
abbrev q2129920 : Q 2129920 1 := advance 2080768 16384 12 3 4 2 1 q2080768
abbrev q2179072 : Q 2179072 4 := advance 2129920 16384 12 3 1 3 4 q2129920
abbrev q2228224 : Q 2228224 1 := advance 2179072 16384 12 3 4 2 1 q2179072
abbrev q2277376 : Q 2277376 4 := advance 2228224 16384 12 3 1 3 4 q2228224
abbrev q2326528 : Q 2326528 2 := advance 2277376 16384 12 3 4 3 2 q2277376
abbrev q2375680 : Q 2375680 4 := advance 2326528 16384 12 3 2 2 4 q2326528
abbrev q2424832 : Q 2424832 3 := advance 2375680 16384 12 3 4 4 3 q2375680
end H2Mid2
end

section
namespace H2Mid2
abbrev q2473984 : Q 2473984 2 := advance 2424832 16384 12 3 3 4 2 q2424832
abbrev q2523136 : Q 2523136 0 := advance 2473984 16384 12 3 2 3 0 q2473984
abbrev q2572288 : Q 2572288 3 := advance 2523136 16384 12 3 0 3 3 q2523136
abbrev q2621440 : Q 2621440 0 := advance 2572288 16384 12 3 3 2 0 q2572288
abbrev q2670592 : Q 2670592 0 := advance 2621440 16384 12 3 0 0 0 q2621440
abbrev q2719744 : Q 2719744 0 := advance 2670592 16384 12 3 0 0 0 q2670592
abbrev q2768896 : Q 2768896 2 := advance 2719744 16384 12 3 0 2 2 q2719744
abbrev q2818048 : Q 2818048 4 := advance 2768896 16384 12 3 2 2 4 q2768896
abbrev q2867200 : Q 2867200 1 := advance 2818048 16384 12 3 4 2 1 q2818048
abbrev q2916352 : Q 2916352 4 := advance 2867200 16384 12 3 1 3 4 q2867200
abbrev q2965504 : Q 2965504 4 := advance 2916352 16384 12 3 4 0 4 q2916352
abbrev q3014656 : Q 3014656 1 := advance 2965504 16384 12 3 4 2 1 q2965504
end H2Mid2
end

section
namespace H2Mid2
abbrev q3063808 : Q 3063808 2 := advance 3014656 16384 12 3 1 1 2 q3014656
abbrev q3112960 : Q 3112960 1 := advance 3063808 16384 12 3 2 4 1 q3063808
abbrev q3162112 : Q 3162112 1 := advance 3112960 16384 12 3 1 0 1 q3112960
abbrev q3211264 : Q 3211264 1 := advance 3162112 16384 12 3 1 0 1 q3162112
abbrev q3260416 : Q 3260416 1 := advance 3211264 16384 12 3 1 0 1 q3211264
abbrev q3309568 : Q 3309568 3 := advance 3260416 16384 12 3 1 2 3 q3260416
abbrev q3358720 : Q 3358720 1 := advance 3309568 16384 12 3 3 3 1 q3309568
abbrev q3407872 : Q 3407872 3 := advance 3358720 16384 12 3 1 2 3 q3358720
abbrev q3457024 : Q 3457024 1 := advance 3407872 16384 12 3 3 3 1 q3407872
abbrev q3506176 : Q 3506176 1 := advance 3457024 16384 12 3 1 0 1 q3457024
abbrev q3555328 : Q 3555328 4 := advance 3506176 16384 12 3 1 3 4 q3506176
abbrev q3604480 : Q 3604480 4 := advance 3555328 16384 12 3 4 0 4 q3555328
end H2Mid2
end

section
namespace H2Mid2
abbrev q3653632 : Q 3653632 1 := advance 3604480 16384 12 3 4 2 1 q3604480
abbrev q3702784 : Q 3702784 1 := advance 3653632 16384 12 3 1 0 1 q3653632
abbrev q3751936 : Q 3751936 3 := advance 3702784 16384 12 3 1 2 3 q3702784
abbrev q3801088 : Q 3801088 4 := advance 3751936 16384 12 3 3 1 4 q3751936
abbrev q3850240 : Q 3850240 4 := advance 3801088 16384 12 3 4 0 4 q3801088
abbrev q3899392 : Q 3899392 3 := advance 3850240 16384 12 3 4 4 3 q3850240
abbrev q3948544 : Q 3948544 3 := advance 3899392 16384 12 3 3 0 3 q3899392
abbrev q3997696 : Q 3997696 4 := advance 3948544 16384 12 3 3 1 4 q3948544
abbrev q4046848 : Q 4046848 2 := advance 3997696 16384 12 3 4 3 2 q3997696
abbrev q4096000 : Q 4096000 1 := advance 4046848 16384 12 3 2 4 1 q4046848
abbrev q4145152 : Q 4145152 1 := advance 4096000 16384 12 3 1 0 1 q4096000
abbrev q4194304 : Q 4194304 2 := advance 4145152 16384 12 3 1 1 2 q4145152
end H2Mid2
end

section
namespace H2Mid2
abbrev q4243456 : Q 4243456 3 := advance 4194304 16384 12 3 2 1 3 q4194304
abbrev q4292608 : Q 4292608 4 := advance 4243456 16384 12 3 3 1 4 q4243456
abbrev q4341760 : Q 4341760 4 := advance 4292608 16384 12 3 4 0 4 q4292608
abbrev q4390912 : Q 4390912 0 := advance 4341760 16384 12 3 4 1 0 q4341760
abbrev q4440064 : Q 4440064 1 := advance 4390912 16384 12 3 0 1 1 q4390912
abbrev q4489216 : Q 4489216 2 := advance 4440064 16384 12 3 1 1 2 q4440064
abbrev q4538368 : Q 4538368 1 := advance 4489216 16384 12 3 2 4 1 q4489216
abbrev q4587520 : Q 4587520 2 := advance 4538368 16384 12 3 1 1 2 q4538368
abbrev q4636672 : Q 4636672 3 := advance 4587520 16384 12 3 2 1 3 q4587520
abbrev q4685824 : Q 4685824 0 := advance 4636672 16384 12 3 3 2 0 q4636672
abbrev q4734976 : Q 4734976 1 := advance 4685824 16384 12 3 0 1 1 q4685824
abbrev q4784128 : Q 4784128 2 := advance 4734976 16384 12 3 1 1 2 q4734976
end H2Mid2
end

section
namespace H2Mid2
abbrev q4833280 : Q 4833280 3 := advance 4784128 16384 12 3 2 1 3 q4784128
abbrev q4882432 : Q 4882432 1 := advance 4833280 16384 12 3 3 3 1 q4833280
abbrev q4931584 : Q 4931584 0 := advance 4882432 16384 12 3 1 4 0 q4882432
abbrev q4980736 : Q 4980736 2 := advance 4931584 16384 12 3 0 2 2 q4931584
abbrev q5029888 : Q 5029888 4 := advance 4980736 16384 12 3 2 2 4 q4980736
abbrev q5079040 : Q 5079040 1 := advance 5029888 16384 12 3 4 2 1 q5029888
abbrev q5128192 : Q 5128192 0 := advance 5079040 16384 12 3 1 4 0 q5079040
abbrev q5177344 : Q 5177344 4 := advance 5128192 16384 12 3 0 4 4 q5128192
abbrev q5226496 : Q 5226496 4 := advance 5177344 16384 12 3 4 0 4 q5177344
abbrev q5275648 : Q 5275648 3 := advance 5226496 16384 12 3 4 4 3 q5226496
abbrev q5324800 : Q 5324800 2 := advance 5275648 16384 12 3 3 4 2 q5275648
abbrev q5373952 : Q 5373952 2 := advance 5324800 16384 12 3 2 0 2 q5324800
end H2Mid2
end

section
namespace H2Mid2
abbrev q5423104 : Q 5423104 2 := advance 5373952 16384 12 3 2 0 2 q5373952
abbrev q5472256 : Q 5472256 4 := advance 5423104 16384 12 3 2 2 4 q5423104
abbrev q5521408 : Q 5521408 0 := advance 5472256 16384 12 3 4 1 0 q5472256
abbrev q5570560 : Q 5570560 3 := advance 5521408 16384 12 3 0 3 3 q5521408
abbrev q5619712 : Q 5619712 3 := advance 5570560 16384 12 3 3 0 3 q5570560
abbrev q5668864 : Q 5668864 4 := advance 5619712 16384 12 3 3 1 4 q5619712
abbrev q5718016 : Q 5718016 1 := advance 5668864 16384 12 3 4 2 1 q5668864
abbrev q5767168 : Q 5767168 1 := advance 5718016 16384 12 3 1 0 1 q5718016
abbrev q5816320 : Q 5816320 4 := advance 5767168 16384 12 3 1 3 4 q5767168
abbrev q5865472 : Q 5865472 2 := advance 5816320 16384 12 3 4 3 2 q5816320
abbrev q5914624 : Q 5914624 4 := advance 5865472 16384 12 3 2 2 4 q5865472
abbrev q5963776 : Q 5963776 2 := advance 5914624 16384 12 3 4 3 2 q5914624
end H2Mid2
end

section
namespace H2Mid2
abbrev q6012928 : Q 6012928 2 := advance 5963776 16384 12 3 2 0 2 q5963776
abbrev q6062080 : Q 6062080 2 := advance 6012928 16384 12 3 2 0 2 q6012928
abbrev q6111232 : Q 6111232 0 := advance 6062080 16384 12 3 2 3 0 q6062080
abbrev q6160384 : Q 6160384 0 := advance 6111232 16384 12 3 0 0 0 q6111232
abbrev q6209536 : Q 6209536 0 := advance 6160384 16384 12 3 0 0 0 q6160384
abbrev q6258688 : Q 6258688 3 := advance 6209536 16384 12 3 0 3 3 q6209536
abbrev q6307840 : Q 6307840 2 := advance 6258688 16384 12 3 3 4 2 q6258688
abbrev q6356992 : Q 6356992 2 := advance 6307840 16384 12 3 2 0 2 q6307840
abbrev q6406144 : Q 6406144 1 := advance 6356992 16384 12 3 2 4 1 q6356992
abbrev q6455296 : Q 6455296 1 := advance 6406144 16384 12 3 1 0 1 q6406144
abbrev q6504448 : Q 6504448 3 := advance 6455296 16384 12 3 1 2 3 q6455296
abbrev q6553600 : Q 6553600 1 := advance 6504448 16384 12 3 3 3 1 q6504448
end H2Mid2
end

section
namespace H2Mid2
abbrev q6602752 : Q 6602752 0 := advance 6553600 16384 12 3 1 4 0 q6553600
abbrev q6651904 : Q 6651904 3 := advance 6602752 16384 12 3 0 3 3 q6602752
abbrev q6701056 : Q 6701056 4 := advance 6651904 16384 12 3 3 1 4 q6651904
abbrev q6750208 : Q 6750208 1 := advance 6701056 16384 12 3 4 2 1 q6701056
abbrev q6799360 : Q 6799360 0 := advance 6750208 16384 12 3 1 4 0 q6750208
abbrev q6848512 : Q 6848512 0 := advance 6799360 16384 12 3 0 0 0 q6799360
abbrev q6897664 : Q 6897664 4 := advance 6848512 16384 12 3 0 4 4 q6848512
abbrev q6946816 : Q 6946816 2 := advance 6897664 16384 12 3 4 3 2 q6897664
abbrev q6995968 : Q 6995968 4 := advance 6946816 16384 12 3 2 2 4 q6946816
abbrev q7045120 : Q 7045120 4 := advance 6995968 16384 12 3 4 0 4 q6995968
abbrev q7094272 : Q 7094272 0 := advance 7045120 16384 12 3 4 1 0 q7045120
abbrev q7143424 : Q 7143424 0 := advance 7094272 16384 12 3 0 0 0 q7094272
end H2Mid2
end

section
namespace H2Mid2
abbrev q7192576 : Q 7192576 4 := advance 7143424 16384 12 3 0 4 4 q7143424
abbrev q7241728 : Q 7241728 4 := advance 7192576 16384 12 3 4 0 4 q7192576
abbrev q7290880 : Q 7290880 2 := advance 7241728 16384 12 3 4 3 2 q7241728
abbrev q7340032 : Q 7340032 4 := advance 7290880 16384 12 3 2 2 4 q7290880
abbrev q7389184 : Q 7389184 4 := advance 7340032 16384 12 3 4 0 4 q7340032
abbrev q7438336 : Q 7438336 0 := advance 7389184 16384 12 3 4 1 0 q7389184
abbrev q7487488 : Q 7487488 2 := advance 7438336 16384 12 3 0 2 2 q7438336
abbrev q7536640 : Q 7536640 2 := advance 7487488 16384 12 3 2 0 2 q7487488
abbrev q7585792 : Q 7585792 0 := advance 7536640 16384 12 3 2 3 0 q7536640
abbrev q7634944 : Q 7634944 2 := advance 7585792 16384 12 3 0 2 2 q7585792
abbrev q7684096 : Q 7684096 4 := advance 7634944 16384 12 3 2 2 4 q7634944
abbrev q7733248 : Q 7733248 1 := advance 7684096 16384 12 3 4 2 1 q7684096
end H2Mid2
end

section
namespace H2Mid2
abbrev q7782400 : Q 7782400 4 := advance 7733248 16384 12 3 1 3 4 q7733248
abbrev q7831552 : Q 7831552 1 := advance 7782400 16384 12 3 4 2 1 q7782400
abbrev q7880704 : Q 7880704 4 := advance 7831552 16384 12 3 1 3 4 q7831552
abbrev q7929856 : Q 7929856 4 := advance 7880704 16384 12 3 4 0 4 q7880704
abbrev q7979008 : Q 7979008 0 := advance 7929856 16384 12 3 4 1 0 q7929856
abbrev q8028160 : Q 8028160 1 := advance 7979008 16384 12 3 0 1 1 q7979008
abbrev q8077312 : Q 8077312 0 := advance 8028160 16384 12 3 1 4 0 q8028160
abbrev q8126464 : Q 8126464 3 := advance 8077312 16384 12 3 0 3 3 q8077312
abbrev q8175616 : Q 8175616 1 := advance 8126464 16384 12 3 3 3 1 q8126464
abbrev q8224768 : Q 8224768 1 := advance 8175616 16384 12 3 1 0 1 q8175616
abbrev q8273920 : Q 8273920 0 := advance 8224768 16384 12 3 1 4 0 q8224768
abbrev q8323072 : Q 8323072 0 := advance 8273920 16384 12 3 0 0 0 q8273920
end H2Mid2
end

section
namespace H2Mid2
abbrev q8372224 : Q 8372224 0 := advance 8323072 16384 12 3 0 0 0 q8323072
abbrev q8388608 : Q 8388608 3 := advance 8372224 16384 12 1 0 3 3 q8372224
abbrev q8716288 : Q 8716288 3 := advance 8388608 65536 14 5 3 0 3 q8388608
abbrev q9043968 : Q 9043968 0 := advance 8716288 65536 14 5 3 2 0 q8716288
abbrev q9371648 : Q 9371648 4 := advance 9043968 65536 14 5 0 4 4 q9043968
abbrev q9699328 : Q 9699328 1 := advance 9371648 65536 14 5 4 2 1 q9371648
abbrev q10027008 : Q 10027008 4 := advance 9699328 65536 14 5 1 3 4 q9699328
abbrev q10354688 : Q 10354688 0 := advance 10027008 65536 14 5 4 1 0 q10027008
abbrev q10682368 : Q 10682368 3 := advance 10354688 65536 14 5 0 3 3 q10354688
abbrev q11010048 : Q 11010048 2 := advance 10682368 65536 14 5 3 4 2 q10682368
abbrev q11337728 : Q 11337728 4 := advance 11010048 65536 14 5 2 2 4 q11010048
abbrev q11665408 : Q 11665408 2 := advance 11337728 65536 14 5 4 3 2 q11337728
end H2Mid2
end

section
namespace H2Mid2
abbrev q11993088 : Q 11993088 4 := advance 11665408 65536 14 5 2 2 4 q11665408
abbrev q12320768 : Q 12320768 0 := advance 11993088 65536 14 5 4 1 0 q11993088
abbrev q12648448 : Q 12648448 1 := advance 12320768 65536 14 5 0 1 1 q12320768
abbrev q12976128 : Q 12976128 1 := advance 12648448 65536 14 5 1 0 1 q12648448
abbrev q13303808 : Q 13303808 4 := advance 12976128 65536 14 5 1 3 4 q12976128
abbrev q13631488 : Q 13631488 0 := advance 13303808 65536 14 5 4 1 0 q13303808
abbrev q13959168 : Q 13959168 0 := advance 13631488 65536 14 5 0 0 0 q13631488
abbrev q14286848 : Q 14286848 0 := advance 13959168 65536 14 5 0 0 0 q13959168
abbrev q14614528 : Q 14614528 3 := advance 14286848 65536 14 5 0 3 3 q14286848
abbrev q14942208 : Q 14942208 0 := advance 14614528 65536 14 5 3 2 0 q14614528
abbrev q15269888 : Q 15269888 0 := advance 14942208 65536 14 5 0 0 0 q14942208
abbrev q15597568 : Q 15597568 2 := advance 15269888 65536 14 5 0 2 2 q15269888
end H2Mid2
end

section
namespace H2Mid2
abbrev q15925248 : Q 15925248 3 := advance 15597568 65536 14 5 2 1 3 q15597568
abbrev q16252928 : Q 16252928 4 := advance 15925248 65536 14 5 3 1 4 q15925248
abbrev q16580608 : Q 16580608 0 := advance 16252928 65536 14 5 4 1 0 q16252928
abbrev q16908288 : Q 16908288 2 := advance 16580608 65536 14 5 0 2 2 q16580608
abbrev q17235968 : Q 17235968 3 := advance 16908288 65536 14 5 2 1 3 q16908288
abbrev q17563648 : Q 17563648 4 := advance 17235968 65536 14 5 3 1 4 q17235968
abbrev q17891328 : Q 17891328 1 := advance 17563648 65536 14 5 4 2 1 q17563648
abbrev q18219008 : Q 18219008 1 := advance 17891328 65536 14 5 1 0 1 q17891328
abbrev q18546688 : Q 18546688 1 := advance 18219008 65536 14 5 1 0 1 q18219008
abbrev q18874368 : Q 18874368 2 := advance 18546688 65536 14 5 1 1 2 q18546688
abbrev q19202048 : Q 19202048 2 := advance 18874368 65536 14 5 2 0 2 q18874368
abbrev q19529728 : Q 19529728 1 := advance 19202048 65536 14 5 2 4 1 q19202048
end H2Mid2
end

section
namespace H2Mid2
abbrev q19857408 : Q 19857408 4 := advance 19529728 65536 14 5 1 3 4 q19529728
abbrev q20185088 : Q 20185088 4 := advance 19857408 65536 14 5 4 0 4 q19857408
abbrev q20512768 : Q 20512768 1 := advance 20185088 65536 14 5 4 2 1 q20185088
abbrev q20840448 : Q 20840448 3 := advance 20512768 65536 14 5 1 2 3 q20512768
abbrev q21168128 : Q 21168128 3 := advance 20840448 65536 14 5 3 0 3 q20840448
abbrev q21495808 : Q 21495808 2 := advance 21168128 65536 14 5 3 4 2 q21168128
abbrev q21823488 : Q 21823488 2 := advance 21495808 65536 14 5 2 0 2 q21495808
abbrev q22151168 : Q 22151168 2 := advance 21823488 65536 14 5 2 0 2 q21823488
abbrev q22478848 : Q 22478848 4 := advance 22151168 65536 14 5 2 2 4 q22151168
abbrev q22806528 : Q 22806528 0 := advance 22478848 65536 14 5 4 1 0 q22478848
abbrev q23134208 : Q 23134208 3 := advance 22806528 65536 14 5 0 3 3 q22806528
abbrev q23461888 : Q 23461888 4 := advance 23134208 65536 14 5 3 1 4 q23134208
end H2Mid2
end

section
namespace H2Mid2
abbrev q23789568 : Q 23789568 3 := advance 23461888 65536 14 5 4 4 3 q23461888
abbrev q24117248 : Q 24117248 3 := advance 23789568 65536 14 5 3 0 3 q23789568
abbrev q24444928 : Q 24444928 3 := advance 24117248 65536 14 5 3 0 3 q24117248
abbrev q24772608 : Q 24772608 0 := advance 24444928 65536 14 5 3 2 0 q24444928
abbrev q25100288 : Q 25100288 1 := advance 24772608 65536 14 5 0 1 1 q24772608
abbrev q25427968 : Q 25427968 4 := advance 25100288 65536 14 5 1 3 4 q25100288
abbrev q25755648 : Q 25755648 3 := advance 25427968 65536 14 5 4 4 3 q25427968
abbrev q26083328 : Q 26083328 4 := advance 25755648 65536 14 5 3 1 4 q25755648
abbrev q26411008 : Q 26411008 3 := advance 26083328 65536 14 5 4 4 3 q26083328
abbrev q26738688 : Q 26738688 1 := advance 26411008 65536 14 5 3 3 1 q26411008
abbrev q27066368 : Q 27066368 3 := advance 26738688 65536 14 5 1 2 3 q26738688
abbrev q27394048 : Q 27394048 1 := advance 27066368 65536 14 5 3 3 1 q27066368
end H2Mid2
end

section
namespace H2Mid2
abbrev q27721728 : Q 27721728 3 := advance 27394048 65536 14 5 1 2 3 q27394048
abbrev q28049408 : Q 28049408 3 := advance 27721728 65536 14 5 3 0 3 q27721728
abbrev q28377088 : Q 28377088 3 := advance 28049408 65536 14 5 3 0 3 q28049408
abbrev q28704768 : Q 28704768 0 := advance 28377088 65536 14 5 3 2 0 q28377088
abbrev q29032448 : Q 29032448 1 := advance 28704768 65536 14 5 0 1 1 q28704768
abbrev q29360128 : Q 29360128 4 := advance 29032448 65536 14 5 1 3 4 q29032448
abbrev q29687808 : Q 29687808 2 := advance 29360128 65536 14 5 4 3 2 q29360128
abbrev q30015488 : Q 30015488 1 := advance 29687808 65536 14 5 2 4 1 q29687808
abbrev q30343168 : Q 30343168 3 := advance 30015488 65536 14 5 1 2 3 q30015488
abbrev q30670848 : Q 30670848 3 := advance 30343168 65536 14 5 3 0 3 q30343168
abbrev q30998528 : Q 30998528 1 := advance 30670848 65536 14 5 3 3 1 q30670848
abbrev q31326208 : Q 31326208 0 := advance 30998528 65536 14 5 1 4 0 q30998528
end H2Mid2
end

section
namespace H2Mid2
abbrev q31653888 : Q 31653888 1 := advance 31326208 65536 14 5 0 1 1 q31326208
abbrev q31981568 : Q 31981568 0 := advance 31653888 65536 14 5 1 4 0 q31653888
abbrev q32309248 : Q 32309248 4 := advance 31981568 65536 14 5 0 4 4 q31981568
abbrev q32636928 : Q 32636928 3 := advance 32309248 65536 14 5 4 4 3 q32309248
abbrev q32964608 : Q 32964608 3 := advance 32636928 65536 14 5 3 0 3 q32636928
abbrev q33292288 : Q 33292288 2 := advance 32964608 65536 14 5 3 4 2 q32964608
abbrev q33554432 : Q 33554432 1 := advance 33292288 65536 14 4 2 4 1 q33292288
abbrev q35651584 : Q 35651584 2 := advance 33554432 262144 16 8 1 1 2 q33554432
abbrev q37748736 : Q 37748736 0 := advance 35651584 262144 16 8 2 3 0 q35651584
abbrev q39845888 : Q 39845888 0 := advance 37748736 262144 16 8 0 0 0 q37748736
abbrev q41943040 : Q 41943040 0 := advance 39845888 262144 16 8 0 0 0 q39845888
abbrev q44040192 : Q 44040192 4 := advance 41943040 262144 16 8 0 4 4 q41943040
end H2Mid2
end

section
namespace H2Mid2
abbrev q46137344 : Q 46137344 4 := advance 44040192 262144 16 8 4 0 4 q44040192
abbrev q48234496 : Q 48234496 3 := advance 46137344 262144 16 8 4 4 3 q46137344
abbrev q50331648 : Q 50331648 0 := advance 48234496 262144 16 8 3 2 0 q48234496
abbrev q52428800 : Q 52428800 2 := advance 50331648 262144 16 8 0 2 2 q50331648
abbrev q54525952 : Q 54525952 1 := advance 52428800 262144 16 8 2 4 1 q52428800
abbrev q56623104 : Q 56623104 3 := advance 54525952 262144 16 8 1 2 3 q54525952
abbrev q58720256 : Q 58720256 3 := advance 56623104 262144 16 8 3 0 3 q56623104
abbrev q60817408 : Q 60817408 0 := advance 58720256 262144 16 8 3 2 0 q58720256
abbrev q62914560 : Q 62914560 1 := advance 60817408 262144 16 8 0 1 1 q60817408
abbrev q65011712 : Q 65011712 0 := advance 62914560 262144 16 8 1 4 0 q62914560
abbrev q67108864 : Q 67108864 3 := advance 65011712 262144 16 8 0 3 3 q65011712
abbrev q69206016 : Q 69206016 2 := advance 67108864 262144 16 8 3 4 2 q67108864
end H2Mid2
end

section
namespace H2Mid2
abbrev q71303168 : Q 71303168 4 := advance 69206016 262144 16 8 2 2 4 q69206016
abbrev q73400320 : Q 73400320 3 := advance 71303168 262144 16 8 4 4 3 q71303168
abbrev q75497472 : Q 75497472 2 := advance 73400320 262144 16 8 3 4 2 q73400320
abbrev q77594624 : Q 77594624 3 := advance 75497472 262144 16 8 2 1 3 q75497472
abbrev q79691776 : Q 79691776 3 := advance 77594624 262144 16 8 3 0 3 q77594624
abbrev q81788928 : Q 81788928 0 := advance 79691776 262144 16 8 3 2 0 q79691776
abbrev q83886080 : Q 83886080 3 := advance 81788928 262144 16 8 0 3 3 q81788928
abbrev q85983232 : Q 85983232 4 := advance 83886080 262144 16 8 3 1 4 q83886080
abbrev q88080384 : Q 88080384 1 := advance 85983232 262144 16 8 4 2 1 q85983232
abbrev q90177536 : Q 90177536 0 := advance 88080384 262144 16 8 1 4 0 q88080384
abbrev q92274688 : Q 92274688 1 := advance 90177536 262144 16 8 0 1 1 q90177536
abbrev q94371840 : Q 94371840 1 := advance 92274688 262144 16 8 1 0 1 q92274688
end H2Mid2
end

section
namespace H2Mid2
abbrev q96468992 : Q 96468992 3 := advance 94371840 262144 16 8 1 2 3 q94371840
abbrev q98566144 : Q 98566144 4 := advance 96468992 262144 16 8 3 1 4 q96468992
abbrev q100663296 : Q 100663296 1 := advance 98566144 262144 16 8 4 2 1 q98566144
abbrev q102760448 : Q 102760448 4 := advance 100663296 262144 16 8 1 3 4 q100663296
abbrev q104857600 : Q 104857600 4 := advance 102760448 262144 16 8 4 0 4 q102760448
abbrev q106954752 : Q 106954752 1 := advance 104857600 262144 16 8 4 2 1 q104857600
abbrev q109051904 : Q 109051904 1 := advance 106954752 262144 16 8 1 0 1 q106954752
abbrev q111149056 : Q 111149056 0 := advance 109051904 262144 16 8 1 4 0 q109051904
abbrev q113246208 : Q 113246208 2 := advance 111149056 262144 16 8 0 2 2 q111149056
abbrev q115343360 : Q 115343360 4 := advance 113246208 262144 16 8 2 2 4 q113246208
abbrev q117440512 : Q 117440512 1 := advance 115343360 262144 16 8 4 2 1 q115343360
abbrev q119537664 : Q 119537664 2 := advance 117440512 262144 16 8 1 1 2 q117440512
end H2Mid2
end

section
namespace H2Mid2
abbrev q121634816 : Q 121634816 2 := advance 119537664 262144 16 8 2 0 2 q119537664
abbrev q123731968 : Q 123731968 2 := advance 121634816 262144 16 8 2 0 2 q121634816
abbrev q125829120 : Q 125829120 4 := advance 123731968 262144 16 8 2 2 4 q123731968
abbrev q127926272 : Q 127926272 4 := advance 125829120 262144 16 8 4 0 4 q125829120
abbrev q130023424 : Q 130023424 1 := advance 127926272 262144 16 8 4 2 1 q127926272
abbrev q132120576 : Q 132120576 1 := advance 130023424 262144 16 8 1 0 1 q130023424
abbrev q134217728 : Q 134217728 4 := advance 132120576 262144 16 8 1 3 4 q132120576
abbrev q136314880 : Q 136314880 2 := advance 134217728 262144 16 8 4 3 2 q134217728
abbrev q138412032 : Q 138412032 4 := advance 136314880 262144 16 8 2 2 4 q136314880
abbrev q140509184 : Q 140509184 3 := advance 138412032 262144 16 8 4 4 3 q138412032
abbrev q142606336 : Q 142606336 1 := advance 140509184 262144 16 8 3 3 1 q140509184
abbrev q144703488 : Q 144703488 4 := advance 142606336 262144 16 8 1 3 4 q142606336
end H2Mid2
end

section
namespace H2Mid2
abbrev q146800640 : Q 146800640 2 := advance 144703488 262144 16 8 4 3 2 q144703488
abbrev q148897792 : Q 148897792 3 := advance 146800640 262144 16 8 2 1 3 q146800640
abbrev q150994944 : Q 150994944 2 := advance 148897792 262144 16 8 3 4 2 q148897792
abbrev q153092096 : Q 153092096 2 := advance 150994944 262144 16 8 2 0 2 q150994944
abbrev q155189248 : Q 155189248 0 := advance 153092096 262144 16 8 2 3 0 q153092096
abbrev q157286400 : Q 157286400 0 := advance 155189248 262144 16 8 0 0 0 q155189248
abbrev q159383552 : Q 159383552 2 := advance 157286400 262144 16 8 0 2 2 q157286400
abbrev q161480704 : Q 161480704 0 := advance 159383552 262144 16 8 2 3 0 q159383552
abbrev q163577856 : Q 163577856 1 := advance 161480704 262144 16 8 0 1 1 q161480704
abbrev q165675008 : Q 165675008 1 := advance 163577856 262144 16 8 1 0 1 q163577856
abbrev q167772160 : Q 167772160 2 := advance 165675008 262144 16 8 1 1 2 q165675008
abbrev q169869312 : Q 169869312 1 := advance 167772160 262144 16 8 2 4 1 q167772160
end H2Mid2
end

section
namespace H2Mid2
abbrev q171966464 : Q 171966464 3 := advance 169869312 262144 16 8 1 2 3 q169869312
abbrev q174063616 : Q 174063616 4 := advance 171966464 262144 16 8 3 1 4 q171966464
abbrev q176160768 : Q 176160768 4 := advance 174063616 262144 16 8 4 0 4 q174063616
abbrev q178257920 : Q 178257920 4 := advance 176160768 262144 16 8 4 0 4 q176160768
abbrev q180355072 : Q 180355072 3 := advance 178257920 262144 16 8 4 4 3 q178257920
abbrev q182452224 : Q 182452224 2 := advance 180355072 262144 16 8 3 4 2 q180355072
abbrev q184549376 : Q 184549376 4 := advance 182452224 262144 16 8 2 2 4 q182452224
abbrev q186646528 : Q 186646528 1 := advance 184549376 262144 16 8 4 2 1 q184549376
abbrev q188743680 : Q 188743680 2 := advance 186646528 262144 16 8 1 1 2 q186646528
abbrev q190840832 : Q 190840832 3 := advance 188743680 262144 16 8 2 1 3 q188743680
abbrev q192937984 : Q 192937984 0 := advance 190840832 262144 16 8 3 2 0 q190840832
abbrev q195035136 : Q 195035136 2 := advance 192937984 262144 16 8 0 2 2 q192937984
end H2Mid2
end

section
namespace H2Mid2
abbrev q197132288 : Q 197132288 4 := advance 195035136 262144 16 8 2 2 4 q195035136
abbrev q199229440 : Q 199229440 0 := advance 197132288 262144 16 8 4 1 0 q197132288
abbrev q201326592 : Q 201326592 3 := advance 199229440 262144 16 8 0 3 3 q199229440
abbrev q203423744 : Q 203423744 0 := advance 201326592 262144 16 8 3 2 0 q201326592
abbrev q205520896 : Q 205520896 2 := advance 203423744 262144 16 8 0 2 2 q203423744
abbrev q207618048 : Q 207618048 1 := advance 205520896 262144 16 8 2 4 1 q205520896
abbrev q209715200 : Q 209715200 1 := advance 207618048 262144 16 8 1 0 1 q207618048
abbrev q211812352 : Q 211812352 4 := advance 209715200 262144 16 8 1 3 4 q209715200
abbrev q213909504 : Q 213909504 4 := advance 211812352 262144 16 8 4 0 4 q211812352
abbrev q216006656 : Q 216006656 2 := advance 213909504 262144 16 8 4 3 2 q213909504
abbrev q218103808 : Q 218103808 1 := advance 216006656 262144 16 8 2 4 1 q216006656
abbrev q220200960 : Q 220200960 3 := advance 218103808 262144 16 8 1 2 3 q218103808
end H2Mid2
end

section
namespace H2Mid2
abbrev q222298112 : Q 222298112 3 := advance 220200960 262144 16 8 3 0 3 q220200960
abbrev q224395264 : Q 224395264 1 := advance 222298112 262144 16 8 3 3 1 q222298112
abbrev q226492416 : Q 226492416 1 := advance 224395264 262144 16 8 1 0 1 q224395264
abbrev q228589568 : Q 228589568 1 := advance 226492416 262144 16 8 1 0 1 q226492416
abbrev q230686720 : Q 230686720 4 := advance 228589568 262144 16 8 1 3 4 q228589568
abbrev q232783872 : Q 232783872 4 := advance 230686720 262144 16 8 4 0 4 q230686720
abbrev q234881024 : Q 234881024 3 := advance 232783872 262144 16 8 4 4 3 q232783872
abbrev q236978176 : Q 236978176 3 := advance 234881024 262144 16 8 3 0 3 q234881024
abbrev q239075328 : Q 239075328 0 := advance 236978176 262144 16 8 3 2 0 q236978176
abbrev q241172480 : Q 241172480 0 := advance 239075328 262144 16 8 0 0 0 q239075328
abbrev q243269632 : Q 243269632 0 := advance 241172480 262144 16 8 0 0 0 q241172480
abbrev q245366784 : Q 245366784 1 := advance 243269632 262144 16 8 0 1 1 q243269632
end H2Mid2
end

section
namespace H2Mid2
abbrev q247463936 : Q 247463936 3 := advance 245366784 262144 16 8 1 2 3 q245366784
abbrev q249561088 : Q 249561088 1 := advance 247463936 262144 16 8 3 3 1 q247463936
abbrev q251658240 : Q 251658240 4 := advance 249561088 262144 16 8 1 3 4 q249561088
abbrev q253755392 : Q 253755392 4 := advance 251658240 262144 16 8 4 0 4 q251658240
abbrev q255852544 : Q 255852544 0 := advance 253755392 262144 16 8 4 1 0 q253755392
abbrev q257949696 : Q 257949696 3 := advance 255852544 262144 16 8 0 3 3 q255852544
abbrev q260046848 : Q 260046848 3 := advance 257949696 262144 16 8 3 0 3 q257949696
abbrev q262144000 : Q 262144000 0 := advance 260046848 262144 16 8 3 2 0 q260046848
abbrev q264241152 : Q 264241152 4 := advance 262144000 262144 16 8 0 4 4 q262144000
abbrev q266338304 : Q 266338304 4 := advance 264241152 262144 16 8 4 0 4 q264241152
abbrev q268435456 : Q 268435456 1 := advance 266338304 262144 16 8 4 2 1 q266338304
abbrev q270532608 : Q 270532608 1 := advance 268435456 262144 16 8 1 0 1 q268435456
end H2Mid2
end

section
namespace H2Mid2
abbrev q272629760 : Q 272629760 4 := advance 270532608 262144 16 8 1 3 4 q270532608
abbrev q274726912 : Q 274726912 1 := advance 272629760 262144 16 8 4 2 1 q272629760
abbrev q276824064 : Q 276824064 0 := advance 274726912 262144 16 8 1 4 0 q274726912
abbrev q278921216 : Q 278921216 0 := advance 276824064 262144 16 8 0 0 0 q276824064
abbrev q281018368 : Q 281018368 3 := advance 278921216 262144 16 8 0 3 3 q278921216
abbrev q283115520 : Q 283115520 2 := advance 281018368 262144 16 8 3 4 2 q281018368
abbrev q285212672 : Q 285212672 2 := advance 283115520 262144 16 8 2 0 2 q283115520
abbrev q287309824 : Q 287309824 4 := advance 285212672 262144 16 8 2 2 4 q285212672
abbrev q289406976 : Q 289406976 2 := advance 287309824 262144 16 8 4 3 2 q287309824
abbrev q291504128 : Q 291504128 0 := advance 289406976 262144 16 8 2 3 0 q289406976
abbrev q293601280 : Q 293601280 4 := advance 291504128 262144 16 8 0 4 4 q291504128
abbrev q295698432 : Q 295698432 1 := advance 293601280 262144 16 8 4 2 1 q293601280
end H2Mid2
end

section
namespace H2Mid2
abbrev q297795584 : Q 297795584 2 := advance 295698432 262144 16 8 1 1 2 q295698432
abbrev q299892736 : Q 299892736 2 := advance 297795584 262144 16 8 2 0 2 q297795584
abbrev q301989888 : Q 301989888 4 := advance 299892736 262144 16 8 2 2 4 q299892736
abbrev q304087040 : Q 304087040 3 := advance 301989888 262144 16 8 4 4 3 q301989888
abbrev q306184192 : Q 306184192 1 := advance 304087040 262144 16 8 3 3 1 q304087040
abbrev q308281344 : Q 308281344 0 := advance 306184192 262144 16 8 1 4 0 q306184192
abbrev q310378496 : Q 310378496 0 := advance 308281344 262144 16 8 0 0 0 q308281344
abbrev q312475648 : Q 312475648 3 := advance 310378496 262144 16 8 0 3 3 q310378496
abbrev q314572800 : Q 314572800 4 := advance 312475648 262144 16 8 3 1 4 q312475648
abbrev q316669952 : Q 316669952 2 := advance 314572800 262144 16 8 4 3 2 q314572800
abbrev q318767104 : Q 318767104 1 := advance 316669952 262144 16 8 2 4 1 q316669952
abbrev q320864256 : Q 320864256 4 := advance 318767104 262144 16 8 1 3 4 q318767104
end H2Mid2
end

section
namespace H2Mid2
abbrev q322961408 : Q 322961408 0 := advance 320864256 262144 16 8 4 1 0 q320864256
abbrev q325058560 : Q 325058560 2 := advance 322961408 262144 16 8 0 2 2 q322961408
abbrev q327155712 : Q 327155712 3 := advance 325058560 262144 16 8 2 1 3 q325058560
abbrev q329252864 : Q 329252864 3 := advance 327155712 262144 16 8 3 0 3 q327155712
abbrev q331350016 : Q 331350016 2 := advance 329252864 262144 16 8 3 4 2 q329252864
abbrev q333447168 : Q 333447168 4 := advance 331350016 262144 16 8 2 2 4 q331350016
abbrev q335544320 : Q 335544320 2 := advance 333447168 262144 16 8 4 3 2 q333447168
abbrev q337641472 : Q 337641472 2 := advance 335544320 262144 16 8 2 0 2 q335544320
abbrev q339738624 : Q 339738624 2 := advance 337641472 262144 16 8 2 0 2 q337641472
abbrev q341835776 : Q 341835776 4 := advance 339738624 262144 16 8 2 2 4 q339738624
abbrev q343932928 : Q 343932928 4 := advance 341835776 262144 16 8 4 0 4 q341835776
abbrev q346030080 : Q 346030080 3 := advance 343932928 262144 16 8 4 4 3 q343932928
end H2Mid2
end

section
namespace H2Mid2
abbrev q348127232 : Q 348127232 0 := advance 346030080 262144 16 8 3 2 0 q346030080
abbrev q350224384 : Q 350224384 1 := advance 348127232 262144 16 8 0 1 1 q348127232
abbrev q352321536 : Q 352321536 4 := advance 350224384 262144 16 8 1 3 4 q350224384
abbrev q354418688 : Q 354418688 4 := advance 352321536 262144 16 8 4 0 4 q352321536
abbrev q356515840 : Q 356515840 0 := advance 354418688 262144 16 8 4 1 0 q354418688
abbrev q358612992 : Q 358612992 2 := advance 356515840 262144 16 8 0 2 2 q356515840
abbrev q360710144 : Q 360710144 1 := advance 358612992 262144 16 8 2 4 1 q358612992
abbrev q362807296 : Q 362807296 2 := advance 360710144 262144 16 8 1 1 2 q360710144
abbrev q364904448 : Q 364904448 0 := advance 362807296 262144 16 8 2 3 0 q362807296
abbrev q367001600 : Q 367001600 3 := advance 364904448 262144 16 8 0 3 3 q364904448
abbrev q369098752 : Q 369098752 1 := advance 367001600 262144 16 8 3 3 1 q367001600
abbrev q371195904 : Q 371195904 0 := advance 369098752 262144 16 8 1 4 0 q369098752
end H2Mid2
end

section
namespace H2Mid2
abbrev q373293056 : Q 373293056 2 := advance 371195904 262144 16 8 0 2 2 q371195904
abbrev q375390208 : Q 375390208 3 := advance 373293056 262144 16 8 2 1 3 q373293056
abbrev q377487360 : Q 377487360 4 := advance 375390208 262144 16 8 3 1 4 q375390208
abbrev q379584512 : Q 379584512 4 := advance 377487360 262144 16 8 4 0 4 q377487360
abbrev q381681664 : Q 381681664 3 := advance 379584512 262144 16 8 4 4 3 q379584512
abbrev q383778816 : Q 383778816 0 := advance 381681664 262144 16 8 3 2 0 q381681664
abbrev q385875968 : Q 385875968 1 := advance 383778816 262144 16 8 0 1 1 q383778816
abbrev q387973120 : Q 387973120 1 := advance 385875968 262144 16 8 1 0 1 q385875968
abbrev q390070272 : Q 390070272 1 := advance 387973120 262144 16 8 1 0 1 q387973120
abbrev q392167424 : Q 392167424 3 := advance 390070272 262144 16 8 1 2 3 q390070272
abbrev q394264576 : Q 394264576 1 := advance 392167424 262144 16 8 3 3 1 q392167424
abbrev q396361728 : Q 396361728 0 := advance 394264576 262144 16 8 1 4 0 q394264576
end H2Mid2
end

section
namespace H2Mid2
abbrev q398458880 : Q 398458880 1 := advance 396361728 262144 16 8 0 1 1 q396361728
abbrev q400556032 : Q 400556032 0 := advance 398458880 262144 16 8 1 4 0 q398458880
abbrev q402653184 : Q 402653184 1 := advance 400556032 262144 16 8 0 1 1 q400556032
abbrev q404750336 : Q 404750336 3 := advance 402653184 262144 16 8 1 2 3 q402653184
abbrev q406847488 : Q 406847488 3 := advance 404750336 262144 16 8 3 0 3 q404750336
abbrev q408944640 : Q 408944640 0 := advance 406847488 262144 16 8 3 2 0 q406847488
abbrev q411041792 : Q 411041792 1 := advance 408944640 262144 16 8 0 1 1 q408944640
abbrev q413138944 : Q 413138944 3 := advance 411041792 262144 16 8 1 2 3 q411041792
abbrev q415236096 : Q 415236096 4 := advance 413138944 262144 16 8 3 1 4 q413138944
abbrev q417333248 : Q 417333248 1 := advance 415236096 262144 16 8 4 2 1 q415236096
abbrev q419430400 : Q 419430400 3 := advance 417333248 262144 16 8 1 2 3 q417333248
abbrev q421527552 : Q 421527552 2 := advance 419430400 262144 16 8 3 4 2 q419430400
end H2Mid2
end

section
namespace H2Mid2
abbrev q423624704 : Q 423624704 0 := advance 421527552 262144 16 8 2 3 0 q421527552
abbrev q425721856 : Q 425721856 0 := advance 423624704 262144 16 8 0 0 0 q423624704
abbrev q427819008 : Q 427819008 1 := advance 425721856 262144 16 8 0 1 1 q425721856
abbrev q429916160 : Q 429916160 2 := advance 427819008 262144 16 8 1 1 2 q427819008
abbrev q432013312 : Q 432013312 0 := advance 429916160 262144 16 8 2 3 0 q429916160
abbrev q434110464 : Q 434110464 4 := advance 432013312 262144 16 8 0 4 4 q432013312
abbrev q436207616 : Q 436207616 0 := advance 434110464 262144 16 8 4 1 0 q434110464
abbrev q438304768 : Q 438304768 2 := advance 436207616 262144 16 8 0 2 2 q436207616
abbrev q440401920 : Q 440401920 3 := advance 438304768 262144 16 8 2 1 3 q438304768
abbrev q442499072 : Q 442499072 4 := advance 440401920 262144 16 8 3 1 4 q440401920
abbrev q444596224 : Q 444596224 2 := advance 442499072 262144 16 8 4 3 2 q442499072
abbrev q446693376 : Q 446693376 2 := advance 444596224 262144 16 8 2 0 2 q444596224
end H2Mid2
end

section
namespace H2Mid2
abbrev q448790528 : Q 448790528 1 := advance 446693376 262144 16 8 2 4 1 q446693376
abbrev q450887680 : Q 450887680 4 := advance 448790528 262144 16 8 1 3 4 q448790528
abbrev q452984832 : Q 452984832 4 := advance 450887680 262144 16 8 4 0 4 q450887680
abbrev q455081984 : Q 455081984 2 := advance 452984832 262144 16 8 4 3 2 q452984832
abbrev q457179136 : Q 457179136 0 := advance 455081984 262144 16 8 2 3 0 q455081984
abbrev q459276288 : Q 459276288 2 := advance 457179136 262144 16 8 0 2 2 q457179136
abbrev q461373440 : Q 461373440 3 := advance 459276288 262144 16 8 2 1 3 q459276288
abbrev q463470592 : Q 463470592 2 := advance 461373440 262144 16 8 3 4 2 q461373440
abbrev q465567744 : Q 465567744 1 := advance 463470592 262144 16 8 2 4 1 q463470592
abbrev q467664896 : Q 467664896 3 := advance 465567744 262144 16 8 1 2 3 q465567744
abbrev q469762048 : Q 469762048 3 := advance 467664896 262144 16 8 3 0 3 q467664896
abbrev q471859200 : Q 471859200 1 := advance 469762048 262144 16 8 3 3 1 q469762048
end H2Mid2
end

section
namespace H2Mid2
abbrev q473956352 : Q 473956352 4 := advance 471859200 262144 16 8 1 3 4 q471859200
abbrev q476053504 : Q 476053504 4 := advance 473956352 262144 16 8 4 0 4 q473956352
abbrev q478150656 : Q 478150656 0 := advance 476053504 262144 16 8 4 1 0 q476053504
abbrev q480247808 : Q 480247808 2 := advance 478150656 262144 16 8 0 2 2 q478150656
abbrev q482344960 : Q 482344960 4 := advance 480247808 262144 16 8 2 2 4 q480247808
abbrev q483917824 : Q 483917824 4 := advance 482344960 262144 16 6 4 0 4 q482344960
end H2Mid2
end

section
open H2MiddleChain H2MiddleTotal H2Finish
namespace H2Mid2
theorem middle : mid 30110134441897 31110 2343 % 5 = 4 := by
  have h := finish (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175) (d := 15) (A := 483917824) (M := 5)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans q483917824
theorem endpoint : Nat.primeCounting 30110134441897 % 5 = 3 := H2Finish.finish2 middle
end H2Mid2
end

section
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H2 :=
  ⟨H2Mid1.endpoint, H2Mid2.endpoint⟩
end
