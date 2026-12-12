import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1

/-!
Step OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H3: hypothesis H3 of reduction
OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.

Credit: @seionwon; segmented sieve and LMO formalization adapted from @tushargupta-hy,
@tharunekam, and @VestigeClub.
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
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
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
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (_hry : r ≤ y)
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
  simp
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
        (by_cases hb : s.testBit k = true <;> simp [hb]); omega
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
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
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
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (_ha : 2 ≤ a)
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
  simp only [mul_comm, mul_assoc, add_comm]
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
end

section
namespace H2P2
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
end H2P2
end

section
open Finset
namespace H2EasyI
open H2Enum H2Glue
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
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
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
    · simp [h, show ¬b ≤ n by omega, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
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
  simp
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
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
theorem sortedB22301 : incFrom (primes 22301) 0 = true := by decide +kernel
theorem sorted22301 : (primes 22301).Pairwise (· < ·) := (incFrom_spec _ _ sortedB22301).2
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
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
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
end H2MiddlePrune
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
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
end H2MidLit1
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
open Finset H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2SegT H2TargetOrd
open H2Middle H2PrefixProduct H2Query H2P2 H2EasyI H2MiddleRange H2MiddleTotal
open H2MiddleSweep H2MiddleChain H2MiddlePrune H2FastLog

namespace H2Swar32

theorem shr_zero (n : ℕ) : Nat.shiftRight n 0 = n := Nat.shiftRight_zero
theorem int_add (a b : ℤ) : Int.add a b = a + b := rfl
theorem int_sub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem int_ofNat (n : ℕ) : Int.ofNat n = (n : ℤ) := rfl
theorem nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
def headOr (d : ℕ) : List ℕ → ℕ | [] => d | q :: _ => q

theorem add_land_lt {a b m B : ℕ} (hm : m + m < B) :
    Nat.add (Nat.land a m) (Nat.land b m) < B := by
  have h1 : a &&& m ≤ m := Nat.and_le_right
  have h2 : b &&& m ≤ m := Nat.and_le_right
  change (a &&& m) + (b &&& m) < B; omega

-- Fast kernel-friendly replicas of periodic, cpat, depthOf, depthC
def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d

theorem periodicF_fun : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show periodicF step (d + 1) = Nat.lor (periodicF step d)
      (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) from rfl, ih, periodic]

def cpatF (p depth len : ℕ) : ℕ :=
  Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)

theorem cpatF_fun : cpatF = cpat := by
  funext p depth len; simp only [cpatF, periodicF_fun]; rfl

def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1

theorem depthF_fun : depthF = depthOf := by
  funext S p; simp only [depthF, flog_fun]; rfl

def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1

theorem depthCF_fun : depthCF = depthC := by
  funext N m; simp only [depthCF, flog_fun]; rfl

-- General pack lemmas for base 2^g
theorem pack_lt_fin {B : ℕ} (f : ℕ → ℕ) {N : ℕ} (hf : ∀ j < N, f j < B) :
    pack B f N < B ^ N := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ]
    have ih' := ih (fun j hj => hf j (by omega))
    have h1 := Nat.mul_le_mul_right (B ^ N) (show f N + 1 ≤ B from hf N (by omega))
    nlinarith

theorem testBit_pack {g N : ℕ} (hg : 0 < g) (f : ℕ → ℕ) (hf : ∀ j < N, f j < 2 ^ g) (i : ℕ) :
    (pack (2 ^ g) f N).testBit i = (decide (i / g < N) && (f (i / g)).testBit (i % g)) := by
  set q := i / g
  set r := i % g
  have hr : r < g := Nat.mod_lt i hg
  have hqr : g * q + r = i := Nat.div_add_mod i g
  by_cases hq : q < N
  · simp only [hq, decide_true, Bool.true_and]
    have hfp := field_of_pack (B := 2 ^ g) (by positivity) f hf q hq
    have htb : (pack (2 ^ g) f N / (2 ^ g) ^ q % 2 ^ g).testBit r = (f q).testBit r :=
      congrArg (fun n => n.testBit r) hfp
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, hqr] at htb
    simpa [hr] using htb
  · simp only [hq, decide_false, Bool.false_and]
    apply Nat.testBit_eq_false_of_lt
    have hlt := pack_lt_fin (B := 2 ^ g) f hf
    rw [← pow_mul] at hlt
    have hle : g * N ≤ i := by
      have : N ≤ q := by omega
      have := Nat.mul_le_mul_left g this
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)

theorem mul_rep_eq_pack (B c N : ℕ) : c * rep B N = pack B (fun _ => c) N := by
  unfold rep pack
  rw [mul_sum]

theorem periodic_eq_rep (g d : ℕ) (hg : 0 < g) : periodic g d = rep (2 ^ g) (2 ^ d) := by
  rw [← Nat.one_mul (rep (2 ^ g) (2 ^ d)), mul_rep_eq_pack]
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : ∀ j < 2 ^ d, (1 : ℕ) < 2 ^ g := fun _ _ => one_lt_pow₀ (by decide) (by omega)
  rw [testBit_periodic hg, testBit_pack hg _ h1]
  have hone : (1 : ℕ).testBit (i % g) = decide (i % g = 0) := by
    simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := i % g))
  rw [hone]
  have hiff : i < g * 2 ^ d ↔ i / g < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul hg, mul_comm]
  by_cases h : i / g < 2 ^ d
  · simp [h, hiff.mpr h]
  · simp [h, show ¬ i < g * 2 ^ d from fun hc => h (hiff.mp hc)]

theorem pack_land_shr {g k c N : ℕ} (hg : 0 < g) (hk : k < g) (hc : c < 2 ^ (g - k)) (X : ℕ) :
    Nat.land (Nat.shiftRight X k) (Nat.mul c (rep (2 ^ g) N)) =
      pack (2 ^ g) (fun j => Nat.land (Nat.shiftRight (X / (2 ^ g) ^ j % 2 ^ g) k) c) N := by
  have hc2 : c < 2 ^ g := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt : ∀ j < N, Nat.land (Nat.shiftRight (X / (2 ^ g) ^ j % 2 ^ g) k) c < 2 ^ g :=
    fun _ _ => lt_of_le_of_lt Nat.and_le_right hc2
  apply Nat.eq_of_testBit_eq
  intro i
  change ((X >>> k) &&& (c * rep (2 ^ g) N)).testBit i = _
  rw [mul_rep_eq_pack, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_pack hg _ (fun _ _ => hc2), testBit_pack hg _ hlt]
  set q := i / g
  set r := i % g
  have hr : r < g := Nat.mod_lt i hg
  have hqr : g * q + r = i := Nat.div_add_mod i g
  by_cases hq : q < N
  · simp only [hq, decide_true, Bool.true_and]
    change (X.testBit (k + i) && c.testBit r) = (((X / (2 ^ g) ^ q % 2 ^ g) >>> k) &&& c).testBit r
    rw [Nat.testBit_and, Nat.testBit_shiftRight, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hrk : k + r < g
    · have heq : g * q + (k + r) = k + i := by omega
      simp [hrk, heq]
    · have hcb : c.testBit r = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hcb]
  · simp [hq]

theorem pack_land_zero {g c N : ℕ} (hg : 0 < g) (hc : c < 2 ^ g) (X : ℕ) :
    Nat.land X (Nat.mul c (rep (2 ^ g) N)) =
      pack (2 ^ g) (fun j => Nat.land (X / (2 ^ g) ^ j % 2 ^ g) c) N := by
  have h := pack_land_shr (g := g) (k := 0) (c := c) (N := N) hg hg (by simpa using hc) X
  simp only [shr_zero] at h
  exact h

theorem pack_add (B : ℕ) (a b : ℕ → ℕ) (N : ℕ) :
    Nat.add (pack B a N) (pack B b N) = pack B (fun j => Nat.add (a j) (b j)) N := by
  change pack B a N + pack B b N = pack B (fun j => a j + b j) N
  unfold pack
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem pack_mod_field {g N : ℕ} (f : ℕ → ℕ) (hf : ∀ j < N, f j < 2 ^ g) {q : ℕ} (hq : q < N) :
    pack (2 ^ g) f N / (2 ^ g) ^ q % 2 ^ g = f q :=
  field_of_pack (by positivity) f hf q hq

-- 8-bit SWAR popcount
def byteSwar (b : ℕ) : ℕ :=
  let y1 := Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)
  let y2 := Nat.add (Nat.land y1 0x33) (Nat.land (Nat.shiftRight y1 2) 0x33)
  Nat.add (Nat.land y2 0x0f) (Nat.land (Nat.shiftRight y2 4) 0x0f)

theorem byteSwar_ok : ∀ b < 256, byteSwar b = cntBits b 8 := by decide +kernel

theorem cntBits_le (s N : ℕ) : cntBits s N ≤ N := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem cntBits_split32 (v : ℕ) :
    cntBits (v % 2 ^ 32) 32 =
      cntBits (v % 256) 8 +
      cntBits ((v / 256) % 256) 8 +
      cntBits ((v / 65536) % 256) 8 +
      cntBits ((v / 16777216) % 256) 8 := by
  have h1 := cnt_split (T := v) (o := 24) (t := 32) (C := 8) (N1 := 32) (N2 := 24) (N3 := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := cnt_split (T := v) (o := 16) (t := 24) (C := 8) (N1 := 24) (N2 := 16) (N3 := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := cnt_split (T := v) (o := 8) (t := 16) (C := 8) (N1 := 16) (N2 := 8) (N3 := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h1, h2, h3]
  simp only [Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  rfl

def swar32Lane (v : ℕ) : ℕ :=
  let x1 := Nat.add (Nat.land v 0x55555555) (Nat.land (Nat.shiftRight v 1) 0x55555555)
  let x2 := Nat.add (Nat.land x1 0x33333333) (Nat.land (Nat.shiftRight x1 2) 0x33333333)
  let x3 := Nat.add (Nat.land x2 0x0f0f0f0f) (Nat.land (Nat.shiftRight x2 4) 0x0f0f0f0f)
  let x4 := Nat.add (Nat.land x3 0x00ff00ff) (Nat.land (Nat.shiftRight x3 8) 0x00ff00ff)
  Nat.add (Nat.land x4 0x0000ffff) (Nat.land (Nat.shiftRight x4 16) 0x0000ffff)

theorem byte_x3_eq (v : ℕ) :
    let x1 := Nat.add (Nat.land v 0x55555555) (Nat.land (Nat.shiftRight v 1) 0x55555555)
    let x2 := Nat.add (Nat.land x1 0x33333333) (Nat.land (Nat.shiftRight x1 2) 0x33333333)
    Nat.add (Nat.land x2 0x0f0f0f0f) (Nat.land (Nat.shiftRight x2 4) 0x0f0f0f0f) =
      pack (2 ^ 8) (fun j => cntBits ((v / (2 ^ 8) ^ j) % 2 ^ 8) 8) 4 := by
  have r1 : (0x55555555 : ℕ) = Nat.mul 0x55 (rep (2 ^ 8) 4) := by decide
  have r2 : (0x33333333 : ℕ) = Nat.mul 0x33 (rep (2 ^ 8) 4) := by decide
  have r4 : (0x0f0f0f0f : ℕ) = Nat.mul 0x0f (rep (2 ^ 8) 4) := by decide
  have s1 : Nat.add (Nat.land v 0x55555555) (Nat.land (Nat.shiftRight v 1) 0x55555555) =
      pack (2 ^ 8) (fun j =>
        let b := v / (2 ^ 8) ^ j % 2 ^ 8
        Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)) 4 := by
    rw [r1]
    have h0 := pack_land_zero (g := 8) (c := 0x55) (N := 4) (by decide) (by decide) v
    have h1 := pack_land_shr (g := 8) (k := 1) (c := 0x55) (N := 4) (by decide) (by decide) (by decide) v
    rw [h0, h1, pack_add]
  have hb1 : ∀ j < 4,
      (let b := v / (2 ^ 8) ^ j % 2 ^ 8
       Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)) < 2 ^ 8 := by
    intro j _
    have a1 : Nat.land (v / (2 ^ 8) ^ j % 2 ^ 8) 0x55 ≤ 0x55 := Nat.and_le_right
    have a2 : Nat.land (Nat.shiftRight (v / (2 ^ 8) ^ j % 2 ^ 8) 1) 0x55 ≤ 0x55 := Nat.and_le_right
    change _ + _ < 256; omega
  have s2 : ∀ x1, x1 = pack (2 ^ 8) (fun j =>
      let b := v / (2 ^ 8) ^ j % 2 ^ 8
      Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)) 4 →
      Nat.add (Nat.land x1 0x33333333) (Nat.land (Nat.shiftRight x1 2) 0x33333333) =
      pack (2 ^ 8) (fun j =>
        let b := v / (2 ^ 8) ^ j % 2 ^ 8
        let y1 := Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)
        Nat.add (Nat.land y1 0x33) (Nat.land (Nat.shiftRight y1 2) 0x33)) 4 := by
    intro x1 hx1
    rw [r2]
    have h0 := pack_land_zero (g := 8) (c := 0x33) (N := 4) (by decide) (by decide) x1
    have h1 := pack_land_shr (g := 8) (k := 2) (c := 0x33) (N := 4) (by decide) (by decide) (by decide) x1
    rw [h0, h1, pack_add]
    apply sum_congr rfl
    intro j hj
    dsimp only
    have hj4 := mem_range.mp hj
    rw [hx1, pack_mod_field _ hb1 hj4]
  have hb2 : ∀ j < 4,
      (let b := v / (2 ^ 8) ^ j % 2 ^ 8
       let y1 := Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)
       Nat.add (Nat.land y1 0x33) (Nat.land (Nat.shiftRight y1 2) 0x33)) < 2 ^ 8 :=
    fun _ _ => add_land_lt (by decide)
  dsimp only
  rw [s2 _ s1, r4]
  set f2 := fun j =>
    let b := v / (2 ^ 8) ^ j % 2 ^ 8
    let y1 := Nat.add (Nat.land b 0x55) (Nat.land (Nat.shiftRight b 1) 0x55)
    Nat.add (Nat.land y1 0x33) (Nat.land (Nat.shiftRight y1 2) 0x33)
  have h0 := pack_land_zero (g := 8) (c := 0x0f) (N := 4) (by decide) (by decide) (pack (2 ^ 8) f2 4)
  have h1 := pack_land_shr (g := 8) (k := 4) (c := 0x0f) (N := 4) (by decide) (by decide) (by decide) (pack (2 ^ 8) f2 4)
  rw [h0, h1, pack_add]
  apply sum_congr rfl
  intro j hj
  dsimp only
  have hj4 := mem_range.mp hj
  rw [pack_mod_field f2 hb2 hj4]
  have hbm : v / (2 ^ 8) ^ j % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  exact congrArg (· * (2 ^ 8) ^ j) (byteSwar_ok _ hbm)

theorem swar32Lane_ok (v : ℕ) : swar32Lane v = cntBits (v % 2 ^ 32) 32 := by
  unfold swar32Lane
  dsimp only
  rw [byte_x3_eq v]
  set c0 := cntBits (v % 256) 8
  set c1 := cntBits ((v / 256) % 256) 8
  set c2 := cntBits ((v / 65536) % 256) 8
  set c3 := cntBits ((v / 16777216) % 256) 8
  have hle0 : c0 ≤ 8 := cntBits_le _ 8
  have hle1 : c1 ≤ 8 := cntBits_le _ 8
  have hle2 : c2 ≤ 8 := cntBits_le _ 8
  have hle3 : c3 ≤ 8 := cntBits_le _ 8
  have hp : pack (2 ^ 8) (fun j => cntBits ((v / (2 ^ 8) ^ j) % 2 ^ 8) 8) 4 =
      c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 := by
    simp only [pack, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.div_one, mul_one]
    have e2 : (2 ^ 8 : ℕ) ^ 2 = 65536 := by decide
    have e3 : (2 ^ 8 : ℕ) ^ 3 = 16777216 := by decide
    have e1 : (2 ^ 8 : ℕ) = 256 := by decide
    rw [e2, e3, e1]
    simp only [c0, c1, c2, c3]
    ring
  rw [hp]
  set X := c0 + 256 * c1 + 65536 * c2 + 16777216 * c3
  have r8 : (0x00ff00ff : ℕ) = Nat.mul 0xff (rep (2 ^ 16) 2) := by decide
  have hx4 : Nat.add (Nat.land X 0x00ff00ff) (Nat.land (Nat.shiftRight X 8) 0x00ff00ff) =
      (c0 + c1) + 65536 * (c2 + c3) := by
    have hX : X = pack (2 ^ 16) (fun j => if j = 0 then c0 + 256 * c1 else c2 + 256 * c3) 2 := by
      simp only [pack, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one]
      have : (2 ^ 16 : ℕ) = 65536 := by decide
      rw [this]; simp [X]; ring
    have hltX : ∀ j < 2, (if j = 0 then c0 + 256 * c1 else c2 + 256 * c3) < 2 ^ 16 := by
      intro j _; split <;> omega
    rw [r8]
    have h0 := pack_land_zero (g := 16) (c := 0xff) (N := 2) (by decide) (by decide) X
    have h1 := pack_land_shr (g := 16) (k := 8) (c := 0xff) (N := 2) (by decide) (by decide) (by decide) X
    rw [h0, h1, pack_add]
    have f0 := pack_mod_field _ hltX (by decide : 0 < 2)
    have f1 := pack_mod_field _ hltX (by decide : 1 < 2)
    simp only [pow_zero, pow_one, if_true, show (1 : ℕ) ≠ 0 by decide, if_false] at f0 f1
    simp only [pack, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one]
    rw [hX, f0, f1]
    have land255 : ∀ a, Nat.land a 0xff = a % 256 := fun a => by
      change a &&& (2 ^ 8 - 1) = a % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod a 8
    have shr8 : ∀ a, Nat.shiftRight a 8 = a / 256 := fun a => Nat.shiftRight_eq_div_pow a 8
    rw [land255, land255, land255, land255, shr8, shr8]
    have : (2 ^ 16 : ℕ) = 65536 := by decide
    rw [this]
    have m0 : (c0 + 256 * c1) % 256 = c0 := by omega
    have m1 : (c0 + 256 * c1) / 256 % 256 = c1 := by omega
    have m2 : (c2 + 256 * c3) % 256 = c2 := by omega
    have m3 : (c2 + 256 * c3) / 256 % 256 = c3 := by omega
    rw [m0, m1, m2, m3]
    change (c0 + c1) + (c2 + c3) * 65536 = _
    ring
  rw [hx4, cntBits_split32]
  have land65535 : ∀ a, Nat.land a 0x0000ffff = a % 65536 := fun a => by
    change a &&& (2 ^ 16 - 1) = a % 2 ^ 16; exact Nat.and_two_pow_sub_one_eq_mod a 16
  have shr16 : ∀ a, Nat.shiftRight a 16 = a / 65536 := fun a => Nat.shiftRight_eq_div_pow a 16
  rw [land65535, land65535, shr16]
  change ((c0 + c1 + 65536 * (c2 + c3)) % 65536) + ((c0 + c1 + 65536 * (c2 + c3)) / 65536 % 65536) =
    c0 + c1 + c2 + c3
  omega

-- Fast 32-bit scalar popcount (Hacker's Delight)
def pop32HD (z : ℕ) : ℕ :=
  let a := Nat.sub z (Nat.land (Nat.shiftRight z 1) 0x55555555)
  let b := Nat.add (Nat.land a 0x33333333) (Nat.land (Nat.shiftRight a 2) 0x33333333)
  let c := Nat.add (Nat.land b 0x0f0f0f0f) (Nat.land (Nat.shiftRight b 4) 0x0f0f0f0f)
  Nat.land (Nat.shiftRight (Nat.mul c 0x01010101) 24) 63

theorem byte_sub_step1 : ∀ b < 256,
    b = Nat.add (Nat.land b 0x55) (Nat.mul 2 (Nat.land (Nat.shiftRight b 1) 0x55)) := by
  decide +kernel

theorem sub_eq_swar_step1 {z : ℕ} (hz : z < 2 ^ 32) :
    Nat.sub z (Nat.land (Nat.shiftRight z 1) 0x55555555) =
      Nat.add (Nat.land z 0x55555555) (Nat.land (Nat.shiftRight z 1) 0x55555555) := by
  have r1 : (0x55555555 : ℕ) = Nat.mul 0x55 (rep (2 ^ 8) 4) := by decide
  have h0 := pack_land_zero (g := 8) (c := 0x55) (N := 4) (by decide) (by decide) z
  have h1 := pack_land_shr (g := 8) (k := 1) (c := 0x55) (N := 4) (by decide) (by decide) (by decide) z
  have hzpack : z = pack (2 ^ 8) (fun j => z / (2 ^ 8) ^ j % 2 ^ 8) 4 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_pack (by decide) _ (fun _ _ => Nat.mod_lt _ (by decide))]
    by_cases hi : i / 8 < 4
    · have hr : i % 8 < 8 := Nat.mod_lt i (by decide)
      simp only [hi, decide_true, Bool.true_and, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, Nat.div_add_mod]
    · simp only [hi, decide_false, Bool.false_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))
  have hdecomp : z = Nat.add (Nat.land z 0x55555555) (Nat.mul 2 (Nat.land (Nat.shiftRight z 1) 0x55555555)) := by
    rw [r1, h0, h1]
    have hmul2 : Nat.mul 2 (pack (2 ^ 8) (fun j => Nat.land (Nat.shiftRight (z / (2 ^ 8) ^ j % 2 ^ 8) 1) 0x55) 4) =
        pack (2 ^ 8) (fun j => Nat.mul 2 (Nat.land (Nat.shiftRight (z / (2 ^ 8) ^ j % 2 ^ 8) 1) 0x55)) 4 := by
      change 2 * pack _ _ _ = pack _ _ _
      unfold pack; rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by change 2 * (_ * _) = (2 * _) * _; ring)
    rw [hmul2, pack_add]
    conv_lhs => rw [hzpack]
    exact sum_congr rfl (fun j _ => congrArg (· * (2 ^ 8) ^ j) (byte_sub_step1 _ (Nat.mod_lt _ (by decide))))
  change z - (Nat.land (Nat.shiftRight z 1) 0x55555555) =
    (Nat.land z 0x55555555) + (Nat.land (Nat.shiftRight z 1) 0x55555555)
  change z = (Nat.land z 0x55555555) + 2 * (Nat.land (Nat.shiftRight z 1) 0x55555555) at hdecomp
  omega

theorem pop32HD_ok {z : ℕ} (hz : z < 2 ^ 32) : pop32HD z = cntBits z 32 := by
  unfold pop32HD
  dsimp only
  rw [sub_eq_swar_step1 hz, byte_x3_eq z]
  set c0 := cntBits (z % 256) 8
  set c1 := cntBits ((z / 256) % 256) 8
  set c2 := cntBits ((z / 65536) % 256) 8
  set c3 := cntBits ((z / 16777216) % 256) 8
  have hle0 : c0 ≤ 8 := cntBits_le _ 8
  have hle1 : c1 ≤ 8 := cntBits_le _ 8
  have hle2 : c2 ≤ 8 := cntBits_le _ 8
  have hle3 : c3 ≤ 8 := cntBits_le _ 8
  have hp : pack (2 ^ 8) (fun j => cntBits ((z / (2 ^ 8) ^ j) % 2 ^ 8) 8) 4 =
      c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 := by
    simp only [pack, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.div_one, mul_one]
    have e2 : (2 ^ 8 : ℕ) ^ 2 = 65536 := by decide
    have e3 : (2 ^ 8 : ℕ) ^ 3 = 16777216 := by decide
    have e1 : (2 ^ 8 : ℕ) = 256 := by decide
    rw [e2, e3, e1]
    simp only [c0, c1, c2, c3]
    ring
  rw [hp, ← Nat.mod_eq_of_lt hz, cntBits_split32]
  have land63 : ∀ a, Nat.land a 63 = a % 64 := fun a => by
    change a &&& (2 ^ 6 - 1) = a % 2 ^ 6; exact Nat.and_two_pow_sub_one_eq_mod a 6
  have shr24 : ∀ a, Nat.shiftRight a 24 = a / 16777216 := fun a => Nat.shiftRight_eq_div_pow a 24
  rw [land63, shr24]
  change ((c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) * 0x01010101 / 16777216) % 64 =
    c0 + c1 + c2 + c3
  have hmul : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) * 0x01010101 =
      (c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2)) +
      16777216 * ((c0 + c1 + c2 + c3) + 64 * (4 * (c1 + c2 + c3) + 1024 * (c2 + c3) + 262144 * c3)) := by
    ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 16777216),
    Nat.div_eq_of_lt (by omega : c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2) < 16777216),
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

-- Full multi-lane 32-bit SWAR
structure Swar32 where
  P   : ℕ
  m1  : ℕ
  m2  : ℕ
  m4  : ℕ
  m8  : ℕ
  m16 : ℕ

def mkSwar32 (W : ℕ) : Swar32 :=
  let P := periodicF 32 W
  { P   := P
    m1  := Nat.mul 0x55555555 P
    m2  := Nat.mul 0x33333333 P
    m4  := Nat.mul 0x0f0f0f0f P
    m8  := Nat.mul 0x00ff00ff P
    m16 := Nat.mul 0x0000ffff P }

def swar32 (T : ℕ) (sm : Swar32) : ℕ :=
  let x1 := Nat.add (Nat.land T sm.m1) (Nat.land (Nat.shiftRight T 1) sm.m1)
  let x2 := Nat.add (Nat.land x1 sm.m2) (Nat.land (Nat.shiftRight x1 2) sm.m2)
  let x3 := Nat.add (Nat.land x2 sm.m4) (Nat.land (Nat.shiftRight x2 4) sm.m4)
  let x4 := Nat.add (Nat.land x3 sm.m8) (Nat.land (Nat.shiftRight x3 8) sm.m8)
  Nat.add (Nat.land x4 sm.m16) (Nat.land (Nat.shiftRight x4 16) sm.m16)

theorem swar32_eq_pack (T W : ℕ) :
    swar32 T (mkSwar32 W) =
      pack (2 ^ 32) (fun j => cntBits ((T / (2 ^ 32) ^ j) % 2 ^ 32) 32) (2 ^ W) := by
  have hP : periodicF 32 W = rep (2 ^ 32) (2 ^ W) := by
    rw [periodicF_fun, periodic_eq_rep 32 W (by decide)]
  unfold swar32 mkSwar32
  dsimp only
  rw [hP]
  set N := 2 ^ W
  have h10 := pack_land_zero (g := 32) (c := 0x55555555) (N := N) (by decide) (by decide) T
  have h11 := pack_land_shr (g := 32) (k := 1) (c := 0x55555555) (N := N) (by decide) (by decide) (by decide) T
  rw [h10, h11, pack_add]
  set f1 := fun j =>
    let v := T / (2 ^ 32) ^ j % 2 ^ 32
    Nat.add (Nat.land v 0x55555555) (Nat.land (Nat.shiftRight v 1) 0x55555555)
  have hf1 : ∀ j < N, f1 j < 2 ^ 32 := fun _ _ => add_land_lt (by decide)
  have h20 := pack_land_zero (g := 32) (c := 0x33333333) (N := N) (by decide) (by decide) (pack (2 ^ 32) f1 N)
  have h21 := pack_land_shr (g := 32) (k := 2) (c := 0x33333333) (N := N) (by decide) (by decide) (by decide) (pack (2 ^ 32) f1 N)
  rw [h20, h21, pack_add]
  have e2 : pack (2 ^ 32) (fun j => Nat.add (Nat.land (pack (2 ^ 32) f1 N / (2 ^ 32) ^ j % 2 ^ 32) 0x33333333)
      (Nat.land (Nat.shiftRight (pack (2 ^ 32) f1 N / (2 ^ 32) ^ j % 2 ^ 32) 2) 0x33333333)) N =
      pack (2 ^ 32) (fun j => Nat.add (Nat.land (f1 j) 0x33333333) (Nat.land (Nat.shiftRight (f1 j) 2) 0x33333333)) N :=
    sum_congr rfl (fun j hj => by dsimp only; rw [pack_mod_field f1 hf1 (mem_range.mp hj)])
  rw [e2]
  set f2 := fun j => Nat.add (Nat.land (f1 j) 0x33333333) (Nat.land (Nat.shiftRight (f1 j) 2) 0x33333333)
  have hf2 : ∀ j < N, f2 j < 2 ^ 32 := fun _ _ => add_land_lt (by decide)
  have h30 := pack_land_zero (g := 32) (c := 0x0f0f0f0f) (N := N) (by decide) (by decide) (pack (2 ^ 32) f2 N)
  have h31 := pack_land_shr (g := 32) (k := 4) (c := 0x0f0f0f0f) (N := N) (by decide) (by decide) (by decide) (pack (2 ^ 32) f2 N)
  rw [h30, h31, pack_add]
  have e3 : pack (2 ^ 32) (fun j => Nat.add (Nat.land (pack (2 ^ 32) f2 N / (2 ^ 32) ^ j % 2 ^ 32) 0x0f0f0f0f)
      (Nat.land (Nat.shiftRight (pack (2 ^ 32) f2 N / (2 ^ 32) ^ j % 2 ^ 32) 4) 0x0f0f0f0f)) N =
      pack (2 ^ 32) (fun j => Nat.add (Nat.land (f2 j) 0x0f0f0f0f) (Nat.land (Nat.shiftRight (f2 j) 4) 0x0f0f0f0f)) N :=
    sum_congr rfl (fun j hj => by dsimp only; rw [pack_mod_field f2 hf2 (mem_range.mp hj)])
  rw [e3]
  set f3 := fun j => Nat.add (Nat.land (f2 j) 0x0f0f0f0f) (Nat.land (Nat.shiftRight (f2 j) 4) 0x0f0f0f0f)
  have hf3 : ∀ j < N, f3 j < 2 ^ 32 := fun _ _ => add_land_lt (by decide)
  have h40 := pack_land_zero (g := 32) (c := 0x00ff00ff) (N := N) (by decide) (by decide) (pack (2 ^ 32) f3 N)
  have h41 := pack_land_shr (g := 32) (k := 8) (c := 0x00ff00ff) (N := N) (by decide) (by decide) (by decide) (pack (2 ^ 32) f3 N)
  rw [h40, h41, pack_add]
  have e4 : pack (2 ^ 32) (fun j => Nat.add (Nat.land (pack (2 ^ 32) f3 N / (2 ^ 32) ^ j % 2 ^ 32) 0x00ff00ff)
      (Nat.land (Nat.shiftRight (pack (2 ^ 32) f3 N / (2 ^ 32) ^ j % 2 ^ 32) 8) 0x00ff00ff)) N =
      pack (2 ^ 32) (fun j => Nat.add (Nat.land (f3 j) 0x00ff00ff) (Nat.land (Nat.shiftRight (f3 j) 8) 0x00ff00ff)) N :=
    sum_congr rfl (fun j hj => by dsimp only; rw [pack_mod_field f3 hf3 (mem_range.mp hj)])
  rw [e4]
  set f4 := fun j => Nat.add (Nat.land (f3 j) 0x00ff00ff) (Nat.land (Nat.shiftRight (f3 j) 8) 0x00ff00ff)
  have hf4 : ∀ j < N, f4 j < 2 ^ 32 := fun _ _ => add_land_lt (by decide)
  have h50 := pack_land_zero (g := 32) (c := 0x0000ffff) (N := N) (by decide) (by decide) (pack (2 ^ 32) f4 N)
  have h51 := pack_land_shr (g := 32) (k := 16) (c := 0x0000ffff) (N := N) (by decide) (by decide) (by decide) (pack (2 ^ 32) f4 N)
  rw [h50, h51, pack_add]
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [pack_mod_field f4 hf4 (mem_range.mp hj)]
  have hlane : Nat.add (Nat.land (f4 j) 0x0000ffff) (Nat.land (Nat.shiftRight (f4 j) 16) 0x0000ffff) =
      swar32Lane (T / (2 ^ 32) ^ j % 2 ^ 32) := rfl
  rw [hlane, swar32Lane_ok, Nat.mod_mod]

theorem cntBits_blocks (T : ℕ) : ∀ q,
    ∑ j ∈ range q, cntBits ((T / (2 ^ 32) ^ j) % 2 ^ 32) 32 = cntBits (T % 2 ^ (32 * q)) (32 * q) := by
  intro q
  induction q with
  | zero => simp [cntBits]
  | succ q ih =>
    rw [sum_range_succ, ih]
    have h := cnt_split (T := T) (o := 32 * q) (t := 32 * (q + 1)) (C := 32)
      (N1 := 32 * (q + 1)) (N2 := 32 * q) (N3 := 32)
      (by omega) (by omega) le_rfl le_rfl (by omega)
    rw [h, show 32 * (q + 1) - 32 * q = 32 by omega, Nat.mod_mod, Nat.shiftRight_eq_div_pow, ← pow_mul]

theorem cntBits_congr_top {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1; ext i; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia; push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]

theorem pack_mod_mersenne (B : ℕ) (f : ℕ → ℕ) (N : ℕ) (hB : 1 < B) :
    pack B f N ≡ ∑ j ∈ range N, f j [MOD (B - 1)] := by
  have hBm : B ≡ 1 [MOD (B - 1)] := by
    change B % (B - 1) = 1 % (B - 1)
    calc B % (B - 1) = ((B - 1) + 1) % (B - 1) := by congr 1; omega
      _ = 1 % (B - 1) := Nat.add_mod_left _ _
  induction N with
  | zero => simp [pack, Nat.ModEq]
  | succ N ih =>
    rw [pack, sum_range_succ, ← pack, sum_range_succ]
    exact ih.add ((hBm.pow N).mul_left (f N) |>.trans (by simp [Nat.ModEq]))

theorem swar32_full {T S W : ℕ} (hT : T < 2 ^ S) (hSW : S ≤ 32 * 2 ^ W) (hS : S < 4294967295) :
    Nat.mod (swar32 T (mkSwar32 W)) 4294967295 = cntBits T S := by
  rw [swar32_eq_pack]
  have hm := pack_mod_mersenne (2 ^ 32) (fun j => cntBits ((T / (2 ^ 32) ^ j) % 2 ^ 32) 32) (2 ^ W) (by decide)
  rw [cntBits_blocks] at hm
  have hT2 : T < 2 ^ (32 * 2 ^ W) := lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) hSW)
  rw [Nat.mod_eq_of_lt hT2, cntBits_congr_top hT hSW le_rfl] at hm
  have hlt : cntBits T S < 4294967295 := lt_of_le_of_lt (cntBits_le T S) hS
  change pack (2 ^ 32) _ (2 ^ W) % 4294967295 = _
  have hm' : pack (2 ^ 32) (fun j => cntBits ((T / (2 ^ 32) ^ j) % 2 ^ 32) 32) (2 ^ W) % 4294967295 =
      cntBits T S % 4294967295 := hm
  rw [hm', Nat.mod_eq_of_lt hlt]

def pref32 (ds : ℕ) (sm : Swar32) : ℕ :=
  Nat.shiftLeft (Nat.mul ds sm.P) 32

def query32 (Q' T t : ℕ) : ℕ :=
  let o := Nat.land t 0xffffffe0
  let r := Nat.land t 31
  let z := Nat.land (Nat.shiftRight T o) (Nat.sub (Nat.shiftLeft 1 r) 1)
  Nat.add (Nat.land (Nat.shiftRight Q' o) 4294967295) (pop32HD z)

theorem mask_e0_bit : ∀ i < 32, (0xffffffe0 : ℕ).testBit i = decide (5 ≤ i) := by decide

theorem query32_ok {T S W t : ℕ} (ht : t ≤ S) (hSW : S ≤ 32 * 2 ^ W) (hW32 : 32 * 2 ^ W < 2 ^ 32) :
    query32 (pref32 (swar32 T (mkSwar32 W)) (mkSwar32 W)) T t = cntBits (T % 2 ^ t) S := by
  have ht32 : t < 2 ^ 32 := by omega
  set q := t / 32
  set r := t % 32
  have hr : r < 32 := Nat.mod_lt t (by decide)
  have hqr : 32 * q + r = t := Nat.div_add_mod t 32
  have ho : Nat.land t 0xffffffe0 = 32 * q := by
    apply Nat.eq_of_testBit_eq
    intro i
    change (t &&& 0xffffffe0).testBit i = (32 * q).testBit i
    rw [Nat.testBit_and]
    have hmul : 32 * q = (t >>> 5) <<< 5 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; change 32 * q = t / 32 * 32; ring
    rw [hmul, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : i < 32
    · rw [mask_e0_bit i hi]
      by_cases hi5 : 5 ≤ i
      · simp [hi5, show 5 + (i - 5) = i by omega]
      · simp [hi5]
    · have ht0 : t.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ht32 (Nat.pow_le_pow_right (by decide) (by omega)))
      have hm0 : (0xffffffe0 : ℕ).testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : (0xffffffe0 : ℕ) < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have ht1 : t.testBit (5 + (i - 5)) = false := by rw [show 5 + (i - 5) = i by omega]; exact ht0
      simp [ht0, hm0, ht1]
  have hr_eq : Nat.land t 31 = r := by
    change t &&& (2 ^ 5 - 1) = t % 2 ^ 5
    exact Nat.and_two_pow_sub_one_eq_mod t 5
  have hz_eq : Nat.land (Nat.shiftRight T (32 * q)) (Nat.sub (Nat.shiftLeft 1 r) 1) =
      (T >>> (32 * q)) % 2 ^ r := by
    have hsh : Nat.shiftLeft 1 r = 2 ^ r := by change 1 <<< r = 2 ^ r; rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh]
    exact Nat.and_two_pow_sub_one_eq_mod _ r
  have hz_lt : (T >>> (32 * q)) % 2 ^ r < 2 ^ 32 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hr.le)
  have htail : pop32HD ((T >>> (32 * q)) % 2 ^ r) = cntBits ((T >>> (32 * q)) % 2 ^ r) 32 :=
    pop32HD_ok hz_lt
  have hbase : Nat.land (Nat.shiftRight (pref32 (swar32 T (mkSwar32 W)) (mkSwar32 W)) (32 * q)) 4294967295 =
      cntBits (T % 2 ^ (32 * q)) S := by
    have land32 : ∀ a, Nat.land a 4294967295 = a % 2 ^ 32 := fun a => by
      change a &&& (2 ^ 32 - 1) = a % 2 ^ 32; exact Nat.and_two_pow_sub_one_eq_mod a 32
    rw [land32]
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0]
      unfold pref32
      change (((swar32 T (mkSwar32 W) * (mkSwar32 W).P) <<< 32) >>> 0) % 2 ^ 32 = cntBits (T % 1) S
      rw [Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.mul_mod_left]
      simp [cntBits, Nat.mod_one]
    · have hqW : q - 1 < 2 ^ W := by omega
      unfold pref32
      have hP : (mkSwar32 W).P = rep (2 ^ 32) (2 ^ W) := by
        unfold mkSwar32; dsimp only; rw [periodicF_fun, periodic_eq_rep 32 W (by decide)]
      rw [hP]
      have hsh : (((swar32 T (mkSwar32 W) * rep (2 ^ 32) (2 ^ W)) <<< 32) >>> (32 * q)) =
          (swar32 T (mkSwar32 W) * rep (2 ^ 32) (2 ^ W)) / (2 ^ 32) ^ (q - 1) := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← pow_mul]
        have heq : 32 * q = 32 + 32 * (q - 1) := by omega
        rw [heq, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
      change (((swar32 T (mkSwar32 W) * rep (2 ^ 32) (2 ^ W)) <<< 32) >>> (32 * q)) % 2 ^ 32 = _
      rw [hsh]
      set f := fun j => cntBits ((T / (2 ^ 32) ^ j) % 2 ^ 32) 32
      have hf : ∀ j < 2 ^ W, f j < 2 ^ 32 := fun j _ =>
        lt_of_le_of_lt (cntBits_le _ 32) (by decide)
      have hd : ∀ j < 2 ^ W, swar32 T (mkSwar32 W) / (2 ^ 32) ^ j % 2 ^ 32 = f j := fun j hj => by
        rw [swar32_eq_pack]; exact pack_mod_field f hf hj
      have hb : ∀ j < 2 ^ W, pre f j < 2 ^ 32 := by
        intro j hj
        unfold pre
        rw [cntBits_blocks T (j + 1)]
        exact lt_of_le_of_lt (cntBits_le _ _) (by omega)
      have hrep := rep_eq (B := 2 ^ 32) (by decide) (2 ^ W)
      rw [hrep]
      rw [prefix_field (B := 2 ^ 32) (by decide) hqW f hd hb]
      unfold pre
      rw [show q - 1 + 1 = q by omega, cntBits_blocks T q]
      exact cntBits_congr_top (Nat.mod_lt T (by positivity)) le_rfl (by omega)
  unfold query32
  dsimp only
  rw [ho, hr_eq, hz_eq, hbase, htail]
  have hsp := cnt_split (T := T) (o := 32 * q) (t := t) (C := 32) (N1 := S) (N2 := S) (N3 := 32)
    (by omega) (by omega) ht (by omega) (by omega)
  rw [show t - 32 * q = r by omega] at hsp
  have hmr : ((T >>> (32 * q)) % 2 ^ 32) % 2 ^ r = (T >>> (32 * q)) % 2 ^ r := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hr.le)]
  rw [hmr] at hsp
  exact hsp.symm

-- Fused enumSum without List allocation
noncomputable def enumSum (f : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun m off acc => Bool.rec (Nat.add (f off) acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d

theorem enumAcc_append : ∀ (d m off : ℕ) (acc : List ℕ),
    enumAcc d m off acc = enumAcc d m off [] ++ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc
    rw [enumAcc_zero, enumAcc_zero]
    split_ifs <;> simp
  | succ d ih =>
    intro m off acc
    rw [enumAcc_succ, enumAcc_succ]
    split_ifs
    · simp
    · rw [ih _ _ acc, ih _ _ (_ ++ _), ih _ _ (enumAcc d _ _ []), List.append_assoc]

theorem enumSum_eq (f : ℕ → ℕ) : ∀ (d m off acc : ℕ),
    enumSum f d m off acc = lsum f (enumAcc d m off []) + acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc
    show Bool.rec (motive := fun _ => ℕ) (Nat.add (f off) acc) acc (Nat.beq m 0) = _
    rw [beq_rec, enumAcc_zero]
    split_ifs
    · simp [lsum]
    · simp [lsum]
  | succ d ih =>
    intro m off acc
    change Bool.rec (motive := fun _ => ℕ)
      (enumSum f d (m % 2 ^ 2 ^ d) off (enumSum f d (m >>> 2 ^ d) (off + 2 ^ d) acc))
      acc (Nat.beq m 0) = _
    rw [beq_rec, enumAcc_succ]
    split_ifs
    · simp [lsum]
    · rw [ih, ih]
      conv_rhs => rw [enumAcc_append]
      simp only [lsum_eq, List.map_append, List.sum_append]
      ring

noncomputable def ivalSum (B a b : ℕ) (f : ℕ → ℕ) : ℕ :=
  enumSum f (Nat.add (flog (Nat.sub b a)) 1) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a 0

theorem ivalSum_eq (B a b : ℕ) (f : ℕ → ℕ) :
    ivalSum B a b f = ∑ n ∈ bits B a b, f n := by
  unfold ivalSum
  rw [enumSum_eq, Nat.add_zero, flog_fun]
  exact (sum_ival (B := B) (a := a) (b := b) (dd := (b - a).log2 + 1)
    (le_of_lt Nat.lt_log2_self) (s := bits B a b) (fun n => by simp [bits, and_assoc]) f).symm

-- Exact cntBits_clip for Matches
theorem cntBits_spec {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (N : ℕ) (hN : u ≤ N) :
    Fc r (A + u) = Fc r A + cntBits (T % 2 ^ u) N := by
  have he : cntBits (T % 2 ^ u) N =
      ((range u).filter (fun j => Surv r (2 * (A + j) + 1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]; simp [hj, show j < N by omega]
    · simp [hj]
  rw [he]
  simp only [Fc, card_filter, sum_range_add]

theorem cntBits_clip {T A S r : ℕ} (ht : Matches T A S r) (N : ℕ) (hN : S ≤ N) (t : ℕ) :
    Fc r (min t (A + S)) = Fc r (min t A) + cntBits (T % 2 ^ (clip A S t)) N := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le,
      show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simp [cntBits, Nat.mod_one]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A + S) = A + clip A S t by unfold clip; omega]
    exact cntBits_spec ht (min_le_left ..) N (le_trans (min_le_left ..) hN)

-- Exact piece identity using shifted mask Bs = B >>> a and precomputed qB = pref32(swar32 Bs smY) smY
theorem bits_shift {B a u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (f : ℕ → ℕ) :
    ∑ n ∈ bits B u v, f n = ∑ k ∈ bits (B >>> a) (u - a) (v - a), f (a + k) := by
  apply sum_bij (fun n _ => n - a)
  · intro n hn
    obtain ⟨hn, hb⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by
      rw [Nat.testBit_shiftRight, show a + (n - a) = n by omega]; exact hb⟩
  · intro n1 h1 n2 h2 h
    have hn1 := (mem_Ico.mp (mem_filter.mp h1).1).1
    have hn2 := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  · intro k hk
    obtain ⟨hk, hb⟩ := mem_filter.mp hk
    obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    rw [Nat.testBit_shiftRight] at hb
    refine ⟨a + k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hb⟩, by omega⟩
  · intro n hn
    have h1 := (mem_Ico.mp (mem_filter.mp hn).1).1
    rw [Nat.add_sub_of_le (le_trans hau h1)]

theorem card_bits_eq_cntBits {B a u N : ℕ} (hau : a ≤ u) (hN : u - a ≤ N) :
    (bits B a u).card = cntBits ((B >>> a) % 2 ^ (u - a)) N := by
  unfold bits cntBits
  apply card_bij (fun n _ => n - a)
  · intro n hn
    obtain ⟨hn, hb⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by rwa [Nat.add_sub_of_le h1]⟩
  · intro n1 h1 n2 h2 h
    have hn1 := (mem_Ico.mp (mem_filter.mp h1).1).1
    have hn2 := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  · intro k hk
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hk
    refine ⟨a + k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hk.2.2⟩, by omega⟩

theorem prefixTotal_step {T B w a b A S W V r : ℕ}
    (ht : Matches T A S r) (hT : T < 2 ^ S)
    (ha : 0 < a) (hab : a ≤ b)
    (hSW : S ≤ 32 * 2 ^ W) (hW32 : 32 * 2 ^ W < 2 ^ 32)
    (hV : b - a ≤ 32 * 2 ^ V) (hV32 : 32 * 2 ^ V < 2 ^ 32) :
    let u := cut w a b (A + S)
    let v := cut w a b A
    let ds := swar32 T (mkSwar32 W)
    let Bs := B >>> a
    let qB := pref32 (swar32 Bs (mkSwar32 V)) (mkSwar32 V)
    prefixTotal B w a b r (A + S) = prefixTotal B w a b r A +
      (if Nat.blt a v then
        (if Nat.blt a u then query32 qB Bs (u - a) * (Nat.mod ds 4294967295) else 0) +
        (if Nat.blt u v then
          ivalSum Bs (u - a) (v - a)
            (fun k => query32 (pref32 ds (mkSwar32 W)) T (target w (a + k) - A)) else 0)
      else 0) := by
  dsimp only
  set u := cut w a b (A + S)
  set v := cut w a b A
  set ds := swar32 T (mkSwar32 W)
  set Bs := B >>> a
  set qB := pref32 (swar32 Bs (mkSwar32 V)) (mkSwar32 V)
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  have hmain : prefixTotal B w a b r (A + S) = prefixTotal B w a b r A +
      ∑ n ∈ bits B a b, cntBits (T % 2 ^ (clip A S (target w n))) S := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    exact cntBits_clip ht S le_rfl (target w n)
  rw [hmain]
  congr 1
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have hzero : ∑ n ∈ bits B v b, cntBits (T % 2 ^ (clip A S (target w n))) S = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    rw [show clip A S (target w n) = 0 by unfold clip; omega]
    simp [cntBits, Nat.mod_one]
  rw [hzero, Nat.add_zero]
  have hfull : ∑ n ∈ bits B a u, cntBits (T % 2 ^ (clip A S (target w n))) S =
      if Nat.blt a u then query32 qB Bs (u - a) * (Nat.mod ds 4294967295) else 0 := by
    by_cases hlt : a < u
    · rw [Nat.blt_eq.mpr hlt, if_pos rfl]
      have hconst : ∑ n ∈ bits B a u, cntBits (T % 2 ^ (clip A S (target w n))) S =
          (bits B a u).card * cntBits T S := by
        trans ∑ _n ∈ bits B a u, cntBits T S
        · apply sum_congr rfl
          intro n hn
          obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
          have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
          rw [show clip A S (target w n) = S by unfold clip; omega, Nat.mod_eq_of_lt hT]
        · simp
      rw [hconst, swar32_full hT hSW (by omega),
        query32_ok (S := b - a) (W := V) (by omega) hV hV32,
        ← card_bits_eq_cntBits hau (by omega)]
    · have hbe : Nat.blt a u = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
      rw [hbe, if_neg Bool.false_ne_true]
      have hemp : bits B a u = ∅ := by
        ext n; simp only [bits, mem_filter, mem_Ico, notMem_empty, iff_false]; omega
      rw [hemp, sum_empty]
  have hloc : ∑ n ∈ bits B u v, cntBits (T % 2 ^ (clip A S (target w n))) S =
      if Nat.blt u v then
        ivalSum Bs (u - a) (v - a)
          (fun k => query32 (pref32 ds (mkSwar32 W)) T (target w (a + k) - A)) else 0 := by
    by_cases hlt : u < v
    · rw [Nat.blt_eq.mpr hlt, if_pos rfl, ivalSum_eq, bits_shift hau huv]
      apply sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hk).1
      have h1' : u ≤ a + k := by omega
      have h2' : a + k < v := by omega
      have he := (before (w := w) (t := A + S) (hau.trans h1') (h2'.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1')
      rw [show clip A S (target w (a + k)) = target w (a + k) - A by unfold clip; omega]
      exact (query32_ok (by omega) hSW hW32).symm
    · have hbe : Nat.blt u v = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
      rw [hbe, if_neg Bool.false_ne_true]
      have hemp : bits B u v = ∅ := by
        ext n; simp only [bits, mem_filter, mem_Ico, notMem_empty, iff_false]; omega
      rw [hemp, sum_empty]
  by_cases hav : a < v
  · rw [Nat.blt_eq.mpr hav, if_pos rfl, hfull, hloc]
  · have hbe : Nat.blt a v = false := Bool.eq_false_iff.mpr (fun h => hav (Nat.blt_eq.mp h))
    have hbu : Nat.blt a u = false := Bool.eq_false_iff.mpr (fun h => hav (lt_of_lt_of_le (Nat.blt_eq.mp h) huv))
    have hbv : Nat.blt u v = false := Bool.eq_false_iff.mpr (fun h => hav (lt_of_le_of_lt hau (Nat.blt_eq.mp h)))
    rw [hbe, if_neg Bool.false_ne_true, hfull, hloc, hbu, hbv]
    simp

-- Precomputed per-prime entries
structure PEntry32 where
  p   : ℕ
  cpS : ℕ
  Pp  : ℕ
  Np  : ℕ
  qP  : ℕ
  qN  : ℕ
  w   : ℕ
  a   : ℕ

def buildEntries32 (x y S P N : ℕ) (smY : Swar32) : List ℕ → ℕ → List PEntry32
  | [], _ => []
  | p :: ps, R =>
    let R' := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
    let a := Nat.add (Nat.div y p) 1
    let Pp := Nat.shiftRight (Nat.land P R') a
    let Np := Nat.shiftRight (Nat.land N R') a
    let e : PEntry32 :=
      { p := p
        cpS := cpatF p (depthF S p) (Nat.add S p)
        Pp := Pp
        Np := Np
        qP := if 17 ≤ p then pref32 (swar32 Pp smY) smY else 0
        qN := if 17 ≤ p then pref32 (swar32 Np smY) smY else 0
        w := Nat.div x p
        a := a }
    e :: buildEntries32 x y S P N smY ps R'

noncomputable def evalSweep32 (y A S : ℕ) (smS : Swar32) (es : List PEntry32) (T : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun e _ ih t =>
      if Nat.ble (Nat.div e.w (Nat.add (Nat.mul 2 A) 1)) e.p then 0 else
        let contrib : ℤ :=
          if 17 ≤ e.p then
            let b := Nat.add y 1
            let v := cut e.w e.a b A
            if Nat.blt e.a v then
              let ds := swar32 t smS
              let u := cut e.w e.a b (Nat.add A S)
              let fullPart : ℤ :=
                if Nat.blt e.a u then
                  let fullS := Nat.mod ds 4294967295
                  let cP := query32 e.qP e.Pp (Nat.sub u e.a)
                  let cN := query32 e.qN e.Np (Nat.sub u e.a)
                  Int.sub (Int.ofNat (Nat.mul cP fullS)) (Int.ofNat (Nat.mul cN fullS))
                else 0
              let locPart : ℤ :=
                if Nat.blt u v then
                  let Q' := pref32 ds smS
                  let ua := Nat.sub u e.a
                  let va := Nat.sub v e.a
                  let locP := ivalSum e.Pp ua va (fun k => query32 Q' t (Nat.sub (Nat.div (Nat.add (Nat.div e.w (Nat.add e.a k)) 1) 2) A))
                  let locN := ivalSum e.Np ua va (fun k => query32 Q' t (Nat.sub (Nat.div (Nat.add (Nat.div e.w (Nat.add e.a k)) 1) 2) A))
                  Int.sub (Int.ofNat locP) (Int.ofNat locN)
                else 0
              Int.add fullPart locPart
            else 0
          else 0
        Int.add contrib
          (ih (Nat.land t (Nat.shiftRight e.cpS (Nat.mod (Nat.add A (Nat.div (Nat.add e.p 1) 2)) e.p)))))
    es T

def takeActive (x A : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then [] else p :: takeActive x A ps

noncomputable def run32 (x y S W V P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  let smS := mkSwar32 W
  let smY := mkSwar32 V
  let es := buildEntries32 x y S P N smY (takeActive x A ps) R
  let T0 := Nat.sub (Nat.pow 2 S) 1
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun _ ih a => Int.add (evalSweep32 y a S smS es T0) (ih (Nat.add a S))) n A

theorem takeActive_split (x A : ℕ) (ps : List ℕ) (hsort : ps.Pairwise (· < ·)) (hpos : ∀ p ∈ ps, 0 < p) :
    ∃ rest, ps = takeActive x A ps ++ rest ∧
      ∀ r ∈ rest, x / r / (2 * A + 1) ≤ r := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    have hlt := (List.pairwise_cons.mp hsort).1
    have hps := (List.pairwise_cons.mp hsort).2
    have hppos : 0 < p := hpos p (by simp)
    by_cases hf : x / p / (2 * A + 1) ≤ p
    · refine ⟨p :: ps, ?_, ?_⟩
      · unfold takeActive
        change p :: ps = (if Nat.ble (x / p / (2 * A + 1)) p then [] else _) ++ (p :: ps)
        rw [Nat.ble_eq.mpr hf, if_pos rfl]; rfl
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hf
        · have hpr : p < r := hlt r hmem
          have hdiv := Nat.div_le_div_right (c := 2 * A + 1) (Nat.div_le_div_left (a := x) hpr.le hppos)
          omega
    · obtain ⟨rest, hsplit, hrest⟩ := ih hps (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      refine ⟨rest, ?_, hrest⟩
      unfold takeActive
      have hbf : Nat.ble (x / p / (2 * A + 1)) p = false :=
        Bool.eq_false_iff.mpr (fun h => hf (Nat.ble_eq.mp h))
      change p :: ps = (if Nat.ble (x / p / (2 * A + 1)) p then [] else p :: takeActive x A ps) ++ rest
      rw [hbf, if_neg Bool.false_ne_true, List.cons_append, ← hsplit]

theorem evalSweep32_eq {x y A S W V P N b : ℕ} {PL : List ℕ}
    (hPL : PrimeList y PL) (hb : b ≤ y + 1)
    (hSW : S ≤ 32 * 2 ^ W) (hW32 : 32 * 2 ^ W < 2 ^ 32)
    (hV : y + 1 ≤ 32 * 2 ^ V) (hV32 : 32 * 2 ^ V < 2 ^ 32)
    (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a) (hT : T < 2 ^ S)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A + S) P N PL ps =
      total x y A P N PL ps +
      evalSweep32 y A S (mkSwar32 W) (buildEntries32 x y S P N (mkSwar32 V) ps (prior y a PL)) T := by
  induction ps generalizing a T with
  | nil => simp [total, buildEntries32, evalSweep32]
  | cons p ps ih =>
    obtain ⟨hs, he⟩ := hc
    obtain ⟨hp, hap, hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬ q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq, hqa, by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p + 1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr, _, hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr, hlt q hq, hq'⟩
      · rintro ⟨hpr, hle, hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr, by omega, hub⟩)).resolve_left (by omega)
    by_cases hf : x / p / (2 * A + 1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p :: ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      rw [heq]
      unfold buildEntries32 evalSweep32
      dsimp only
      have hbt : Nat.ble (x / p / (2 * A + 1)) p = true := Nat.ble_eq.mpr hf
      change total x y A P N PL (p :: ps) =
        total x y A P N PL (p :: ps) + (if Nat.ble (x / p / (2 * A + 1)) p then 0 else _)
      rw [hbt, if_pos rfl, add_zero]
    · have ht' := skip_spec ht (by omega) hap hgap
      have hclr := clear_spec ht' hp (by omega)
      have hT' : clr A T p (depthOf S p) S < 2 ^ S :=
        lt_of_le_of_lt Nat.and_le_left hT
      have htail := ih (by omega : 3 ≤ p + 1) hT' hc' hclr
      have hnextR : Nat.land (prior y a PL) (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1)) =
          rough y p PL := by
        rw [cpatF_fun, depthCF_fun]
        exact (gap hPL hap hgap).symm ▸ nextR_ok hPL hp (by omega)
      have hclrF : Nat.land T (Nat.shiftRight (cpatF p (depthF S p) (Nat.add S p))
          (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p)) = clr A T p (depthOf S p) S := by
        rw [cpatF_fun, depthF_fun]; rfl
      rw [succ_prior] at htail
      have hbf : Nat.ble (x / p / (2 * A + 1)) p = false :=
        Bool.eq_false_iff.mpr (fun h => hf (Nat.ble_eq.mp h))
      unfold buildEntries32
      dsimp only
      rw [hnextR]
      simp only [total, List.map_cons, List.sum_cons]
      change (if 17 ≤ p then level x y p (A + S) P N (rough y p PL) else 0) +
          total x y (A + S) P N PL ps =
        ((if 17 ≤ p then level x y p A P N (rough y p PL) else 0) + total x y A P N PL ps) +
        (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
          Int.add (if 17 ≤ p then _ else 0)
            (evalSweep32 y A S (mkSwar32 W) (buildEntries32 x y S P N (mkSwar32 V) ps (rough y p PL))
              (Nat.land T (Nat.shiftRight (cpatF p (depthF S p) (Nat.add S p))
                (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p)))))
      rw [hbf, if_neg Bool.false_ne_true, hclrF]
      by_cases h17 : 17 ≤ p
      · simp only [if_pos h17]
        have hstepP := prefixTotal_step (B := P &&& rough y p PL) (w := x / p)
          (a := y / p + 1) (b := y + 1) (A := A) (S := S) (W := W) (V := V)
          ht' hT (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.div_le_self y p)) hSW hW32
          (le_trans (Nat.sub_le ..) hV) hV32
        have hstepN := prefixTotal_step (B := N &&& rough y p PL) (w := x / p)
          (a := y / p + 1) (b := y + 1) (A := A) (S := S) (W := W) (V := V)
          ht' hT (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.div_le_self y p)) hSW hW32
          (le_trans (Nat.sub_le ..) hV) hV32
        have hlev : level x y p (A + S) P N (rough y p PL) =
            level x y p A P N (rough y p PL) +
            (if Nat.blt (y / p + 1) (cut (x / p) (y / p + 1) (y + 1) A) then
              Int.add
                (if Nat.blt (y / p + 1) (cut (x / p) (y / p + 1) (y + 1) (A + S)) then
                  Int.sub
                    (Int.ofNat (Nat.mul (query32 (pref32 (swar32 ((P &&& rough y p PL) >>> (y / p + 1)) (mkSwar32 V)) (mkSwar32 V))
                      ((P &&& rough y p PL) >>> (y / p + 1)) (cut (x / p) (y / p + 1) (y + 1) (A + S) - (y / p + 1)))
                      (Nat.mod (swar32 T (mkSwar32 W)) 4294967295)))
                    (Int.ofNat (Nat.mul (query32 (pref32 (swar32 ((N &&& rough y p PL) >>> (y / p + 1)) (mkSwar32 V)) (mkSwar32 V))
                      ((N &&& rough y p PL) >>> (y / p + 1)) (cut (x / p) (y / p + 1) (y + 1) (A + S) - (y / p + 1)))
                      (Nat.mod (swar32 T (mkSwar32 W)) 4294967295)))
                else 0)
                (if Nat.blt (cut (x / p) (y / p + 1) (y + 1) (A + S)) (cut (x / p) (y / p + 1) (y + 1) A) then
                  Int.sub
                    (Int.ofNat (ivalSum ((P &&& rough y p PL) >>> (y / p + 1))
                      (cut (x / p) (y / p + 1) (y + 1) (A + S) - (y / p + 1))
                      (cut (x / p) (y / p + 1) (y + 1) A - (y / p + 1))
                      (fun k => query32 (pref32 (swar32 T (mkSwar32 W)) (mkSwar32 W)) T
                        (target (x / p) ((y / p + 1) + k) - A))))
                    (Int.ofNat (ivalSum ((N &&& rough y p PL) >>> (y / p + 1))
                      (cut (x / p) (y / p + 1) (y + 1) (A + S) - (y / p + 1))
                      (cut (x / p) (y / p + 1) (y + 1) A - (y / p + 1))
                      (fun k => query32 (pref32 (swar32 T (mkSwar32 W)) (mkSwar32 W)) T
                        (target (x / p) ((y / p + 1) + k) - A))))
                else 0)
            else 0) := by
          unfold level signTotal
          rw [hstepP, hstepN]
          simp only [int_add, int_sub, int_ofNat, nat_mul]
          split_ifs <;> push_cast <;> ring
        rw [htail, hlev]
        exact (show ∀ a b c d : ℤ, (a + c) + (b + d) = (a + b) + Int.add c d from
          fun _ _ _ _ => by simp only [int_add]; ring) _ _ _ _
      · simp only [if_neg h17, zero_add]
        rw [htail]
        simp only [int_add, zero_add]

theorem run32_eq {x y Re s S W V : ℕ}
    (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y + 1) (hS0 : 0 < S)
    (hSW : S ≤ 32 * 2 ^ W) (hW32 : 32 * 2 ^ W < 2 ^ 32)
    (hV : y + 1 ≤ 32 * 2 ^ V) (hV32 : 32 * 2 ^ V < 2 ^ 32) (n A : ℕ) :
    state x y Re s (A + n * S) = state x y Re s A +
      run32 x y S W V (posMask y s (primes y)) (negMask y s (primes y))
        (prior y 3 (primes y)) (primesIn (primes y) Re) n A := by
  have hPL := primes_ok hy0 hy1
  have hcov := covers hPL hsort hRe
  set ps := primesIn (primes y) Re
  set P := posMask y s (primes y)
  set N := negMask y s (primes y)
  obtain ⟨rest, hsplit, hrest⟩ := takeActive_split x A ps hcov.1 (fun p hp => ((hcov.2 p).mp hp).1.pos)
  set psAct := takeActive x A ps
  have hcovAct : Covers 3 (headOr Re rest) psAct := by
    have hsortAct : psAct.Pairwise (· < ·) := by
      have h1 := hcov.1
      rw [hsplit, List.pairwise_append] at h1
      exact h1.1
    refine ⟨hsortAct, fun p => ?_⟩
    cases hrest_eq : rest with
    | nil =>
      rw [hrest_eq, List.append_nil] at hsplit
      rw [← hsplit]; exact hcov.2 p
    | cons q qs =>
      have h1 := hcov.1
      rw [hsplit, hrest_eq, List.pairwise_append] at h1
      have hqmem : q ∈ ps := by rw [hsplit, hrest_eq]; simp
      have hqlt : q < Re := ((hcov.2 q).mp hqmem).2.2
      simp only [headOr]
      constructor
      · intro hp
        have hpmem : p ∈ ps := by rw [hsplit]; exact List.mem_append_left _ hp
        have h2 := (hcov.2 p).mp hpmem
        exact ⟨h2.1, h2.2.1, h1.2.2 p hp q (by simp)⟩
      · rintro ⟨hpr, h3, hpq⟩
        have hpmem : p ∈ ps := (hcov.2 p).mpr ⟨hpr, h3, by omega⟩
        rw [hsplit, hrest_eq, List.mem_append] at hpmem
        rcases hpmem with h | h
        · exact h
        · rcases List.mem_cons.mp h with rfl | h'
          · omega
          · have := (List.pairwise_cons.mp h1.2.1).1 p h'; omega
  have hbAct : headOr Re rest ≤ y + 1 := by
    cases hrest_eq : rest with
    | nil => exact hRe
    | cons q qs =>
      have hqmem : q ∈ ps := by rw [hsplit, hrest_eq]; simp
      have hqlt : q < Re := ((hcov.2 q).mp hqmem).2.2
      simp only [headOr]
      omega
  have hrest_frozen : ∀ a, A ≤ a → total x y (a + S) P N (primes y) rest = total x y a P N (primes y) rest := by
    intro a ha
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have hrmem : r ∈ ps := by rw [hsplit]; exact List.mem_append_right _ hr
    obtain ⟨hpr, _, hrRe⟩ := (hcov.2 r).mp hrmem
    have hfr := hrest r hr
    have hmon : x / r / (2 * a + 1) ≤ x / r / (2 * A + 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    rw [frozen hPL hpr.pos (by omega) (le_trans hmon hfr)]
  have htot_split : ∀ a, state x y Re s a =
      total x y a P N (primes y) psAct + total x y a P N (primes y) rest := by
    intro a
    unfold state total
    change ((ps.map _).sum) = _
    rw [hsplit, List.map_append, List.sum_append]
  have hT0 : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    change 2 ^ S - 1 < 2 ^ S
    have : 0 < 2 ^ S := by positivity
    omega
  unfold run32
  dsimp only
  have hloop : ∀ k a, A ≤ a →
      total x y (a + k * S) P N (primes y) psAct =
        total x y a P N (primes y) psAct +
        Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
          (fun _ ih a' => Int.add (evalSweep32 y a' S (mkSwar32 W)
            (buildEntries32 x y S P N (mkSwar32 V) psAct (prior y 3 (primes y))) (Nat.sub (Nat.pow 2 S) 1))
            (ih (Nat.add a' S))) k a := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a ha
      have hstep := evalSweep32_eq (x := x) (A := a) (S := S) (W := W) (V := V)
        (P := P) (N := N) hPL hbAct hSW hW32 hV hV32 psAct le_rfl hT0 hcovAct (initial a S)
      have hnext := ih (a + S) (by omega)
      rw [show a + (k + 1) * S = (a + S) + k * S by ring, hnext, hstep]
      have hrec :
          Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
            (fun _ ih a' => Int.add (evalSweep32 y a' S (mkSwar32 W)
              (buildEntries32 x y S P N (mkSwar32 V) psAct (prior y 3 (primes y))) (Nat.sub (Nat.pow 2 S) 1))
              (ih (Nat.add a' S))) (k + 1) a =
          evalSweep32 y a S (mkSwar32 W)
            (buildEntries32 x y S P N (mkSwar32 V) psAct (prior y 3 (primes y))) (Nat.sub (Nat.pow 2 S) 1) +
          Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
            (fun _ ih a' => Int.add (evalSweep32 y a' S (mkSwar32 W)
              (buildEntries32 x y S P N (mkSwar32 V) psAct (prior y 3 (primes y))) (Nat.sub (Nat.pow 2 S) 1))
              (ih (Nat.add a' S))) k (a + S) := rfl
      rw [hrec]
      ring
  have hrest_loop : ∀ k a, A ≤ a →
      total x y (a + k * S) P N (primes y) rest = total x y a P N (primes y) rest := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a ha
      rw [show a + (k + 1) * S = (a + S) + k * S by ring, ih (a + S) (by omega), hrest_frozen a ha]
  rw [htot_split (A + n * S), htot_split A, hloop n A le_rfl, hrest_loop n A le_rfl]
  ring

end H2Swar32
end

section
open Finset H2Swar32 H2MiddleChain H2MidLit1
namespace H2MidExact
noncomputable abbrev S0 (a : ℕ) : ℤ := state 11092009835083 22301 1825 148 a

theorem mid_start : S0 0 = 0 := start 11092009835083 22301 1825 148

theorem step_exact {S W n a : ℕ} {val : ℤ}
    (hS0 : 0 < S := by decide)
    (hSW : S ≤ 32 * 2 ^ W := by decide)
    (hW32 : 32 * 2 ^ W < 2 ^ 32 := by decide)
    (he : run32 11092009835083 22301 S W 10 PL NL RL ML n a = val) :
    S0 (a + n * S) = S0 a + val := by
  have h := run32_eq (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148)
    (S := S) (W := W) (V := 10)
    (by decide) (by decide) sorted22301 (by decide) hS0 hSW hW32 (by decide) (by decide) n a
  rw [← PL_eq, ← NL_eq, ← RL_eq, ← ML_eq, he] at h
  exact h

theorem acc_step {a b S W n : ℕ} {v d tot : ℤ}
    (hS0 : 0 < S := by decide)
    (hSW : S ≤ 32 * 2 ^ W := by decide)
    (hW32 : 32 * 2 ^ W < 2 ^ 32 := by decide)
    (hb : a + n * S = b := by decide)
    (hp : S0 a = v)
    (hc : run32 11092009835083 22301 S W 10 PL NL RL ML n a = d)
    (ht : v + d = tot := by decide) : S0 b = tot := by
  rw [← hb, step_exact hS0 hSW hW32 hc, hp, ht]

theorem c0 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 8 0 = (-15384004070 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c1 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 131072 = (-3631473446 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c2 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 163840 = (-3510112982 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c3 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 196608 = (-3370312176 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c4 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 229376 = (-3257388564 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c5 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 262144 = (-3115237295 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c6 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 294912 = (-2988652007 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c7 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 327680 = (-2891177919 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c8 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 360448 = (-2797963576 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c9 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 393216 = (-2703934131 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c10 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 425984 = (-2621876888 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c11 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 458752 = (-2530827874 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c12 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 491520 = (-2471587071 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c13 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 524288 = (-2407183581 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c14 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 557056 = (-2343561348 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c15 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 589824 = (-2270951987 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c16 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 622592 = (-2225327297 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c17 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 655360 = (-2166757885 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c18 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 688128 = (-2120623135 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c19 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 720896 = (-2076991335 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c20 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 753664 = (-2021012677 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c21 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 786432 = (-1980352117 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c22 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 819200 = (-1943384366 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c23 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 851968 = (-1896367333 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c24 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 884736 = (-1873793550 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c25 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 917504 = (-1832813792 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c26 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 950272 = (-1796691282 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c27 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 983040 = (-1763596557 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c28 : run32 11092009835083 22301 16384 9 10 PL NL RL ML 2 1015808 = (-1729262281 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c29 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1048576 = (-6629896613 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c30 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1179648 = (-6214781891 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c31 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1310720 = (-5850395202 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c32 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1441792 = (-5517812426 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c33 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1572864 = (-5234025880 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c34 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1703936 = (-4962728253 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c35 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1835008 = (-4741432929 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c36 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 2 1966080 = (-4523996366 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c37 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 2097152 = (-8504593275 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c38 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 2359296 = (-7873123757 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c39 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 2621440 = (-7321735112 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c40 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 2883584 = (-6863686098 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c41 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 3145728 = (-6456119623 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c42 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 3407872 = (-6102517596 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c43 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 3670016 = (-5778154117 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c44 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 4 3932160 = (-5492332943 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c45 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 4194304 = (-10234516086 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c46 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 4718592 = (-9380706793 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c47 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 5242880 = (-8670350695 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c48 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 5767168 = (-8055291260 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c49 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 6291456 = (-7518650634 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c50 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 6815744 = (-7050861377 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c51 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 7340032 = (-6640636278 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c52 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 8 7864320 = (-6279637712 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c53 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 8388608 = (-11594354533 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c54 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 9437184 = (-10513441322 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c55 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 10485760 = (-9621916877 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c56 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 11534336 = (-8862683878 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c57 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 12582912 = (-8218369837 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c58 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 13631488 = (-7645731719 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c59 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 14680064 = (-7133298609 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c60 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 15728640 = (-6681077902 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c61 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 16777216 = (-6289376060 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c62 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 17825792 = (-5944656203 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c63 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 18874368 = (-5617019464 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c64 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 19922944 = (-5327031129 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c65 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 20971520 = (-5067151598 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c66 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 22020096 = (-4828880209 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c67 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 23068672 = (-4610721883 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c68 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 24117248 = (-4409576410 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c69 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 25165824 = (-4225478166 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c70 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 26214400 = (-4051412709 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c71 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 27262976 = (-3891228662 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c72 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 28311552 = (-3744798878 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c73 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 29360128 = (-3610057344 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c74 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 30408704 = (-3481928378 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c75 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 31457280 = (-3361304066 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c76 : run32 11092009835083 22301 65536 11 10 PL NL RL ML 16 32505856 = (-3247483229 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c77 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 33554432 = (-11946548638 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c78 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 37748736 = (-10561469224 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c79 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 41943040 = (-9439772838 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c80 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 46137344 = (-8503442485 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c81 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 50331648 = (-7688543199 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c82 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 54525952 = (-7000119285 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c83 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 58720256 = (-6407462696 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c84 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 62914560 = (-5882658875 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c85 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 67108864 = (-5417563144 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c86 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 71303168 = (-5007085106 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c87 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 75497472 = (-4651285659 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c88 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 79691776 = (-4314462734 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c89 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 83886080 = (-4005546110 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c90 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 88080384 = (-3719132798 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c91 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 92274688 = (-3459709676 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c92 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 16 96468992 = (-3243419367 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c93 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 100663296 = (-5872698634 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c94 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 109051904 = (-5149267678 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c95 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 117440512 = (-4499040764 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c96 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 125829120 = (-3930758823 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c97 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 134217728 = (-3452533989 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c98 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 142606336 = (-3007368083 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c99 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 150994944 = (-2617330699 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c100 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 159383552 = (-2257372239 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c101 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 167772160 = (-1955010888 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c102 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 176160768 = (-1668840225 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c103 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 184549376 = (-1389763402 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c104 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 192937984 = (-1158916689 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c105 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 201326592 = (-917283529 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c106 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 209715200 = (-717676489 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c107 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 218103808 = (-524793004 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c108 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 226492416 = (-323806003 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c109 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 32 234881024 = (-167014317 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel
theorem c110 : run32 11092009835083 22301 262144 13 10 PL NL RL ML 21 243269632 = (-34633017 : ℤ) := by
  set_option maxRecDepth 200000 in decide +kernel

theorem mid_exact : S0 248774656 = (-528492510809 : ℤ) := by
  have h := mid_start
  have h := acc_step (b := 131072) (tot := (-15384004070 : ℤ)) (hp := h) (hc := c0)
  have h := acc_step (b := 163840) (tot := (-19015477516 : ℤ)) (hp := h) (hc := c1)
  have h := acc_step (b := 196608) (tot := (-22525590498 : ℤ)) (hp := h) (hc := c2)
  have h := acc_step (b := 229376) (tot := (-25895902674 : ℤ)) (hp := h) (hc := c3)
  have h := acc_step (b := 262144) (tot := (-29153291238 : ℤ)) (hp := h) (hc := c4)
  have h := acc_step (b := 294912) (tot := (-32268528533 : ℤ)) (hp := h) (hc := c5)
  have h := acc_step (b := 327680) (tot := (-35257180540 : ℤ)) (hp := h) (hc := c6)
  have h := acc_step (b := 360448) (tot := (-38148358459 : ℤ)) (hp := h) (hc := c7)
  have h := acc_step (b := 393216) (tot := (-40946322035 : ℤ)) (hp := h) (hc := c8)
  have h := acc_step (b := 425984) (tot := (-43650256166 : ℤ)) (hp := h) (hc := c9)
  have h := acc_step (b := 458752) (tot := (-46272133054 : ℤ)) (hp := h) (hc := c10)
  have h := acc_step (b := 491520) (tot := (-48802960928 : ℤ)) (hp := h) (hc := c11)
  have h := acc_step (b := 524288) (tot := (-51274547999 : ℤ)) (hp := h) (hc := c12)
  have h := acc_step (b := 557056) (tot := (-53681731580 : ℤ)) (hp := h) (hc := c13)
  have h := acc_step (b := 589824) (tot := (-56025292928 : ℤ)) (hp := h) (hc := c14)
  have h := acc_step (b := 622592) (tot := (-58296244915 : ℤ)) (hp := h) (hc := c15)
  have h := acc_step (b := 655360) (tot := (-60521572212 : ℤ)) (hp := h) (hc := c16)
  have h := acc_step (b := 688128) (tot := (-62688330097 : ℤ)) (hp := h) (hc := c17)
  have h := acc_step (b := 720896) (tot := (-64808953232 : ℤ)) (hp := h) (hc := c18)
  have h := acc_step (b := 753664) (tot := (-66885944567 : ℤ)) (hp := h) (hc := c19)
  have h := acc_step (b := 786432) (tot := (-68906957244 : ℤ)) (hp := h) (hc := c20)
  have h := acc_step (b := 819200) (tot := (-70887309361 : ℤ)) (hp := h) (hc := c21)
  have h := acc_step (b := 851968) (tot := (-72830693727 : ℤ)) (hp := h) (hc := c22)
  have h := acc_step (b := 884736) (tot := (-74727061060 : ℤ)) (hp := h) (hc := c23)
  have h := acc_step (b := 917504) (tot := (-76600854610 : ℤ)) (hp := h) (hc := c24)
  have h := acc_step (b := 950272) (tot := (-78433668402 : ℤ)) (hp := h) (hc := c25)
  have h := acc_step (b := 983040) (tot := (-80230359684 : ℤ)) (hp := h) (hc := c26)
  have h := acc_step (b := 1015808) (tot := (-81993956241 : ℤ)) (hp := h) (hc := c27)
  have h := acc_step (b := 1048576) (tot := (-83723218522 : ℤ)) (hp := h) (hc := c28)
  have h := acc_step (b := 1179648) (tot := (-90353115135 : ℤ)) (hp := h) (hc := c29)
  have h := acc_step (b := 1310720) (tot := (-96567897026 : ℤ)) (hp := h) (hc := c30)
  have h := acc_step (b := 1441792) (tot := (-102418292228 : ℤ)) (hp := h) (hc := c31)
  have h := acc_step (b := 1572864) (tot := (-107936104654 : ℤ)) (hp := h) (hc := c32)
  have h := acc_step (b := 1703936) (tot := (-113170130534 : ℤ)) (hp := h) (hc := c33)
  have h := acc_step (b := 1835008) (tot := (-118132858787 : ℤ)) (hp := h) (hc := c34)
  have h := acc_step (b := 1966080) (tot := (-122874291716 : ℤ)) (hp := h) (hc := c35)
  have h := acc_step (b := 2097152) (tot := (-127398288082 : ℤ)) (hp := h) (hc := c36)
  have h := acc_step (b := 2359296) (tot := (-135902881357 : ℤ)) (hp := h) (hc := c37)
  have h := acc_step (b := 2621440) (tot := (-143776005114 : ℤ)) (hp := h) (hc := c38)
  have h := acc_step (b := 2883584) (tot := (-151097740226 : ℤ)) (hp := h) (hc := c39)
  have h := acc_step (b := 3145728) (tot := (-157961426324 : ℤ)) (hp := h) (hc := c40)
  have h := acc_step (b := 3407872) (tot := (-164417545947 : ℤ)) (hp := h) (hc := c41)
  have h := acc_step (b := 3670016) (tot := (-170520063543 : ℤ)) (hp := h) (hc := c42)
  have h := acc_step (b := 3932160) (tot := (-176298217660 : ℤ)) (hp := h) (hc := c43)
  have h := acc_step (b := 4194304) (tot := (-181790550603 : ℤ)) (hp := h) (hc := c44)
  have h := acc_step (b := 4718592) (tot := (-192025066689 : ℤ)) (hp := h) (hc := c45)
  have h := acc_step (b := 5242880) (tot := (-201405773482 : ℤ)) (hp := h) (hc := c46)
  have h := acc_step (b := 5767168) (tot := (-210076124177 : ℤ)) (hp := h) (hc := c47)
  have h := acc_step (b := 6291456) (tot := (-218131415437 : ℤ)) (hp := h) (hc := c48)
  have h := acc_step (b := 6815744) (tot := (-225650066071 : ℤ)) (hp := h) (hc := c49)
  have h := acc_step (b := 7340032) (tot := (-232700927448 : ℤ)) (hp := h) (hc := c50)
  have h := acc_step (b := 7864320) (tot := (-239341563726 : ℤ)) (hp := h) (hc := c51)
  have h := acc_step (b := 8388608) (tot := (-245621201438 : ℤ)) (hp := h) (hc := c52)
  have h := acc_step (b := 9437184) (tot := (-257215555971 : ℤ)) (hp := h) (hc := c53)
  have h := acc_step (b := 10485760) (tot := (-267728997293 : ℤ)) (hp := h) (hc := c54)
  have h := acc_step (b := 11534336) (tot := (-277350914170 : ℤ)) (hp := h) (hc := c55)
  have h := acc_step (b := 12582912) (tot := (-286213598048 : ℤ)) (hp := h) (hc := c56)
  have h := acc_step (b := 13631488) (tot := (-294431967885 : ℤ)) (hp := h) (hc := c57)
  have h := acc_step (b := 14680064) (tot := (-302077699604 : ℤ)) (hp := h) (hc := c58)
  have h := acc_step (b := 15728640) (tot := (-309210998213 : ℤ)) (hp := h) (hc := c59)
  have h := acc_step (b := 16777216) (tot := (-315892076115 : ℤ)) (hp := h) (hc := c60)
  have h := acc_step (b := 17825792) (tot := (-322181452175 : ℤ)) (hp := h) (hc := c61)
  have h := acc_step (b := 18874368) (tot := (-328126108378 : ℤ)) (hp := h) (hc := c62)
  have h := acc_step (b := 19922944) (tot := (-333743127842 : ℤ)) (hp := h) (hc := c63)
  have h := acc_step (b := 20971520) (tot := (-339070158971 : ℤ)) (hp := h) (hc := c64)
  have h := acc_step (b := 22020096) (tot := (-344137310569 : ℤ)) (hp := h) (hc := c65)
  have h := acc_step (b := 23068672) (tot := (-348966190778 : ℤ)) (hp := h) (hc := c66)
  have h := acc_step (b := 24117248) (tot := (-353576912661 : ℤ)) (hp := h) (hc := c67)
  have h := acc_step (b := 25165824) (tot := (-357986489071 : ℤ)) (hp := h) (hc := c68)
  have h := acc_step (b := 26214400) (tot := (-362211967237 : ℤ)) (hp := h) (hc := c69)
  have h := acc_step (b := 27262976) (tot := (-366263379946 : ℤ)) (hp := h) (hc := c70)
  have h := acc_step (b := 28311552) (tot := (-370154608608 : ℤ)) (hp := h) (hc := c71)
  have h := acc_step (b := 29360128) (tot := (-373899407486 : ℤ)) (hp := h) (hc := c72)
  have h := acc_step (b := 30408704) (tot := (-377509464830 : ℤ)) (hp := h) (hc := c73)
  have h := acc_step (b := 31457280) (tot := (-380991393208 : ℤ)) (hp := h) (hc := c74)
  have h := acc_step (b := 32505856) (tot := (-384352697274 : ℤ)) (hp := h) (hc := c75)
  have h := acc_step (b := 33554432) (tot := (-387600180503 : ℤ)) (hp := h) (hc := c76)
  have h := acc_step (b := 37748736) (tot := (-399546729141 : ℤ)) (hp := h) (hc := c77)
  have h := acc_step (b := 41943040) (tot := (-410108198365 : ℤ)) (hp := h) (hc := c78)
  have h := acc_step (b := 46137344) (tot := (-419547971203 : ℤ)) (hp := h) (hc := c79)
  have h := acc_step (b := 50331648) (tot := (-428051413688 : ℤ)) (hp := h) (hc := c80)
  have h := acc_step (b := 54525952) (tot := (-435739956887 : ℤ)) (hp := h) (hc := c81)
  have h := acc_step (b := 58720256) (tot := (-442740076172 : ℤ)) (hp := h) (hc := c82)
  have h := acc_step (b := 62914560) (tot := (-449147538868 : ℤ)) (hp := h) (hc := c83)
  have h := acc_step (b := 67108864) (tot := (-455030197743 : ℤ)) (hp := h) (hc := c84)
  have h := acc_step (b := 71303168) (tot := (-460447760887 : ℤ)) (hp := h) (hc := c85)
  have h := acc_step (b := 75497472) (tot := (-465454845993 : ℤ)) (hp := h) (hc := c86)
  have h := acc_step (b := 79691776) (tot := (-470106131652 : ℤ)) (hp := h) (hc := c87)
  have h := acc_step (b := 83886080) (tot := (-474420594386 : ℤ)) (hp := h) (hc := c88)
  have h := acc_step (b := 88080384) (tot := (-478426140496 : ℤ)) (hp := h) (hc := c89)
  have h := acc_step (b := 92274688) (tot := (-482145273294 : ℤ)) (hp := h) (hc := c90)
  have h := acc_step (b := 96468992) (tot := (-485604982970 : ℤ)) (hp := h) (hc := c91)
  have h := acc_step (b := 100663296) (tot := (-488848402337 : ℤ)) (hp := h) (hc := c92)
  have h := acc_step (b := 109051904) (tot := (-494721100971 : ℤ)) (hp := h) (hc := c93)
  have h := acc_step (b := 117440512) (tot := (-499870368649 : ℤ)) (hp := h) (hc := c94)
  have h := acc_step (b := 125829120) (tot := (-504369409413 : ℤ)) (hp := h) (hc := c95)
  have h := acc_step (b := 134217728) (tot := (-508300168236 : ℤ)) (hp := h) (hc := c96)
  have h := acc_step (b := 142606336) (tot := (-511752702225 : ℤ)) (hp := h) (hc := c97)
  have h := acc_step (b := 150994944) (tot := (-514760070308 : ℤ)) (hp := h) (hc := c98)
  have h := acc_step (b := 159383552) (tot := (-517377401007 : ℤ)) (hp := h) (hc := c99)
  have h := acc_step (b := 167772160) (tot := (-519634773246 : ℤ)) (hp := h) (hc := c100)
  have h := acc_step (b := 176160768) (tot := (-521589784134 : ℤ)) (hp := h) (hc := c101)
  have h := acc_step (b := 184549376) (tot := (-523258624359 : ℤ)) (hp := h) (hc := c102)
  have h := acc_step (b := 192937984) (tot := (-524648387761 : ℤ)) (hp := h) (hc := c103)
  have h := acc_step (b := 201326592) (tot := (-525807304450 : ℤ)) (hp := h) (hc := c104)
  have h := acc_step (b := 209715200) (tot := (-526724587979 : ℤ)) (hp := h) (hc := c105)
  have h := acc_step (b := 218103808) (tot := (-527442264468 : ℤ)) (hp := h) (hc := c106)
  have h := acc_step (b := 226492416) (tot := (-527967057472 : ℤ)) (hp := h) (hc := c107)
  have h := acc_step (b := 234881024) (tot := (-528290863475 : ℤ)) (hp := h) (hc := c108)
  have h := acc_step (b := 243269632) (tot := (-528457877792 : ℤ)) (hp := h) (hc := c109)
  have h := acc_step (b := 248774656) (tot := (-528492510809 : ℤ)) (hp := h) (hc := c110)
  exact h

theorem mid_finish :
    (∑ r ∈ (Ico 17 1825).filter Nat.Prime, H2Lmo.Inner r (22301 + 1) 22301 11092009835083) =
      S0 248774656 := by
  have h := finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15)
    (A := 248774656) (M := 0)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  simpa [Int.ModEq, S0] using h

end H2MidExact
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  change (∑ r ∈ (Finset.Ico 17 1825).filter Nat.Prime,
    H2Lmo.Inner r (22301 + 1) 22301 11092009835083) % 70368744177663 = 69840251666854
  rw [H2MidExact.mid_finish, H2MidExact.mid_exact]
  decide
