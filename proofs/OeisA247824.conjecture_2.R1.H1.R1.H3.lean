import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
The semiprime correction for Khai-Hoan Nguyen-Dang’s counterexample.
The 600485 possible smaller primes are counted once, with the second prime
at least the first. We sum the prime ranks at the quotient endpoints and
subtract the triangular sum of ranks immediately before the smaller primes.

Physbuzz formalized the Meissel reduction. The segmented sieve, fast pattern
fold and block invariant are adapted from @tushargupta-hy (OMA PRs #188865
and #168753). The absolute-rank method is due to @tharunekam (see #241056).
PR #110776 recorded four partial counts for this endpoint. Here we evaluate
the blocks modulo 2^56 - 1 and recover the sum by the bound in Band.finish.
-/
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
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
end H2Masks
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
end H2SegT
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
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
end H2P2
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
open Finset H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
end H2TargetRank
end

section
open H2P2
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
end H2Blocks
end

section
open H2Masks
namespace H1Gen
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
end H1Gen
end

section
open Finset H2Pop
namespace H2Query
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
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2 H2Blocks
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (65534,16,13,65535), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
noncomputable def walkE (T M : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun a _ ih o r acc =>
      Bool.rec
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a))
theorem walkE_spec {T M N : ℕ} (hN : N ≤ 524286) :
    ∀ (qs : List ℕ) (o r acc : ℕ), r = cntBits (T % 2 ^ o) N → o ≤ N → (∀ a ∈ qs, a ≤ N) →
      walkE T M qs o r acc ≡ acc + (qs.map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
  intro qs
  induction qs with
  | nil => intro o r acc _ _ _; simp [walkE]; rfl
  | cons a t ih =>
    intro o r acc hr ho hq
    have ha : a ≤ N := hq a (by simp)
    have ht : ∀ b ∈ t, b ≤ N := fun b hb => hq b (by simp [hb])
    have hstep : ∀ r', r' = cntBits (T % 2 ^ a) N →
        walkE T M t a r' (Nat.mod (Nat.add acc r') M) ≡
          acc + ((a :: t).map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
      intro r' hr'
      refine (ih a r' _ hr' ha ht).trans ?_
      simp only [List.map_cons, List.sum_cons]
      rw [← hr', ← add_assoc]
      exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    show Bool.rec (motive := fun _ => ℕ)
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a) ≡ _ [MOD M]
    cases hb : Nat.ble o a with
    | false =>
      apply hstep
      exact ecnt_spec (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) ha
    | true =>
      have hoa : o ≤ a := Nat.le_of_ble_eq_true hb
      apply hstep
      show r + ecnt ((T >>> o) % 2 ^ (a - o)) (a - o) = _
      rw [ecnt_spec (N := N) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) (by omega), hr]
      have e := H2Query.cnt_split (T := T) (o := o) (t := a) (C := a - o) (N1 := N) (N2 := N)
        (N3 := N) hoa (by omega) ha ho (by omega)
      rw [Nat.mod_mod] at e
      exact e.symm
theorem Fc_exact {A S t k Y : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2)) (ht : t ≤ S) :
    Fc Y (A + t) = Fc Y A + cntBits (segTab A S PL % 2 ^ t) S := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) S le_rfl
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    rcases hcase with rfl | ⟨hkY, hA, hend⟩
    · rfl
    · apply filter_congr
      intro i hi
      simp only [mem_Ico] at hi
      exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit, ← hsame, ← hc]
  rfl
theorem terms_exact {x k A S kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2)) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => 1 + Nat.primeCounting (x / p))).sum =
      lp.length * (Fc k A + Nat.primeCounting (k - 1)) +
        (lp.map (fun p => cntBits (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) S)).sum := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_exact (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) hPL hkt hcase (by omega)
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    rw [iht, ← he, hf]
    ring
noncomputable def p2stepE (x Y K S M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (ecnt T S)) M,
   walkE T M (List.reverse (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))
     0 0 (Nat.mod (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c))) M))
theorem p2_stepE {x Y K S M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hS : S ≤ 524286)
    (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepE x Y K S M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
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
  have hmem : ∀ p ∈ ps, s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < s * S + S ∧ x / p < Y ^ 2 ∧
      Y ≤ x / p + 1 := by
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
    nlinarith [Nat.mul_le_mul_right p hc']
  have hterms := terms_exact (x := x) (A := s * S) (S := S) hPLt hY hkt hcase ps hmem
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  have hTlt : T < 2 ^ S := segTab_lt _ _ _
  constructor
  · -- base
    have hf := Fc_exact (A := s * S) (S := S) (t := S) (Y := Y) hPLt hkt hcase le_rfl
    rw [Nat.mod_eq_of_lt hTlt, show s * S + S = (s + 1) * S by ring] at hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (ecnt T S)) M : ℕ) : ℤ) [ZMOD M]
    rw [ecnt_spec hTlt hS le_rfl, hf]
    show _ ≡ (((v.1 + cntBits T S) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    push_cast
    exact hb.add_right _
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    have hw := walkE_spec (T := T) (M := M) (N := S) hS
      ((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse) 0 0
      ((v.2 + lsum (fun _ => 1) ps * (v.1 + c)) % M) (by simp [cntBits, Nat.mod_one]) (by omega) (by
        intro a ha
        rw [List.mem_reverse, lmapN_eq, List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        have := hmem p hp
        show (x / p + 1) / 2 - s * S ≤ S
        omega)
    have hsum : (((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse).map
        (fun a => cntBits (T % 2 ^ a) S)).sum =
        (ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum := by
      rw [List.map_reverse, List.sum_reverse, lmapN_eq, List.map_map]; rfl
    rw [hsum] at hw
    have hw' := (Int.natCast_modEq_iff).mpr hw
    refine Int.ModEq.trans ?_ hw'.symm
    have e1 : (ps.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum =
        (((ps.map (fun p => 1 + Nat.primeCounting (x / p))).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e1, hterms, lsum_one]
    have hl := ha.add ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have hr : ((((v.2 + ps.length * (v.1 + c)) % M : ℕ) : ℤ)) ≡
        (v.2 : ℤ) + ps.length * ((v.1 : ℤ) + c) [ZMOD M] := by
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    have key := (hl.add_right ((ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum : ℕ)).trans
      (hr.add_right _).symm
    rw [Nat.cast_add (((v.2 + ps.length * (v.1 + c)) % M)), Nat.cast_add, Nat.cast_mul, ← add_assoc]
    rw [hT] at key
    push_cast at key ⊢
    exact key
theorem blockE {x Y K M c kt kp s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList (kp-1) lp)
    (hkt : 3 ≤ kt) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y) (hK : K ≤ kp^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (p2stepE x Y K 262144 M kp c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj z hz
  apply p2_stepE (kt := kt) ht hkt (by omega) (by decide) (by decide) hp hkp hkpY hK hc hx hxK hz _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
end H1P2E
end

open Finset H2Glue H2Enum H2Primes H2Masks H2P2 H2Blocks H2SegT H2TargetRank H1Gen
namespace Band
set_option maxRecDepth 100000 in
def F : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091,31121,31123,31139,31147,31151,31153,31159,31177,31181,31183,31189,31193,31219,31223,31231,31237,31247,31249,31253,31259,31267,31271,31277,31307,31319,31321,31327,31333,31337,31357,31379,31387,31391,31393,31397,31469,31477,31481,31489,31511,31513,31517,31531,31541,31543,31547,31567,31573,31583,31601,31607,31627,31643,31649,31657,31663,31667,31687,31699,31721,31723,31727,31729,31741,31751,31769,31771,31793,31799,31817,31847,31849,31859,31873,31883,31891,31907,31957,31963,31973,31981,31991,32003,32009,32027,32029,32051,32057,32059,32063,32069,32077,32083,32089,32099,32117,32119,32141,32143,32159,32173,32183,32189,32191,32203,32213,32233,32237,32251,32257,32261,32297,32299,32303,32309,32321,32323,32327,32341,32353,32359,32363,32369,32371,32377,32381,32401,32411,32413,32423,32429,32441,32443,32467,32479,32491,32497,32503,32507,32531,32533,32537,32561,32563,32569,32573,32579,32587,32603,32609,32611,32621,32633,32647,32653,32687,32693,32707,32713,32717,32719,32749,32771,32779,32783,32789,32797,32801,32803,32831,32833,32839,32843,32869,32887,32909,32911,32917,32933,32939,32941,32957,32969,32971,32983,32987,32993,32999,33013,33023,33029,33037,33049,33053,33071,33073,33083,33091,33107,33113,33119,33149,33151,33161,33179,33181,33191,33199,33203,33211,33223,33247,33287,33289,33301,33311,33317,33329,33331,33343,33347,33349,33353,33359,33377,33391,33403,33409,33413,33427,33457,33461,33469,33479,33487,33493,33503,33521,33529,33533,33547,33563,33569,33577,33581,33587,33589,33599,33601,33613,33617,33619,33623,33629,33637,33641,33647,33679,33703,33713,33721,33739,33749,33751,33757,33767,33769,33773,33791,33797,33809,33811,33827,33829,33851,33857,33863,33871,33889,33893,33911,33923,33931,33937,33941,33961,33967,33997,34019,34031,34033,34039,34057,34061,34123,34127,34129,34141,34147,34157,34159,34171,34183,34211,34213,34217,34231,34253,34259,34261,34267,34273,34283,34297,34301,34303,34313,34319,34327,34337,34351,34361,34367,34369,34381,34403,34421,34429,34439,34457,34469,34471,34483,34487,34499,34501,34511,34513,34519,34537,34543,34549,34583,34589,34591,34603,34607,34613,34631,34649,34651,34667,34673,34679,34687,34693,34703,34721,34729,34739,34747,34757,34759,34763,34781,34807,34819,34841,34843,34847,34849,34871,34877,34883,34897,34913,34919,34939,34949,34961,34963,34981,35023,35027,35051,35053,35059,35069,35081,35083,35089,35099,35107,35111,35117,35129,35141,35149,35153,35159,35171,35201,35221,35227,35251,35257,35267,35279,35281,35291,35311,35317,35323,35327,35339,35353,35363,35381,35393,35401,35407,35419,35423,35437,35447,35449,35461,35491,35507,35509,35521,35527,35531,35533,35537,35543,35569,35573,35591,35593,35597,35603,35617,35671,35677,35729,35731,35747,35753,35759,35771,35797,35801,35803,35809,35831,35837,35839,35851,35863,35869,35879,35897,35899,35911,35923,35933,35951,35963,35969,35977,35983,35993,35999,36007,36011,36013,36017,36037,36061,36067,36073,36083,36097,36107,36109,36131,36137,36151,36161,36187,36191,36209,36217,36229,36241,36251,36263,36269,36277,36293,36299,36307,36313,36319,36341,36343,36353,36373,36383,36389,36433,36451,36457,36467,36469,36473,36479,36493,36497,36523,36527,36529,36541,36551,36559,36563,36571,36583,36587,36599,36607,36629,36637,36643,36653,36671,36677,36683,36691,36697,36709,36713,36721,36739,36749,36761,36767,36779,36781,36787,36791,36793,36809,36821,36833,36847,36857,36871,36877,36887,36899,36901,36913,36919,36923,36929,36931,36943,36947,36973,36979,36997,37003,37013,37019,37021,37039,37049,37057,37061,37087,37097,37117,37123,37139,37159,37171,37181,37189,37199,37201,37217,37223,37243,37253,37273,37277,37307,37309,37313,37321,37337,37339,37357,37361,37363,37369,37379,37397,37409,37423,37441,37447,37463,37483,37489,37493,37501,37507,37511,37517,37529,37537,37547,37549,37561,37567,37571,37573,37579,37589,37591,37607,37619,37633,37643,37649,37657,37663,37691,37693,37699,37717,37747,37781,37783,37799,37811,37813,37831,37847,37853,37861,37871,37879,37889,37897,37907,37951,37957,37963,37967,37987,37991,37993,37997,38011,38039,38047,38053,38069,38083,38113,38119,38149,38153,38167,38177,38183,38189,38197,38201,38219,38231,38237,38239,38261,38273,38281,38287,38299,38303,38317,38321,38327,38329,38333,38351,38371,38377,38393,38431,38447,38449,38453,38459,38461,38501,38543,38557,38561,38567,38569,38593,38603,38609,38611,38629,38639,38651,38653,38669,38671,38677,38693,38699,38707,38711,38713,38723,38729,38737,38747,38749,38767,38783,38791,38803,38821,38833,38839,38851,38861,38867,38873,38891,38903,38917,38921,38923,38933,38953,38959,38971,38977,38993,39019,39023,39041,39043,39047,39079,39089,39097,39103,39107,39113,39119,39133,39139,39157,39161,39163,39181,39191,39199,39209,39217,39227,39229,39233,39239,39241,39251,39293,39301,39313,39317,39323,39341,39343,39359,39367,39371,39373,39383,39397,39409,39419,39439,39443,39451,39461,39499,39503,39509,39511,39521,39541,39551,39563,39569,39581,39607,39619,39623,39631,39659,39667,39671,39679,39703,39709,39719,39727,39733,39749,39761,39769,39779,39791,39799,39821,39827,39829,39839,39841,39847,39857,39863,39869,39877,39883,39887,39901,39929,39937,39953,39971,39979,39983,39989,40009,40013,40031,40037,40039,40063,40087,40093,40099,40111,40123,40127,40129,40151,40153,40163,40169,40177,40189,40193,40213,40231,40237,40241,40253,40277,40283,40289,40343,40351,40357,40361,40387,40423,40427,40429,40433,40459,40471,40483,40487,40493,40499,40507,40519,40529,40531,40543,40559,40577,40583,40591,40597,40609,40627,40637,40639,40693,40697,40699,40709,40739,40751,40759,40763,40771,40787,40801,40813,40819,40823,40829,40841,40847,40849,40853,40867,40879,40883,40897,40903,40927,40933,40939,40949,40961,40973,40993,41011,41017,41023,41039,41047,41051,41057,41077,41081,41113,41117,41131,41141,41143,41149,41161,41177,41179,41183,41189,41201,41203,41213,41221,41227,41231,41233,41243,41257,41263,41269,41281,41299,41333,41341,41351,41357,41381,41387,41389,41399,41411,41413,41443,41453,41467,41479,41491,41507,41513,41519,41521,41539,41543,41549,41579,41593,41597,41603,41609,41611,41617,41621,41627,41641,41647,41651,41659,41669,41681,41687,41719,41729,41737,41759,41761,41771,41777,41801,41809,41813,41843,41849,41851,41863,41879,41887,41893,41897,41903,41911,41927,41941,41947,41953,41957,41959,41969,41981,41983,41999,42013,42017,42019,42023,42043,42061,42071,42073,42083,42089,42101,42131,42139,42157,42169,42179,42181,42187,42193,42197,42209,42221,42223,42227,42239,42257,42281,42283,42293,42299,42307,42323,42331,42337,42349,42359,42373,42379,42391,42397,42403,42407,42409,42433,42437,42443,42451,42457,42461,42463,42467,42473,42487,42491,42499,42509,42533,42557,42569,42571,42577,42589,42611,42641,42643,42649,42667,42677,42683,42689,42697,42701,42703,42709,42719,42727,42737,42743,42751,42767,42773,42787,42793,42797,42821,42829,42839,42841,42853,42859,42863,42899,42901,42923,42929,42937,42943,42953,42961,42967,42979,42989,43003,43013,43019,43037,43049,43051,43063,43067,43093,43103,43117,43133,43151,43159,43177,43189,43201,43207,43223,43237,43261,43271,43283,43291,43313,43319,43321,43331,43391,43397,43399]
noncomputable def primeBasis : List ℕ :=
  ([2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 128 177 177 221 7) ++
    primesE 32768 221 221 43401 15
theorem basis_ok : PrimeList 43400 primeBasis := by
  apply toPrimeList
  refine range_append (range_append (range_append
    (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
set_option maxRecDepth 100000 in
theorem basis_eq : F = primeBasis := by decide +kernel
theorem ok {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 43401) : PrimeList (t-1) (filt t F) :=
  filt_ok (basis_eq ▸ basis_ok) (by omega) ht
set_option maxRecDepth 100000 in
theorem cut : Nat.primeCounting 43399 = 4525 :=
  (primeCount_list (ok (t := 43400) (by decide) (by decide))).trans (by decide +kernel)
end Band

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

open H2Seg H2SegT H2Primes H2P2 H2FastTable H2Glue H2Enum H2Masks H1P2E
namespace Band.Fast
noncomputable def primesF (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (table (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesF_eq : primesF = primesSeg := by
  funext; simp only [primesF, primesSeg, table_eq]
noncomputable def listF (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (Nat.log2 len) 1
  primesF (Nat.pow 2 dp) kp a b dp PLp
theorem listF_eq : listF = p2list := by
  funext; simp only [listF, p2list, primesF_eq]
noncomputable def eval (x Y K S M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := table (Nat.mul s S) S PLt
  let ps := listF x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (ecnt T S)) M,
   walkE T M (List.reverse (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))
     0 0 (Nat.mod (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c))) M))
theorem eval_eq : eval = p2stepE := by
  funext; simp only [eval, p2stepE, listF_eq, table_eq]
end Band.Fast

open Finset H2P2 H2Rank H2Blocks H2TargetRank H2SegT H2Seg H2Pop H1P2E H1Gen
namespace Band

abbrev X := 81744924555066
abbrev Y := 43400
abbrev K := 9041290
abbrev M := 72057594037927935
abbrev S := 262144
abbrev C := Q X Y K S M

theorem smallRank (h : C 17 (592492,0)) : Nat.primeCounting 9041289 = 605010 := by
  have ha := h.1
  change (Fc Y 4456448 : ℤ) % M = 592492 % M at ha
  have hb : Fc Y 4456448 ≤ 4456448 := (card_filter_le _ _).trans_eq (card_range _)
  have hs : Fc Y 4456448 = 592492 := by unfold M at ha; omega
  have seg := Fc_exact (A := 4456448) (S := 262144) (t := 64197) (k := 3100) (Y := 43400)
    (ok (t := 3100) (by decide) (by decide)) (by decide) (by decide) (by decide)
  let w := segTab 4456448 262144 (filt 3100 F) % 2^64197
  have he := ecnt_spec (u := w) (l := 64197) (N := 262144)
    (Nat.mod_lt _ (by positivity)) (by decide) (by decide)
  have hw : ecnt w 64197 = 7994 := by set_option maxRecDepth 100000 in decide +kernel
  change Fc Y 4520645 = Fc Y 4456448 + cntBits w 262144 at seg
  rw [hs, ← he, hw] at seg
  exact pi_from_fc (k := Y) (by decide) (by decide) (by decide) (by decide) (by decide) seg cut

theorem finish (h17 : C 17 (592492,0)) (h : C 3593 (92783135,1873911571695)) :
    (∑ p ∈ (Nat.primesLE 9041289).filter (43399 < ·),
      (Nat.primeCounting (81744924555066/p) - Nat.primeCounting (p-1))) = 1690902959215 := by
  let B := P2set Y K
  have setEq : (Nat.primesLE 9041289).filter (43399 < ·) = B := by
    ext p
    simp only [B, P2set, mem_filter, Nat.mem_primesLE, mem_Ico, Y, K]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  rw [setEq]
  have hc := pi_sub_one (y := 43399) (p := 9041290) (by decide)
  change Nat.primeCounting 9041289 = Nat.primeCounting 43399 + B.card at hc
  rw [smallRank h17, cut] at hc
  have hcard : B.card = 600485 := by omega
  have hr := sum_pi_sub_one 43399 9041290
  change 2 * ∑ p ∈ B, Nat.primeCounting (p-1) =
    2 * B.card * Nat.primeCounting 43399 + B.card * (B.card-1) at hr
  rw [hcard, cut] at hr
  have lower : ∑ p ∈ B, Nat.primeCounting (p-1) = 183008011995 := by omega
  have hdiv (p) (hp : p ∈ B) : 81744924555066 / p ≤ 1883523607 := by
    have hY : 43400 ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
    exact (Nat.div_le_div_left (a := 81744924555066) hY (by decide)).trans (by decide)
  have q := p2_final h (by
    intro p hp
    have hd := hdiv p hp
    change (81744924555066 / p + 1) / 2 / 262144 < 3593
    omega)
  have bound : (∑ p ∈ B, Nat.primeCounting (81744924555066 / p)) ≤ B.card * 1883523608 := by
    calc
      _ ≤ ∑ _p ∈ B, 1883523608 := sum_le_sum fun p hp => by
        have hπ : Nat.primeCounting (81744924555066 / p) ≤ 81744924555066 / p + 1 := by apply Nat.count_le
        have hd := hdiv p hp
        omega
      _ = _ := by simp
  rw [hcard] at bound
  change (∑ p ∈ B, ((1 + Nat.primeCounting (81744924555066/p) : ℕ) : ℤ)) % 72057594037927935 =
    1873911571695 % 72057594037927935 at q
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul,
    mul_one, hcard, ← Nat.cast_sum] at q
  have upper : ∑ p ∈ B, Nat.primeCounting (81744924555066/p) = 1873910971210 := by omega
  have mono (p) (hp : p ∈ B) : Nat.primeCounting (p-1) ≤ Nat.primeCounting (81744924555066/p) := by
    have hK : p < 9041290 := (mem_Ico.mp (mem_filter.mp hp).1).2
    have pp : p.Prime := (mem_filter.mp hp).2
    apply Nat.monotone_primeCounting
    apply (Nat.le_div_iff_mul_le pp.pos).mpr
    have hb := Nat.mul_le_mul (Nat.sub_le p 1) (show p ≤ 9041289 by omega)
    have hc' := Nat.mul_le_mul_right 9041289 (show p ≤ 9041289 by omega)
    omega
  rw [Finset.sum_tsub_distrib B mono, upper, lower]

end Band

open H2P2 H2Blocks H1P2E H1Gen
namespace Band
theorem advance (s n t : ℕ) (u v : V) (h : C s u)
    (hb : 3 ≤ t ∧ t ≤ 43401 := by decide)
    (ht : t = Y ∨ (t ≤ Y ∧ Y ≤ 2*(s*S)+1 ∧ 2*((s+n)*S) < t^2) := by decide)
    (he : run (Fast.eval X Y K S M 3010 4525 (filt t F) (filt 3010 F)) s u n = v := by
      set_option maxRecDepth 200000 in decide +kernel) : C (s+n) v := by
  rw [Fast.eval_eq] at he
  exact blockE (ok (t := t) (by omega) hb.2) (ok (t := 3010) (by decide) (by decide))
    hb.1 (by decide) (by decide) (by decide) ht (by change (4525 : ℤ) ≡ (Nat.primeCounting 43399 : ℤ) [ZMOD (M : ℤ)]; rw [cut]; decide) (by decide) (by decide) h he
theorem b0 : C 0 (0,0) := Q_zero .. 
end Band

namespace Band
abbrev b1 : C 1 (38866,0) := advance 0 1 43400 (0,0) (38866,0) b0
abbrev b5 : C 5 (186784,0) := advance 1 4 1792 (38866,0) (186784,0) b1
abbrev b9 : C 9 (325653,0) := advance 5 4 2304 (186784,0) (325653,0) b5
abbrev b13 : C 13 (460357,0) := advance 9 4 2816 (325653,0) (460357,0) b9
abbrev b17 : C 17 (592492,0) := advance 13 4 3072 (460357,0) (592492,0) b13
abbrev b18 : C 18 (625162,14600752402) := advance 17 1 3328 (592492,0) (625162,14600752402) b17
abbrev b19 : C 19 (657702,33100234468) := advance 18 1 3328 (625162,14600752402) (657702,33100234468) b18
abbrev b20 : C 20 (690192,50613145353) := advance 19 1 3328 (657702,33100234468) (690192,50613145353) b19
abbrev b21 : C 21 (722604,67223152860) := advance 20 1 3328 (690192,50613145353) (722604,67223152860) b20
abbrev b22 : C 22 (754877,83062638050) := advance 21 1 3584 (722604,67223152860) (754877,83062638050) b21
abbrev b23 : C 23 (787128,98289885688) := advance 22 1 3584 (754877,83062638050) (787128,98289885688) b22
abbrev b24 : C 24 (819225,112843550409) := advance 23 1 3584 (787128,98289885688) (819225,112843550409) b23
abbrev b25 : C 25 (851208,126745583444) := advance 24 1 3840 (819225,112843550409) (851208,126745583444) b24
abbrev b26 : C 26 (883118,140105857073) := advance 25 1 3840 (851208,126745583444) (883118,140105857073) b25
abbrev b27 : C 27 (915028,152980385533) := advance 26 1 3840 (883118,140105857073) (915028,152980385533) b26
abbrev b28 : C 28 (946827,165349306481) := advance 27 1 3840 (915028,152980385533) (946827,165349306481) b27
abbrev b29 : C 29 (978505,177275258729) := advance 28 1 4096 (946827,165349306481) (978505,177275258729) b28
abbrev b30 : C 30 (1010209,188871739800) := advance 29 1 4096 (978505,177275258729) (1010209,188871739800) b29
abbrev b31 : C 31 (1041800,199998759210) := advance 30 1 4096 (1010209,188871739800) (1041800,199998759210) b30
abbrev b32 : C 32 (1073347,210893177210) := advance 31 1 4352 (1041800,199998759210) (1073347,210893177210) b31
abbrev b33 : C 33 (1104852,221388256486) := advance 32 1 4352 (1073347,210893177210) (1104852,221388256486) b32
abbrev b34 : C 34 (1136355,231569687664) := advance 33 1 4352 (1104852,221388256486) (1136355,231569687664) b33
abbrev b35 : C 35 (1167743,241445566399) := advance 34 1 4352 (1136355,231569687664) (1167743,241445566399) b34
abbrev b36 : C 36 (1199045,251096370026) := advance 35 1 4352 (1167743,241445566399) (1199045,251096370026) b35
abbrev b37 : C 37 (1230274,260376805912) := advance 36 1 4608 (1199045,251096370026) (1230274,260376805912) b36
abbrev b38 : C 38 (1261487,269473202232) := advance 37 1 4608 (1230274,260376805912) (1261487,269473202232) b37
abbrev b39 : C 39 (1292582,278399074934) := advance 38 1 4608 (1261487,269473202232) (1292582,278399074934) b38
abbrev b40 : C 40 (1323706,286964263383) := advance 39 1 4608 (1292582,278399074934) (1323706,286964263383) b39
abbrev b41 : C 41 (1354858,295434992052) := advance 40 1 4864 (1323706,286964263383) (1354858,295434992052) b40
abbrev b42 : C 42 (1385915,303642892533) := advance 41 1 4864 (1354858,295434992052) (1385915,303642892533) b41
abbrev b43 : C 43 (1416760,311658084483) := advance 42 1 4864 (1385915,303642892533) (1416760,311658084483) b42
abbrev b44 : C 44 (1447789,319579469270) := advance 43 1 4864 (1416760,311658084483) (1447789,319579469270) b43
abbrev b45 : C 45 (1478649,327101144550) := advance 44 1 4864 (1447789,319579469270) (1478649,327101144550) b44
abbrev b46 : C 46 (1509498,334615016525) := advance 45 1 5120 (1478649,327101144550) (1509498,334615016525) b45
abbrev b47 : C 47 (1540354,341918914602) := advance 46 1 5120 (1509498,334615016525) (1540354,341918914602) b46
abbrev b48 : C 48 (1571137,349095699357) := advance 47 1 5120 (1540354,341918914602) (1571137,349095699357) b47
abbrev b49 : C 49 (1601786,356243802644) := advance 48 1 5120 (1571137,349095699357) (1601786,356243802644) b48
abbrev b50 : C 50 (1632530,363130827495) := advance 49 1 5376 (1601786,356243802644) (1632530,363130827495) b49
abbrev b51 : C 51 (1663252,369936715067) := advance 50 1 5376 (1632530,363130827495) (1663252,369936715067) b50
abbrev b52 : C 52 (1693892,376495495395) := advance 51 1 5376 (1663252,369936715067) (1693892,376495495395) b51
abbrev b54 : C 54 (1755127,389362815229) := advance 52 2 5376 (1693892,376495495395) (1755127,389362815229) b52
abbrev b56 : C 56 (1816121,401838566957) := advance 54 2 5632 (1755127,389362815229) (1816121,401838566957) b54
abbrev b58 : C 58 (1877196,413806310762) := advance 56 2 5632 (1816121,401838566957) (1877196,413806310762) b56
abbrev b60 : C 60 (1937860,425368287291) := advance 58 2 5632 (1877196,413806310762) (1937860,425368287291) b58
abbrev b62 : C 62 (1998567,436614282566) := advance 60 2 5888 (1937860,425368287291) (1998567,436614282566) b60
abbrev b64 : C 64 (2059165,447462479574) := advance 62 2 5888 (1998567,436614282566) (2059165,447462479574) b62
abbrev b66 : C 66 (2119448,457978628831) := advance 64 2 5888 (2059165,447462479574) (2119448,457978628831) b64
abbrev b68 : C 68 (2179731,468092725294) := advance 66 2 6144 (2119448,457978628831) (2179731,468092725294) b66
abbrev b70 : C 70 (2239957,478049817805) := advance 68 2 6144 (2179731,468092725294) (2239957,478049817805) b68
abbrev b72 : C 72 (2300131,487611010464) := advance 70 2 6400 (2239957,478049817805) (2300131,487611010464) b70
abbrev b74 : C 74 (2360265,497009009826) := advance 72 2 6400 (2300131,487611010464) (2360265,497009009826) b72
abbrev b76 : C 76 (2420383,506124960997) := advance 74 2 6400 (2360265,497009009826) (2420383,506124960997) b74
abbrev b78 : C 78 (2480251,515040439719) := advance 76 2 6400 (2420383,506124960997) (2480251,515040439719) b76
abbrev b80 : C 80 (2539877,523633304071) := advance 78 2 6656 (2480251,515040439719) (2539877,523633304071) b78
abbrev b82 : C 82 (2599529,532176174767) := advance 80 2 6656 (2539877,523633304071) (2599529,532176174767) b80
abbrev b84 : C 84 (2659131,540440778034) := advance 82 2 6656 (2599529,532176174767) (2659131,540440778034) b82
abbrev b86 : C 86 (2718738,548541342674) := advance 84 2 6912 (2659131,540440778034) (2718738,548541342674) b84
abbrev b88 : C 88 (2778281,556483334596) := advance 86 2 6912 (2718738,548541342674) (2778281,556483334596) b86
abbrev b90 : C 90 (2837667,564133101152) := advance 88 2 6912 (2778281,556483334596) (2837667,564133101152) b88
abbrev b92 : C 92 (2896783,571625515235) := advance 90 2 7168 (2837667,564133101152) (2896783,571625515235) b90
abbrev b94 : C 94 (2956014,578996358690) := advance 92 2 7168 (2896783,571625515235) (2956014,578996358690) b92
abbrev b96 : C 96 (3015291,586244477771) := advance 94 2 7168 (2956014,578996358690) (3015291,586244477771) b94
abbrev b98 : C 98 (3074378,593288046429) := advance 96 2 7424 (3015291,586244477771) (3074378,593288046429) b96
abbrev b100 : C 100 (3133388,600132429709) := advance 98 2 7424 (3074378,593288046429) (3133388,600132429709) b98
abbrev b102 : C 102 (3192353,606900224502) := advance 100 2 7424 (3133388,600132429709) (3192353,606900224502) b100
abbrev b104 : C 104 (3251078,613582237237) := advance 102 2 7424 (3192353,606900224502) (3251078,613582237237) b102
abbrev b106 : C 106 (3309883,620178551074) := advance 104 2 7680 (3251078,613582237237) (3309883,620178551074) b104
abbrev b108 : C 108 (3368719,626582199554) := advance 106 2 7680 (3309883,620178551074) (3368719,626582199554) b106
abbrev b110 : C 110 (3427555,632941364852) := advance 108 2 7680 (3368719,626582199554) (3427555,632941364852) b108
abbrev b112 : C 112 (3486130,639110115581) := advance 110 2 7680 (3427555,632941364852) (3486130,639110115581) b110
abbrev b114 : C 114 (3544663,645199632512) := advance 112 2 7936 (3486130,639110115581) (3544663,645199632512) b112
abbrev b116 : C 116 (3603267,651096341578) := advance 114 2 7936 (3544663,645199632512) (3603267,651096341578) b114
abbrev b118 : C 118 (3661609,657024446939) := advance 116 2 7936 (3603267,651096341578) (3661609,657024446939) b116
abbrev b120 : C 120 (3720054,662755962510) := advance 118 2 7936 (3661609,657024446939) (3720054,662755962510) b118
abbrev b122 : C 122 (3778516,668420520183) := advance 120 2 8192 (3720054,662755962510) (3778516,668420520183) b120
abbrev b124 : C 124 (3836671,674036058571) := advance 122 2 8192 (3778516,668420520183) (3836671,674036058571) b122
abbrev b126 : C 126 (3894985,679585867092) := advance 124 2 8192 (3836671,674036058571) (3894985,679585867092) b124
abbrev b128 : C 128 (3953285,684858268934) := advance 126 2 8448 (3894985,679585867092) (3953285,684858268934) b126
abbrev b130 : C 130 (4011519,690168247896) := advance 128 2 8448 (3953285,684858268934) (4011519,690168247896) b128
abbrev b132 : C 132 (4069519,695414899096) := advance 130 2 8448 (4011519,690168247896) (4069519,695414899096) b130
abbrev b134 : C 134 (4127634,700662097885) := advance 132 2 8448 (4069519,695414899096) (4127634,700662097885) b132
abbrev b136 : C 136 (4185627,705908735088) := advance 134 2 8448 (4127634,700662097885) (4185627,705908735088) b134
abbrev b138 : C 138 (4243745,710858206001) := advance 136 2 8704 (4185627,705908735088) (4243745,710858206001) b136
abbrev b140 : C 140 (4301615,715763789923) := advance 138 2 8704 (4243745,710858206001) (4301615,715763789923) b138
abbrev b142 : C 142 (4359420,720739902383) := advance 140 2 8704 (4301615,715763789923) (4359420,720739902383) b140
abbrev b144 : C 144 (4417294,725558161442) := advance 142 2 8704 (4359420,720739902383) (4417294,725558161442) b142
abbrev b146 : C 146 (4475056,730391311902) := advance 144 2 8960 (4417294,725558161442) (4475056,730391311902) b144
abbrev b148 : C 148 (4532752,735021286765) := advance 146 2 8960 (4475056,730391311902) (4532752,735021286765) b146
abbrev b150 : C 150 (4590309,739573842213) := advance 148 2 8960 (4532752,735021286765) (4590309,739573842213) b148
abbrev b152 : C 152 (4647964,744072639431) := advance 150 2 8960 (4590309,739573842213) (4647964,744072639431) b150
abbrev b154 : C 154 (4705537,748622571078) := advance 152 2 9216 (4647964,744072639431) (4705537,748622571078) b152
abbrev b156 : C 156 (4763280,753176605673) := advance 154 2 9216 (4705537,748622571078) (4763280,753176605673) b154
abbrev b158 : C 158 (4820854,757536253266) := advance 156 2 9216 (4763280,753176605673) (4820854,757536253266) b156
abbrev b160 : C 160 (4878282,761783357967) := advance 158 2 9216 (4820854,757536253266) (4878282,761783357967) b158
abbrev b162 : C 162 (4935591,766105490281) := advance 160 2 9472 (4878282,761783357967) (4935591,766105490281) b160
abbrev b164 : C 164 (4993040,770274125611) := advance 162 2 9472 (4935591,766105490281) (4993040,770274125611) b162
abbrev b166 : C 166 (5050436,774420807410) := advance 164 2 9472 (4993040,770274125611) (5050436,774420807410) b164
abbrev b168 : C 168 (5107754,778528388682) := advance 166 2 9472 (5050436,774420807410) (5107754,778528388682) b166
abbrev b170 : C 170 (5165061,782666956986) := advance 168 2 9472 (5107754,778528388682) (5165061,782666956986) b168
abbrev b172 : C 172 (5222212,786711607434) := advance 170 2 9728 (5165061,782666956986) (5222212,786711607434) b170
abbrev b174 : C 174 (5279512,790616020185) := advance 172 2 9728 (5222212,786711607434) (5279512,790616020185) b172
abbrev b176 : C 176 (5336672,794611071360) := advance 174 2 9728 (5279512,790616020185) (5336672,794611071360) b174
abbrev b178 : C 178 (5393720,798515020814) := advance 176 2 9728 (5336672,794611071360) (5393720,798515020814) b176
abbrev b180 : C 180 (5450855,802367965454) := advance 178 2 9728 (5393720,798515020814) (5450855,802367965454) b178
abbrev b186 : C 186 (5622181,813729628199) := advance 180 6 9984 (5450855,802367965454) (5622181,813729628199) b180
abbrev b192 : C 192 (5792882,824718687688) := advance 186 6 10240 (5622181,813729628199) (5792882,824718687688) b186
abbrev b198 : C 198 (5963569,835436552007) := advance 192 6 10240 (5792882,824718687688) (5963569,835436552007) b192
abbrev b204 : C 204 (6133835,845793155919) := advance 198 6 10496 (5963569,835436552007) (6133835,845793155919) b198
abbrev b210 : C 210 (6304311,855741009361) := advance 204 6 10496 (6133835,845793155919) (6304311,855741009361) b204
abbrev b216 : C 216 (6473868,865548211665) := advance 210 6 10752 (6304311,855741009361) (6473868,865548211665) b210
abbrev b222 : C 222 (6643221,875117552907) := advance 216 6 11008 (6473868,865548211665) (6643221,875117552907) b216
abbrev b228 : C 228 (6812225,884327295789) := advance 222 6 11008 (6643221,875117552907) (6812225,884327295789) b222
abbrev b234 : C 234 (6981099,893297167521) := advance 228 6 11264 (6812225,884327295789) (6981099,893297167521) b228
abbrev b240 : C 240 (7150108,902104773392) := advance 234 6 11264 (6981099,893297167521) (7150108,902104773392) b234
abbrev b246 : C 246 (7318824,910616172563) := advance 240 6 11520 (7150108,902104773392) (7318824,910616172563) b240
abbrev b252 : C 252 (7487058,918777968051) := advance 246 6 11520 (7318824,910616172563) (7487058,918777968051) b246
abbrev b258 : C 258 (7655180,927079670765) := advance 252 6 11776 (7487058,918777968051) (7655180,927079670765) b252
abbrev b264 : C 264 (7822892,935085749441) := advance 258 6 11776 (7655180,927079670765) (7822892,935085749441) b258
abbrev b270 : C 270 (7990500,942980864653) := advance 264 6 12032 (7822892,935085749441) (7990500,942980864653) b264
abbrev b276 : C 276 (8158410,950719930193) := advance 270 6 12032 (7990500,942980864653) (8158410,950719930193) b270
abbrev b282 : C 282 (8325647,958100494637) := advance 276 6 12288 (8158410,950719930193) (8325647,958100494637) b276
abbrev b288 : C 288 (8492597,965403180498) := advance 282 6 12544 (8325647,958100494637) (8492597,965403180498) b282
abbrev b294 : C 294 (8659457,972456240325) := advance 288 6 12544 (8492597,965403180498) (8659457,972456240325) b288
abbrev b300 : C 300 (8826325,979550000568) := advance 294 6 12544 (8659457,972456240325) (8826325,979550000568) b294
abbrev b306 : C 306 (8992797,986591373809) := advance 300 6 12800 (8826325,979550000568) (8992797,986591373809) b300
abbrev b312 : C 312 (9159307,993210814432) := advance 306 6 12800 (8992797,986591373809) (9159307,993210814432) b306
abbrev b318 : C 318 (9325445,999959859233) := advance 312 6 13056 (9159307,993210814432) (9325445,999959859233) b312
abbrev b324 : C 324 (9491697,1006406336527) := advance 318 6 13056 (9325445,999959859233) (9491697,1006406336527) b318
abbrev b330 : C 330 (9657679,1012928994230) := advance 324 6 13312 (9491697,1006406336527) (9657679,1012928994230) b324
abbrev b336 : C 336 (9823505,1019418596552) := advance 330 6 13312 (9657679,1012928994230) (9823505,1019418596552) b330
abbrev b342 : C 342 (9989212,1025404503398) := advance 336 6 13568 (9823505,1019418596552) (9989212,1025404503398) b336
abbrev b348 : C 348 (10154418,1031399910597) := advance 342 6 13568 (9989212,1025404503398) (10154418,1031399910597) b342
abbrev b354 : C 354 (10319898,1037402580147) := advance 348 6 13824 (10154418,1031399910597) (10319898,1037402580147) b348
abbrev b360 : C 360 (10484956,1043262240032) := advance 354 6 13824 (10319898,1037402580147) (10484956,1043262240032) b354
abbrev b366 : C 366 (10649706,1049159765579) := advance 360 6 14080 (10484956,1043262240032) (10649706,1049159765579) b360
abbrev b372 : C 372 (10814902,1054871519070) := advance 366 6 14080 (10649706,1049159765579) (10814902,1054871519070) b366
abbrev b378 : C 378 (10979111,1060463081341) := advance 372 6 14080 (10814902,1054871519070) (10979111,1060463081341) b372
abbrev b384 : C 384 (11143856,1066006109900) := advance 378 6 14336 (10979111,1060463081341) (11143856,1066006109900) b378
abbrev b390 : C 390 (11308292,1071193698958) := advance 384 6 14336 (11143856,1066006109900) (11308292,1071193698958) b384
abbrev b396 : C 396 (11472714,1076491334519) := advance 390 6 14592 (11308292,1071193698958) (11472714,1076491334519) b390
abbrev b402 : C 402 (11636819,1082061503581) := advance 396 6 14592 (11472714,1076491334519) (11636819,1082061503581) b396
abbrev b408 : C 408 (11800748,1087220178832) := advance 402 6 14848 (11636819,1082061503581) (11800748,1087220178832) b402
abbrev b414 : C 414 (11964742,1092272576536) := advance 408 6 14848 (11800748,1087220178832) (11964742,1092272576536) b408
abbrev b420 : C 420 (12128475,1097382032803) := advance 414 6 14848 (11964742,1092272576536) (12128475,1097382032803) b414
abbrev b426 : C 426 (12292307,1102159416555) := advance 420 6 15104 (12128475,1097382032803) (12292307,1102159416555) b420
abbrev b432 : C 432 (12455853,1107123310816) := advance 426 6 15104 (12292307,1102159416555) (12455853,1107123310816) b426
abbrev b438 : C 438 (12619133,1111650971929) := advance 432 6 15360 (12455853,1107123310816) (12619133,1111650971929) b432
abbrev b444 : C 444 (12782640,1116592976776) := advance 438 6 15360 (12619133,1111650971929) (12782640,1116592976776) b438
abbrev b450 : C 450 (12945717,1121315246907) := advance 444 6 15616 (12782640,1116592976776) (12945717,1121315246907) b444
abbrev b456 : C 456 (13109127,1126071476656) := advance 450 6 15616 (12945717,1121315246907) (13109127,1126071476656) b450
abbrev b462 : C 462 (13272194,1130584331795) := advance 456 6 15616 (13109127,1126071476656) (13272194,1130584331795) b456
abbrev b468 : C 468 (13435159,1135152642727) := advance 462 6 15872 (13272194,1130584331795) (13435159,1135152642727) b462
abbrev b474 : C 474 (13597842,1139614648257) := advance 468 6 15872 (13435159,1135152642727) (13597842,1139614648257) b468
abbrev b480 : C 480 (13760649,1144144132822) := advance 474 6 15872 (13597842,1139614648257) (13760649,1144144132822) b474
abbrev b486 : C 486 (13923128,1148533279498) := advance 480 6 16128 (13760649,1144144132822) (13923128,1148533279498) b480
abbrev b492 : C 492 (14085578,1153072265429) := advance 486 6 16128 (13923128,1148533279498) (14085578,1153072265429) b486
abbrev b498 : C 498 (14247917,1157465401256) := advance 492 6 16384 (14085578,1153072265429) (14247917,1157465401256) b492
abbrev b504 : C 504 (14410144,1161593292939) := advance 498 6 16384 (14247917,1157465401256) (14410144,1161593292939) b498
abbrev b510 : C 510 (14572286,1165710227839) := advance 504 6 16384 (14410144,1161593292939) (14572286,1165710227839) b504
abbrev b516 : C 516 (14734294,1170063338083) := advance 510 6 16640 (14572286,1165710227839) (14734294,1170063338083) b510
abbrev b522 : C 522 (14896071,1174094127131) := advance 516 6 16640 (14734294,1170063338083) (14896071,1174094127131) b516
abbrev b528 : C 528 (15058226,1177974209941) := advance 522 6 16640 (14896071,1174094127131) (15058226,1177974209941) b522
abbrev b534 : C 534 (15219979,1181865815406) := advance 528 6 16896 (15058226,1177974209941) (15219979,1181865815406) b528
abbrev b540 : C 540 (15381694,1185907009640) := advance 534 6 16896 (15219979,1181865815406) (15381694,1185907009640) b534
abbrev b546 : C 546 (15543035,1189495301227) := advance 540 6 17152 (15381694,1185907009640) (15543035,1189495301227) b540
abbrev b552 : C 552 (15704554,1193339278112) := advance 546 6 17152 (15543035,1189495301227) (15704554,1193339278112) b546
abbrev b558 : C 558 (15866095,1197333752532) := advance 552 6 17152 (15704554,1193339278112) (15866095,1197333752532) b552
abbrev b564 : C 564 (16027346,1200970870060) := advance 558 6 17408 (15866095,1197333752532) (16027346,1200970870060) b558
abbrev b570 : C 570 (16188521,1204740527126) := advance 564 6 17408 (16027346,1200970870060) (16188521,1204740527126) b564
abbrev b576 : C 576 (16349851,1208369767140) := advance 570 6 17408 (16188521,1204740527126) (16349851,1208369767140) b570
abbrev b582 : C 582 (16510847,1212001110255) := advance 576 6 17664 (16349851,1208369767140) (16510847,1212001110255) b576
abbrev b588 : C 588 (16671988,1215933144029) := advance 582 6 17664 (16510847,1212001110255) (16671988,1215933144029) b582
abbrev b594 : C 594 (16832814,1219586051215) := advance 588 6 17664 (16671988,1215933144029) (16832814,1219586051215) b588
abbrev b600 : C 600 (16993762,1222935553210) := advance 594 6 17920 (16832814,1219586051215) (16993762,1222935553210) b594
abbrev b606 : C 606 (17154363,1226504867404) := advance 600 6 17920 (16993762,1222935553210) (17154363,1226504867404) b600
abbrev b612 : C 612 (17314907,1230039875956) := advance 606 6 17920 (17154363,1226504867404) (17314907,1230039875956) b606
abbrev b618 : C 618 (17475407,1233311075574) := advance 612 6 18176 (17314907,1230039875956) (17475407,1233311075574) b612
abbrev b624 : C 624 (17635843,1236681949218) := advance 618 6 18176 (17475407,1233311075574) (17635843,1236681949218) b618
abbrev b630 : C 630 (17796171,1240279428642) := advance 624 6 18176 (17635843,1236681949218) (17796171,1240279428642) b624
abbrev b636 : C 636 (17956437,1243623158662) := advance 630 6 18432 (17796171,1240279428642) (17956437,1243623158662) b630
abbrev b642 : C 642 (18116702,1246978430659) := advance 636 6 18432 (17956437,1243623158662) (18116702,1246978430659) b636
abbrev b648 : C 648 (18276808,1250400327852) := advance 642 6 18688 (18116702,1246978430659) (18276808,1250400327852) b642
abbrev b654 : C 654 (18436999,1253631915034) := advance 648 6 18688 (18276808,1250400327852) (18436999,1253631915034) b648
abbrev b660 : C 660 (18597161,1256798617742) := advance 654 6 18688 (18436999,1253631915034) (18597161,1256798617742) b654
abbrev b666 : C 666 (18756894,1259975199421) := advance 660 6 18688 (18597161,1256798617742) (18756894,1259975199421) b660
abbrev b672 : C 672 (18916783,1262820302621) := advance 666 6 18944 (18756894,1259975199421) (18916783,1262820302621) b666
abbrev b678 : C 678 (19076761,1265993602439) := advance 672 6 18944 (18916783,1262820302621) (19076761,1265993602439) b672
abbrev b684 : C 684 (19236363,1269422975178) := advance 678 6 18944 (19076761,1265993602439) (19236363,1269422975178) b678
abbrev b690 : C 690 (19395917,1272417685107) := advance 684 6 19200 (19236363,1269422975178) (19395917,1272417685107) b684
abbrev b696 : C 696 (19555397,1275592994627) := advance 690 6 19200 (19395917,1272417685107) (19555397,1275592994627) b690
abbrev b702 : C 702 (19715201,1278598169491) := advance 696 6 19200 (19555397,1275592994627) (19715201,1278598169491) b696
abbrev b708 : C 708 (19874313,1281607488494) := advance 702 6 19456 (19715201,1278598169491) (19874313,1281607488494) b702
abbrev b714 : C 714 (20033666,1284900817494) := advance 708 6 19456 (19874313,1281607488494) (20033666,1284900817494) b708
abbrev b720 : C 720 (20193379,1287798533119) := advance 714 6 19456 (20033666,1284900817494) (20193379,1287798533119) b714
abbrev b726 : C 726 (20353040,1290455166500) := advance 720 6 19712 (20193379,1287798533119) (20353040,1290455166500) b720
abbrev b732 : C 732 (20512245,1293459306074) := advance 726 6 19712 (20353040,1290455166500) (20512245,1293459306074) b726
abbrev b738 : C 738 (20671131,1296157721566) := advance 732 6 19712 (20512245,1293459306074) (20671131,1296157721566) b732
abbrev b744 : C 744 (20830189,1299229777021) := advance 738 6 19968 (20671131,1296157721566) (20830189,1299229777021) b738
abbrev b750 : C 750 (20989093,1302199571660) := advance 744 6 19968 (20830189,1299229777021) (20989093,1302199571660) b744
abbrev b756 : C 756 (21147879,1305107476112) := advance 750 6 19968 (20989093,1302199571660) (21147879,1305107476112) b750
abbrev b762 : C 762 (21306726,1307930838549) := advance 756 6 20224 (21147879,1305107476112) (21306726,1307930838549) b756
abbrev b768 : C 768 (21465601,1310647135371) := advance 762 6 20224 (21306726,1307930838549) (21465601,1310647135371) b762
abbrev b774 : C 774 (21624392,1313535147297) := advance 768 6 20224 (21465601,1310647135371) (21624392,1313535147297) b768
abbrev b780 : C 780 (21783040,1316053417920) := advance 774 6 20224 (21624392,1313535147297) (21783040,1316053417920) b774
abbrev b786 : C 786 (21941628,1318808569692) := advance 780 6 20480 (21783040,1316053417920) (21941628,1318808569692) b780
abbrev b792 : C 792 (22100257,1321605820789) := advance 786 6 20480 (21941628,1318808569692) (22100257,1321605820789) b786
abbrev b798 : C 798 (22258722,1324201405908) := advance 792 6 20480 (22100257,1321605820789) (22258722,1324201405908) b792
abbrev b804 : C 804 (22416930,1326770404171) := advance 798 6 20736 (22258722,1324201405908) (22416930,1326770404171) b798
abbrev b810 : C 810 (22575549,1329583133214) := advance 804 6 20736 (22416930,1326770404171) (22575549,1329583133214) b804
abbrev b816 : C 816 (22733814,1332188860444) := advance 810 6 20736 (22575549,1329583133214) (22733814,1332188860444) b810
abbrev b822 : C 822 (22892064,1334721454244) := advance 816 6 20992 (22733814,1332188860444) (22892064,1334721454244) b816
abbrev b828 : C 828 (23050011,1337455304582) := advance 822 6 20992 (22892064,1334721454244) (23050011,1337455304582) b822
abbrev b834 : C 834 (23208165,1339954164023) := advance 828 6 20992 (23050011,1337455304582) (23208165,1339954164023) b828
abbrev b840 : C 840 (23366222,1342656507450) := advance 834 6 20992 (23208165,1339954164023) (23366222,1342656507450) b834
abbrev b846 : C 846 (23524697,1345212280099) := advance 840 6 21248 (23366222,1342656507450) (23524697,1345212280099) b840
abbrev b852 : C 852 (23682482,1347714480021) := advance 846 6 21248 (23524697,1345212280099) (23682482,1347714480021) b846
abbrev b858 : C 858 (23840447,1350495224888) := advance 852 6 21248 (23682482,1347714480021) (23840447,1350495224888) b852
abbrev b864 : C 864 (23998182,1352576606087) := advance 858 6 21504 (23840447,1350495224888) (23998182,1352576606087) b858
abbrev b870 : C 870 (24156113,1355273855220) := advance 864 6 21504 (23998182,1352576606087) (24156113,1355273855220) b864
abbrev b876 : C 876 (24313788,1357891411426) := advance 870 6 21504 (24156113,1355273855220) (24313788,1357891411426) b870
abbrev b882 : C 882 (24471357,1360184874721) := advance 876 6 21760 (24313788,1357891411426) (24471357,1360184874721) b876
abbrev b888 : C 888 (24629115,1362910360366) := advance 882 6 21760 (24471357,1360184874721) (24629115,1362910360366) b882
abbrev b894 : C 894 (24786914,1365060721205) := advance 888 6 21760 (24629115,1362910360366) (24786914,1365060721205) b888
abbrev b900 : C 900 (24944382,1367423180080) := advance 894 6 21760 (24786914,1365060721205) (24944382,1367423180080) b894
abbrev b906 : C 906 (25101563,1369901192629) := advance 900 6 22016 (24944382,1367423180080) (25101563,1369901192629) b900
abbrev b912 : C 912 (25259209,1372167641678) := advance 906 6 22016 (25101563,1369901192629) (25259209,1372167641678) b906
abbrev b918 : C 918 (25416744,1374676405382) := advance 912 6 22016 (25259209,1372167641678) (25416744,1374676405382) b912
abbrev b924 : C 924 (25574044,1376996469294) := advance 918 6 22016 (25416744,1374676405382) (25574044,1376996469294) b918
abbrev b930 : C 930 (25731239,1379048878956) := advance 924 6 22272 (25574044,1376996469294) (25731239,1379048878956) b924
abbrev b936 : C 936 (25888473,1381578985887) := advance 930 6 22272 (25731239,1379048878956) (25888473,1381578985887) b930
abbrev b942 : C 942 (26045622,1383709062008) := advance 936 6 22272 (25888473,1381578985887) (26045622,1383709062008) b936
abbrev b948 : C 948 (26202870,1385694679690) := advance 942 6 22528 (26045622,1383709062008) (26202870,1385694679690) b942
abbrev b954 : C 954 (26359777,1388007489960) := advance 948 6 22528 (26202870,1385694679690) (26359777,1388007489960) b948
abbrev b960 : C 960 (26516497,1390440406398) := advance 954 6 22528 (26359777,1388007489960) (26516497,1390440406398) b954
abbrev b966 : C 966 (26673369,1392489016385) := advance 960 6 22528 (26516497,1390440406398) (26673369,1392489016385) b960
abbrev b972 : C 972 (26830343,1394709940173) := advance 966 6 22784 (26673369,1392489016385) (26830343,1394709940173) b966
abbrev b978 : C 978 (26986890,1397024800802) := advance 972 6 22784 (26830343,1394709940173) (26986890,1397024800802) b972
abbrev b984 : C 984 (27143426,1399027891139) := advance 978 6 22784 (26986890,1397024800802) (27143426,1399027891139) b978
abbrev b990 : C 990 (27300523,1401069695078) := advance 984 6 22784 (27143426,1399027891139) (27300523,1401069695078) b984
abbrev b996 : C 996 (27457114,1403396991255) := advance 990 6 23040 (27300523,1401069695078) (27457114,1403396991255) b990
abbrev b1002 : C 1002 (27613891,1405407883873) := advance 996 6 23040 (27457114,1403396991255) (27613891,1405407883873) b996
abbrev b1008 : C 1008 (27770634,1407595885227) := advance 1002 6 23040 (27613891,1405407883873) (27770634,1407595885227) b1002
abbrev b1014 : C 1014 (27927148,1409601094898) := advance 1008 6 23296 (27770634,1407595885227) (27927148,1409601094898) b1008
abbrev b1020 : C 1020 (28083677,1411673532484) := advance 1014 6 23296 (27927148,1409601094898) (28083677,1411673532484) b1014
abbrev b1026 : C 1026 (28240437,1413870240307) := advance 1020 6 23296 (28083677,1411673532484) (28240437,1413870240307) b1020
abbrev b1032 : C 1032 (28396872,1416164339793) := advance 1026 6 23296 (28240437,1413870240307) (28396872,1416164339793) b1026
abbrev b1038 : C 1038 (28552987,1418271842269) := advance 1032 6 23552 (28396872,1416164339793) (28552987,1418271842269) b1032
abbrev b1044 : C 1044 (28709369,1420419652242) := advance 1038 6 23552 (28552987,1418271842269) (28709369,1420419652242) b1038
abbrev b1050 : C 1050 (28865895,1422665201736) := advance 1044 6 23552 (28709369,1420419652242) (28865895,1422665201736) b1044
abbrev b1056 : C 1056 (29022465,1424575802609) := advance 1050 6 23552 (28865895,1422665201736) (29022465,1424575802609) b1050
abbrev b1062 : C 1062 (29178542,1426700438631) := advance 1056 6 23808 (29022465,1424575802609) (29178542,1426700438631) b1056
abbrev b1068 : C 1068 (29334655,1428690460937) := advance 1062 6 23808 (29178542,1426700438631) (29334655,1428690460937) b1062
abbrev b1074 : C 1074 (29490859,1430779014852) := advance 1068 6 23808 (29334655,1428690460937) (29490859,1430779014852) b1068
abbrev b1080 : C 1080 (29646869,1432701444247) := advance 1074 6 23808 (29490859,1430779014852) (29646869,1432701444247) b1074
abbrev b1086 : C 1086 (29802939,1434514957777) := advance 1080 6 24064 (29646869,1432701444247) (29802939,1434514957777) b1080
abbrev b1092 : C 1092 (29958884,1436397452841) := advance 1086 6 24064 (29802939,1434514957777) (29958884,1436397452841) b1086
abbrev b1098 : C 1098 (30114856,1438260175036) := advance 1092 6 24064 (29958884,1436397452841) (30114856,1438260175036) b1092
abbrev b1104 : C 1104 (30270743,1440343766383) := advance 1098 6 24064 (30114856,1438260175036) (30270743,1440343766383) b1098
abbrev b1110 : C 1110 (30426683,1442347167611) := advance 1104 6 24320 (30270743,1440343766383) (30426683,1442347167611) b1104
abbrev b1116 : C 1116 (30582597,1444330047321) := advance 1110 6 24320 (30426683,1442347167611) (30582597,1444330047321) b1110
abbrev b1122 : C 1122 (30738144,1446169549313) := advance 1116 6 24320 (30582597,1444330047321) (30738144,1446169549313) b1116
abbrev b1128 : C 1128 (30894387,1448142173909) := advance 1122 6 24320 (30738144,1446169549313) (30894387,1448142173909) b1122
abbrev b1134 : C 1134 (31050110,1449938544185) := advance 1128 6 24576 (30894387,1448142173909) (31050110,1449938544185) b1128
abbrev b1140 : C 1140 (31206009,1451899653529) := advance 1134 6 24576 (31050110,1449938544185) (31206009,1451899653529) b1134
abbrev b1146 : C 1146 (31361526,1454089749186) := advance 1140 6 24576 (31206009,1451899653529) (31361526,1454089749186) b1140
abbrev b1152 : C 1152 (31517475,1456102648699) := advance 1146 6 24832 (31361526,1454089749186) (31517475,1456102648699) b1146
abbrev b1158 : C 1158 (31672869,1457872115724) := advance 1152 6 24832 (31517475,1456102648699) (31672869,1457872115724) b1152
abbrev b1164 : C 1164 (31828333,1459777766214) := advance 1158 6 24832 (31672869,1457872115724) (31828333,1459777766214) b1158
abbrev b1170 : C 1170 (31983979,1461469448391) := advance 1164 6 24832 (31828333,1459777766214) (31983979,1461469448391) b1164
abbrev b1176 : C 1176 (32139308,1463457783890) := advance 1170 6 24832 (31983979,1461469448391) (32139308,1463457783890) b1170
abbrev b1182 : C 1182 (32294495,1465229943428) := advance 1176 6 25088 (32139308,1463457783890) (32294495,1465229943428) b1176
abbrev b1188 : C 1188 (32449732,1467075423691) := advance 1182 6 25088 (32294495,1465229943428) (32449732,1467075423691) b1182
abbrev b1194 : C 1194 (32605027,1468702236762) := advance 1188 6 25088 (32449732,1467075423691) (32605027,1468702236762) b1188
abbrev b1200 : C 1200 (32760617,1470597990438) := advance 1194 6 25088 (32605027,1468702236762) (32760617,1470597990438) b1194
abbrev b1206 : C 1206 (32915839,1472371756319) := advance 1200 6 25344 (32760617,1470597990438) (32915839,1472371756319) b1200
abbrev b1212 : C 1212 (33070779,1474252620853) := advance 1206 6 25344 (32915839,1472371756319) (33070779,1474252620853) b1206
abbrev b1218 : C 1218 (33226144,1476109016785) := advance 1212 6 25344 (33070779,1474252620853) (33226144,1476109016785) b1212
abbrev b1224 : C 1224 (33381361,1477940960537) := advance 1218 6 25344 (33226144,1476109016785) (33381361,1477940960537) b1218
abbrev b1230 : C 1230 (33536049,1479446383885) := advance 1224 6 25600 (33381361,1477940960537) (33536049,1479446383885) b1224
abbrev b1236 : C 1236 (33691333,1481227878960) := advance 1230 6 25600 (33536049,1479446383885) (33691333,1481227878960) b1230
abbrev b1242 : C 1242 (33846479,1483085359272) := advance 1236 6 25600 (33691333,1481227878960) (33846479,1483085359272) b1236
abbrev b1248 : C 1248 (34001515,1484781759295) := advance 1242 6 25600 (33846479,1483085359272) (34001515,1484781759295) b1242
abbrev b1254 : C 1254 (34156402,1486554198486) := advance 1248 6 25856 (34001515,1484781759295) (34156402,1486554198486) b1248
abbrev b1260 : C 1260 (34311328,1488163259083) := advance 1254 6 25856 (34156402,1486554198486) (34311328,1488163259083) b1254
abbrev b1266 : C 1266 (34466410,1490020140930) := advance 1260 6 25856 (34311328,1488163259083) (34466410,1490020140930) b1260
abbrev b1272 : C 1272 (34621097,1491643894737) := advance 1266 6 25856 (34466410,1490020140930) (34621097,1491643894737) b1266
abbrev b1278 : C 1278 (34775755,1493518006043) := advance 1272 6 26112 (34621097,1491643894737) (34775755,1493518006043) b1272
abbrev b1284 : C 1284 (34930681,1495191421391) := advance 1278 6 26112 (34775755,1493518006043) (34930681,1495191421391) b1278
abbrev b1290 : C 1290 (35085147,1497012207953) := advance 1284 6 26112 (34930681,1495191421391) (35085147,1497012207953) b1284
abbrev b1296 : C 1296 (35239882,1498699822832) := advance 1290 6 26112 (35085147,1497012207953) (35239882,1498699822832) b1290
abbrev b1302 : C 1302 (35394263,1500466045720) := advance 1296 6 26368 (35239882,1498699822832) (35394263,1500466045720) b1296
abbrev b1308 : C 1308 (35549039,1502026684497) := advance 1302 6 26368 (35394263,1500466045720) (35549039,1502026684497) b1302
abbrev b1314 : C 1314 (35703756,1503772673669) := advance 1308 6 26368 (35549039,1502026684497) (35703756,1503772673669) b1308
abbrev b1320 : C 1320 (35858511,1505239988866) := advance 1314 6 26368 (35703756,1503772673669) (35858511,1505239988866) b1314
abbrev b1326 : C 1326 (36013027,1506965138264) := advance 1320 6 26368 (35858511,1505239988866) (36013027,1506965138264) b1320
abbrev b1332 : C 1332 (36167439,1508553120319) := advance 1326 6 26624 (36013027,1506965138264) (36167439,1508553120319) b1326
abbrev b1338 : C 1338 (36321959,1510220301117) := advance 1332 6 26624 (36167439,1508553120319) (36321959,1510220301117) b1332
abbrev b1344 : C 1344 (36476567,1511712879036) := advance 1338 6 26624 (36321959,1510220301117) (36476567,1511712879036) b1338
abbrev b1350 : C 1350 (36630781,1513613796816) := advance 1344 6 26624 (36476567,1511712879036) (36630781,1513613796816) b1344
abbrev b1356 : C 1356 (36785077,1515155870873) := advance 1350 6 26880 (36630781,1513613796816) (36785077,1515155870873) b1350
abbrev b1362 : C 1362 (36939488,1516741248857) := advance 1356 6 26880 (36785077,1515155870873) (36939488,1516741248857) b1356
abbrev b1368 : C 1368 (37093517,1518222282023) := advance 1362 6 26880 (36939488,1516741248857) (37093517,1518222282023) b1362
abbrev b1374 : C 1374 (37247710,1519671909575) := advance 1368 6 26880 (37093517,1518222282023) (37247710,1519671909575) b1368
abbrev b1380 : C 1380 (37402207,1521464244524) := advance 1374 6 27136 (37247710,1519671909575) (37402207,1521464244524) b1374
abbrev b1386 : C 1386 (37556319,1522888539644) := advance 1380 6 27136 (37402207,1521464244524) (37556319,1522888539644) b1380
abbrev b1392 : C 1392 (37710320,1524469536174) := advance 1386 6 27136 (37556319,1522888539644) (37710320,1524469536174) b1386
abbrev b1398 : C 1398 (37864344,1526056751251) := advance 1392 6 27136 (37710320,1524469536174) (37864344,1526056751251) b1392
abbrev b1404 : C 1404 (38018425,1527498600408) := advance 1398 6 27136 (37864344,1526056751251) (38018425,1527498600408) b1398
abbrev b1410 : C 1410 (38172396,1529136856746) := advance 1404 6 27392 (38018425,1527498600408) (38172396,1529136856746) b1404
abbrev b1416 : C 1416 (38326856,1530513597456) := advance 1410 6 27392 (38172396,1529136856746) (38326856,1530513597456) b1410
abbrev b1422 : C 1422 (38480565,1531934675656) := advance 1416 6 27392 (38326856,1530513597456) (38480565,1531934675656) b1416
abbrev b1428 : C 1428 (38634223,1533554071954) := advance 1422 6 27392 (38480565,1531934675656) (38634223,1533554071954) b1422
abbrev b1434 : C 1434 (38788079,1535334952602) := advance 1428 6 27648 (38634223,1533554071954) (38788079,1535334952602) b1428
abbrev b1440 : C 1440 (38941831,1536695468210) := advance 1434 6 27648 (38788079,1535334952602) (38941831,1536695468210) b1434
abbrev b1446 : C 1446 (39095837,1538412549764) := advance 1440 6 27648 (38941831,1536695468210) (39095837,1538412549764) b1440
abbrev b1452 : C 1452 (39249573,1539509242468) := advance 1446 6 27648 (39095837,1538412549764) (39249573,1539509242468) b1446
abbrev b1458 : C 1458 (39403311,1540964537049) := advance 1452 6 27904 (39249573,1539509242468) (39403311,1540964537049) b1452
abbrev b1464 : C 1464 (39556877,1542583270324) := advance 1458 6 27904 (39403311,1540964537049) (39556877,1542583270324) b1458
abbrev b1470 : C 1470 (39710887,1544208342202) := advance 1464 6 27904 (39556877,1542583270324) (39710887,1544208342202) b1464
abbrev b1476 : C 1476 (39864570,1545521492141) := advance 1470 6 27904 (39710887,1544208342202) (39864570,1545521492141) b1470
abbrev b1482 : C 1482 (40018119,1547159403089) := advance 1476 6 27904 (39864570,1545521492141) (40018119,1547159403089) b1476
abbrev b1488 : C 1488 (40171784,1548402722305) := advance 1482 6 28160 (40018119,1547159403089) (40171784,1548402722305) b1482
abbrev b1494 : C 1494 (40325632,1550012555440) := advance 1488 6 28160 (40171784,1548402722305) (40325632,1550012555440) b1488
abbrev b1500 : C 1500 (40479476,1551669601665) := advance 1494 6 28160 (40325632,1550012555440) (40479476,1551669601665) b1494
abbrev b1506 : C 1506 (40632970,1552967796117) := advance 1500 6 28160 (40479476,1551669601665) (40632970,1552967796117) b1500
abbrev b1512 : C 1512 (40786632,1554107661561) := advance 1506 6 28160 (40632970,1552967796117) (40786632,1554107661561) b1506
abbrev b1518 : C 1518 (40940109,1555333445428) := advance 1512 6 28416 (40786632,1554107661561) (40940109,1555333445428) b1512
abbrev b1524 : C 1524 (41093921,1556769038875) := advance 1518 6 28416 (40940109,1555333445428) (41093921,1556769038875) b1518
abbrev b1530 : C 1530 (41247176,1558498375622) := advance 1524 6 28416 (41093921,1556769038875) (41247176,1558498375622) b1524
abbrev b1536 : C 1536 (41400615,1559986251370) := advance 1530 6 28416 (41247176,1558498375622) (41400615,1559986251370) b1530
abbrev b1542 : C 1542 (41554117,1561604128796) := advance 1536 6 28672 (41400615,1559986251370) (41554117,1561604128796) b1536
abbrev b1548 : C 1548 (41707537,1562894762111) := advance 1542 6 28672 (41554117,1561604128796) (41707537,1562894762111) b1542
abbrev b1554 : C 1554 (41860768,1564357613248) := advance 1548 6 28672 (41707537,1562894762111) (41860768,1564357613248) b1548
abbrev b1560 : C 1560 (42014264,1565531983083) := advance 1554 6 28672 (41860768,1564357613248) (42014264,1565531983083) b1554
abbrev b1566 : C 1566 (42167556,1567005315202) := advance 1560 6 28672 (42014264,1565531983083) (42167556,1567005315202) b1560
abbrev b1572 : C 1572 (42320658,1568272638068) := advance 1566 6 28928 (42167556,1567005315202) (42320658,1568272638068) b1566
abbrev b1578 : C 1578 (42473739,1569968731949) := advance 1572 6 28928 (42320658,1568272638068) (42473739,1569968731949) b1572
abbrev b1584 : C 1584 (42626907,1571288046510) := advance 1578 6 28928 (42473739,1569968731949) (42626907,1571288046510) b1578
abbrev b1590 : C 1590 (42780146,1572483485286) := advance 1584 6 28928 (42626907,1571288046510) (42780146,1572483485286) b1584
abbrev b1596 : C 1596 (42933306,1573811943390) := advance 1590 6 28928 (42780146,1572483485286) (42933306,1573811943390) b1590
abbrev b1602 : C 1602 (43086409,1575231455605) := advance 1596 6 29184 (42933306,1573811943390) (43086409,1575231455605) b1596
abbrev b1608 : C 1608 (43239605,1576440365959) := advance 1602 6 29184 (43086409,1575231455605) (43239605,1576440365959) b1602
abbrev b1614 : C 1614 (43392620,1577696519125) := advance 1608 6 29184 (43239605,1576440365959) (43392620,1577696519125) b1608
abbrev b1620 : C 1620 (43545558,1579087602548) := advance 1614 6 29184 (43392620,1577696519125) (43545558,1579087602548) b1614
abbrev b1626 : C 1626 (43698471,1580396486806) := advance 1620 6 29440 (43545558,1579087602548) (43698471,1580396486806) b1620
abbrev b1632 : C 1632 (43851555,1581797446185) := advance 1626 6 29440 (43698471,1580396486806) (43851555,1581797446185) b1626
abbrev b1638 : C 1638 (44004535,1583335260527) := advance 1632 6 29440 (43851555,1581797446185) (44004535,1583335260527) b1632
abbrev b1644 : C 1644 (44156921,1584657826231) := advance 1638 6 29440 (44004535,1583335260527) (44156921,1584657826231) b1638
abbrev b1650 : C 1650 (44309961,1586029190987) := advance 1644 6 29440 (44156921,1584657826231) (44309961,1586029190987) b1644
abbrev b1656 : C 1656 (44462885,1587360738510) := advance 1650 6 29696 (44309961,1586029190987) (44462885,1587360738510) b1650
abbrev b1662 : C 1662 (44615667,1588741529825) := advance 1656 6 29696 (44462885,1587360738510) (44615667,1588741529825) b1656
abbrev b1668 : C 1668 (44768524,1589993384131) := advance 1662 6 29696 (44615667,1588741529825) (44768524,1589993384131) b1662
abbrev b1674 : C 1674 (44920997,1591204480643) := advance 1668 6 29696 (44768524,1589993384131) (44920997,1591204480643) b1668
abbrev b1680 : C 1680 (45073628,1592599477403) := advance 1674 6 29696 (44920997,1591204480643) (45073628,1592599477403) b1674
abbrev b1686 : C 1686 (45226425,1594089361247) := advance 1680 6 29952 (45073628,1592599477403) (45226425,1594089361247) b1680
abbrev b1692 : C 1692 (45378945,1595675088226) := advance 1686 6 29952 (45226425,1594089361247) (45378945,1595675088226) b1686
abbrev b1698 : C 1698 (45531654,1596811556614) := advance 1692 6 29952 (45378945,1595675088226) (45531654,1596811556614) b1692
abbrev b1704 : C 1704 (45684289,1597951649462) := advance 1698 6 29952 (45531654,1596811556614) (45684289,1597951649462) b1698
abbrev b1710 : C 1710 (45836708,1599324515654) := advance 1704 6 29952 (45684289,1597951649462) (45836708,1599324515654) b1704
abbrev b1716 : C 1716 (45989147,1600610034609) := advance 1710 6 30208 (45836708,1599324515654) (45989147,1600610034609) b1710
abbrev b1722 : C 1722 (46141580,1601715620372) := advance 1716 6 30208 (45989147,1600610034609) (46141580,1601715620372) b1716
abbrev b1728 : C 1728 (46294224,1602963461495) := advance 1722 6 30208 (46141580,1601715620372) (46294224,1602963461495) b1722
abbrev b1734 : C 1734 (46446925,1604540238194) := advance 1728 6 30208 (46294224,1602963461495) (46446925,1604540238194) b1728
abbrev b1740 : C 1740 (46599817,1605796466295) := advance 1734 6 30208 (46446925,1604540238194) (46599817,1605796466295) b1734
abbrev b1746 : C 1746 (46752319,1607196669236) := advance 1740 6 30464 (46599817,1605796466295) (46752319,1607196669236) b1740
abbrev b1752 : C 1752 (46904731,1608601869281) := advance 1746 6 30464 (46752319,1607196669236) (46904731,1608601869281) b1746
abbrev b1758 : C 1758 (47057386,1609870483488) := advance 1752 6 30464 (46904731,1608601869281) (47057386,1609870483488) b1752
abbrev b1764 : C 1764 (47209603,1610954520906) := advance 1758 6 30464 (47057386,1609870483488) (47209603,1610954520906) b1758
abbrev b1770 : C 1770 (47361829,1611805680564) := advance 1764 6 30464 (47209603,1610954520906) (47361829,1611805680564) b1764
abbrev b1776 : C 1776 (47513903,1613039303094) := advance 1770 6 30720 (47361829,1611805680564) (47513903,1613039303094) b1770
abbrev b1782 : C 1782 (47666339,1614562567854) := advance 1776 6 30720 (47513903,1613039303094) (47666339,1614562567854) b1776
abbrev b1788 : C 1788 (47818655,1615756309231) := advance 1782 6 30720 (47666339,1614562567854) (47818655,1615756309231) b1782
abbrev b1794 : C 1794 (47970636,1617001758334) := advance 1788 6 30720 (47818655,1615756309231) (47970636,1617001758334) b1788
abbrev b1800 : C 1800 (48122845,1617962822653) := advance 1794 6 30976 (47970636,1617001758334) (48122845,1617962822653) b1794
abbrev b1806 : C 1806 (48275029,1619264532115) := advance 1800 6 30976 (48122845,1617962822653) (48275029,1619264532115) b1800
abbrev b1812 : C 1812 (48427410,1620618333023) := advance 1806 6 30976 (48275029,1619264532115) (48427410,1620618333023) b1806
abbrev b1818 : C 1818 (48579475,1621637052858) := advance 1812 6 30976 (48427410,1620618333023) (48579475,1621637052858) b1812
abbrev b1824 : C 1824 (48731627,1622853559208) := advance 1818 6 30976 (48579475,1621637052858) (48731627,1622853559208) b1818
abbrev b1830 : C 1830 (48884072,1624073906971) := advance 1824 6 30976 (48731627,1622853559208) (48884072,1624073906971) b1824
abbrev b1836 : C 1836 (49036247,1625249013368) := advance 1830 6 31232 (48884072,1624073906971) (49036247,1625249013368) b1830
abbrev b1842 : C 1842 (49188385,1626428008279) := advance 1836 6 31232 (49036247,1625249013368) (49188385,1626428008279) b1836
abbrev b1848 : C 1848 (49340291,1627660074210) := advance 1842 6 31232 (49188385,1626428008279) (49340291,1627660074210) b1842
abbrev b1854 : C 1854 (49492418,1628846259299) := advance 1848 6 31232 (49340291,1627660074210) (49492418,1628846259299) b1848
abbrev b1860 : C 1860 (49644306,1629936880342) := advance 1854 6 31232 (49492418,1628846259299) (49644306,1629936880342) b1854
abbrev b1866 : C 1866 (49796060,1631080841893) := advance 1860 6 31488 (49644306,1629936880342) (49796060,1631080841893) b1860
abbrev b1872 : C 1872 (49947938,1632128361738) := advance 1866 6 31488 (49796060,1631080841893) (49947938,1632128361738) b1866
abbrev b1878 : C 1878 (50100095,1633328944245) := advance 1872 6 31488 (49947938,1632128361738) (50100095,1633328944245) b1872
abbrev b1884 : C 1884 (50252049,1634382926648) := advance 1878 6 31488 (50100095,1633328944245) (50252049,1634382926648) b1878
abbrev b1890 : C 1890 (50403908,1635540693154) := advance 1884 6 31488 (50252049,1634382926648) (50403908,1635540693154) b1884
abbrev b1896 : C 1896 (50555713,1636651251491) := advance 1890 6 31744 (50403908,1635540693154) (50555713,1636651251491) b1890
abbrev b1902 : C 1902 (50707668,1637916982229) := advance 1896 6 31744 (50555713,1636651251491) (50707668,1637916982229) b1896
abbrev b1908 : C 1908 (50859433,1639135635387) := advance 1902 6 31744 (50707668,1637916982229) (50859433,1639135635387) b1902
abbrev b1914 : C 1914 (51011083,1640357972872) := advance 1908 6 31744 (50859433,1639135635387) (51011083,1640357972872) b1908
abbrev b1920 : C 1920 (51162902,1641379748282) := advance 1914 6 31744 (51011083,1640357972872) (51162902,1641379748282) b1914
abbrev b1926 : C 1926 (51314755,1642712006739) := advance 1920 6 32000 (51162902,1641379748282) (51314755,1642712006739) b1920
abbrev b1932 : C 1932 (51466597,1643945397845) := advance 1926 6 32000 (51314755,1642712006739) (51466597,1643945397845) b1926
abbrev b1938 : C 1938 (51618385,1645182191633) := advance 1932 6 32000 (51466597,1643945397845) (51618385,1645182191633) b1932
abbrev b1944 : C 1944 (51770025,1646371478166) := advance 1938 6 32000 (51618385,1645182191633) (51770025,1646371478166) b1938
abbrev b1950 : C 1950 (51921628,1647460341218) := advance 1944 6 32000 (51770025,1646371478166) (51921628,1647460341218) b1944
abbrev b1956 : C 1956 (52073404,1648552201604) := advance 1950 6 32256 (51921628,1647460341218) (52073404,1648552201604) b1950
abbrev b1962 : C 1962 (52224825,1649751459485) := advance 1956 6 32256 (52073404,1648552201604) (52224825,1649751459485) b1956
abbrev b1968 : C 1968 (52376471,1651006872539) := advance 1962 6 32256 (52224825,1649751459485) (52376471,1651006872539) b1962
abbrev b1974 : C 1974 (52527856,1651950956710) := advance 1968 6 32256 (52376471,1651006872539) (52527856,1651950956710) b1968
abbrev b1980 : C 1980 (52679514,1653055763409) := advance 1974 6 32256 (52527856,1651950956710) (52679514,1653055763409) b1974
abbrev b1986 : C 1986 (52831128,1654216658346) := advance 1980 6 32512 (52679514,1653055763409) (52831128,1654216658346) b1980
abbrev b1992 : C 1992 (52982764,1655116239457) := advance 1986 6 32512 (52831128,1654216658346) (52982764,1655116239457) b1986
abbrev b1998 : C 1998 (53134008,1656177468955) := advance 1992 6 32512 (52982764,1655116239457) (53134008,1656177468955) b1992
abbrev b2004 : C 2004 (53285270,1657081983916) := advance 1998 6 32512 (53134008,1656177468955) (53285270,1657081983916) b1998
abbrev b2010 : C 2010 (53436716,1658416025056) := advance 2004 6 32512 (53285270,1657081983916) (53436716,1658416025056) b2004
abbrev b2016 : C 2016 (53587972,1659753722605) := advance 2010 6 32512 (53436716,1658416025056) (53587972,1659753722605) b2010
abbrev b2022 : C 2022 (53739319,1660880596778) := advance 2016 6 32768 (53587972,1659753722605) (53739319,1660880596778) b2016
abbrev b2028 : C 2028 (53890467,1661903156274) := advance 2022 6 32768 (53739319,1660880596778) (53890467,1661903156274) b2022
abbrev b2034 : C 2034 (54042251,1662928524630) := advance 2028 6 32768 (53890467,1661903156274) (54042251,1662928524630) b2028
abbrev b2040 : C 2040 (54193735,1664010954727) := advance 2034 6 32768 (54042251,1662928524630) (54193735,1664010954727) b2034
abbrev b2046 : C 2046 (54345168,1665096522291) := advance 2040 6 32768 (54193735,1664010954727) (54345168,1665096522291) b2040
abbrev b2052 : C 2052 (54496202,1666130884617) := advance 2046 6 33024 (54345168,1665096522291) (54496202,1666130884617) b2046
abbrev b2058 : C 2058 (54647333,1667058812617) := advance 2052 6 33024 (54496202,1666130884617) (54647333,1667058812617) b2052
abbrev b2064 : C 2064 (54798742,1668262913677) := advance 2058 6 33024 (54647333,1667058812617) (54798742,1668262913677) b2058
abbrev b2070 : C 2070 (54950185,1669415475633) := advance 2064 6 33024 (54798742,1668262913677) (54950185,1669415475633) b2064
abbrev b2076 : C 2076 (55101481,1670461094434) := advance 2070 6 33024 (54950185,1669415475633) (55101481,1670461094434) b2070
abbrev b2082 : C 2082 (55252553,1671344170329) := advance 2076 6 33280 (55101481,1670461094434) (55252553,1671344170329) b2076
abbrev b2088 : C 2088 (55403831,1672616792603) := advance 2082 6 33280 (55252553,1671344170329) (55403831,1672616792603) b2082
abbrev b2094 : C 2094 (55555062,1673560107104) := advance 2088 6 33280 (55403831,1672616792603) (55555062,1673560107104) b2088
abbrev b2100 : C 2100 (55706138,1674672721566) := advance 2094 6 33280 (55555062,1673560107104) (55706138,1674672721566) b2094
abbrev b2106 : C 2106 (55857402,1675844132593) := advance 2100 6 33280 (55706138,1674672721566) (55857402,1675844132593) b2100
abbrev b2112 : C 2112 (56008322,1676795049770) := advance 2106 6 33280 (55857402,1675844132593) (56008322,1676795049770) b2106
abbrev b2118 : C 2118 (56159538,1677748562056) := advance 2112 6 33536 (56008322,1676795049770) (56159538,1677748562056) b2112
abbrev b2124 : C 2124 (56310419,1678929382569) := advance 2118 6 33536 (56159538,1677748562056) (56310419,1678929382569) b2118
abbrev b2130 : C 2130 (56461444,1679775066272) := advance 2124 6 33536 (56310419,1678929382569) (56461444,1679775066272) b2124
abbrev b2136 : C 2136 (56612337,1680736495333) := advance 2130 6 33536 (56461444,1679775066272) (56612337,1680736495333) b2130
abbrev b2142 : C 2142 (56763401,1681870209920) := advance 2136 6 33536 (56612337,1680736495333) (56763401,1681870209920) b2136
abbrev b2148 : C 2148 (56914120,1682950270909) := advance 2142 6 33792 (56763401,1681870209920) (56914120,1682950270909) b2142
abbrev b2154 : C 2154 (57065063,1683748043315) := advance 2148 6 33792 (56914120,1682950270909) (57065063,1683748043315) b2148
abbrev b2160 : C 2160 (57215794,1684833715704) := advance 2154 6 33792 (57065063,1683748043315) (57215794,1684833715704) b2154
abbrev b2166 : C 2166 (57366269,1685979658850) := advance 2160 6 33792 (57215794,1684833715704) (57366269,1685979658850) b2160
abbrev b2172 : C 2172 (57517057,1687186002921) := advance 2166 6 33792 (57366269,1685979658850) (57517057,1687186002921) b2166
abbrev b2178 : C 2178 (57667686,1688049926429) := advance 2172 6 34048 (57517057,1687186002921) (57667686,1688049926429) b2172
abbrev b2184 : C 2184 (57818078,1689147258218) := advance 2178 6 34048 (57667686,1688049926429) (57818078,1689147258218) b2178
abbrev b2190 : C 2190 (57969014,1690362858752) := advance 2184 6 34048 (57818078,1689147258218) (57969014,1690362858752) b2184
abbrev b2196 : C 2196 (58119810,1691291490082) := advance 2190 6 34048 (57969014,1690362858752) (58119810,1691291490082) b2190
abbrev b2202 : C 2202 (58270956,1692629844788) := advance 2196 6 34048 (58119810,1691291490082) (58270956,1692629844788) b2196
abbrev b2208 : C 2208 (58421789,1693505280969) := advance 2202 6 34048 (58270956,1692629844788) (58421789,1693505280969) b2202
abbrev b2214 : C 2214 (58572182,1694616958092) := advance 2208 6 34304 (58421789,1693505280969) (58572182,1694616958092) b2208
abbrev b2220 : C 2220 (58723242,1695496886936) := advance 2214 6 34304 (58572182,1694616958092) (58723242,1695496886936) b2214
abbrev b2226 : C 2226 (58874045,1696731645241) := advance 2220 6 34304 (58723242,1695496886936) (58874045,1696731645241) b2220
abbrev b2232 : C 2232 (59024705,1697674875117) := advance 2226 6 34304 (58874045,1696731645241) (59024705,1697674875117) b2226
abbrev b2238 : C 2238 (59175406,1698620461394) := advance 2232 6 34304 (59024705,1697674875117) (59175406,1698620461394) b2232
abbrev b2244 : C 2244 (59326127,1699213125706) := advance 2238 6 34304 (59175406,1698620461394) (59326127,1699213125706) b2238
abbrev b2250 : C 2250 (59476703,1700282206565) := advance 2244 6 34560 (59326127,1699213125706) (59476703,1700282206565) b2244
abbrev b2256 : C 2256 (59626922,1701294753073) := advance 2250 6 34560 (59476703,1700282206565) (59626922,1701294753073) b2250
abbrev b2262 : C 2262 (59777301,1702011180451) := advance 2256 6 34560 (59626922,1701294753073) (59777301,1702011180451) b2256
abbrev b2268 : C 2268 (59928014,1703088439853) := advance 2262 6 34560 (59777301,1702011180451) (59928014,1703088439853) b2262
abbrev b2274 : C 2274 (60078307,1704048419643) := advance 2268 6 34560 (59928014,1703088439853) (60078307,1704048419643) b2268
abbrev b2280 : C 2280 (60228905,1705071063029) := advance 2274 6 34816 (60078307,1704048419643) (60228905,1705071063029) b2274
abbrev b2286 : C 2286 (60379578,1705855353234) := advance 2280 6 34816 (60228905,1705071063029) (60379578,1705855353234) b2280
abbrev b2292 : C 2292 (60529889,1706580973726) := advance 2286 6 34816 (60379578,1705855353234) (60529889,1706580973726) b2286
abbrev b2298 : C 2298 (60680091,1707611333404) := advance 2292 6 34816 (60529889,1706580973726) (60680091,1707611333404) b2292
abbrev b2304 : C 2304 (60830635,1708704943363) := advance 2298 6 34816 (60680091,1707611333404) (60830635,1708704943363) b2298
abbrev b2310 : C 2310 (60981085,1709679693112) := advance 2304 6 34816 (60830635,1708704943363) (60981085,1709679693112) b2304
abbrev b2316 : C 2316 (61131526,1710778612777) := advance 2310 6 35072 (60981085,1709679693112) (61131526,1710778612777) b2310
abbrev b2322 : C 2322 (61282015,1711819381983) := advance 2316 6 35072 (61131526,1710778612777) (61282015,1711819381983) b2316
abbrev b2328 : C 2328 (61432534,1712739704356) := advance 2322 6 35072 (61282015,1711819381983) (61432534,1712739704356) b2322
abbrev b2334 : C 2334 (61582658,1713785293019) := advance 2328 6 35072 (61432534,1712739704356) (61582658,1713785293019) b2328
abbrev b2340 : C 2340 (61732543,1714648472857) := advance 2334 6 35072 (61582658,1713785293019) (61732543,1714648472857) b2334
abbrev b2346 : C 2346 (61882820,1715699279561) := advance 2340 6 35072 (61732543,1714648472857) (61882820,1715699279561) b2340
abbrev b2352 : C 2352 (62033177,1716628725814) := advance 2346 6 35328 (61882820,1715699279561) (62033177,1716628725814) b2346
abbrev b2358 : C 2358 (62183552,1717187845551) := advance 2352 6 35328 (62033177,1716628725814) (62183552,1717187845551) b2352
abbrev b2364 : C 2364 (62333673,1718184013038) := advance 2358 6 35328 (62183552,1717187845551) (62333673,1718184013038) b2358
abbrev b2370 : C 2370 (62483650,1719120266030) := advance 2364 6 35328 (62333673,1718184013038) (62483650,1719120266030) b2364
abbrev b2376 : C 2376 (62633878,1720183965210) := advance 2370 6 35328 (62483650,1719120266030) (62633878,1720183965210) b2370
abbrev b2382 : C 2382 (62784318,1721187146618) := advance 2376 6 35584 (62633878,1720183965210) (62784318,1721187146618) b2376
abbrev b2388 : C 2388 (62934711,1722192859447) := advance 2382 6 35584 (62784318,1721187146618) (62934711,1722192859447) b2382
abbrev b2394 : C 2394 (63085042,1723138183991) := advance 2388 6 35584 (62934711,1722192859447) (63085042,1723138183991) b2388
abbrev b2400 : C 2400 (63234771,1724148670309) := advance 2394 6 35584 (63085042,1723138183991) (63234771,1724148670309) b2394
abbrev b2406 : C 2406 (63385042,1725035046269) := advance 2400 6 35584 (63234771,1724148670309) (63385042,1725035046269) b2400
abbrev b2412 : C 2412 (63535072,1725796633380) := advance 2406 6 35584 (63385042,1725035046269) (63535072,1725796633380) b2406
abbrev b2418 : C 2418 (63685373,1726750731059) := advance 2412 6 35840 (63535072,1725796633380) (63685373,1726750731059) b2412
abbrev b2424 : C 2424 (63835700,1727388404653) := advance 2418 6 35840 (63685373,1726750731059) (63835700,1727388404653) b2418
abbrev b2430 : C 2430 (63985723,1728219245845) := advance 2424 6 35840 (63835700,1727388404653) (63985723,1728219245845) b2424
abbrev b2436 : C 2436 (64135680,1729116225853) := advance 2430 6 35840 (63985723,1728219245845) (64135680,1729116225853) b2430
abbrev b2442 : C 2442 (64285853,1729758489810) := advance 2436 6 35840 (64135680,1729116225853) (64285853,1729758489810) b2436
abbrev b2448 : C 2448 (64435694,1730852721146) := advance 2442 6 35840 (64285853,1729758489810) (64435694,1730852721146) b2442
abbrev b2454 : C 2454 (64585709,1732013848340) := advance 2448 6 36096 (64435694,1730852721146) (64585709,1732013848340) b2448
abbrev b2460 : C 2460 (64735608,1733113170072) := advance 2454 6 36096 (64585709,1732013848340) (64735608,1733113170072) b2454
abbrev b2466 : C 2466 (64885793,1734085195604) := advance 2460 6 36096 (64735608,1733113170072) (64885793,1734085195604) b2460
abbrev b2472 : C 2472 (65035308,1734864908577) := advance 2466 6 36096 (64885793,1734085195604) (65035308,1734864908577) b2466
abbrev b2478 : C 2478 (65185069,1735776678816) := advance 2472 6 36096 (65035308,1734864908577) (65185069,1735776678816) b2472
abbrev b2484 : C 2484 (65335073,1736494608583) := advance 2478 6 36096 (65185069,1735776678816) (65335073,1736494608583) b2478
abbrev b2490 : C 2490 (65484916,1737410494720) := advance 2484 6 36352 (65335073,1736494608583) (65484916,1737410494720) b2484
abbrev b2496 : C 2496 (65635110,1738394124485) := advance 2490 6 36352 (65484916,1737410494720) (65635110,1738394124485) b2490
abbrev b2502 : C 2502 (65785107,1738985647859) := advance 2496 6 36352 (65635110,1738394124485) (65785107,1738985647859) b2496
abbrev b2508 : C 2508 (65934812,1739841923998) := advance 2502 6 36352 (65785107,1738985647859) (65934812,1739841923998) b2502
abbrev b2514 : C 2514 (66084380,1740700070325) := advance 2508 6 36352 (65934812,1739841923998) (66084380,1740700070325) b2508
abbrev b2520 : C 2520 (66234204,1741626097844) := advance 2514 6 36352 (66084380,1740700070325) (66234204,1741626097844) b2514
abbrev b2526 : C 2526 (66383719,1742289149044) := advance 2520 6 36608 (66234204,1741626097844) (66383719,1742289149044) b2520
abbrev b2532 : C 2532 (66533526,1743418989309) := advance 2526 6 36608 (66383719,1742289149044) (66533526,1743418989309) b2526
abbrev b2538 : C 2538 (66682993,1744418155315) := advance 2532 6 36608 (66533526,1743418989309) (66682993,1744418155315) b2532
abbrev b2544 : C 2544 (66832969,1745286108043) := advance 2538 6 36608 (66682993,1744418155315) (66832969,1745286108043) b2538
abbrev b2550 : C 2550 (66983002,1745888326772) := advance 2544 6 36608 (66832969,1745286108043) (66983002,1745888326772) b2544
abbrev b2556 : C 2556 (67132515,1746693141533) := advance 2550 6 36608 (66983002,1745888326772) (67132515,1746693141533) b2550
abbrev b2562 : C 2562 (67282592,1747634351624) := advance 2556 6 36864 (67132515,1746693141533) (67282592,1747634351624) b2556
abbrev b2568 : C 2568 (67431924,1748442964849) := advance 2562 6 36864 (67282592,1747634351624) (67431924,1748442964849) b2562
abbrev b2574 : C 2574 (67581875,1749455700129) := advance 2568 6 36864 (67431924,1748442964849) (67581875,1749455700129) b2568
abbrev b2580 : C 2580 (67731244,1750064746536) := advance 2574 6 36864 (67581875,1749455700129) (67731244,1750064746536) b2574
abbrev b2586 : C 2586 (67881317,1750810686169) := advance 2580 6 36864 (67731244,1750064746536) (67881317,1750810686169) b2580
abbrev b2592 : C 2592 (68030938,1751558226841) := advance 2586 6 37120 (67881317,1750810686169) (68030938,1751558226841) b2586
abbrev b2598 : C 2598 (68180588,1752579802137) := advance 2592 6 37120 (68030938,1751558226841) (68180588,1752579802137) b2592
abbrev b2604 : C 2604 (68330167,1753262356805) := advance 2598 6 37120 (68180588,1752579802137) (68330167,1753262356805) b2598
abbrev b2610 : C 2610 (68479634,1753946648147) := advance 2604 6 37120 (68330167,1753262356805) (68479634,1753946648147) b2604
abbrev b2616 : C 2616 (68629164,1754975110103) := advance 2610 6 37120 (68479634,1753946648147) (68629164,1754975110103) b2610
abbrev b2622 : C 2622 (68778448,1755731038636) := advance 2616 6 37120 (68629164,1754975110103) (68778448,1755731038636) b2616
abbrev b2628 : C 2628 (68927809,1756901673850) := advance 2622 6 37120 (68778448,1755731038636) (68927809,1756901673850) b2622
abbrev b2634 : C 2634 (69077199,1757661068969) := advance 2628 6 37376 (68927809,1756901673850) (69077199,1757661068969) b2628
abbrev b2640 : C 2640 (69226621,1758629396339) := advance 2634 6 37376 (69077199,1757661068969) (69226621,1758629396339) b2634
abbrev b2646 : C 2646 (69375973,1759599584108) := advance 2640 6 37376 (69226621,1758629396339) (69375973,1759599584108) b2640
abbrev b2652 : C 2652 (69525476,1760154888509) := advance 2646 6 37376 (69375973,1759599584108) (69525476,1760154888509) b2646
abbrev b2658 : C 2658 (69674985,1761129309533) := advance 2652 6 37376 (69525476,1760154888509) (69674985,1761129309533) b2652
abbrev b2664 : C 2664 (69824381,1761896686000) := advance 2658 6 37376 (69674985,1761129309533) (69824381,1761896686000) b2658
abbrev b2670 : C 2670 (69973728,1762665809884) := advance 2664 6 37632 (69824381,1761896686000) (69973728,1762665809884) b2664
abbrev b2676 : C 2676 (70122961,1763436183483) := advance 2670 6 37632 (69973728,1762665809884) (70122961,1763436183483) b2670
abbrev b2682 : C 2682 (70272036,1764489264522) := advance 2676 6 37632 (70122961,1763436183483) (70272036,1764489264522) b2676
abbrev b2688 : C 2688 (70421513,1765403869069) := advance 2682 6 37632 (70272036,1764489264522) (70421513,1765403869069) b2682
abbrev b2694 : C 2694 (70570574,1766108928848) := advance 2688 6 37632 (70421513,1765403869069) (70570574,1766108928848) b2688
abbrev b2700 : C 2700 (70720162,1767027409867) := advance 2694 6 37632 (70570574,1766108928848) (70720162,1767027409867) b2694
abbrev b2706 : C 2706 (70869412,1768018491956) := advance 2700 6 37888 (70720162,1767027409867) (70869412,1768018491956) b2700
abbrev b2712 : C 2712 (71018789,1768728012231) := advance 2706 6 37888 (70869412,1768018491956) (71018789,1768728012231) b2706
abbrev b2718 : C 2718 (71167952,1769439128638) := advance 2712 6 37888 (71018789,1768728012231) (71167952,1769439128638) b2712
abbrev b2724 : C 2724 (71317117,1770294204909) := advance 2718 6 37888 (71167952,1769439128638) (71317117,1770294204909) b2718
abbrev b2730 : C 2730 (71466451,1771222413679) := advance 2724 6 37888 (71317117,1770294204909) (71466451,1771222413679) b2724
abbrev b2736 : C 2736 (71615530,1772080943468) := advance 2730 6 37888 (71466451,1771222413679) (71615530,1772080943468) b2730
abbrev b2742 : C 2742 (71764791,1773084670755) := advance 2736 6 38144 (71615530,1772080943468) (71764791,1773084670755) b2736
abbrev b2748 : C 2748 (71913787,1773946765066) := advance 2742 6 38144 (71764791,1773084670755) (71913787,1773946765066) b2742
abbrev b2754 : C 2754 (72062993,1774810557331) := advance 2748 6 38144 (71913787,1773946765066) (72062993,1774810557331) b2748
abbrev b2760 : C 2760 (72212236,1775748470135) := advance 2754 6 38144 (72062993,1774810557331) (72212236,1775748470135) b2754
abbrev b2766 : C 2766 (72361506,1776832793624) := advance 2760 6 38144 (72212236,1775748470135) (72361506,1776832793624) b2760
abbrev b2772 : C 2772 (72510296,1777412453827) := advance 2766 6 38144 (72361506,1776832793624) (72510296,1777412453827) b2766
abbrev b2778 : C 2778 (72659526,1778138316407) := advance 2772 6 38400 (72510296,1777412453827) (72659526,1778138316407) b2772
abbrev b2784 : C 2784 (72808830,1778938285900) := advance 2778 6 38400 (72659526,1778138316407) (72808830,1778938285900) b2778
abbrev b2790 : C 2790 (72957850,1779885912177) := advance 2784 6 38400 (72808830,1778938285900) (72957850,1779885912177) b2784
abbrev b2796 : C 2796 (73106900,1780835422946) := advance 2790 6 38400 (72957850,1779885912177) (73106900,1780835422946) b2790
abbrev b2802 : C 2802 (73255716,1781713744081) := advance 2796 6 38400 (73106900,1780835422946) (73255716,1781713744081) b2796
abbrev b2808 : C 2808 (73404622,1782593610682) := advance 2802 6 38400 (73255716,1781713744081) (73404622,1782593610682) b2802
abbrev b2814 : C 2814 (73553690,1783181499646) := advance 2808 6 38656 (73404622,1782593610682) (73553690,1783181499646) b2808
abbrev b2820 : C 2820 (73703198,1783991513556) := advance 2814 6 38656 (73553690,1783181499646) (73703198,1783991513556) b2814
abbrev b2826 : C 2826 (73851989,1784655601872) := advance 2820 6 38656 (73703198,1783991513556) (73851989,1784655601872) b2820
abbrev b2832 : C 2832 (74000842,1785468895239) := advance 2826 6 38656 (73851989,1784655601872) (74000842,1785468895239) b2826
abbrev b2838 : C 2838 (74150164,1786283840562) := advance 2832 6 38656 (74000842,1785468895239) (74150164,1786283840562) b2832
abbrev b2844 : C 2844 (74299294,1786951959298) := advance 2838 6 38656 (74150164,1786283840562) (74299294,1786951959298) b2838
abbrev b2850 : C 2850 (74448351,1787695903456) := advance 2844 6 38656 (74299294,1786951959298) (74448351,1787695903456) b2844
abbrev b2856 : C 2856 (74597481,1788366756662) := advance 2850 6 38912 (74448351,1787695903456) (74597481,1788366756662) b2850
abbrev b2862 : C 2862 (74746268,1789412190451) := advance 2856 6 38912 (74597481,1788366756662) (74746268,1789412190451) b2856
abbrev b2868 : C 2868 (74894861,1790385039164) := advance 2862 6 38912 (74746268,1789412190451) (74894861,1790385039164) b2862
abbrev b2874 : C 2874 (75044055,1791209767966) := advance 2868 6 38912 (74894861,1790385039164) (75044055,1791209767966) b2868
abbrev b2880 : C 2880 (75192790,1791735822706) := advance 2874 6 38912 (75044055,1791209767966) (75192790,1791735822706) b2874
abbrev b2886 : C 2886 (75341351,1792337962651) := advance 2880 6 38912 (75192790,1791735822706) (75341351,1792337962651) b2880
abbrev b2892 : C 2892 (75490182,1793167634381) := advance 2886 6 39168 (75341351,1792337962651) (75490182,1793167634381) b2886
abbrev b2898 : C 2898 (75639182,1793998818786) := advance 2892 6 39168 (75490182,1793167634381) (75639182,1793998818786) b2892
abbrev b2904 : C 2904 (75787918,1794756018944) := advance 2898 6 39168 (75639182,1793998818786) (75787918,1794756018944) b2898
abbrev b2910 : C 2910 (75936619,1795742446596) := advance 2904 6 39168 (75787918,1794756018944) (75936619,1795742446596) b2904
abbrev b2916 : C 2916 (76085543,1796274535378) := advance 2910 6 39168 (75936619,1795742446596) (76085543,1796274535378) b2910
abbrev b2922 : C 2922 (76234336,1796960018914) := advance 2916 6 39168 (76085543,1796274535378) (76234336,1796960018914) b2916
abbrev b2928 : C 2928 (76383042,1797723124545) := advance 2922 6 39424 (76234336,1796960018914) (76383042,1797723124545) b2922
abbrev b2934 : C 2934 (76531629,1798564286964) := advance 2928 6 39424 (76383042,1797723124545) (76531629,1798564286964) b2928
abbrev b2940 : C 2940 (76680229,1799406977986) := advance 2934 6 39424 (76531629,1798564286964) (76680229,1799406977986) b2934
abbrev b2946 : C 2946 (76828863,1800174621947) := advance 2940 6 39424 (76680229,1799406977986) (76828863,1800174621947) b2940
abbrev b2952 : C 2952 (76977821,1800866663486) := advance 2946 6 39424 (76828863,1800174621947) (76977821,1800866663486) b2946
abbrev b2958 : C 2958 (77126585,1801714305219) := advance 2952 6 39424 (76977821,1800866663486) (77126585,1801714305219) b2952
abbrev b2964 : C 2964 (77275224,1802409107184) := advance 2958 6 39424 (77126585,1801714305219) (77275224,1802409107184) b2958
abbrev b2970 : C 2970 (77423816,1803337418646) := advance 2964 6 39680 (77275224,1802409107184) (77423816,1803337418646) b2964
abbrev b2976 : C 2976 (77572469,1803647350638) := advance 2970 6 39680 (77423816,1803337418646) (77572469,1803647350638) b2970
abbrev b2982 : C 2982 (77720502,1804501451866) := advance 2976 6 39680 (77572469,1803647350638) (77720502,1804501451866) b2976
abbrev b2988 : C 2988 (77868967,1805279572457) := advance 2982 6 39680 (77720502,1804501451866) (77868967,1805279572457) b2982
abbrev b2994 : C 2994 (78017652,1805903092278) := advance 2988 6 39680 (77868967,1805279572457) (78017652,1805903092278) b2988
abbrev b3000 : C 3000 (78165954,1806684054114) := advance 2994 6 39680 (78017652,1805903092278) (78165954,1806684054114) b2994
abbrev b3006 : C 3006 (78314604,1807466586991) := advance 3000 6 39936 (78165954,1806684054114) (78314604,1807466586991) b3000
abbrev b3012 : C 3012 (78463411,1808328967145) := advance 3006 6 39936 (78314604,1807466586991) (78463411,1808328967145) b3006
abbrev b3018 : C 3018 (78611956,1808957420423) := advance 3012 6 39936 (78463411,1808328967145) (78611956,1808957420423) b3012
abbrev b3024 : C 3024 (78760498,1809823036631) := advance 3018 6 39936 (78611956,1808957420423) (78760498,1809823036631) b3018
abbrev b3030 : C 3030 (78909123,1810690370934) := advance 3024 6 39936 (78760498,1809823036631) (78909123,1810690370934) b3024
abbrev b3036 : C 3036 (79057519,1811559068991) := advance 3030 6 39936 (78909123,1810690370934) (79057519,1811559068991) b3030
abbrev b3042 : C 3042 (79205778,1812350350870) := advance 3036 6 40192 (79057519,1811559068991) (79205778,1812350350870) b3036
abbrev b3048 : C 3048 (79354415,1813143191150) := advance 3042 6 40192 (79205778,1812350350870) (79354415,1813143191150) b3042
abbrev b3054 : C 3054 (79502776,1813778617767) := advance 3048 6 40192 (79354415,1813143191150) (79502776,1813778617767) b3048
abbrev b3060 : C 3060 (79651298,1814494889872) := advance 3054 6 40192 (79502776,1813778617767) (79651298,1814494889872) b3054
abbrev b3066 : C 3066 (79799819,1815212511779) := advance 3060 6 40192 (79651298,1814494889872) (79799819,1815212511779) b3060
abbrev b3072 : C 3072 (79947890,1815851509524) := advance 3066 6 40192 (79799819,1815212511779) (79947890,1815851509524) b3066
abbrev b3078 : C 3078 (80096195,1816331591705) := advance 3072 6 40192 (79947890,1815851509524) (80096195,1816331591705) b3072
abbrev b3084 : C 3084 (80244551,1816972945311) := advance 3078 6 40448 (80096195,1816331591705) (80244551,1816972945311) b3078
abbrev b3090 : C 3090 (80392656,1817776073454) := advance 3084 6 40448 (80244551,1816972945311) (80392656,1817776073454) b3084
abbrev b3096 : C 3096 (80541259,1818419956658) := advance 3090 6 40448 (80392656,1817776073454) (80541259,1818419956658) b3090
abbrev b3102 : C 3102 (80689515,1819145475739) := advance 3096 6 40448 (80541259,1818419956658) (80689515,1819145475739) b3096
abbrev b3108 : C 3108 (80837808,1819710722508) := advance 3102 6 40448 (80689515,1819145475739) (80837808,1819710722508) b3102
abbrev b3114 : C 3114 (80986152,1820681694139) := advance 3108 6 40448 (80837808,1819710722508) (80986152,1820681694139) b3108
abbrev b3120 : C 3120 (81134795,1821492240734) := advance 3114 6 40448 (80986152,1820681694139) (81134795,1821492240734) b3114
abbrev b3126 : C 3126 (81283032,1822141897656) := advance 3120 6 40704 (81134795,1821492240734) (81283032,1822141897656) b3120
abbrev b3132 : C 3132 (81431437,1823118358403) := advance 3126 6 40704 (81283032,1822141897656) (81431437,1823118358403) b3126
abbrev b3138 : C 3138 (81579346,1823688958003) := advance 3132 6 40704 (81431437,1823118358403) (81579346,1823688958003) b3132
abbrev b3144 : C 3144 (81727589,1824505534942) := advance 3138 6 40704 (81579346,1823688958003) (81727589,1824505534942) b3138
abbrev b3150 : C 3150 (81875791,1825160111415) := advance 3144 6 40704 (81727589,1824505534942) (81875791,1825160111415) b3144
abbrev b3156 : C 3156 (82023630,1825979764902) := advance 3150 6 40704 (81875791,1825160111415) (82023630,1825979764902) b3150
abbrev b3162 : C 3162 (82171798,1826636524386) := advance 3156 6 40960 (82023630,1825979764902) (82171798,1826636524386) b3156
abbrev b3168 : C 3168 (82319859,1827212184044) := advance 3162 6 40960 (82171798,1826636524386) (82319859,1827212184044) b3162
abbrev b3174 : C 3174 (82468086,1828118434074) := advance 3168 6 40960 (82319859,1827212184044) (82468086,1828118434074) b3168
abbrev b3180 : C 3180 (82616326,1829026512875) := advance 3174 6 40960 (82468086,1828118434074) (82616326,1829026512875) b3174
abbrev b3186 : C 3186 (82764353,1829688052472) := advance 3180 6 40960 (82616326,1829026512875) (82764353,1829688052472) b3180
abbrev b3192 : C 3192 (82912447,1830351042669) := advance 3186 6 40960 (82764353,1829688052472) (82912447,1830351042669) b3186
abbrev b3198 : C 3198 (83060467,1831264103777) := advance 3192 6 40960 (82912447,1830351042669) (83060467,1831264103777) b3192
abbrev b3204 : C 3204 (83208770,1831762950916) := advance 3198 6 41216 (83060467,1831264103777) (83208770,1831762950916) b3198
abbrev b3210 : C 3210 (83356771,1832429163128) := advance 3204 6 41216 (83208770,1831762950916) (83356771,1832429163128) b3204
abbrev b3216 : C 3216 (83504804,1833263507785) := advance 3210 6 41216 (83356771,1832429163128) (83504804,1833263507785) b3210
abbrev b3222 : C 3222 (83653182,1834099267835) := advance 3216 6 41216 (83504804,1833263507785) (83653182,1834099267835) b3216
abbrev b3228 : C 3228 (83801238,1834685413141) := advance 3222 6 41216 (83653182,1834099267835) (83801238,1834685413141) b3222
abbrev b3234 : C 3234 (83949125,1835272533924) := advance 3228 6 41216 (83801238,1834685413141) (83949125,1835272533924) b3228
abbrev b3240 : C 3240 (84097210,1835860663463) := advance 3234 6 41216 (83949125,1835272533924) (84097210,1835860663463) b3234
abbrev b3246 : C 3246 (84245092,1836449731791) := advance 3240 6 41472 (84097210,1835860663463) (84245092,1836449731791) b3240
abbrev b3252 : C 3252 (84393077,1837208716627) := advance 3246 6 41472 (84245092,1836449731791) (84393077,1837208716627) b3246
abbrev b3258 : C 3258 (84541295,1837884480447) := advance 3252 6 41472 (84393077,1837208716627) (84541295,1837884480447) b3252
abbrev b3264 : C 3264 (84689485,1838646147291) := advance 3258 6 41472 (84541295,1837884480447) (84689485,1838646147291) b3258
abbrev b3270 : C 3270 (84837134,1839409189212) := advance 3264 6 41472 (84689485,1838646147291) (84837134,1839409189212) b3264
abbrev b3276 : C 3276 (84985328,1840088563661) := advance 3270 6 41472 (84837134,1839409189212) (84985328,1840088563661) b3270
abbrev b3282 : C 3282 (85133395,1840939288949) := advance 3276 6 41728 (84985328,1840088563661) (85133395,1840939288949) b3276
abbrev b3288 : C 3288 (85281257,1841450489174) := advance 3282 6 41728 (85133395,1840939288949) (85281257,1841450489174) b3282
abbrev b3294 : C 3294 (85429268,1842304016208) := advance 3288 6 41728 (85281257,1841450489174) (85429268,1842304016208) b3288
abbrev b3300 : C 3300 (85576877,1843073597107) := advance 3294 6 41728 (85429268,1842304016208) (85576877,1843073597107) b3294
abbrev b3306 : C 3306 (85724663,1843416155180) := advance 3300 6 41728 (85576877,1843073597107) (85724663,1843416155180) b3300
abbrev b3312 : C 3312 (85872214,1844359828362) := advance 3306 6 41728 (85724663,1843416155180) (85872214,1844359828362) b3306
abbrev b3318 : C 3318 (86020163,1844961517362) := advance 3312 6 41728 (85872214,1844359828362) (86020163,1844961517362) b3312
abbrev b3324 : C 3324 (86168039,1845219876937) := advance 3318 6 41984 (86020163,1844961517362) (86168039,1845219876937) b3318
abbrev b3330 : C 3330 (86316000,1845909854299) := advance 3324 6 41984 (86168039,1845219876937) (86316000,1845909854299) b3324
abbrev b3336 : C 3336 (86463502,1846687344232) := advance 3330 6 41984 (86316000,1845909854299) (86463502,1846687344232) b3330
abbrev b3342 : C 3342 (86611529,1847379697760) := advance 3336 6 41984 (86463502,1846687344232) (86611529,1847379697760) b3336
abbrev b3348 : C 3348 (86759407,1848159851124) := advance 3342 6 41984 (86611529,1847379697760) (86759407,1848159851124) b3342
abbrev b3354 : C 3354 (86907073,1848854591898) := advance 3348 6 41984 (86759407,1848159851124) (86907073,1848854591898) b3348
abbrev b3360 : C 3360 (87054876,1849550417203) := advance 3354 6 41984 (86907073,1848854591898) (87054876,1849550417203) b3354
abbrev b3366 : C 3366 (87202651,1850073268840) := advance 3360 6 42240 (87054876,1849550417203) (87202651,1850073268840) b3360
abbrev b3372 : C 3372 (87350414,1850684158513) := advance 3366 6 42240 (87202651,1850073268840) (87350414,1850684158513) b3366
abbrev b3378 : C 3378 (87498072,1851383539935) := advance 3372 6 42240 (87350414,1850684158513) (87498072,1851383539935) b3372
abbrev b3384 : C 3384 (87645606,1852084084674) := advance 3378 6 42240 (87498072,1851383539935) (87645606,1852084084674) b3378
abbrev b3390 : C 3390 (87793427,1852610284031) := advance 3384 6 42240 (87645606,1852084084674) (87793427,1852610284031) b3384
abbrev b3396 : C 3396 (87941345,1853225246496) := advance 3390 6 42240 (87793427,1852610284031) (87941345,1853225246496) b3390
abbrev b3402 : C 3402 (88088909,1853841491466) := advance 3396 6 42240 (87941345,1853225246496) (88088909,1853841491466) b3396
abbrev b3408 : C 3408 (88236549,1854635011775) := advance 3402 6 42496 (88088909,1853841491466) (88236549,1854635011775) b3402
abbrev b3414 : C 3414 (88384229,1855165041952) := advance 3408 6 42496 (88236549,1854635011775) (88384229,1855165041952) b3408
abbrev b3420 : C 3420 (88532050,1855695757011) := advance 3414 6 42496 (88384229,1855165041952) (88532050,1855695757011) b3414
abbrev b3426 : C 3426 (88679835,1856404537342) := advance 3420 6 42496 (88532050,1855695757011) (88679835,1856404537342) b3420
abbrev b3432 : C 3432 (88827711,1856937041095) := advance 3426 6 42496 (88679835,1856404537342) (88827711,1856937041095) b3426
abbrev b3438 : C 3438 (88975264,1857470426237) := advance 3432 6 42496 (88827711,1856937041095) (88975264,1857470426237) b3432
abbrev b3444 : C 3444 (89122689,1858360880746) := advance 3438 6 42496 (88975264,1857470426237) (89122689,1858360880746) b3438
abbrev b3450 : C 3450 (89270323,1858806816746) := advance 3444 6 42752 (89122689,1858360880746) (89270323,1858806816746) b3444
abbrev b3456 : C 3456 (89417812,1859700401430) := advance 3450 6 42752 (89270323,1858806816746) (89417812,1859700401430) b3450
abbrev b3462 : C 3462 (89565293,1860058438726) := advance 3456 6 42752 (89417812,1859700401430) (89565293,1860058438726) b3456
abbrev b3468 : C 3468 (89712814,1860686131734) := advance 3462 6 42752 (89565293,1860058438726) (89712814,1860686131734) b3462
abbrev b3474 : C 3474 (89860126,1861314692542) := advance 3468 6 42752 (89712814,1860686131734) (89860126,1861314692542) b3468
abbrev b3480 : C 3480 (90007740,1861944238399) := advance 3474 6 42752 (89860126,1861314692542) (90007740,1861944238399) b3474
abbrev b3486 : C 3486 (90155142,1862664905163) := advance 3480 6 42752 (90007740,1861944238399) (90155142,1862664905163) b3480
abbrev b3492 : C 3492 (90302636,1863296590267) := advance 3486 6 43008 (90155142,1862664905163) (90302636,1863296590267) b3486
abbrev b3498 : C 3498 (90450319,1864019525088) := advance 3492 6 43008 (90302636,1863296590267) (90450319,1864019525088) b3492
abbrev b3504 : C 3504 (90597785,1864924940710) := advance 3498 6 43008 (90450319,1864019525088) (90597785,1864924940710) b3498
abbrev b3510 : C 3510 (90745092,1865287563670) := advance 3504 6 43008 (90597785,1864924940710) (90745092,1865287563670) b3504
abbrev b3516 : C 3516 (90892643,1865923384126) := advance 3510 6 43008 (90745092,1865287563670) (90892643,1865923384126) b3510
abbrev b3522 : C 3522 (91040045,1866287466332) := advance 3516 6 43008 (90892643,1865923384126) (91040045,1866287466332) b3516
abbrev b3528 : C 3528 (91187194,1867107425961) := advance 3522 6 43264 (91040045,1866287466332) (91187194,1867107425961) b3522
abbrev b3534 : C 3534 (91334594,1867837649489) := advance 3528 6 43264 (91187194,1867107425961) (91334594,1867837649489) b3528
abbrev b3540 : C 3540 (91482101,1868477537261) := advance 3534 6 43264 (91334594,1867837649489) (91482101,1868477537261) b3534
abbrev b3546 : C 3546 (91629537,1869301537721) := advance 3540 6 43264 (91482101,1868477537261) (91629537,1869301537721) b3540
abbrev b3552 : C 3552 (91776671,1869943280810) := advance 3546 6 43264 (91629537,1869301537721) (91776671,1869943280810) b3546
abbrev b3558 : C 3558 (91924085,1870310567541) := advance 3552 6 43264 (91776671,1869943280810) (91924085,1870310567541) b3552
abbrev b3564 : C 3564 (92071268,1871138659603) := advance 3558 6 43264 (91924085,1870310567541) (92071268,1871138659603) b3558
abbrev b3570 : C 3570 (92218549,1871507263164) := advance 3564 6 43264 (92071268,1871138659603) (92218549,1871507263164) b3564
abbrev b3576 : C 3576 (92365952,1872337967600) := advance 3570 6 43400 (92218549,1871507263164) (92365952,1872337967600) b3570
abbrev b3582 : C 3582 (92513285,1872984971721) := advance 3576 6 43400 (92365952,1872337967600) (92513285,1872984971721) b3576
abbrev b3588 : C 3588 (92660550,1873447959986) := advance 3582 6 43400 (92513285,1872984971721) (92660550,1873447959986) b3582
abbrev b3593 : C 3593 (92783135,1873911571695) := advance 3588 5 43400 (92660550,1873447959986) (92783135,1873911571695) b3588
end Band

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H3 :=
  Band.finish Band.b17 Band.b3593
