import FormalConjectures.ErdosProblems.«1142»

namespace E1142
open Erdos1142

private def iMask (L : List ℕ) : ℕ := L.foldr (fun r m => (1 <<< r) ||| m) 0
private def rMask (d p k : ℕ) : ℕ :=
  iMask ((List.range p).filter fun r => (List.range k).any fun e => ((2 * r + 1) * d) % p == (2 ^ (e + 1)) % p)
private def pMask (p m : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => let e := pMask p m t; e ||| (e <<< (p * 2 ^ t))
private def cMask (d top : ℕ) (rules : List (ℕ × ℕ)) : ℕ :=
  rules.foldr (fun (p, k) m => pMask p (rMask d p k) (top.log2 + 1 - p.log2) ||| m) 0
private def allCov (m lo hi : ℕ) : Prop := (m >>> lo) &&& ((1 <<< (hi + 1 - lo)) - 1) = (1 <<< (hi + 1 - lo)) - 1
private instance (m lo hi : ℕ) : Decidable (allCov m lo hi) := by unfold allCov; infer_instance
private def mkB (k : ℕ) (ps qs : List ℕ) : List (ℕ × ℕ) := ps.map (·, k) ++ qs.map (·, k + 1)

private def b0 := mkB 6 [11, 13, 7, 17] []
private def b1 := mkB 9 [13, 19, 17, 23, 29, 37, 41, 43, 47] [7]
private def b2 := mkB 11 [19, 23, 17, 29, 37, 41, 43, 47, 53, 59, 61, 67, 31, 71, 79, 83, 89, 73, 97, 101, 103, 107, 109, 113, 131, 137, 139] [7]
private def b3 := mkB 17 [29, 23, 37, 41, 47, 43, 53, 59, 61, 67, 71, 79, 83, 97, 101, 103, 31, 107] [17, 7]
private def b4 := mkB 27 [37, 53, 47, 41, 59, 61, 67, 71, 79, 43, 83, 97, 101, 103, 107, 109, 113] [23, 17, 7]
private def b5 := mkB 35 [53, 59, 61, 67, 71, 47, 41, 79, 83, 97, 101, 103, 107, 43, 109, 131, 137, 139, 113, 149, 157] [23, 17, 7]

private lemma iMask_ok {L : List ℕ} {r : ℕ} (h : (iMask L).testBit r = true) : r ∈ L := by
  induction L with
  | nil => simp [iMask] at h
  | cons x xs ih =>
    change ((1 <<< x) ||| iMask xs).testBit r = true at h
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun e => e ▸ List.mem_cons_self) fun hxs => List.mem_cons_of_mem _ (ih hxs)

private lemma pMask_ok (p m : ℕ) (hm : ∀ r, m.testBit r = true → r < p) :
    ∀ t k, (pMask p m t).testBit k = true → m.testBit (k % p) = true
  | 0, k, h => by change m.testBit k = true at h; simpa only [Nat.mod_eq_of_lt (hm k h)] using h
  | t + 1, k, h => by
    simp only [pMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact pMask_ok p m hm t k h
    · have hk : k % p = (k - p * 2 ^ t) % p := by conv_lhs => rw [← Nat.sub_add_cancel hle]; exact Nat.add_mul_mod_self_left ..
      exact hk ▸ pMask_ok p m hm t _ h

private lemma not_prop {n p e : ℕ} (hp : 1 < p) (he : 0 < e) (hl : 2 ^ e + p < n) (hm : n % p = 2 ^ e % p) : ¬Erdos1142Prop n := fun h => by
  rcases (h.2 e he (by omega)).eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)) with h | h <;> omega

private lemma allCov_ok {m lo hi k : ℕ} (h : allCov m lo hi) (hlo : lo ≤ k) (hhi : k ≤ hi) : m.testBit k = true := by
  have h' := congrArg (·.testBit (k - lo)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at h'
  have hm : k - lo < hi + 1 - lo := by omega
  simpa only [hm, decide_true, Bool.and_true, Nat.add_sub_of_le hlo] using h'

private lemma cMask_ok {d top start m : ℕ} {rules : List (ℕ × ℕ)} (hs : start ≤ (2 * m + 1) * d)
    (hr : ∀ r ∈ rules, 1 < r.1 ∧ 2 ^ r.2 + r.1 < start) (hb : (cMask d top rules).testBit m = true) :
    ¬Erdos1142Prop ((2 * m + 1) * d) := by
  induction rules with
  | nil => simp [cMask] at hb
  | cons r rs ih =>
    obtain ⟨p, k⟩ := r
    change (pMask p (rMask d p k) (top.log2 + 1 - p.log2) ||| cMask d top rs).testBit m = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h | h
    · have hm := pMask_ok p (rMask d p k) (fun r hr => List.mem_range.mp (List.mem_filter.mp (iMask_ok hr)).1) _ _ h
      obtain ⟨i, hi, hres⟩ := List.any_eq_true.mp (List.mem_filter.mp (iMask_ok hm)).2
      obtain ⟨hp, hpk⟩ : 1 < p ∧ 2 ^ k + p < start := hr (p, k) List.mem_cons_self
      have hpw : (2 : ℕ) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (List.mem_range.mp hi))
      refine not_prop hp (Nat.succ_pos i) (by omega) ?_
      have hmod : m % p ≡ m [MOD p] := Nat.mod_mod m p
      exact (((hmod.mul_left 2).add_right 1).mul_right d).symm.trans (beq_iff_eq.mp hres)
    · exact ih (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) h

private lemma crit_dvd {n p : ℕ} (h : Erdos1142Prop n) (hp : 1 < p) (hb : 2 ^ (p - 1) + p < n)
    (hc : (List.range p).all (fun r => r == 0 || (List.range (p - 1)).any fun e => r == 2 ^ (e + 1) % p) = true) : p ∣ n := by
  by_contra hnd
  have hz : (n % p == 0) = false := beq_false_of_ne fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
  have hres := List.all_eq_true.mp hc (n % p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [hz, Bool.false_or] at hres
  obtain ⟨e, he, hres⟩ := List.any_eq_true.mp hres
  have hpw : (2 : ℕ) ^ (e + 1) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (List.mem_range.mp he))
  exact not_prop hp (Nat.succ_pos e) (by omega) (beq_iff_eq.mp hres) h

private lemma band_ok {n d start stop lo hi : ℕ} {rules : List (ℕ × ℕ)} (hs : start ≤ n) (ht : n ≤ stop)
    (hn : n % 2 = 1) (hd : d ∣ n) (ho : d % 2 = 1) (hl : (2 * lo - 1) * d < start) (hu : stop < (2 * hi + 3) * d)
    (hr : ∀ r ∈ rules, 1 < r.1 ∧ 2 ^ r.2 + r.1 < start) (hc : allCov (cMask d hi rules) lo hi) : ¬Erdos1142Prop n := by
  obtain ⟨a, ha⟩ := hd
  have hao : a % 2 = 1 := by simpa only [ha, Nat.mul_mod, ho, one_mul, Nat.mod_mod] using hn
  let m := a / 2
  have hrep : n = (2 * m + 1) * d := by have : a = 2 * m + 1 := (by omega); rw [ha, this, Nat.mul_comm]
  have hlo : lo ≤ m := by by_contra hb; have := Nat.mul_le_mul_right d (show 2 * m + 1 ≤ 2 * lo - 1 by omega); omega
  have hhi : m ≤ hi := by by_contra hb; have := Nat.mul_le_mul_right d (show 2 * hi + 3 ≤ 2 * m + 1 by omega); omega
  rw [hrep] at hs ⊢; exact cMask_ok hs hr (allCov_ok hc hlo hhi)

private def exs : List ℕ := [4, 7, 15, 21, 45, 75, 105]
private def smMask : ℕ := iMask ((List.range 106).filter fun n =>
  exs.contains n || (List.range 6).any fun e => (n == 2 ^ (e + 1) + 1) ||
    [2, 3, 5, 7].any fun p => decide (2 ^ (e + 1) + p < n) && (n % p == 2 ^ (e + 1) % p))

set_option maxHeartbeats 600000 in
private lemma classify {n : ℕ} (hn : n ≤ 2 ^ 44) (h : Erdos1142Prop n) : n ∈ exs := by
  by_cases hsm : n < 106
  · have hck : allCov smMask 3 105 := by decide +kernel
    have hm := (List.mem_filter.mp (iMask_ok (allCov_ok hck (show 3 ≤ n from h.1) (by omega)))).2
    rcases Bool.or_eq_true .. |>.mp hm with hg | hb
    · simpa using hg
    · obtain ⟨e, _, he⟩ := List.any_eq_true.mp hb
      rcases Bool.or_eq_true .. |>.mp he with he | he
      · have heq := beq_iff_eq.mp he; have hp := h.2 (e + 1) (Nat.succ_pos e) (by omega)
        rw [show n - 2 ^ (e + 1) = 1 by omega] at hp; simp at hp
      · obtain ⟨p, hp, he⟩ := List.any_eq_true.mp he
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
        exact (not_prop ((show ∀ q ∈ ([2, 3, 5, 7] : List ℕ), 1 < q by decide) p hp) (Nat.succ_pos e) he.1 he.2 h).elim
  exfalso
  have ho : n % 2 = 1 := by
    have hp := h.2 1 (by decide) (by simpa using h.1)
    have := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 (by omega); simp only [pow_one] at this; omega
  have hl : 106 ≤ n := Nat.le_of_not_lt hsm
  have h15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (crit_dvd (p := 3) h (by decide) (by omega) (by decide +kernel)) (crit_dvd (p := 5) h (by decide) (by omega) (by decide +kernel))
  have step {d p stop start lo hi : ℕ} {rules : List (ℕ × ℕ)} (hd : d ∣ n) (hs : start ≤ n)
      (ho' : d % 2 = 1) (hl' : (2 * lo - 1) * d < start) (hu' : stop < (2 * hi + 3) * d)
      (hr : ∀ r ∈ rules, 1 < r.1 ∧ 2 ^ r.2 + r.1 < start) (hc : allCov (cMask d hi rules) lo hi)
      (hp : 1 < p) (hcp : Nat.Coprime d p) (hb : 2 ^ (p - 1) + p ≤ stop)
      (hcov : (List.range p).all (fun r => r == 0 || (List.range (p - 1)).any fun e => r == 2 ^ (e + 1) % p) = true) :
      stop < n ∧ d * p ∣ n := by
    have hgt : stop < n := by by_contra hle; exact band_ok hs (Nat.le_of_not_lt hle) ho hd ho' hl' hu' hr hc h
    exact ⟨hgt, hcp.mul_dvd_of_dvd_of_dvd hd (crit_dvd h hp (by omega) hcov)⟩
  have h1035 : 1035 < n := by
    by_contra hle; rcases lt_trichotomy n 465 with hlt | rfl | hgt
    · exact band_ok (start := 106) (stop := 464) (lo := 4) (hi := 14) (rules := b0) hl (by omega) ho h15 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h
    · exact not_prop (p := 11) (e := 8) (by decide) (by decide) (by decide) (by decide) h
    · exact band_ok (start := 466) (stop := 1035) (lo := 16) (hi := 34) (rules := b0) hgt (by omega) ho h15 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h
  have h165 : 165 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h15 (crit_dvd (p := 11) h (by decide) (by omega) (by decide +kernel))
  obtain ⟨h1, d1⟩ := step (p := 11 + 2) (start := 1036) (stop := 4109) (lo := 3) (hi := 11) (rules := b1) h165 h1035 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨h2, d2⟩ := step (p := 19) (start := 4110) (stop := 262163) (lo := 1) (hi := 60) (rules := b2) d1 h1 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨h3, d3⟩ := step (p := 29) (start := 262164) (stop := 268435485) (lo := 3) (hi := 3292) (rules := b3) d2 h2 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨h4, d4⟩ := step (p := 37) (start := 268435486) (stop := 68719476773) (lo := 114) (hi := 29071) (rules := b4) d3 h3 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  exact band_ok (start := 68719476774) (lo := 786) (hi := 201144) (rules := b5) h4 hn ho d4 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h

end E1142

theorem OMA.solution : type_of% @Erdos1142.erdos_1142.variants.mientka_weitzenkamp := by
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hn, h⟩ => by simpa [E1142.exs] using E1142.classify hn h, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals refine ⟨by decide, ?_⟩; first | exact Erdos1142.erdos_1142.test_4 | exact Erdos1142.erdos_1142.test_7 | exact Erdos1142.erdos_1142.test_15 | exact Erdos1142.erdos_1142.test_21 | exact Erdos1142.erdos_1142.test_45 | exact Erdos1142.erdos_1142.test_75 | exact Erdos1142.erdos_1142.test_105
