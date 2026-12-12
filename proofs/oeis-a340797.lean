/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Aryan-Poonacha (upstream commit e9b655fc5b060378483c1bae84031c90b8a77601).
Proof from @perturbedmuffin (PR #225653, commit bf266a5adbc6bddc40f3a2a0e69bbb3bc16aa9a8).
Source: https://github.com/lefttosolve2/open-math-agents/blob/bf266a5adbc6bddc40f3a2a0e69bbb3bc16aa9a8/proofs/oeis-a340797.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a340797
import Mathlib

/-! A340797: the highly composite numbers from 240 to 2095133040 are records for Brazilian divisors

The statement is finite. A branch and bound search over prime factorizations (`chk`, proved sound in
`chk_sound`) certifies, for each pair of consecutive highly composite numbers `a < b`, that every
`m < b` has at most `tau a` divisors; this gives the list of all 69 records of `tau` up to
`2095133040`. The same search with the certified non-Brazilian numbers `1, 2, 3, 4, 5, 6, 9` bounds the
number of Brazilian divisors of every `m` below each highly composite number `h ≥ 240`, and the
classification of the non-Brazilian divisors of `h` (`1`, `6`, primes other than `7` and `13`, squares
of primes) gives the matching lower bound for `h` itself. -/
namespace OMA.A340797

open OMA.S_oeis_a340797

/-- `lg p f x`: how many times `x` can be divided by `p` before it drops below `p` (fuel `f`). -/
def lg (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x < p then 0 else lg p f (x / p) + 1

/-- The number of elements of `S` that divide `n`. -/
def cnt (S : List ℕ) (n : ℕ) : ℕ := S.countP (fun d => n % d == 0)

/-- Branch and bound: `chk S Lb budget ps x n0 mult` certifies `mult * tau m ≤ budget + cnt S (n0 * m)`
for every `m ≤ x` whose prime factors lie in `ps` or are at least `Lb`. -/
def chk (S : List ℕ) (Lb budget : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], x, n0, mult => decide (mult * 2 ^ lg Lb 40 x ≤ budget + cnt S n0)
  | p :: ps, x, n0, mult =>
      decide (mult * 2 ^ lg p 40 x ≤ budget + cnt S n0) ||
        (List.range (lg p 40 x + 1)).all fun e =>
          chk S Lb budget ps (x / p ^ e) (n0 * p ^ e) (mult * (e + 1))

lemma tau_prime_mul_le {q n : ℕ} (hq : q.Prime) (hn : 0 < n) : tau (q * n) ≤ 2 * tau n := by
  unfold tau
  have hsub : (q * n).divisors ⊆ n.divisors ∪ n.divisors.image (q * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    by_cases hqd : q ∣ d
    · right
      obtain ⟨d', rfl⟩ := hqd
      refine ⟨d', ?_, rfl⟩
      rw [Nat.mem_divisors]
      exact ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp hd.1, hn.ne'⟩
    · left
      exact ⟨Nat.Coprime.dvd_of_dvd_mul_left ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm hd.1, hn.ne'⟩
  calc (q * n).divisors.card ≤ (n.divisors ∪ n.divisors.image (q * ·)).card := Finset.card_le_card hsub
    _ ≤ n.divisors.card + (n.divisors.image (q * ·)).card := Finset.card_union_le _ _
    _ ≤ n.divisors.card + n.divisors.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * n.divisors.card := by ring

lemma tau_le_pow_lg (p : ℕ) (hp : 2 ≤ p) : ∀ (f x m : ℕ), 0 < m → m ≤ x → x < p ^ f →
    (∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) → tau m ≤ 2 ^ lg p f x := by
  intro f
  induction f with
  | zero =>
    intro x m hm hmx hx
    simp at hx
    omega
  | succ f ih =>
    intro x m hm hmx hx hq
    by_cases h1 : m = 1
    · subst h1
      have : tau 1 = 1 := by simp [tau]
      rw [this]
      exact Nat.one_le_two_pow
    · obtain ⟨q, hqp, hqd⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m := ⟨m.minFac, Nat.minFac_prime h1, Nat.minFac_dvd m⟩
      obtain ⟨m', rfl⟩ := hqd
      have hpq : p ≤ q := hq q hqp (Dvd.intro _ rfl)
      have hm' : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have hqm : q ≤ q * m' := Nat.le_mul_of_pos_right _ hm'
      have hxp : ¬ x < p := by omega
      have hlg : lg p (f + 1) x = lg p f (x / p) + 1 := by simp [lg, hxp]
      have hm'le : m' ≤ x / p := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc m' * p ≤ m' * q := Nat.mul_le_mul_left _ hpq
          _ = q * m' := Nat.mul_comm _ _
          _ ≤ x := hmx
      have hxf : x / p < p ^ f := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ']
        exact hx
      have ih' := ih (x / p) m' hm' hm'le hxf (fun r hr hrd => hq r hr (Dvd.dvd.mul_left hrd q))
      rw [hlg, pow_succ]
      calc tau (q * m') ≤ 2 * tau m' := tau_prime_mul_le hqp hm'
        _ ≤ 2 * 2 ^ lg p f (x / p) := Nat.mul_le_mul_left _ ih'
        _ = 2 ^ lg p f (x / p) * 2 := Nat.mul_comm _ _

lemma le_lg (p : ℕ) (hp : 2 ≤ p) : ∀ (f x e : ℕ), p ^ e ≤ x → x < p ^ f → e ≤ lg p f x := by
  intro f
  induction f with
  | zero =>
    intro x e h1 h2
    simp at h2
    have : 0 < p ^ e := Nat.pow_pos (by omega)
    omega
  | succ f ih =>
    intro x e h1 h2
    cases e with
    | zero => exact Nat.zero_le _
    | succ e =>
      have hpe : p ≤ p ^ (e + 1) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hxp : ¬ x < p := by omega
      have hlg : lg p (f + 1) x = lg p f (x / p) + 1 := by simp [lg, hxp]
      rw [hlg]
      have h3 : p ^ e ≤ x / p := by
        rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]
        exact h1
      have h4 : x / p < p ^ f := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ']
        exact h2
      have := ih (x / p) e h3 h4
      omega

lemma tau_pow_mul {p e m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) : tau (p ^ e * m) = (e + 1) * tau m := by
  unfold tau
  rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)),
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma cnt_mono (S : List ℕ) (a b : ℕ) : cnt S a ≤ cnt S (a * b) := by
  unfold cnt
  apply List.countP_mono_left
  intro d _ hd
  simp only [beq_iff_eq] at hd ⊢
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hd) b)

theorem chk_sound (S : List ℕ) (Lb budget : ℕ) (hL : 2 ≤ Lb) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime ∧ p < Lb) →
    ∀ x n0 mult : ℕ, chk S Lb budget ps x n0 mult = true → x < 2 ^ 40 →
    ∀ m : ℕ, 0 < m → m ≤ x → (∀ q : ℕ, q.Prime → q ∣ m → q ∈ ps ∨ Lb ≤ q) →
      mult * tau m ≤ budget + cnt S (n0 * m) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ x n0 mult hc hx m hm hmx hq
    simp only [chk, decide_eq_true_eq] at hc
    have h1 : tau m ≤ 2 ^ lg Lb 40 x :=
      tau_le_pow_lg Lb hL 40 x m hm hmx (lt_of_lt_of_le hx (Nat.pow_le_pow_left hL 40))
        (fun q hqp hqd => by
          rcases hq q hqp hqd with h | h
          · simp at h
          · exact h)
    calc mult * tau m ≤ mult * 2 ^ lg Lb 40 x := Nat.mul_le_mul_left _ h1
      _ ≤ budget + cnt S n0 := hc
      _ ≤ budget + cnt S (n0 * m) := Nat.add_le_add_left (cnt_mono S n0 m) _
  | cons p ps ih =>
    intro hsorted hprime x n0 mult hc hx m hm hmx hq
    have hp : p.Prime := (hprime p (by simp)).1
    have hpL : p < Lb := (hprime p (by simp)).2
    rw [List.pairwise_cons] at hsorted
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    rcases hc with hc | hc
    · have hge : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q := by
        intro q hqp hqd
        rcases hq q hqp hqd with h | h
        · rcases List.mem_cons.mp h with h | h
          · omega
          · exact (hsorted.1 q h).le
        · omega
      have h1 := tau_le_pow_lg p hp.two_le 40 x m hm hmx
        (lt_of_lt_of_le hx (Nat.pow_le_pow_left hp.two_le 40)) hge
      calc mult * tau m ≤ mult * 2 ^ lg p 40 x := Nat.mul_le_mul_left _ h1
        _ ≤ budget + cnt S n0 := hc
        _ ≤ budget + cnt S (n0 * m) := Nat.add_le_add_left (cnt_mono S n0 m) _
    · obtain ⟨e, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
      have hm' : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have hpe : p ^ e ≤ x := le_trans (Nat.le_mul_of_pos_right _ hm') hmx
      have he : e ≤ lg p 40 x :=
        le_lg p hp.two_le 40 x e hpe (lt_of_lt_of_le hx (Nat.pow_le_pow_left hp.two_le 40))
      have hce := hc e (by omega)
      have hm'x : m' ≤ x / p ^ e := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos), Nat.mul_comm]
        exact hmx
      have key := ih hsorted.2 (fun q hq' => hprime q (List.mem_cons_of_mem _ hq')) (x / p ^ e)
        (n0 * p ^ e) (mult * (e + 1)) hce (lt_of_le_of_lt (Nat.div_le_self _ _) hx) m' hm' hm'x
        (by
          intro q hqp hqd
          rcases hq q hqp (Dvd.dvd.mul_left hqd _) with h | h
          · rcases List.mem_cons.mp h with h | h
            · subst h
              exact absurd hqd hpm'
            · exact Or.inl h
          · exact Or.inr h)
      rw [tau_pow_mul hp hpm']
      calc mult * ((e + 1) * tau m') = mult * (e + 1) * tau m' := by ring
        _ ≤ budget + cnt S (n0 * p ^ e * m') := key
        _ = budget + cnt S (n0 * (p ^ e * m')) := by rw [Nat.mul_assoc]

lemma card_add_le {α : Type} [DecidableEq α] (D A T : Finset α) (hA : A ⊆ D) (hT : T ⊆ D)
    (hd : Disjoint A T) : A.card + T.card ≤ D.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset hA hT)

lemma bc_add_cnt_le (S : List ℕ) (hS : S.Nodup) (hnb : ∀ d ∈ S, ¬ Brazilian d) (m : ℕ) (hm : 0 < m) :
    brazilCount m + cnt S m ≤ tau m := by
  classical
  have h1 : cnt S m = ((S.filter (fun d => m % d == 0)).toFinset).card := by
    rw [List.toFinset_card_of_nodup (hS.filter _)]
    simp [cnt, List.countP_eq_length_filter]
  rw [h1]
  unfold brazilCount tau
  refine card_add_le _ _ _ (Finset.filter_subset _ _) ?_ ?_
  · intro d hd
    simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hd
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mod_eq_zero hd.2, hm.ne'⟩
  · rw [Finset.disjoint_left]
    intro d hdA hdT
    simp only [List.mem_toFinset, List.mem_filter] at hdT
    exact hnb d hdT.1 (Finset.mem_filter.mp hdA).2

/-- The number `∏ p ^ e` described by a factorization list. -/
def bld : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: l => pe.1 ^ pe.2 * bld l

/-- The number of divisors `∏ (e + 1)` read off a factorization list. -/
def tauL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: l => (pe.2 + 1) * tauL l

lemma prime_dvd_bld : ∀ (l : List (ℕ × ℕ)), (∀ pe ∈ l, pe.1.Prime) → ∀ q : ℕ, q.Prime → q ∣ bld l →
    q ∈ l.map Prod.fst
  | [], _, q, hq, h => by
      simp only [bld, Nat.dvd_one] at h
      exact absurd h hq.ne_one
  | pe :: l, hl, q, hq, h => by
      simp only [bld] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq (hl pe (by simp))).mp (hq.dvd_of_dvd_pow h)
        simp [this]
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr (prime_dvd_bld l (fun pe' h' => hl pe' (List.mem_cons_of_mem _ h')) q hq h)

lemma tau_bld : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise (· < ·) → (∀ pe ∈ l, pe.1.Prime) →
    tau (bld l) = tauL l
  | [], _, _ => by simp [bld, tauL, tau]
  | pe :: l, hs, hl => by
      simp only [List.map_cons, List.pairwise_cons] at hs
      have hp := hl pe (by simp)
      have hl' : ∀ pe' ∈ l, pe'.1.Prime := fun pe' h' => hl pe' (List.mem_cons_of_mem _ h')
      have hnd : ¬ pe.1 ∣ bld l := fun h =>
        lt_irrefl _ (hs.1 _ (prime_dvd_bld l hl' pe.1 hp h))
      simp only [bld, tauL]
      rw [tau_pow_mul hp hnd, tau_bld l hs.2 hl']

lemma bld_pos : ∀ (l : List (ℕ × ℕ)), (∀ pe ∈ l, pe.1.Prime) → 0 < bld l
  | [], _ => by simp [bld]
  | pe :: l, hl => by
      simp only [bld]
      exact Nat.mul_pos (Nat.pow_pos (hl pe (by simp)).pos)
        (bld_pos l (fun pe' h' => hl pe' (List.mem_cons_of_mem _ h')))

lemma braz_mul {a c : ℕ} (ha : 2 ≤ a) (hc : a + 2 ≤ c) : Brazilian (a * c) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  have hlt : b < a * (b + 1) := by nlinarith
  refine ⟨⟨b, hlt⟩, by show 2 ≤ b; omega, by show b + 1 < a * (b + 1); nlinarith, ?_⟩
  show (Nat.digits b (a * (b + 1))).Pairwise (· = ·)
  have h1 : a * (b + 1) = a + b * a := by ring
  rw [h1, Nat.digits_add b (by omega) a a (by omega) (Or.inl (by omega)),
    Nat.digits_of_lt b a (by omega) (by omega)]
  simp

lemma braz_of_composite (d : ℕ) (h1 : 1 < d) (hnp : ¬ d.Prime) (hsq : ∀ p : ℕ, p.Prime → d ≠ p ^ 2)
    (h6 : d ≠ 6) : Brazilian d := by
  obtain ⟨p, c, hp, rfl, hmin⟩ : ∃ p c : ℕ, p.Prime ∧ d = p * c ∧ ∀ k : ℕ, 2 ≤ k → k ∣ d → p ≤ k :=
    ⟨d.minFac, d / d.minFac, Nat.minFac_prime (by omega), (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm,
      fun k hk hkd => Nat.minFac_le_of_dvd hk hkd⟩
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c
      · simp at h1
      · simp at hnp
        exact absurd hp hnp
    · exact h
  have hpc : p ≤ c := hmin c hc2 (Dvd.intro_left p rfl)
  have hne : c ≠ p := by
    rintro rfl
    exact hsq c hp (by ring)
  have hne2 : c ≠ p + 1 := by
    rintro rfl
    rcases hp.eq_two_or_odd' with h2 | ⟨k, hk⟩
    · subst h2
      exact h6 rfl
    · have h2d : 2 ∣ p * (p + 1) := Dvd.dvd.mul_left ⟨k + 1, by omega⟩ p
      have := hmin 2 (le_refl 2) h2d
      have := hp.two_le
      omega
  exact braz_mul hp.two_le (by omega)

lemma braz7 : Brazilian 7 := by
  unfold Brazilian
  decide

lemma braz13 : Brazilian 13 := by
  unfold Brazilian
  decide

/-- Certified non-Brazilian numbers used in the upper bounds. -/
def SS : List ℕ := [1, 2, 3, 4, 5, 6, 9]

lemma SS_nb : ∀ d ∈ SS, ¬ Brazilian d := by
  unfold Brazilian SS
  decide

/-- Candidates for the non-Brazilian divisors of `bld l`. -/
def cand (l : List (ℕ × ℕ)) : List ℕ := 1 :: 6 :: (l.map Prod.fst ++ l.map (fun pe => pe.1 ^ 2))

/-- An upper bound for the number of non-Brazilian divisors of `bld l`. -/
def nbK (l : List (ℕ × ℕ)) : ℕ :=
  ((cand l).filter (fun c => bld l % c == 0 && c != 7 && c != 13)).length

lemma tau_le_bc_add (l : List (ℕ × ℕ)) (hl : ∀ pe ∈ l, pe.1.Prime) :
    tau (bld l) ≤ brazilCount (bld l) + nbK l := by
  classical
  have hpos := bld_pos l hl
  unfold brazilCount tau nbK
  refine le_trans (Finset.card_le_card (t := Finset.filter Brazilian (bld l).divisors ∪
    ((cand l).filter (fun c => bld l % c == 0 && c != 7 && c != 13)).toFinset) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (List.toFinset_card_le _) _))
  intro d hd
  rw [Finset.mem_union]
  by_cases hb : Brazilian d
  · exact Or.inl (Finset.mem_filter.mpr ⟨hd, hb⟩)
  · right
    rw [Nat.mem_divisors] at hd
    have hd7 : d ≠ 7 := fun h => hb (h ▸ braz7)
    have hd13 : d ≠ 13 := fun h => hb (h ▸ braz13)
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨?_, ⟨Nat.mod_eq_zero_of_dvd hd.1, hd7⟩, hd13⟩
    simp only [cand, List.mem_cons, List.mem_append, List.mem_map]
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases hd6 : d = 6
    · exact Or.inr (Or.inl hd6)
    right; right
    by_cases hdp : d.Prime
    · left
      have := prime_dvd_bld l hl d hdp hd.1
      rwa [List.mem_map] at this
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ d = p ^ 2
    · right
      obtain ⟨p, hp, rfl⟩ := hsq
      have := prime_dvd_bld l hl p hp (Dvd.dvd.trans (Dvd.intro_left (p ^ 1) (by ring)) hd.1)
      rw [List.mem_map] at this
      obtain ⟨pe, hpe, rfl⟩ := this
      exact ⟨pe, hpe, rfl⟩
    · exfalso
      have hd0 : d ≠ 0 := fun h => by
        subst h
        simp at hd
      exact hb (braz_of_composite d (by omega) hdp (fun p hp h => hsq ⟨p, hp, h⟩) hd6)

/-- The primes handled by branching; every other prime is at least `23`. -/
def PR : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

lemma PR_sorted : PR.Pairwise (· < ·) := by
  unfold PR
  decide

lemma PR_prime : ∀ p ∈ PR, p.Prime ∧ p < 23 := by
  intro p hp
  simp only [PR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma small_prime (q : ℕ) (hq : q.Prime) : q ∈ PR ∨ 23 ≤ q := by
  rcases Nat.lt_or_ge q 23 with h | h
  · left
    interval_cases q <;> first | (simp [PR]; done) | (exfalso; revert hq; norm_num)
  · exact Or.inr h

lemma chk_use (S : List ℕ) (budget h : ℕ) (hh : h < 2 ^ 40) (hc : chk S 23 budget PR (h - 1) 1 1 = true) :
    ∀ m : ℕ, 0 < m → m < h → tau m ≤ budget + cnt S m := by
  intro m hm hmh
  have := chk_sound S 23 budget (by norm_num) PR PR_sorted PR_prime (h - 1) 1 1 hc (by omega) m hm
    (by omega) (fun q hq _ => small_prime q hq)
  simpa using this

/-- One step of the chain of records: every `m` below `b.1` has at most `a.2` divisors. -/
def okP (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) && decide (a.2 < b.2) && decide (b.1 < 2 ^ 40) && chk [] 23 a.2 PR (b.1 - 1) 1 1

/-- All steps of a chain of records starting at `a`. -/
def chainFrom (a : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | b :: l => okP a b && chainFrom b l

lemma chainFrom_of_index : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ),
    (∀ i < l.length, okP ((a :: l).getD i (0, 0)) (l.getD i (0, 0)) = true) → chainFrom a l = true
  | [], _, _ => rfl
  | b :: l, a, h => by
      simp only [chainFrom, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by simp), chainFrom_of_index l b (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa using this

lemma rec_chain : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ), chainFrom a l = true →
    (∀ b ∈ a :: l, tau b.1 = b.2) → 0 < a.1 → (∀ m : ℕ, 0 < m → m < a.1 → tau m < a.2) →
    (∀ b ∈ a :: l, a.1 ≤ b.1) ∧
    ∀ n : ℕ, a.1 ≤ n → n ≤ ((a :: l).getLast (List.cons_ne_nil a l)).1 →
      (Record tau n ↔ n ∈ (a :: l).map Prod.fst) := by
  intro l
  induction l with
  | nil =>
    intro a _ htau hpos hrec
    refine ⟨by simp, ?_⟩
    intro n h1 h2
    simp only [List.getLast_singleton] at h2
    have hn : n = a.1 := le_antisymm h2 h1
    subst hn
    simp only [List.map_cons, List.map_nil, List.mem_singleton, iff_true]
    exact ⟨hpos, fun m hm hlt => by rw [htau a (by simp)]; exact hrec m hm hlt⟩
  | cons b l ih =>
    intro a hc htau hpos hrec
    simp only [chainFrom, okP, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hab, hab2⟩, hb40⟩, hchk⟩, hrest⟩ := hc
    have hbound : ∀ m : ℕ, 0 < m → m < b.1 → tau m ≤ a.2 := by
      intro m hm hmb
      have := chk_use [] a.2 b.1 hb40 hchk m hm hmb
      simpa [cnt] using this
    have hta : tau a.1 = a.2 := htau a (by simp)
    obtain ⟨ih1, ih2⟩ := ih b hrest (fun c hc' => htau c (List.mem_cons_of_mem _ hc')) (by omega)
      (fun m hm hmb => lt_of_le_of_lt (hbound m hm hmb) hab2)
    have hreca : Record tau a.1 := ⟨hpos, fun m hm hlt => by rw [hta]; exact hrec m hm hlt⟩
    refine ⟨?_, ?_⟩
    · intro c hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact le_refl _
      · exact le_trans hab.le (ih1 c hc')
    · intro n h1 h2
      rw [List.getLast_cons_cons] at h2
      rcases Nat.lt_or_ge n b.1 with hnb | hnb
      · simp only [List.map_cons, List.mem_cons]
        constructor
        · intro hr
          left
          by_contra hne
          have hlt : a.1 < n := lt_of_le_of_ne h1 (Ne.symm hne)
          have h3 := hr.2 a.1 hpos hlt
          have h4 := hbound n hr.1 hnb
          omega
        · rintro (rfl | hmem | hmem)
          · exact hreca
          · omega
          · exfalso
            obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hmem
            have := ih1 c (List.mem_cons_of_mem _ hc')
            omega
      · have hne : n ≠ a.1 := by omega
        rw [ih2 n hnb h2]
        simp only [List.map_cons, List.mem_cons]
        constructor
        · intro h
          exact Or.inr h
        · rintro (h | h)
          · exact absurd h hne
          · exact h

/-- The factorizations of the highly composite numbers `2, 4, 6, …, 2095133040` (numbers 2 to 69). -/
def F0 : List (List (ℕ × ℕ)) := [
  [(2, 1)], [(2, 2)], [(2, 1), (3, 1)], [(2, 2), (3, 1)], [(2, 3), (3, 1)], [(2, 2), (3, 2)],
  [(2, 4), (3, 1)], [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 1), (5, 1)], [(2, 2), (3, 2), (5, 1)],
  [(2, 4), (3, 1), (5, 1)], [(2, 3), (3, 2), (5, 1)], [(2, 4), (3, 2), (5, 1)],
  [(2, 3), (3, 1), (5, 1), (7, 1)], [(2, 2), (3, 2), (5, 1), (7, 1)], [(2, 4), (3, 1), (5, 1), (7, 1)],
  [(2, 3), (3, 2), (5, 1), (7, 1)], [(2, 4), (3, 2), (5, 1), (7, 1)], [(2, 3), (3, 3), (5, 1), (7, 1)],
  [(2, 5), (3, 2), (5, 1), (7, 1)], [(2, 4), (3, 3), (5, 1), (7, 1)], [(2, 6), (3, 2), (5, 1), (7, 1)],
  [(2, 4), (3, 2), (5, 2), (7, 1)], [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)],
  [(2, 4), (3, 4), (5, 1), (7, 1)], [(2, 5), (3, 2), (5, 2), (7, 1)],
  [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1)],
  [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1)], [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1)],
  [(2, 6), (3, 2), (5, 1), (7, 1), (11, 1)], [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1)],
  [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1)], [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1)],
  [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1)], [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1)],
  [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)],
  [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)],
  [(2, 6), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)],
  [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)], [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1)],
  [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)], [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)],
  [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)], [(2, 6), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)],
  [(2, 7), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)], [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)],
  [(2, 4), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1)],
  [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)],
  [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 6), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 7), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 4), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
  [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 5), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)],
  [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
  [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]]

/-- The highly composite numbers after `1` with their numbers of divisors. -/
def D0 : List (ℕ × ℕ) := F0.map (fun l => (bld l, tauL l))

/-- A factorization list is sorted and uses only the primes of `PR`. -/
def okL (l : List (ℕ × ℕ)) : Bool :=
  decide ((l.map Prod.fst).Pairwise (· < ·)) && (l.map Prod.fst).all (fun p => decide (p ∈ PR))

lemma okL_prime (l : List (ℕ × ℕ)) (h : okL l = true) : ∀ pe ∈ l, pe.1.Prime := by
  intro pe hpe
  simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (PR_prime pe.1 (h.2 pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩))).1

/-- The factorizations of the highly composite numbers `240, …, 2095133040` (numbers 12 to 69). -/
def FB : List (List (ℕ × ℕ)) := F0.drop 10

/-- The Brazilian-divisor count of `bld l` beats every smaller number. -/
def okB (l : List (ℕ × ℕ)) : Bool :=
  decide (0 < tauL l - nbK l) && decide (bld l < 2 ^ 40) &&
    chk SS 23 (tauL l - nbK l - 1) PR (bld l - 1) 1 1

/-- The highly composite numbers up to `2095133040`. -/
def Hs : List ℕ := ((1, 1) :: D0).map Prod.fst

lemma F0_ok : F0.all okL = true := by decide +kernel

lemma D0_len : D0.length = 68 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma chain_idx : ∀ i < 68,
    okP ((((1, 1) : ℕ × ℕ) :: D0).getD i (0, 0)) (D0.getD i (0, 0)) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

lemma chain_ok : chainFrom (1, 1) D0 = true :=
  chainFrom_of_index D0 (1, 1) (fun i hi => chain_idx i (by rw [D0_len] at hi; exact hi))

lemma FB_len : FB.length = 58 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma FB_idx : ∀ i < 58, okB (FB.getD i []) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

lemma FB_ok : ∀ l ∈ FB, okB l = true := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have := FB_idx i (by rw [FB_len] at hi; exact hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

lemma Hs_big : Hs.filter (fun h => decide (240 ≤ h)) = FB.map bld := by decide +kernel

lemma hlast : (((1, 1) :: D0).getLast (List.cons_ne_nil _ _)).1 = 2095133040 := by decide +kernel

lemma rank240 : ((Hs.filter (fun h => decide (h ≤ 240))).toFinset).card = 12 := by decide +kernel

lemma rankN : ((Hs.filter (fun h => decide (h ≤ 2095133040))).toFinset).card = 69 := by decide +kernel

lemma mem240 : 240 ∈ Hs := by decide +kernel

lemma memN : 2095133040 ∈ Hs := by decide +kernel

theorem result : Record tau 240 ∧ rank tau 240 = 12 ∧ Record tau 2095133040 ∧
    rank tau 2095133040 = 69 ∧
    ∀ n : ℕ, 240 ≤ n → n ≤ 2095133040 → Record tau n → Record brazilCount n := by
  have htauD : ∀ b ∈ ((1, 1) : ℕ × ℕ) :: D0, tau b.1 = b.2 := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [tau]
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      have hok := List.all_eq_true.mp F0_ok l hl
      have hpr := okL_prime l hok
      simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact tau_bld l hok.1 hpr
  obtain ⟨hmin, hiff⟩ := rec_chain D0 (1, 1) chain_ok htauD (by norm_num) (by intro m hm hlt; omega)
  have hiff' : ∀ n : ℕ, 1 ≤ n → n ≤ 2095133040 → (Record tau n ↔ n ∈ Hs) := fun n h1 h2 =>
    hiff n h1 (by rw [hlast]; exact h2)
  have hone : ∀ n ∈ Hs, 1 ≤ n := by
    intro n hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    exact hmin b hb
  have hrank : ∀ N : ℕ, N ≤ 2095133040 → ∀ inst : DecidablePred (Record tau),
      (@Finset.filter ℕ (Record tau) inst (Finset.Icc 1 N)) =
        (Hs.filter (fun h => decide (h ≤ N))).toFinset := by
    intro N hN inst
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩
      exact ⟨(hiff' n h1 (le_trans h2 hN)).mp hr, h2⟩
    · rintro ⟨hmem, h2⟩
      exact ⟨⟨hone n hmem, h2⟩, (hiff' n (hone n hmem) (le_trans h2 hN)).mpr hmem⟩
  refine ⟨(hiff' 240 (by norm_num) (by norm_num)).mpr mem240, ?_,
    (hiff' 2095133040 (by norm_num) le_rfl).mpr memN, ?_, ?_⟩
  · unfold rank
    rw [hrank 240 (by norm_num)]
    exact rank240
  · unfold rank
    rw [hrank 2095133040 le_rfl]
    exact rankN
  · intro n h240 hN hr
    have hmem := (hiff' n (by omega) hN).mp hr
    have hmem' : n ∈ Hs.filter (fun h => decide (240 ≤ h)) :=
      List.mem_filter.mpr ⟨hmem, by simpa using h240⟩
    rw [Hs_big] at hmem'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem'
    have hokB := FB_ok l hl
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at hokB
    obtain ⟨⟨hB, h40⟩, hchk⟩ := hokB
    have hok := List.all_eq_true.mp F0_ok l (List.mem_of_mem_drop hl)
    have hpr := okL_prime l hok
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlow := tau_le_bc_add l hpr
    have htl : tau (bld l) = tauL l := tau_bld l hok.1 hpr
    refine ⟨bld_pos l hpr, fun m hm hlt => ?_⟩
    have h1 := chk_use SS (tauL l - nbK l - 1) (bld l) h40 hchk m hm hlt
    have h2 := bc_add_cnt_le SS (by decide) SS_nb m hm
    omega

end OMA.A340797

theorem OMA.solution : type_of% @OMA.S_oeis_a340797.main := OMA.A340797.result
