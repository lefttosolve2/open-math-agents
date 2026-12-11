import OMAReductions.R_oeis_a384336_R1
import Mathlib

/-
Proof of hypothesis H1 of the Left to Solve reduction oeis-a384336.R1: some value of OEIS A384336 occurs
infinitely often. A384336 is the lag-1 version of the factor-counting sequence A124056 (the current term is not
counted). The proof adapts the proof that some class recurs in the class-map sequences of A124056 to lag 1.
-/

/-! ## Module FactorCounting.Basic -/
section M_FactorCounting_Basic

/-!
The factor-counting sequence: definitions and the successor formula

Definitions copied from `statements/mo-376929.lean` (Left to Solve, Apache-2.0).
`F 0 = 1`, `F (n+1) = #{ j ≤ n : F j ∣ F n }`.

Main API:
* `occ n d` = number of `j ≤ n` with `F j = d`; `D n x` = number of `j ≤ n` with `F j ∣ x`.
* `F_succ : F (n+1) = D n (F n)`; `D_eq_sum : D n x = ∑ d ∈ x.divisors, occ n d`.
* `D_succ`, `occ_succ` (one-step updates), `F_le`, `two_le_F`, `three_le_F`,
  `occ_one`, `occ_two` (1 occurs twice, 2 once), `occ_add_two_le` (k-th occurrence ↦ successor ≥ k+2).
-/

namespace FactorCounting

/-- The next term after the list `l`. -/
def next (l : List ℕ) : ℕ := l.countP fun x => decide (x ∣ l.getLastD 1)

/-- The first `n + 1` terms. -/
def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pre n ++ [next (pre n)]

/-- The `n`-th term, from `n = 0`. -/
def F (n : ℕ) : ℕ := (pre n).getLastD 1

/-- Number of `j ≤ n` with `F j ∣ x`. -/
def D (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => F j ∣ x)).card

lemma F_succ_next (n : ℕ) : F (n + 1) = next (pre n) := by
  simp [F, pre]

lemma pre_eq_map (n : ℕ) : pre n = (List.range (n + 1)).map F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [pre, F_succ_next]

lemma F_zero : F 0 = 1 := rfl

lemma F_eq_getLast (n : ℕ) : (pre n).getLastD 1 = F n := rfl

lemma countP_range_eq (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (List.range n).countP (fun j => decide (p j)) = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

/-- The successor formula: `F (n+1)` counts the `j ≤ n` with `F j ∣ F n`. -/
theorem F_succ (n : ℕ) : F (n + 1) = D n (F n) := by
  rw [F_succ_next, next, F_eq_getLast, pre_eq_map, List.countP_map, D]
  exact countP_range_eq (fun j => F j ∣ F n) (n + 1)

lemma D_le (n x : ℕ) : D n x ≤ n + 1 := by
  unfold D
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `F n ≤ n + 1`. -/
theorem F_le (n : ℕ) : F n ≤ n + 1 := by
  cases n with
  | zero => simp [F_zero]
  | succ n => rw [F_succ]; exact (D_le n _).trans (by omega)

lemma F_one : F 1 = 1 := by decide
lemma mem_D {n x j : ℕ} : j ∈ (Finset.range (n + 1)).filter (fun j => F j ∣ x) ↔ j ≤ n ∧ F j ∣ x := by
  simp

lemma F_pos (n : ℕ) : 0 < F n := by
  cases n with
  | zero => simp [F_zero]
  | succ n =>
    rw [F_succ]; unfold D
    exact Finset.card_pos.mpr ⟨n, mem_D.mpr ⟨le_rfl, dvd_rfl⟩⟩

lemma two_le_F {n : ℕ} (hn : 2 ≤ n) : 2 ≤ F n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  rw [F_succ]; unfold D
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range (k + 1 + 1)).filter (fun j => F j ∣ F (k + 1)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_D.mpr ⟨by omega, by simp [F_zero]⟩
    · exact mem_D.mpr ⟨by omega, by simp [F_one]⟩
  exact (Finset.card_le_card hsub).trans' (by simp)

lemma F_ne_one {n : ℕ} (hn : 2 ≤ n) : F n ≠ 1 := by
  have := two_le_F hn; omega

/-- A first occurrence (time `t ≥ 2`) of a value none of whose divisors `> 1` occurred before is
followed by `3`. (Generalises 'a new prime is followed by 3'.) -/
theorem first_primitive_three {t w : ℕ} (ht : 2 ≤ t) (hw : F t = w)
    (hnew : ∀ j < t, F j ∣ w → F j = 1) : F (t + 1) = 3 := by
  rw [F_succ, hw]; unfold D
  rw [show (Finset.range (t + 1)).filter (fun j => F j ∣ w) = {0, 1, t} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hd⟩
      by_contra hne
      have hlt : j < t := by omega
      exact F_ne_one (n := j) (by omega) (hnew j hlt hd)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp [F_zero]⟩
      · exact ⟨by omega, by simp [F_one]⟩
      · exact ⟨by omega, hw ▸ dvd_rfl⟩]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
  simp

end FactorCounting

end M_FactorCounting_Basic

/-! ## Module Landing.LGen -/
section M_Landing_LGen

/-!
Lag-1 class-map sequences (D_1 of notes/03_theorem.md)

For a class map `g` put `c 0 = 1`, `c 1 = 2` and, for `n ≥ 1`,
`c (n+1) = #{ j ≤ n - 1 : g (c j) ∣ g (c n) } = Dg g n (g (c n)) - 1`
(the current term is not counted). For `g = id` this is OEIS A384336 (`Bridge.lean`).

This file is `FactorCounting/Gen.lean` with the output lowered by one. Changes:
* `c_succ` holds for `n ≥ 1` and reads `Dg g n (g (c g n)) - 1`;
* `c_pos` needs `g 1 = 1` (then `c 0 = 1` is counted in every counter);
* the successor lemmas (`class_succ_diff`, `class_succ_lt`, `class_freeze`, `succ_of_class_one`) need the
  earlier index to be `≥ 1`; pair injectivity holds on indices `≥ 1`.
-/

namespace FactorCounting.Lag

variable (g : ℕ → ℕ)

/-- The next term after the list `l` (the last entry itself included). -/
def nextG (l : List ℕ) : ℕ := l.countP fun x => decide (g x ∣ g (l.getLastD 1))

/-- The first `n + 1` terms. -/
def preG : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 2]
  | n + 2 => preG (n + 1) ++ [nextG g (preG (n + 1)) - 1]

/-- The `n`-th term. -/
def c (n : ℕ) : ℕ := (preG g n).getLastD 1

/-- Class occurrences. -/
def cocc (n d : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) = d)).card

/-- Class counter. -/
def Dg (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) ∣ x)).card

variable {g}

lemma c_succ_next (n : ℕ) : c g (n + 2) = nextG g (preG g (n + 1)) - 1 := by simp [c, preG]

lemma c_zero : c g 0 = 1 := rfl

lemma c_one : c g 1 = 2 := rfl

lemma preG_eq_map (n : ℕ) : preG g n = (List.range (n + 1)).map (c g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range_succ, List.map_append, ← ih]
      simp [preG, c_succ_next]

theorem c_succ {n : ℕ} (hn : 1 ≤ n) : c g (n + 1) = Dg g n (g (c g n)) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [c_succ_next, nextG, show (preG g (m + 1)).getLastD 1 = c g (m + 1) from rfl, preG_eq_map,
    List.countP_map, Dg]
  congr 1
  exact countP_range_eq (fun j => g (c g j) ∣ g (c g (m + 1))) (m + 1 + 1)

lemma Dg_le (n x : ℕ) : Dg g n x ≤ n + 1 := by
  unfold Dg; exact (Finset.card_filter_le _ _).trans (by simp)

lemma Dg_self_pos (n : ℕ) : 1 ≤ Dg g n (g (c g n)) := by
  unfold Dg; exact Finset.card_pos.mpr ⟨n, by simp⟩

theorem c_le (n : ℕ) : c g n ≤ n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [c_zero, c_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [c_succ (by omega)]; have := Dg_le (g := g) m (g (c g m)); omega

/-- With `g 1 = 1` the seed term `c 0 = 1` and the current term are both counted. -/
lemma Dg_self_two (hg1 : g 1 = 1) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ Dg g n (g (c g n)) := by
  unfold Dg
  have h2 : ({0, n} : Finset ℕ) ⊆ (Finset.range (n + 1)).filter (fun j => g (c g j) ∣ g (c g n)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp [c_zero, hg1]
    · simp
  have := Finset.card_le_card h2
  rw [Finset.card_pair (by omega)] at this
  exact this

theorem c_pos (hg1 : g 1 = 1) (n : ℕ) : 0 < c g n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [c_zero, c_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [c_succ (by omega)]; have := Dg_self_two hg1 (show 1 ≤ m by omega); omega

lemma Dg_split {a b : ℕ} (x : ℕ) (hab : a ≤ b) :
    Dg g b x = Dg g a x + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ x)).card := by
  unfold Dg
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cocc_split {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    cocc g b d = cocc g a d + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = d)).card := by
  unfold cocc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma Dg_succ (n x : ℕ) : Dg g (n + 1) x = Dg g n x + if g (c g (n + 1)) ∣ x then 1 else 0 := by
  rw [Dg_split x (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma cocc_succ (n d : ℕ) : cocc g (n + 1) d = cocc g n d + if g (c g (n + 1)) = d then 1 else 0 := by
  rw [cocc_split d (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

/-- Class counter as a sum of class counts over divisors. -/
theorem Dg_eq_sum (n : ℕ) {x : ℕ} (hx : x ≠ 0) : Dg g n x = ∑ d ∈ x.divisors, cocc g n d := by
  unfold Dg cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c g j)) (t := x.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Nat.dvd_of_mem_divisors hd⟩, h2⟩
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hj.2, hx⟩

/-- Successors of two occurrences of the same class: exact difference (earlier index `≥ 1`). -/
theorem class_succ_diff {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : g (c g a) = g (c g b)) :
    c g (b + 1) = c g (a + 1) +
      ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b))).card := by
  rw [c_succ (by omega), c_succ ha, h, Dg_split _ hab]
  have := Dg_self_pos (g := g) a
  rw [h] at this
  omega

theorem class_succ_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (h : g (c g a) = g (c g b)) :
    c g (a + 1) < c g (b + 1) := by
  rw [class_succ_diff ha hab.le h]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b)) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, dvd_rfl⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

/-- Pair injectivity on indices `≥ 1`. -/
theorem class_pair_injOn : Set.InjOn (fun n => (g (c g n), c g (n + 1))) {n | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := class_succ_lt ha h h1; omega
  · have := class_succ_lt hb h h1.symm; omega

/-- **Freeze lemma for classes** (earlier index `≥ 1`). -/
theorem class_freeze {a b s : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (ha : g (c g a) = s) (hb : g (c g b) = s)
    (hfree : ∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) :
    c g (b + 1) + cocc g a s = c g (a + 1) + cocc g b s := by
  rw [class_succ_diff ha1 hab (ha.trans hb.symm), hb, cocc_split s hab]
  have : (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ s) =
      (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hfree j (by omega) (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ dvd_rfl⟩
  rw [this]; omega

end FactorCounting.Lag

end M_Landing_LGen

/-! ## Module Landing.LCounter -/
section M_Landing_LCounter

/-!
Counter-visit identity for the lag-1 sequences (from `FactorCounting/GenCounter.lean`, unchanged
except the namespace), and the class-map structures of `FactorCounting/ClassS.lean`.
-/

namespace FactorCounting.Lag

variable {g : ℕ → ℕ}

theorem gen_counter_hit_exists {s a N y : ℕ} (haN : a ≤ N) (hy1 : Dg g a s < y)
    (hy2 : y ≤ Dg g N s) : ∃ t, a < t ∧ t ≤ N ∧ g (c g t) ∣ s ∧ Dg g t s = y := by
  classical
  have ex : ∃ k, y ≤ Dg g (a + k) s := ⟨N - a, by rw [show a + (N - a) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ Dg g (a + k) s := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : Dg g (a + k') s < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - a := Nat.find_min' ex (by rw [show a + (N - a) = N by omega]; exact hy2)
  have hstep := Dg_succ (g := g) (a + k') s
  rw [show a + k' + 1 = a + k by omega] at hstep
  have hdv : g (c g (a + k)) ∣ s := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨a + k, by omega, by omega, hdv, by omega⟩

/-- Divisor maps: `g m ∣ m` for `m ≥ 1`. -/
structure DivMap (g : ℕ → ℕ) : Prop where
  dvd : ∀ m, 1 ≤ m → g m ∣ m

lemma DivMap.pos {g : ℕ → ℕ} (hg : DivMap g) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ g m := by
  rcases Nat.eq_zero_or_pos (g m) with h | h
  · have := hg.dvd m hm; rw [h, zero_dvd_iff] at this; omega
  · exact h

lemma DivMap.one {g : ℕ → ℕ} (hg : DivMap g) : g 1 = 1 :=
  Nat.eq_one_of_dvd_one (hg.dvd 1 le_rfl)

/-- **Theorem L(a), δ = 1 (part (i))**: for every divisor map some class is visited infinitely often. -/
def TheoremL1 : Prop :=
  ∀ g : ℕ → ℕ, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s

end FactorCounting.Lag

end M_Landing_LCounter

/-! ## Module Landing.LClassA -/
section M_Landing_LClassA

/-!
Theorem A in class form, under NoRec (notes/08b §2.1)

Throughout, `g` is a class map and **NoRec**: every class is visited only finitely often.

* `cl_le`: a class is at most its term (`g m ≤ m`).
* `last_classOne`: there is `T₁` after which class 1 is never visited.
* `minClass_le` (Lemma 2.1): the minimal classes are bounded.
* `cl_small_divisor`, `cl_confine` (Lemma 2.2): after `T₁`, every term has a divisor in `[2, B]`, so no
  term after `T₁` is `≡ 1 mod P` with `P = (B+2)!`.
-/

namespace FactorCounting.Lag

variable {g : ℕ → ℕ}

/-- NoRec: every class is visited only finitely often. -/
def NoRec (g : ℕ → ℕ) : Prop := ∀ s, ∃ N, ∀ n > N, g (c g n) ≠ s

lemma cl_le (hg : DivMap g) {m : ℕ} (hm : 1 ≤ m) : g m ≤ m :=
  Nat.le_of_dvd (by omega) (hg.dvd m hm)

lemma cl_pos (hg : DivMap g) (n : ℕ) : 1 ≤ g (c g n) := hg.pos _ (c_pos hg.one n)

/-- A class is minimal if it is visited, is not 1, and no visited class other than 1 and itself
divides it. -/
def MinClass (g : ℕ → ℕ) (s : ℕ) : Prop :=
  (∃ t, g (c g t) = s) ∧ s ≠ 1 ∧ ∀ j, g (c g j) ∣ s → g (c g j) = 1 ∨ g (c g j) = s

lemma last_classOne (h : NoRec g) : ∃ T₁, ∀ n > T₁, g (c g n) ≠ 1 := h 1

/-- Counting the divisor events of a minimal class at its first visit. -/
lemma Dg_first_minClass (hg : DivMap g) {s t T₁ : ℕ} (hmin : MinClass g s)
    (ht : g (c g t) = s) (hfirst : ∀ j < t, g (c g j) ≠ s) :
    Dg g t s = cocc g t 1 + 1 := by
  classical
  have hsplit : (Finset.range (t + 1)).filter (fun j => g (c g j) ∣ s) =
      (Finset.range (t + 1)).filter (fun j => g (c g j) = 1) ∪ {t} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hd⟩
      rcases hmin.2.2 j hd with h1 | h1
      · exact Or.inl ⟨hj, h1⟩
      · right; by_contra hne; exact hfirst j (by omega) h1
    · rintro (⟨hj, h1⟩ | rfl)
      · exact ⟨hj, h1 ▸ one_dvd s⟩
      · exact ⟨by omega, ht ▸ dvd_rfl⟩
  unfold Dg cocc
  rw [hsplit, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, not_and]
    intro _ h; exact hmin.2.1 (ht ▸ h)

/-- **Lemma 2.1.** Under NoRec the minimal classes are bounded. -/
theorem minClass_le (hg : DivMap g) (h : NoRec g) : ∃ B, ∀ s, MinClass g s → s ≤ B := by
  classical
  obtain ⟨T₁, hT₁⟩ := last_classOne h
  set A := cocc g T₁ 1
  -- the value A has a class visited finitely often (lag 1: first visits output A, not A + 1)
  obtain ⟨N', hN'⟩ := h (g A)
  refine ⟨T₁ + N' + 1, fun s hmin => ?_⟩
  obtain ⟨t0, ht0⟩ := hmin.1
  have ex : ∃ t, g (c g t) = s := ⟨t0, ht0⟩
  set t := Nat.find ex
  have ht : g (c g t) = s := Nat.find_spec ex
  have hfirst : ∀ j < t, g (c g j) ≠ s := fun j hj => Nat.find_min ex hj
  have hsle : s ≤ t + 1 := ht ▸ (cl_le hg (c_pos hg.one t)).trans (c_le t)
  by_cases htT : t ≤ T₁
  · omega
  · push Not at htT
    -- after T₁ the class-1 count is frozen at A
    have hA : cocc g t 1 = A := by
      rw [cocc_split 1 htT.le]
      have : (Finset.Ico (T₁ + 1) (t + 1)).filter (fun j => g (c g j) = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_Ico] at hj
        exact hT₁ j (by omega)
      rw [this]; simp [A]
    have hsucc : c g (t + 1) = A := by
      rw [c_succ (by omega), ht, Dg_first_minClass hg hmin ht hfirst (T₁ := T₁), hA]; omega
    have : t + 1 ≤ N' := by
      by_contra hc; push Not at hc
      exact hN' (t + 1) hc (by rw [hsucc])
    omega

/-- **Lemma 2.2 (small divisor).** Every visited class other than 1 has a divisor in `[2, B]`. -/
theorem cl_small_divisor (hg : DivMap g) (h : NoRec g) :
    ∃ B, ∀ n, g (c g n) ≠ 1 → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ c g n := by
  obtain ⟨B, hB⟩ := minClass_le hg h
  refine ⟨B, ?_⟩
  -- strong induction on the class value
  have key : ∀ s, ∀ n, g (c g n) = s → s ≠ 1 → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro n hn hs1
    have hspos : 1 ≤ s := hn ▸ cl_pos hg n
    by_cases hm : ∀ j, g (c g j) ∣ s → g (c g j) = 1 ∨ g (c g j) = s
    · exact ⟨s, by omega, hB s ⟨⟨n, hn⟩, hs1, hm⟩, dvd_rfl⟩
    · push Not at hm
      obtain ⟨j, hjd, hj1, hjs⟩ := hm
      have hjpos := cl_pos hg j
      have hlt : g (c g j) < s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hjd) hjs
      obtain ⟨e, he2, heB, hed⟩ := ih _ hlt j rfl hj1
      exact ⟨e, he2, heB, hed.trans hjd⟩
  intro n hn1
  obtain ⟨e, he2, heB, hed⟩ := key _ n rfl hn1
  exact ⟨e, he2, heB, hed.trans (hg.dvd _ (c_pos hg.one n))⟩

/-- Class runs: between two visits of a class `s` with no other subclass event in between, every
integer from the first successor to the last is a term (at a time in `(a, b+1]`). -/
theorem cl_run_values {a s : ℕ} (ha1 : 1 ≤ a) (ha : g (c g a) = s) :
    ∀ b, a ≤ b → g (c g b) = s → (∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) →
    ∀ y, c g (a + 1) ≤ y → y ≤ c g (b + 1) → ∃ n, a < n ∧ n ≤ b + 1 ∧ c g n = y := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hab hb hfree y hy1 hy2
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a + 1, by omega, le_rfl, by omega⟩
  · classical
    let S := (Finset.Ico a b).filter (fun j => g (c g j) = s)
    have hS : S.Nonempty := ⟨a, by simp [S, ha, hlt]⟩
    have hb'mem : S.max' hS ∈ S := S.max'_mem hS
    set b' := S.max' hS with hb'def
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hb'mem
    have hmax : ∀ j, a ≤ j → j < b → g (c g j) = s → j ≤ b' := fun j h1 h2 h3 =>
      S.le_max' j (by simp [S, h1, h2, h3])
    have hfr := class_freeze (a := b') (b := b) (by omega) hb'mem.1.2.le hb'mem.2 hb
      (fun j h1 h2 h3 => hfree j (by omega) h2 h3)
    have hocc : cocc g b s = cocc g b' s + 1 := by
      rw [cocc_split s hb'mem.1.2.le]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨b, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        have := hmax j (by omega) (by omega) h3
        omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, hb⟩
    have hstep : c g (b + 1) = c g (b' + 1) + 1 := by omega
    by_cases hc : y = c g (b + 1)
    · exact ⟨b + 1, by omega, le_rfl, hc.symm⟩
    · obtain ⟨n, hn1, hn2, hn3⟩ := ih b' hb'mem.1.2 hb'mem.1.1 hb'mem.2
        (fun j h1 h2 h3 => hfree j h1 (by omega) h3) y hy1 (by omega)
      exact ⟨n, hn1, by omega, hn3⟩

/-- **Lemma 2.3 (run bound).** -/
theorem cl_run_bound (hg : DivMap g) (h : NoRec g) :
    ∃ P T₁, 2 ≤ P ∧ (∀ n > T₁, g (c g n) ≠ 1) ∧
      ∀ a b s, T₁ < a → a ≤ b → g (c g a) = s → g (c g b) = s →
      (∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) → cocc g b s + 1 < cocc g a s + P := by
  obtain ⟨B, hB⟩ := cl_small_divisor hg h
  obtain ⟨T₁, hT₁⟩ := last_classOne h
  set P := (B + 2).factorial
  have hP2 : 2 ≤ P := by have := Nat.self_le_factorial (B + 2); omega
  have hconf : ∀ n > T₁, c g n % P ≠ 1 := by
    intro n hn hmod
    obtain ⟨e, he2, heB, hed⟩ := hB n (hT₁ n hn)
    have h1 : e ∣ P := Nat.dvd_factorial (by omega) (by omega)
    have h2 : e ∣ c g n % P := (Nat.dvd_mod_iff h1).mpr hed
    rw [hmod] at h2
    have := Nat.le_of_dvd one_pos h2
    omega
  refine ⟨P, T₁, hP2, hT₁, fun a b s haT hab ha hb hfree => ?_⟩
  have hfr := class_freeze (by omega) hab ha hb hfree
  by_contra hcon
  push Not at hcon
  set y0 := c g (a + 1)
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < P ∧ P * q + r = y0 - 1 + (P - 1) :=
    ⟨(y0 - 1 + (P - 1)) / P, (y0 - 1 + (P - 1)) % P, Nat.mod_lt _ (by omega), Nat.div_add_mod _ _⟩
  have hy0 : 1 ≤ y0 := c_pos hg.one _
  set z := P * q with hz
  have hx1 : (z + 1) % P = 1 := by
    rw [hz, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨n, hn1, hn2, hn3⟩ := cl_run_values (by omega) ha b hab hb hfree (z + 1) (by omega) (by omega)
  exact hconf n (by omega) (hn3 ▸ hx1)

/-- Class events of proper subclasses `> 1` of `v` up to time `N`. -/
def Ecl (g : ℕ → ℕ) (N v : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun j => g (c g j) ∣ v ∧ g (c g j) ≠ v ∧ g (c g j) ≠ 1)).card

lemma cl_window_le {P T₁ : ℕ}
    (hP : ∀ a b s, T₁ < a → a ≤ b → g (c g a) = s → g (c g b) = s →
      (∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) → cocc g b s + 1 < cocc g a s + P)
    {c0 N v : ℕ} (hT : T₁ ≤ c0) (hcN : c0 ≤ N)
    (hfree : ∀ j, c0 < j → j ≤ N → g (c g j) ∣ v → g (c g j) = v) :
    cocc g N v ≤ cocc g c0 v + (P - 1) := by
  classical
  set W := (Finset.Ico (c0 + 1) (N + 1)).filter (fun j => g (c g j) = v) with hW
  rw [cocc_split v hcN]
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · rw [← hW, hW0]; simp
  · set a := W.min' hWne
    set b := W.max' hWne
    have ha : a ∈ W := W.min'_mem hWne
    have hb : b ∈ W := W.max'_mem hWne
    simp only [hW, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hab : a ≤ b := W.min'_le_max' hWne
    have hWcount : W.card + cocc g c0 v = cocc g b v := by
      rw [cocc_split v (show c0 ≤ b by omega)]
      have : (Finset.Ico (c0 + 1) (b + 1)).filter (fun j => g (c g j) = v) = W := by
        ext j
        simp only [hW, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have : j ≤ b := W.le_max' j
            (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩)
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [this]; ring
    have hocca : cocc g a v = cocc g c0 v + 1 := by
      rw [cocc_split v (show c0 ≤ a by omega)]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : a ≤ j := W.min'_le j
          (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, h3⟩)
        omega
      · rintro rfl; exact ⟨⟨ha.1.1, by omega⟩, ha.2⟩
    have hrun := hP a b v (by omega) hab ha.2 hb.2 (fun j hj1 hj2 hdv => hfree j (by omega) (by omega) hdv)
    have : W.card ≤ P - 1 := by omega
    rw [← hW] at *
    omega

/-- **Lemma 2.4, recursion.** `cocc N v ≤ (T₁ + 1) + (P - 1)(1 + Ecl N v)` for every `v`. -/
theorem cl_occ_le_mul (hg : DivMap g) (h : NoRec g) :
    ∃ P T₁, 2 ≤ P ∧ (∀ n > T₁, g (c g n) ≠ 1) ∧
      ∀ v N, cocc g N v ≤ (T₁ + 1) + (P - 1) * (1 + Ecl g N v) := by
  obtain ⟨P, T₁, hP2, hT₁, hP⟩ := cl_run_bound hg h
  refine ⟨P, T₁, hP2, hT₁, fun v N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  classical
  have hle_cocc : ∀ M, cocc g M v ≤ M + 1 := fun M => by
    unfold cocc; exact (Finset.card_filter_le _ _).trans (by simp)
  by_cases hNT : N ≤ T₁
  · have := hle_cocc N; omega
  push Not at hNT
  set Z := (Finset.Ioc T₁ N).filter (fun j => g (c g j) ∣ v ∧ g (c g j) ≠ v) with hZ
  rcases Z.eq_empty_or_nonempty with hZ0 | hZne
  · have hwin := cl_window_le hP (c0 := T₁) (N := N) (v := v) le_rfl hNT.le
      (fun j hj1 hj2 hdv => by
        by_contra hne
        have : j ∈ Z := by simp only [hZ, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨hj1, hj2⟩, hdv, hne⟩
        rw [hZ0] at this; simp at this)
    have := hle_cocc T₁
    have : (P - 1) ≤ (P - 1) * (1 + Ecl g N v) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · set j0 := Z.max' hZne
    have hj0 : j0 ∈ Z := Z.max'_mem hZne
    simp only [hZ, Finset.mem_filter, Finset.mem_Ioc] at hj0
    obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
    have ih' := ih i (by omega)
    have hwin := cl_window_le hP (c0 := j0) (N := N) (v := v) (by omega) hj0.1.2
      (fun j hj1 hj2 hdv => by
        by_contra hne
        have : j ≤ j0 := Z.le_max' j
          (by simp only [hZ, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, hj2⟩, hdv, hne⟩)
        omega)
    have hoccj0 : cocc g j0 v = cocc g i v := by
      rw [hi, cocc_succ, if_neg (by rw [← hi]; exact hj0.2.2)]; simp
    have hEN : Ecl g i v + 1 ≤ Ecl g N v := by
      unfold Ecl
      have hsplit : (Finset.range (N + 1)).filter
            (fun j => g (c g j) ∣ v ∧ g (c g j) ≠ v ∧ g (c g j) ≠ 1) ⊇
          insert j0 ((Finset.range (i + 1)).filter
            (fun j => g (c g j) ∣ v ∧ g (c g j) ≠ v ∧ g (c g j) ≠ 1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | hj
        · exact ⟨by omega, hj0.2.1, hj0.2.2, hT₁ _ hj0.1.1⟩
        · exact ⟨by omega, hj.2⟩
      have := Finset.card_le_card hsplit
      rw [Finset.card_insert_of_notMem (by simp; omega)] at this
      exact this
    have : (P - 1) * (1 + Ecl g i v) + (P - 1) ≤ (P - 1) * (1 + Ecl g N v) := by
      have : (P - 1) * (1 + Ecl g i v) + (P - 1) = (P - 1) * (1 + (Ecl g i v + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end FactorCounting.Lag

end M_Landing_LClassA

/-! ## Module FactorCounting.Dichotomy -/
section M_FactorCounting_Dichotomy

/-!
The dichotomy

* `H2 → Main` (the argument of the merged reduction `mo-376929.R1` with H1, redone for this API);
* `Main → ThreeRecurs → H2`;
* `¬ Tendsto F atTop atTop → H2` (pigeonhole) and `H2 → ¬ Tendsto F atTop atTop`.
Hence: either every positive integer appears, or `F n → ∞` (`dichotomy`), and
`Main ↔ H2 ↔ ThreeRecurs ↔ ¬ Tendsto F atTop atTop`.
-/

end M_FactorCounting_Dichotomy

/-! ## Module FactorCounting.NotH2 -/
section M_FactorCounting_NotH2

/-!
Structure under NOT-H2 (every value occurs only finitely often)

* `notH2_of_not_main`: if some positive integer is missing, every value occurs finitely often.
* `eventually_gt`: under NOT-H2, `F n → ∞`.
* `eventually_avoid`: the finitely many values taken up to time `T` eventually stop occurring.
* `omega_eventually_ge` (**height theorem, Ω form**): under NOT-H2, for every `K`, eventually
  every term has at least `K` prime factors counted with multiplicity. (Poverty-lemma induction.)
* `eventually_not_prime`: in particular, eventually no term is prime.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Every value occurs only finitely often. -/
def NotH2 : Prop := ∀ v : ℕ, ∃ N, ∀ n > N, F n ≠ v

/-- A proper divisor of a nonzero number has fewer prime factors. -/
lemma cardFactors_lt_of_dvd {d w : ℕ} (hd : d ∣ w) (hne : d ≠ w) (hw : w ≠ 0 := by omega) : Ω d < Ω w := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hw
  have he0 : e ≠ 0 := by rintro rfl; simp at hw
  have he1 : e ≠ 1 := by rintro rfl; simp at hne
  rw [cardFactors_mul hd0 he0]
  have : 0 < Ω e := cardFactors_pos_iff_one_lt.mpr (by omega)
  omega

end FactorCounting

end M_FactorCounting_NotH2

/-! ## Module FactorCounting.Runs -/
section M_FactorCounting_Runs

/-!
Runs of consecutive successors and the run bound under NOT-H2

* `run_values`: between two occurrences `a ≤ b` of `v` with no proper divisor of `v` occurring in
  `(a, b]`, every integer in `[F (a+1), F (b+1)]` is a term (the successors form a run).
* `minimal_le`: under NOT-H2 the minimal values (values `≥ 2` with no value `d`, `1 < d`, properly
  dividing them) are bounded (their first occurrences are followed by 3).
* `small_divisor`: under NOT-H2 there is `B` such that every value `≥ 2` has a divisor in `[2, B]`.
* `no_value_one_mod`: hence there is `P ≥ 2` such that no value `x ≥ 2` has `x % P = 1`.
* `run_bound`: under NOT-H2 every such run has fewer than `P` elements; equivalently a value occurs
  fewer than `P - 1` additional times while its proper divisors are absent (`occ_run_bound`).
(This is the run bound of notes/04 §3.2, with the Jacobsthal constant replaced by `P = (B+2)!`.)
-/

namespace FactorCounting

/-- A value `w ≥ 2` none of whose proper divisors `> 1` is a value. -/
def IsMinimalValue (w : ℕ) : Prop :=
  (∃ t, F t = w) ∧ 2 ≤ w ∧ ∀ j, F j ∣ w → F j = 1 ∨ F j = w

lemma minimal_le (h : NotH2) : ∃ B, ∀ w, IsMinimalValue w → w ≤ B := by
  obtain ⟨N, hN⟩ := h 3
  refine ⟨N, fun w ⟨⟨t0, ht0⟩, hw2, hmin⟩ => ?_⟩
  classical
  have ex : ∃ t, F t = w := ⟨t0, ht0⟩
  have ft : F (Nat.find ex) = w := Nat.find_spec ex
  have ht2 : 2 ≤ Nat.find ex := by
    by_contra hlt
    rcases (show Nat.find ex = 0 ∨ Nat.find ex = 1 by omega) with h0 | h0
    · rw [h0, F_zero] at ft; omega
    · rw [h0, F_one] at ft; omega
  have h3 : F (Nat.find ex + 1) = 3 := first_primitive_three ht2 ft
    (fun j hj hd => (hmin j hd).resolve_right (Nat.find_min ex hj))
  have : Nat.find ex + 1 ≤ N := by
    by_contra hc
    exact hN (Nat.find ex + 1) (by omega) h3
  have := F_le (Nat.find ex)
  omega

lemma small_divisor (h : NotH2) :
    ∃ B, ∀ v, (∃ t, F t = v) → 2 ≤ v → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ v := by
  obtain ⟨B, hB⟩ := minimal_le h
  refine ⟨B, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv hv2
  by_cases hm : ∀ j, F j ∣ v → F j = 1 ∨ F j = v
  · exact ⟨v, hv2, hB v ⟨hv, hv2, hm⟩, dvd_rfl⟩
  · push Not at hm
    obtain ⟨j, hjd, hj1, hjv⟩ := hm
    have hpos : 0 < F j := F_pos j
    have hlt : F j < v := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hjd) hjv
    obtain ⟨e, he2, heB, hed⟩ := ih (F j) hlt ⟨j, rfl⟩ (by omega)
    exact ⟨e, he2, heB, hed.trans hjd⟩

end FactorCounting

end M_FactorCounting_Runs

/-! ## Module FactorCounting.Multiplicity -/
section M_FactorCounting_Multiplicity

/-!
The multiplicity recursion under NOT-H2 (notes/04 §3.3, finite-time form)

`E N v` = number of times `j ≤ N` at which a proper divisor `> 1` of `v` occurs.

* `occ_window_le`: if no proper divisor `> 1` of `v` occurs in `(c, N]`, then `v` occurs at most
  `P - 1` times in `(c, N]`.
* `occ_le_mul` (**multiplicity recursion**): under NOT-H2 there is `P ≥ 2` with
  `occ N v ≤ (P - 1) * (1 + E N v)` for all `N` and all `v ≥ 2`.
-/

namespace FactorCounting

/-- Occurrences up to `N` of proper divisors `> 1` of `v`. -/
def E (N v : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1)).card

end FactorCounting

end M_FactorCounting_Multiplicity

/-! ## Module FactorCounting.TheoremA -/
section M_FactorCounting_TheoremA

/-!
Theorem A (notes/04), in the form `(2Jτ)^Ω`, and Corollary B

* `E_le_sum`: `E N v ≤ ∑_{d ∣ v, 1 < d < v} occ N d`.
* `occ_le_pow` (under NOT-H2): there is `J ≥ 1` with `occ N v ≤ (2 J τ(v))^{Ω(v)}` for all `N`, `v ≥ 2`.
* `theoremA` (under NOT-H2): `F (n+1) ≤ 2 + τ(x) (2 J τ(x))^{Ω(x)}`, `x = F n`, for all `n ≥ 1`.
  (notes/04 has the sharper `3 (2JW)^{W+1}`; this weaker form already bounds `F (n+1)` by a
  function of `Ω(F n)` and `τ(F n)`.)
* `main_iff_omega_liminf` (**Corollary B**): every positive integer appears iff infinitely many
  terms have at most `K` prime factors (with multiplicity), for some `K`.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma card_divisors_mono {d v : ℕ} (hd : d ∣ v) (hv : v ≠ 0 := by omega) :
    d.divisors.card ≤ v.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hv hd)

end FactorCounting

end M_FactorCounting_TheoremA

/-! ## Module FactorCounting.MainOfF -/
section M_FactorCounting_MainOfF

/-!
The closing step: Theorem F implies the conjecture (notes/04 §23 + coordinator's closing step)

* `two_pow_cardFactors_le`: `2^Ω(v) ≤ v` (`v ≥ 1`); `cardFactors_le_log`: `Ω(v) ≤ log₂ v`.
* `card_divisors_le_two_pow_cardFactors`: `τ(v) ≤ 2^Ω(v)`.
* `TheoremF K b`: for all large `N`, at least `b N` indices `n ∈ (0, N]` have `Ω(F n) < K N`.
* `Bd J k`: explicit bound: `V = 2 + 2^k (2J 2^k)^k`, `Bd J k = 2 + V (2 J V)^{log₂ V}`.
* `main_of_F`: if `TheoremF K b` and for every `J` there are arbitrarily large `N` with
  `Bd J (K N) < b N`, then every positive integer appears.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Splitting off the smallest prime factor. -/
lemma minFac_split {v : ℕ} (hv : 2 ≤ v) :
    v = v.minFac * (v / v.minFac) ∧ (v.minFac).Prime ∧ 1 ≤ v / v.minFac ∧ v / v.minFac < v ∧
      Ω v = Ω (v / v.minFac) + 1 := by
  have hp : (v.minFac).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd v
  have heq : v = v.minFac * (v / v.minFac) := (Nat.mul_div_cancel' hdv).symm
  have hy : 1 ≤ v / v.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  refine ⟨heq, hp, hy, Nat.div_lt_self (by omega) hp.one_lt, ?_⟩
  conv_lhs => rw [heq]
  rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_eq_one_iff_prime.mpr hp]
  ring

lemma two_pow_cardFactors_le {v : ℕ} (hv : v ≠ 0) : 2 ^ Ω v ≤ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    have := ih _ hlt (by omega)
    rw [hΩ, pow_succ]
    calc 2 ^ Ω (v / v.minFac) * 2 ≤ (v / v.minFac) * v.minFac :=
          Nat.mul_le_mul this hp.two_le
      _ = v := by rw [mul_comm]; exact heq.symm

lemma cardFactors_le_log {v : ℕ} (hv : v ≠ 0) : Ω v ≤ Nat.log 2 v :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_cardFactors_le hv)

lemma card_divisors_le_two_pow_cardFactors {v : ℕ} (hv : v ≠ 0) : v.divisors.card ≤ 2 ^ Ω v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    set p := v.minFac
    set y := v / p
    have hsub : v.divisors ⊆ y.divisors ∪ y.divisors.image (p * ·) := by
      intro d hd
      have hdv := Nat.dvd_of_mem_divisors hd
      rw [Finset.mem_union, Finset.mem_image]
      by_cases hpd : p ∣ d
      · right
        obtain ⟨e, rfl⟩ := hpd
        refine ⟨e, Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
        rw [heq] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdv
      · left
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        have hcop : Nat.Coprime d p :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
        rw [heq] at hdv
        exact hcop.dvd_of_dvd_mul_left hdv
    have h1 := Finset.card_le_card hsub
    have h2' := Finset.card_union_le y.divisors (y.divisors.image (p * ·))
    have h3 : (y.divisors.image (p * ·)).card ≤ y.divisors.card := Finset.card_image_le
    have h4 := ih y hlt (by omega)
    rw [hΩ, pow_succ]
    omega

end FactorCounting

end M_FactorCounting_MainOfF

/-! ## Module Landing.LClassA2 -/
section M_Landing_LClassA2

/-!
Theorem A in class form, part 2 (notes/08b Lemma 2.4, Corollary 2.5), under NoRec

* `cl_occ_pow` (Lemma 2.4): `cocc N v ≤ C₀ (2 J τ(v))^{Ω(v)}` for all `v ≥ 2`, `N`.
* `cl_succ_le` (Cor. 2.5(a)): if `Ω(g(c n)) < k` then `c(n+1) ≤ (T₁+1) + 2^k · C₀ (2J 2^k)^k`.
* `cl_count_small` (Cor. 2.5(b)): `#{m ≤ M : c m ≤ V} ≤ (T₁+1) + V · C₀ (2JV)^{log₂ V}`.
All constants depend on `g` only, not on `N` or `M`.
-/

namespace FactorCounting.Lag

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {g : ℕ → ℕ}

lemma Ecl_le_sum (hg : DivMap g) (N v : ℕ) (hv : v ≠ 0) :
    Ecl g N v ≤ ∑ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v), cocc g N d := by
  unfold Ecl cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c g j))
    (t := v.divisors.filter (fun d => 1 < d ∧ d < v))]
  · apply Finset.sum_le_sum
    intro d _
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨_, hd, hne, h1⟩ := hj
    have hpos := cl_pos hg j
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hv⟩, by omega, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne⟩

/-- Class 1 is visited at most `T₁ + 1` times. -/
lemma cocc_one_le {T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c g n) ≠ 1) (N : ℕ) : cocc g N 1 ≤ T₁ + 1 := by
  unfold cocc
  calc ((Finset.range (N + 1)).filter (fun j => g (c g j) = 1)).card
      ≤ (Finset.range (T₁ + 1)).card := by
        apply Finset.card_le_card; intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        by_contra hc; exact hT₁ j (by omega) hj.2
    _ = T₁ + 1 := Finset.card_range _

/-- **Lemma 2.4.** -/
theorem cl_occ_pow (hg : DivMap g) (h : NoRec g) :
    ∃ J C₀ T₁, 1 ≤ J ∧ 1 ≤ C₀ ∧ (∀ n > T₁, g (c g n) ≠ 1) ∧ T₁ + 1 ≤ C₀ ∧
      ∀ v, 2 ≤ v → ∀ N, cocc g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v) := by
  obtain ⟨P, T₁, hP2, hT₁, hrec⟩ := cl_occ_le_mul hg h
  refine ⟨P, T₁ + 2, T₁, by omega, by omega, hT₁, by omega, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv N
  set J := P
  set C₀ := T₁ + 2
  set t := v.divisors.card
  set k := Ω v
  have ht : 1 ≤ t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hk : 1 ≤ k := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hterm : ∀ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v),
      cocc g N d ≤ C₀ * (2 * J * t) ^ (k - 1) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdv, _⟩, h1, h2⟩ := hd
    have hrec' := ih d h2 (by omega) N
    have hΩ : Ω d ≤ k - 1 := by
      have := cardFactors_lt_of_dvd hdv (by omega); omega
    have hτ : d.divisors.card ≤ t := card_divisors_mono hdv
    calc cocc g N d ≤ C₀ * (2 * J * d.divisors.card) ^ (Ω d) := hrec'
      _ ≤ C₀ * (2 * J * t) ^ (Ω d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by gcongr) _)
      _ ≤ C₀ * (2 * J * t) ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hΩ)
  set B := (2 * J * t) ^ (k - 1)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hE : Ecl g N v ≤ t * (C₀ * B) := by
    refine (Ecl_le_sum hg N v (by omega)).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hmain := hrec v N
  have hpow : (2 * J * t) ^ k = 2 * J * t * B := by
    simp only [B]; rw [← pow_succ']; congr 1; omega
  -- cocc ≤ (T₁+1) + (J-1)(1+E) ≤ J (C₀ + E) ≤ J C₀ (1 + t B) ≤ C₀ · 2 J t B
  have h1 : cocc g N v ≤ J * (C₀ + Ecl g N v) := by
    have : (J - 1) * (1 + Ecl g N v) ≤ J * (1 + Ecl g N v) := Nat.mul_le_mul_right _ (by omega)
    have e : J * (C₀ + Ecl g N v) = J * (T₁ + 1) + J * (1 + Ecl g N v) := by simp only [C₀]; ring
    have : T₁ + 1 ≤ J * (T₁ + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : J * (C₀ + Ecl g N v) ≤ J * (C₀ + t * (C₀ * B)) := Nat.mul_le_mul_left _ (by omega)
  have h3 : J * (C₀ + t * (C₀ * B)) ≤ C₀ * (2 * J * t * B) := by
    have htB : 1 ≤ t * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : J * (C₀ + t * (C₀ * B)) = J * C₀ * (1 + t * B) := by ring
    have e2 : C₀ * (2 * J * t * B) = J * C₀ * (2 * (t * B)) := by ring
    rw [e1, e2]; exact Nat.mul_le_mul_left _ (by omega)
  rw [hpow]
  exact h1.trans (h2.trans h3)

/-- **Corollary 2.5(a).** -/
theorem cl_succ_le {J C₀ T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c g n) ≠ 1) (hJ : 1 ≤ J)
    (hocc : ∀ v, 2 ≤ v → ∀ N, cocc g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v))
    {n k : ℕ} (hn : 1 ≤ n) (hk : Ω (g (c g n)) < k) (hpos : 1 ≤ g (c g n)) :
    c g (n + 1) ≤ (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) := by
  set s := g (c g n)
  have hs0 : s ≠ 0 := by omega
  refine (show c g (n + 1) ≤ Dg g n s by rw [c_succ hn]; exact Nat.sub_le _ _).trans ?_
  rw [Dg_eq_sum n hs0, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hs0)]
  have h1 := cocc_one_le hT₁ n
  have hτ : s.divisors.card ≤ 2 ^ k :=
    (card_divisors_le_two_pow_cardFactors hs0).trans (Nat.pow_le_pow_right (by norm_num) hk.le)
  have hb1 : 1 ≤ 2 * J * 2 ^ k := by have := Nat.one_le_two_pow (n := k); nlinarith
  have hterm : ∀ d ∈ s.divisors.erase 1, cocc g n d ≤ C₀ * (2 * J * 2 ^ k) ^ k := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd1, hds, _⟩ := hd
    have hd2 : 2 ≤ d := by have := Nat.pos_of_dvd_of_pos hds (by omega); omega
    refine (hocc d hd2 n).trans (Nat.mul_le_mul_left _ ?_)
    calc (2 * J * d.divisors.card) ^ (Ω d) ≤ (2 * J * 2 ^ k) ^ (Ω d) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((card_divisors_mono hds hs0).trans hτ)) _
      _ ≤ (2 * J * 2 ^ k) ^ k := by
          apply Nat.pow_le_pow_right hb1
          rcases eq_or_ne d s with rfl | hne
          · exact hk.le
          · exact ((cardFactors_lt_of_dvd hds hne hs0).trans hk).le
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul] at this
  have hc : (s.divisors.erase 1).card ≤ 2 ^ k := Finset.card_erase_le.trans hτ
  have := Nat.mul_le_mul_right (C₀ * (2 * J * 2 ^ k) ^ k) hc
  omega

/-- **Corollary 2.5(b).** -/
theorem cl_count_small (hg : DivMap g) {J C₀ T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c g n) ≠ 1) (hJ : 1 ≤ J)
    (hocc : ∀ v, 2 ≤ v → ∀ N, cocc g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v)) (M V : ℕ) :
    ((Finset.range (M + 1)).filter (fun m => c g m ≤ V)).card ≤
      (T₁ + 1) + V * (C₀ * (2 * J * V) ^ (Nat.log 2 V)) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun m => g (c g m)) (t := Finset.range (V + 1))]
  · have hfib : ∀ s ∈ Finset.range (V + 1),
        (((Finset.range (M + 1)).filter (fun m => c g m ≤ V)).filter
          (fun m => g (c g m) = s)).card ≤ cocc g M s := by
      intro s _
      unfold cocc
      apply Finset.card_le_card
      intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    refine (Finset.sum_le_sum hfib).trans ?_
    have hb : ∀ s ∈ Finset.range (V + 1), cocc g M s ≤
        (if s < 2 then (if s = 1 then T₁ + 1 else 0) else C₀ * (2 * J * V) ^ (Nat.log 2 V)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      split_ifs with h2 h1
      · subst h1; exact cocc_one_le hT₁ M
      · have hs0 : s = 0 := by omega
        subst hs0
        unfold cocc
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj; have := cl_pos hg j; omega
      · have hs2 : 2 ≤ s := by omega
        refine (hocc s hs2 M).trans (Nat.mul_le_mul_left _ ?_)
        have hτ : s.divisors.card ≤ V := (Nat.card_divisors_le_self s).trans (by omega)
        have hΩ : Ω s ≤ Nat.log 2 V :=
          (cardFactors_le_log (by omega)).trans (Nat.log_mono_right (by omega))
        have hV1 : 1 ≤ V := by omega
        have hbase : 1 ≤ 2 * J * V := by nlinarith
        calc (2 * J * s.divisors.card) ^ (Ω s) ≤ (2 * J * V) ^ (Ω s) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτ) _
          _ ≤ (2 * J * V) ^ (Nat.log 2 V) := Nat.pow_le_pow_right hbase hΩ
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    have hc1 : ((Finset.range (V + 1)).filter (fun s => s < 2) |>.filter (fun s => s = 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb; omega
    have hc2 : ((Finset.range (V + 1)).filter (fun s => ¬ s < 2)).card ≤ V := by
      calc ((Finset.range (V + 1)).filter (fun s => ¬ s < 2)).card
          ≤ (Finset.Ico 2 (V + 1)).card := by
            apply Finset.card_le_card; intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            simp only [Finset.mem_Ico]; omega
        _ ≤ V := by simp
    have := Nat.mul_le_mul_right (C₀ * (2 * J * V) ^ (Nat.log 2 V)) hc2
    have := Nat.mul_le_mul_right (T₁ + 1) hc1
    omega
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm
    simp only [Finset.mem_coe, Finset.mem_range]
    have := cl_le hg (c_pos hg.one m)
    omega

end FactorCounting.Lag

end M_Landing_LClassA2

/-! ## Module Landing.LClassE -/
section M_Landing_LClassE

/-!
Theorem E in class form (notes/08b Lemma 2.6), exact finite form

Same as `SmallMass.smallMass`, with classes in place of values; in (II) `d = 1` is allowed.
-/

namespace FactorCounting.Lag

open Finset

variable {g : ℕ → ℕ}

/-- Pair injectivity for terms: `(c n, c (n+1))` are pairwise distinct for `n ≥ 1`. -/
theorem term_pair_injOn : Set.InjOn (fun n => (c g n, c g (n + 1))) {n | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [Prod.mk.injEq] at hab
  apply class_pair_injOn (g := g) ha hb
  simp only [Prod.mk.injEq]
  exact ⟨by rw [hab.1], hab.2⟩

theorem cl_smallMass (hg : DivMap g) {N V Hh D τm : ℕ}
    (hτ : ∀ n ≤ N, (c g n).divisors.card ≤ τm) (hV : τm * Hh ≤ V) (hV2 : 2 ≤ V) (hD : 1 ≤ D)
    (hbig : 2 * (((N + 1) / (Hh + 1)) * ((N + 1) / D + 1)) ^ 2 + 2 ≤ N) :
    N ≤ 4 * ((range (N + 1)).filter (fun n => c g n ≤ V)).card ∨ ∃ d < D, Hh < cocc g N d := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hI, hII⟩ := hcon
  set small := ((range (N + 1)).filter (fun n => c g n ≤ V)).card
  -- B: times n < N whose successor exceeds V
  set B := (range N).filter (fun n => V < c g (n + 1))
  have hBc : ((range N).filter (fun n => ¬ V < c g (n + 1))).card ≤ small := by
    refine card_le_card_of_injOn (fun n => n + 1) (fun n hn => ?_) (fun a _ b _ h => by simpa using h)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, not_lt] at hn
    simp only [mem_coe, mem_filter, mem_range]
    exact ⟨by omega, hn.2⟩
  -- heavy values
  set Hv := (range (N + 2)).filter (fun d => Hh < cocc g N d)
  have hHv : Hv.card * (Hh + 1) ≤ N + 1 := by
    have h1 : Hv.card * (Hh + 1) ≤ ∑ d ∈ Hv, cocc g N d := by
      rw [card_eq_sum_ones, sum_mul, one_mul]
      apply sum_le_sum; intro d hd; simp only [Hv, mem_filter] at hd; omega
    have h2 : ∑ d ∈ Hv, cocc g N d ≤ N + 1 := by
      unfold cocc
      rw [← card_biUnion]
      · refine (card_le_card ?_).trans (by simp : (range (N + 1)).card ≤ N + 1)
        intro j hj
        simp only [mem_biUnion, mem_filter] at hj
        obtain ⟨_, _, hj, _⟩ := hj; exact hj
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [disjoint_filter]; intro j _ h1 h2; exact hab (h1.symm.trans h2)
    omega
  have hHvc : Hv.card ≤ (N + 1) / (Hh + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hHv
  -- every c g n with n ∈ B lies in H'
  set kmax := (N + 1) / D
  set H' := (Hv ×ˢ range (kmax + 1)).image (fun p => p.1 * p.2)
  have hH'c : H'.card ≤ ((N + 1) / (Hh + 1)) * (kmax + 1) := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ hHvc
  have hmemH' : ∀ n ∈ B, c g n ∈ H' := by
    intro n hn
    simp only [B, mem_filter, mem_range] at hn
    obtain ⟨hnN, hlarge⟩ := hn
    have hn1 : 1 ≤ n := by
      by_contra h0; have : n = 0 := by omega
      subst this; rw [c_one] at hlarge; omega
    -- some divisor of c g n is heavy
    have hcls0 : g (c g n) ≠ 0 := (Nat.pos_of_ne_zero (by have := hg.pos _ (c_pos hg.one n); omega)).ne'
    have hτcls : (g (c g n)).divisors.card ≤ τm :=
      (Finset.card_le_card (Nat.divisors_subset_of_dvd (c_pos hg.one n).ne' (hg.dvd _ (c_pos hg.one n)))).trans
        (hτ n (by omega))
    have hex : ∃ d ∈ (g (c g n)).divisors, Hh < cocc g n d := by
      by_contra hno
      push Not at hno
      have : c g (n + 1) ≤ τm * Hh := by
        have hcs : c g (n + 1) ≤ Dg g n (g (c g n)) := by rw [c_succ hn1]; omega
        refine hcs.trans ?_
        rw [Dg_eq_sum n hcls0]
        calc ∑ d ∈ (g (c g n)).divisors, cocc g n d ≤ ∑ _d ∈ (g (c g n)).divisors, Hh :=
              sum_le_sum hno
          _ = (g (c g n)).divisors.card * Hh := by rw [sum_const, smul_eq_mul]
          _ ≤ τm * Hh := Nat.mul_le_mul_right _ hτcls
      omega
    obtain ⟨d, hd, hocc⟩ := hex
    have hdv : d ∣ c g n := (Nat.dvd_of_mem_divisors hd).trans (hg.dvd _ (c_pos hg.one n))
    have hFn := c_pos hg.one n
    have hFle := c_le (g := g) n
    have hoccN : Hh < cocc g N d := by
      have := cocc_split (g := g) d (show n ≤ N by omega); omega
    have hdD : D ≤ d := by
      by_contra hlt; push Not at hlt; have := hII d hlt; omega
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv hFn
    have hdN : d < N + 2 := by have := Nat.le_of_dvd hFn hdv; omega
    obtain ⟨k, hk⟩ := hdv
    have hkle : k ≤ kmax := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc k * D ≤ k * d := Nat.mul_le_mul_left _ hdD
        _ = c g n := by rw [hk, mul_comm]
        _ ≤ N + 1 := by omega
    exact mem_image.mpr ⟨(d, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hdN, hoccN⟩,
      mem_range.mpr (by omega)⟩, hk.symm⟩
  -- B2: n with n, n+1 ∈ B
  set B2 := (range (N - 1)).filter (fun n => n ∈ B ∧ n + 1 ∈ B)
  have pos_of_mem : ∀ n, n ∈ (B2 : Set ℕ) → n ∈ {n : ℕ | 1 ≤ n} := by
    intro n hn
    simp only [B2, B, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
    by_contra h0; have : n = 0 := by omega
    subst this; have := hn.2.1.2; rw [c_one] at this; omega
  have hB2 : B2.card ≤ H'.card ^ 2 := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun n => (c g n, c g (n + 1))) (fun n hn => ?_)
      (fun a ha b hb h => term_pair_injOn (pos_of_mem a ha) (pos_of_mem b hb) h)
    simp only [B2, coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    exact mem_product.mpr ⟨hmemH' n hn.2.1, hmemH' (n + 1) hn.2.2⟩
  have hB2low : N - 1 ≤ B2.card + 2 * small := by
    have hsub : range (N - 1) ⊆ B2 ∪ ((range N).filter (fun n => ¬ V < c g (n + 1)) ∪
        ((range N).filter (fun n => ¬ V < c g (n + 1))).image (fun n => n - 1)) := by
      intro n hn
      rw [mem_range] at hn
      simp only [mem_union, B2, mem_filter, mem_range, B, mem_image]
      by_cases h1 : V < c g (n + 1)
      · by_cases h2 : V < c g (n + 1 + 1)
        · left; exact ⟨hn, ⟨by omega, h1⟩, ⟨by omega, h2⟩⟩
        · right; right; exact ⟨n + 1, ⟨by omega, h2⟩, by omega⟩
      · right; left; exact ⟨by omega, h1⟩
    have := card_le_card hsub
    have h1 := card_union_le B2 ((range N).filter (fun n => ¬ V < c g (n + 1)) ∪
        ((range N).filter (fun n => ¬ V < c g (n + 1))).image (fun n => n - 1))
    have h2 := card_union_le ((range N).filter (fun n => ¬ V < c g (n + 1)))
        (((range N).filter (fun n => ¬ V < c g (n + 1))).image (fun n => n - 1))
    have h3 : (((range N).filter (fun n => ¬ V < c g (n + 1))).image (fun n => n - 1)).card ≤
        ((range N).filter (fun n => ¬ V < c g (n + 1))).card := card_image_le
    simp only [card_range] at this
    omega
  have hsq : H'.card ^ 2 ≤ (((N + 1) / (Hh + 1)) * (kmax + 1)) ^ 2 := Nat.pow_le_pow_left hH'c 2
  omega

end FactorCounting.Lag

end M_Landing_LClassE

/-! ## Module FactorCounting.Counter -/
section M_FactorCounting_Counter

/-!
The counter-visit identity (notes/04 U11), unconditional

For an arbitrary integer `v`, the counter `D t v = #{j ≤ t : F j ∣ v}` moves in unit steps.
* `counter_hit`: every integer `y` with `D s v < y ≤ D N v` (`s ≤ N`) equals `D t v` for exactly one
  `t ∈ (s, N]` with `F t ∣ v`.
* `counter_hit_value`: if moreover `F t = v` then `y = F (t+1)` is a value.
* `nonvalue_count_le`: for `v ≥ 2`, the number of non-values in `(2, D N v]` is at most `E N v`
  (occurrences up to `N` of proper divisors `> 1` of `v`).
* `D_eq_two_add_occ_add_E`: `D N v = 2 + occ N v + E N v` for `N ≥ 1`, `v ≥ 2`.
-/

end M_FactorCounting_Counter

/-! ## Module FactorCounting.NT.SmallDivisor -/
section M_FactorCounting_NT_SmallDivisor

/-!
L5, combinatorial part: small divisors of integers with many prime factors (Mathlib only)

* `minFac_pow_cardFactors_le`: `(minFac m)^Ω(m) ≤ m` for `m ≥ 1`.
* `exists_small_divisor`: if `1 ≤ m`, `j ≤ K ≤ Ω m`, there is `d ∣ m` with `Ω d = j` and
  `d^K ≤ m^j` (`d` = product of the `j` smallest prime factors, built by peeling `minFac`).
* `sd_card_multiples_Ico_le`: `#{m ∈ [a, a+H) : d ∣ m} ≤ H/d + 1` (`1 ≤ a`, `1 ≤ d`).
* `card_covered_le`: `#{m ∈ [a, a+H) : ∃ d ∈ 𝒟, d ∣ m} ≤ Σ_{d ∈ 𝒟} (H/d + 1)` (all `d ≥ 1`).
* `card_bigOmega_le`: if `1 ≤ a`, `a + H ≤ N + 2`, `1 ≤ K`, `j ≤ K`, `(N+1)^j ≤ D^K`, then
  `#{m ∈ [a, a+H) : K ≤ Ω m} ≤ Σ_{d ∈ [1,D], Ω d = j} (H/d + 1)`.
* `card_bigOmega_le_real`: the same, `≤ H · Σ_{d ∈ [1,D], Ω d = j} 1/d + D`.
-/

end M_FactorCounting_NT_SmallDivisor

/-! ## Module FactorCounting.WindowCounter -/
section M_FactorCounting_WindowCounter

/-!
L6: the window counter-visit inequality (notes/04 §28 L6), unconditional

Window `(T, N]` (as `Finset.Ico (T+1) (N+1)`), value `v ≥ 2`, any predicate `Φ`.
* `winH T N v`  = #{t ∈ (T, N] : F t = v}
* `winP T N v`  = #{t ∈ (T, N] : F t ∣ v, 1 < F t < v}
* `winX Φ T N v` = #{t ∈ (T, N] : F t = v ∧ Φ (F (t+1))}
* `occ_eq_add_winH`, `winP_eq_sum`: `occ N v = occ T v + winH`, `winP = Σ_{e ∣ v, 1<e<v} winH e`.
* `sum_winX_le`: `Σ_v winX ≤ #{t ∈ (T,N] : Φ (F (t+1))}`.
* `windowDensity_of_smallDiv`: L5 glue — `Σ_{smallDiv D j} 1/d ≤ R`, `R + D/E ≤ η` ⇒ `WindowDensity`.
* `window_length`: `D N v = D T v + winH + winP` (for `1 ≤ T ≤ N`).
* `window_hits`: #{y ∈ (D T v, D N v] : Φ y} ≤ winP + winX.
* `window_density`: if every interval `[a, a+H) ⊆ [1, N+2)` with `E ≤ H` contains at most `η H`
  integers outside `Φ`, and `0 ≤ η ≤ 1/2`, then `winH ≤ η/(1-η) · winP + E + 2 winX`.
-/

namespace FactorCounting

section Window

variable (Φ : ℕ → Prop) [DecidablePred Φ]

/-- Density hypothesis on `[1, N+2)`: every interval `[a, a+H)` with `1 ≤ a`, `a + H ≤ N + 2`,
`E ≤ H` contains at most `η H` integers outside `Φ`. -/
def WindowDensity (N E : ℕ) (η : ℝ) : Prop :=
  ∀ a H : ℕ, 1 ≤ a → a + H ≤ N + 2 → E ≤ H →
    (((Finset.Ico a (a + H)).filter (fun y => ¬ Φ y)).card : ℝ) ≤ η * H

end Window

end FactorCounting

end M_FactorCounting_WindowCounter

/-! ## Module FactorCounting.WeightedSum -/
section M_FactorCounting_WeightedSum

/-!
Weighted-sum lemma (notes/04 §28 L7; replaces the Dirichlet series)

Let `Hs W = ∑_{t ∈ [2, W]} 1/t`. If `κ ≥ 0`, `κ · Hs W ≤ 1/2`, `h ≥ 0`, and for every `v ∈ [2, W]`
`h v ≤ κ ∑_{e ∈ [2, W], e ∣ v, e ≠ v} h e + a v`, then
`∑_{v ∈ [2, W]} h v / v ≤ 2 ∑_{v ∈ [2, W]} a v / v`.
-/

namespace FactorCounting

open Finset

lemma recip_multiples_Icc (W e : ℕ) (he : 1 ≤ e) :
    ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v ≤
      (1 / e) * ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
  have hinj : Set.InjOn (· / e) ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    rw [← Nat.mul_div_cancel' ha.2.1, ← Nat.mul_div_cancel' hb.2.1, hab]
  have hsub : ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v)).image (· / e) ⊆ Icc 2 W := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    simp only [mem_filter, mem_Icc] at hv
    obtain ⟨⟨h2, hW⟩, ⟨k, rfl⟩, hne⟩ := hv
    rw [Nat.mul_div_cancel_left _ (by omega), mem_Icc]
    have hk : k ≠ 1 := by rintro rfl; simp at hne
    have hk0 : k ≠ 0 := by rintro rfl; simp at h2
    constructor
    · omega
    · exact le_trans (Nat.le_mul_of_pos_left k (by omega)) hW
  calc ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v
      = ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 / (e : ℝ)) * (1 / ((v / e : ℕ) : ℝ)) := by
        apply sum_congr rfl
        intro v hv
        have hd := (mem_filter.mp hv).2.1
        rw [one_div_mul_one_div]
        congr 1
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
    _ = (1 / (e : ℝ)) * ∑ t ∈ ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v)).image (· / e),
          (1 : ℝ) / t := by rw [mul_sum, sum_image hinj]
    _ ≤ (1 / e) * ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem weighted_sum {W : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ 1 / 2) (h a : ℕ → ℝ) (hh0 : ∀ v, 0 ≤ h v)
    (hrec : ∀ v ∈ Icc 2 W,
      h v ≤ κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v) :
    ∑ v ∈ Icc 2 W, h v / v ≤ 2 * ∑ v ∈ Icc 2 W, a v / v := by
  classical
  set Hs := ∑ t ∈ Icc 2 W, (1 : ℝ) / t
  set S := ∑ v ∈ Icc 2 W, h v / v
  set A := ∑ v ∈ Icc 2 W, a v / v
  have hS0 : 0 ≤ S := sum_nonneg fun v hv => div_nonneg (hh0 v) (by positivity)
  -- the double sum
  have hswap : ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e
      ≤ Hs * S := by
    calc ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e
        = ∑ v ∈ Icc 2 W, ∑ e ∈ Icc 2 W, (if e ∣ v ∧ e ≠ v then h e * (1 / (v : ℝ)) else 0) := by
          apply sum_congr rfl; intro v _
          rw [mul_sum, sum_filter]; apply sum_congr rfl; intro e _
          split_ifs <;> ring
      _ = ∑ e ∈ Icc 2 W, ∑ v ∈ Icc 2 W, (if e ∣ v ∧ e ≠ v then h e * (1 / (v : ℝ)) else 0) :=
          sum_comm
      _ = ∑ e ∈ Icc 2 W, h e * ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v := by
          apply sum_congr rfl; intro e _
          rw [mul_sum, sum_filter]
      _ ≤ ∑ e ∈ Icc 2 W, h e * ((1 / (e : ℝ)) * Hs) := by
          apply sum_le_sum; intro e he
          apply mul_le_mul_of_nonneg_left _ (hh0 e)
          exact recip_multiples_Icc W e (by simp only [mem_Icc] at he; omega)
      _ = Hs * S := by rw [mul_sum]; apply sum_congr rfl; intro e _; ring
  have hstep : S ≤ κ * (Hs * S) + A := by
    calc S = ∑ v ∈ Icc 2 W, h v * (1 / (v : ℝ)) := by
            apply sum_congr rfl; intro v _; ring
      _ ≤ ∑ v ∈ Icc 2 W, (κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v) *
            (1 / (v : ℝ)) := by
          apply sum_le_sum; intro v hv
          exact mul_le_mul_of_nonneg_right (hrec v hv) (by positivity)
      _ = κ * ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) *
            ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + A := by
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro v _; ring
      _ ≤ κ * (Hs * S) + A := by gcongr
  have : κ * (Hs * S) ≤ S / 2 := by
    calc κ * (Hs * S) = (κ * Hs) * S := by ring
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hκ hS0
      _ = S / 2 := by ring
  linarith

end FactorCounting

end M_FactorCounting_WeightedSum

/-! ## Module Landing.LClassF -/
section M_Landing_LClassF

/-!
Window inequality and Theorem F in class form (notes/08b Lemmas 2.7, 2.8), exact finite form

Class map `g`, window `(T, N]`, `1 ≤ T ≤ N`. A term `y` is *low* if `Ω(g y) < K`.
* `cl_window_length`: `Dg N v = Dg T v + hC v + PC v` (`PC` counts visits in the window to classes
  dividing `v` other than `v`, including class 1).
* `cl_window_hits`: #{y ∈ (Dg T v, Dg N v] : low y} ≤ PC v + xC v.
* `cl_window_density`: with `WindowDensity (fun y => Ω y < K) N E η`, `hC ≤ κ PC + E + 2 xC`.
* `cl_theoremF_core`: the class form of `theoremF_core`; `False` under explicit size conditions with
  `Sb = 2 (E Hs + 3 (X + 1))`.
-/

namespace FactorCounting.Lag

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {g : ℕ → ℕ}

def hC (g : ℕ → ℕ) (T N v : ℕ) : ℕ := ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v)).card
def PC (g : ℕ → ℕ) (T N v : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) ∣ v ∧ g (c g t) ≠ v)).card
def xC (g : ℕ → ℕ) (K T N v : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v ∧ Ω (g (c g (t + 1))) < K)).card

lemma cl_window_length {T N : ℕ} (hTN : T ≤ N) (v : ℕ) :
    Dg g N v = Dg g T v + hC g T N v + PC g T N v := by
  rw [Dg_split v hTN, add_assoc]
  congr 1
  unfold hC PC
  rw [← card_union_of_disjoint]
  · congr 1; ext t
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g (c g t) = v
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  · rw [disjoint_filter]; intro t _ h1 h2; exact h2.2 h1

/-- Lag 1: the successor at a visit `t` of `v` is `Dg t v - 1`, so the low points are counted in the
window shifted down by one, `(Dg T v - 1, Dg N v - 1]`. -/
lemma cl_window_hits {K T N : ℕ} (hTN : T ≤ N) (v : ℕ) :
    ((Ioc (Dg g T v - 1) (Dg g N v - 1)).filter (fun y => Ω (g y) < K)).card ≤
      PC g T N v + xC g K T N v := by
  classical
  have hex : ∀ y ∈ (Ioc (Dg g T v - 1) (Dg g N v - 1)).filter (fun y => Ω (g y) < K),
      ∃ t, T < t ∧ t ≤ N ∧ g (c g t) ∣ v ∧ Dg g t v = y + 1 := by
    intro y hy
    simp only [mem_filter, mem_Ioc] at hy
    exact gen_counter_hit_exists hTN (by omega) (by omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ (Ioc (Dg g T v - 1) (Dg g N v - 1)).filter (fun y => Ω (g y) < K),
      τ y ∈ (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) ∣ v ∧ g (c g t) ≠ v) ∪
        (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v ∧ Ω (g (c g (t + 1))) < K) := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hτ y hy
    have hyK := (mem_filter.mp hy).2
    simp only [mem_union, mem_filter, mem_Ico]
    by_cases hv : g (c g (τ y)) = v
    · right
      refine ⟨⟨by omega, by omega⟩, hv, ?_⟩
      rw [c_succ (by omega), hv, h4, Nat.add_sub_cancel]; exact hyK
    · left; exact ⟨⟨by omega, by omega⟩, h3, hv⟩
  have hinj : Set.InjOn τ ((Ioc (Dg g T v - 1) (Dg g N v - 1)).filter (fun y => Ω (g y) < K) :
      Set ℕ) := by
    intro a ha b hb hab
    have h1 := (hτ a ha).2.2.2
    have h2 := (hτ b hb).2.2.2
    rw [hab] at h1
    omega
  exact (card_le_card_of_injOn τ hmaps hinj).trans (card_union_le _ _)

/-- Non-low integers have many prime factors: `Ω(g y) ≥ K → Ω y ≥ K`. -/
lemma cardFactors_cl_le (hg : DivMap g) {y : ℕ} (hy : 1 ≤ y) : Ω (g y) ≤ Ω y := by
  rcases eq_or_ne (g y) y with h | h
  · rw [h]
  · exact (cardFactors_lt_of_dvd (hg.dvd y hy) h).le

theorem cl_window_density (hg : DivMap g) {K T N E : ℕ} {η : ℝ} (hTN : T ≤ N)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hdens : WindowDensity (fun y => Ω y < K) N E η) (v : ℕ) :
    (hC g T N v : ℝ) ≤ η / (1 - η) * PC g T N v + E + 2 * xC g K T N v := by
  classical
  set h := hC g T N v
  set P := PC g T N v
  set x := xC g K T N v
  have hlen := cl_window_length (g := g) hTN v
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hκ0 : 0 ≤ η / (1 - η) := div_nonneg hη0 h1η.le
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hx0 : (0 : ℝ) ≤ x := by positivity
  by_cases hE : E ≤ h + P
  · set a := Dg g T v
    have hDN : Dg g N v ≤ N + 1 := Dg_le N v
    have ha1 : 1 ≤ a := by
      show 1 ≤ ((Finset.range (T + 1)).filter (fun j => g (c g j) ∣ v)).card
      exact Finset.card_pos.mpr ⟨0, by simp [c_zero, hg.one]⟩
    have hIco : Ioc (Dg g T v - 1) (Dg g N v - 1) = Ico a (a + (h + P)) := by
      ext y; simp only [mem_Ioc, mem_Ico, a]; omega
    have hd := hdens a (h + P) (by omega) (by omega) hE
    have hlow := cl_window_hits (g := g) (K := K) hTN v
    rw [hIco] at hlow
    -- non-low ⊆ {¬ Ω y < K}
    have hsplit := card_filter_add_card_filter_not (s := Ico a (a + (h + P)))
      (p := fun y => Ω (g y) < K)
    rw [Nat.card_Ico] at hsplit
    have hnonlow : ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card ≤
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω y < K)).card := by
      apply card_le_card; intro y hy
      simp only [mem_filter, mem_Ico, not_lt] at hy ⊢
      exact ⟨hy.1, le_trans hy.2 (cardFactors_cl_le hg (by omega))⟩
    have hR1 : (((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card : ℝ) +
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card = h + P := by
      exact_mod_cast (by omega : ((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card +
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card = h + P)
    have hR2 : (((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card : ℝ) ≤ η * (h + P) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnonlow
      push_cast at hd ⊢; linarith
    have hR3 : (((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card : ℝ) ≤ P + x := by
      exact_mod_cast hlow
    have key : (1 - η) * ((h : ℝ) + P) ≤ P + x := by nlinarith
    have hh : (h : ℝ) ≤ η / (1 - η) * P + x / (1 - η) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1η]; nlinarith
    have hx2 : x / (1 - η) ≤ 2 * x := by rw [div_le_iff₀ h1η]; nlinarith
    have hE0 : (0 : ℝ) ≤ E := by positivity
    linarith
  · push Not at hE
    have : (h : ℝ) < E := by exact_mod_cast (show h < E by omega)
    have : 0 ≤ η / (1 - η) * P := mul_nonneg hκ0 hP0
    linarith

end FactorCounting.Lag

end M_Landing_LClassF

/-! ## Module Landing.LClassFCore -/
section M_Landing_LClassFCore

/-!
Theorem F in class form, exact finite form (notes/08b Lemma 2.8)

`cl_theoremF_core`: `False` under the class-form size conditions, with
`X = #{n ∈ (T, N] : Ω(g(c n)) < K}`, `Hs = ∑_{t ∈ [2, N+1]} 1/t`, `Sb = 2 (E Hs + 3 (X + 1))`:
(H4') `4 ((T+1) + X + V Sb) < N`, (H5') `(T+1) + D Sb ≤ Hh`, (H5'') `(T+1) + X ≤ Hh`.
-/

namespace FactorCounting.Lag

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {g : ℕ → ℕ}

/-- `PC v ≤ hC 1 + ∑_{e ∈ [2, W], e ∣ v, e ≠ v} hC e` for `v ≤ W`. -/
lemma PC_le_sum (hg : DivMap g) {T N W v : ℕ} (hvW : v ≤ W) (hv : 1 ≤ v) :
    PC g T N v ≤ hC g T N 1 + ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), hC g T N e := by
  classical
  unfold PC
  have h1 : 1 ∉ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v) := by simp
  rw [← sum_insert (f := fun e => hC g T N e) h1]
  unfold hC
  rw [card_eq_sum_card_fiberwise (f := fun t => g (c g t))
    (t := insert 1 ((Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v)))]
  · apply sum_le_sum
    intro e _
    apply card_le_card
    intro t ht
    simp only [mem_filter] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq] at ht
    obtain ⟨_, hd, hne⟩ := ht
    have hpos := cl_pos hg t
    have hle : g (c g t) ≤ v := Nat.le_of_dvd (by omega) hd
    simp only [coe_insert, coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq, mem_Icc]
    by_cases h1 : g (c g t) = 1
    · exact Or.inl h1
    · exact Or.inr ⟨⟨by omega, by omega⟩, hd, hne⟩

theorem cl_theoremF_core (hg : DivMap g) {N T K E V Hh D τm : ℕ} {η : ℝ}
    (hT : 1 ≤ T) (hTN : T ≤ N) (hK : 1 ≤ K)
    (hdens : WindowDensity (fun y => Ω y < K) N E η) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hκ : η / (1 - η) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2)
    (hτ : ∀ n ≤ N, (c g n).divisors.card ≤ τm) (hV : τm * Hh ≤ V) (hV2 : 2 ≤ V) (hD : 1 ≤ D)
    (hbig : 2 * (((N + 1) / (Hh + 1)) * ((N + 1) / D + 1)) ^ 2 + 2 ≤ N)
    (hVN : V ≤ N + 1) (hDN : D ≤ N + 2)
    (hH4 : 4 * ((T : ℝ) + 1 + (((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).card : ℝ) +
      V * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      3 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).card : ℝ) + 1)))) < N)
    (hH5 : (T : ℝ) + 1 + D * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      3 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).card : ℝ) + 1))) ≤ Hh)
    (hH5' : T + 1 + ((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).card ≤ Hh) :
    False := by
  classical
  set W := N + 1
  set Hs := ∑ t ∈ Icc 2 W, (1 : ℝ) / t
  set X := ((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).card
  set κ := η / (1 - η)
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg hη0 h1η.le
  have hHs0 : 0 ≤ Hs := sum_nonneg fun t _ => by positivity
  set h : ℕ → ℝ := fun v => (hC g T N v : ℝ)
  set h1 : ℝ := (hC g T N 1 : ℝ)
  -- class-1 visits are low
  have hh1 : hC g T N 1 ≤ X := by
    unfold hC; apply card_le_card; intro t ht
    simp only [mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩; rw [ht.2, cardFactors_one]; omega
  have hh1R : h1 ≤ X := by simp only [h1]; exact_mod_cast hh1
  set a : ℕ → ℝ := fun v => κ * h1 + E + 2 * (xC g K T N v : ℝ)
  have hrec : ∀ v ∈ Icc 2 W, h v ≤ κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v := by
    intro v hv
    rw [mem_Icc] at hv
    have hwd := cl_window_density hg (v := v) hTN hη0 hη hdens
    have hP := PC_le_sum (T := T) (N := N) hg hv.2 (by omega)
    have hPR : (PC g T N v : ℝ) ≤ h1 + ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e := by
      simp only [h1, h]; exact_mod_cast hP
    have := mul_le_mul_of_nonneg_left hPR hκ0
    simp only [h, a]
    nlinarith
  have hS := weighted_sum hκ0 hκ h a (fun v => by positivity) hrec
  set S := ∑ v ∈ Icc 2 W, h v / v
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => by positivity
  -- Σ_v xC ≤ X + 1
  have hXsum : ∑ v ∈ Icc 2 W, (xC g K T N v : ℝ) ≤ X + 1 := by
    have h1' : ∑ v ∈ Icc 2 W, xC g K T N v ≤
        ((Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c g (t + 1))) < K)).card := by
      unfold xC
      rw [← card_biUnion]
      · apply card_le_card; intro t ht
        simp only [mem_biUnion, mem_filter] at ht ⊢
        obtain ⟨_, _, htW, _, hlow⟩ := ht; exact ⟨htW, hlow⟩
      · intro v _ w _ hvw
        rw [Function.onFun, disjoint_filter]
        intro t _ h1 h2; exact hvw (h1.1.symm.trans h2.1)
    have h2' : ((Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c g (t + 1))) < K)).card ≤ X + 1 := by
      have hsub : (Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c g (t + 1))) < K) ⊆
          insert N (((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K)).image (fun n => n - 1)) := by
        intro t ht
        simp only [mem_filter, mem_Ico] at ht
        rw [mem_insert, mem_image]
        by_cases htN : t = N
        · exact Or.inl htN
        · right
          refine ⟨t + 1, ?_, by omega⟩
          simp only [mem_filter, mem_Ico]
          exact ⟨⟨by omega, by omega⟩, ht.2⟩
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
        have := card_image_le (s := (Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < K))
          (f := fun n => n - 1)
        omega))
    have : (∑ v ∈ Icc 2 W, xC g K T N v : ℕ) ≤ X + 1 := h1'.trans h2'
    exact_mod_cast this
  have hA : ∑ v ∈ Icc 2 W, a v / v ≤ E * Hs + 3 * (X + 1) := by
    calc ∑ v ∈ Icc 2 W, a v / v
        = (κ * h1 + E) * Hs + 2 * ∑ v ∈ Icc 2 W, (xC g K T N v : ℝ) / v := by
          simp only [a, Hs]
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro v _; ring
      _ ≤ (κ * h1 + E) * Hs + 2 * ∑ v ∈ Icc 2 W, (xC g K T N v : ℝ) := by
          gcongr with v hv
          have hv1 : (1 : ℝ) ≤ v := by
            have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 1 ≤ v)
          exact div_le_self (by positivity) hv1
      _ ≤ E * Hs + 3 * (X + 1) := by
          have e1 : (κ * h1 + E) * Hs = h1 * (κ * Hs) + E * Hs := by ring
          have e2 : h1 * (κ * Hs) ≤ h1 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hκ (by positivity)
          have hX0 : (0 : ℝ) ≤ X := by positivity
          nlinarith
  set Sb : ℝ := 2 * (E * Hs + 3 * (X + 1))
  have hSb : S ≤ Sb := by have := hS; simp only [Sb]; linarith
  have hhv : ∀ v ∈ Icc 2 W, (hC g T N v : ℝ) ≤ v * Sb := by
    intro v hv
    have hvpos : (0 : ℝ) < v := by have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
    have : (hC g T N v : ℝ) / v ≤ S :=
      single_le_sum (f := fun v => h v / v) (fun w _ => by positivity) hv
    rw [div_le_iff₀ hvpos] at this
    nlinarith
  have hSb0 : 0 ≤ Sb := le_trans hS0 hSb
  rcases cl_smallMass hg hτ hV hV2 hD hbig with hI | ⟨d, hdD, hocc⟩
  · -- (I)
    have hcount : ((range (N + 1)).filter (fun n => c g n ≤ V)).card ≤
        (T + 1) + hC g T N 1 + ∑ v ∈ Icc 2 V, hC g T N v := by
      have hsub : (range (N + 1)).filter (fun n => c g n ≤ V) ⊆
          range (T + 1) ∪ ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = 1) ∪
          (Icc 2 V).biUnion (fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v))) := by
        intro n hn
        simp only [mem_filter, mem_range] at hn
        rw [mem_union, mem_union, mem_range, mem_biUnion]
        by_cases hnT : n < T + 1
        · exact Or.inl hnT
        · right
          have hpos := cl_pos hg n
          have hle := (cl_le hg (c_pos hg.one n)).trans hn.2
          by_cases h1 : g (c g n) = 1
          · left; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h1⟩
          · right
            exact ⟨g (c g n), mem_Icc.mpr ⟨by omega, hle⟩,
              mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      rw [card_range]
      have := card_union_le ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = 1))
        ((Icc 2 V).biUnion (fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v)))
      have := card_biUnion_le (s := Icc 2 V)
        (t := fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v))
      unfold hC
      omega
    have hsumV : (∑ v ∈ Icc 2 V, (hC g T N v : ℝ)) ≤ V * S := by
      calc (∑ v ∈ Icc 2 V, (hC g T N v : ℝ)) ≤ ∑ v ∈ Icc 2 V, (V : ℝ) * (h v / v) := by
            apply sum_le_sum; intro v hv
            have hvpos : (0 : ℝ) < v := by
              have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
            have hvV : (v : ℝ) ≤ V := by exact_mod_cast (mem_Icc.mp hv).2
            simp only [h]
            rw [mul_div_assoc', le_div_iff₀ hvpos]
            have : (0 : ℝ) ≤ hC g T N v := by positivity
            nlinarith
        _ = V * ∑ v ∈ Icc 2 V, h v / v := by rw [mul_sum]
        _ ≤ V * S := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply sum_le_sum_of_subset_of_nonneg
            · intro v hv; rw [mem_Icc] at hv ⊢; omega
            · intro v _ _; positivity
    have hcR : (((range (N + 1)).filter (fun n => c g n ≤ V)).card : ℝ) ≤ (T + 1) + X + V * S := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      linarith
    have hIR : (N : ℝ) ≤ 4 * (((range (N + 1)).filter (fun n => c g n ≤ V)).card : ℝ) := by
      exact_mod_cast hI
    have : (V : ℝ) * S ≤ V * Sb := mul_le_mul_of_nonneg_left hSb (by positivity)
    linarith
  · -- (II)
    have hsplit : cocc g N d = cocc g T d + hC g T N d := cocc_split d hTN
    have hoccT : cocc g T d ≤ T + 1 := by
      unfold cocc; exact (card_filter_le _ _).trans (by simp)
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with hd0 | hd1 | hd2
    · subst hd0
      have : cocc g N 0 = 0 := by
        unfold cocc; rw [card_eq_zero, filter_eq_empty_iff]
        intro j _ hj; have := cl_pos hg j; omega
      omega
    · subst hd1
      omega
    · have hdW : d ∈ Icc 2 W := mem_Icc.mpr ⟨hd2, by omega⟩
      have hh := hhv d hdW
      have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD.le
      have : (d : ℝ) * Sb ≤ D * Sb := mul_le_mul_of_nonneg_right hdD' hSb0
      have hoccR : (cocc g N d : ℝ) ≤ (T + 1) + d * Sb := by
        have := (Nat.cast_le (α := ℝ)).mpr hoccT
        rw [hsplit]; push_cast at this ⊢; linarith
      have : (Hh : ℝ) < cocc g N d := by exact_mod_cast hocc
      linarith

end FactorCounting.Lag

end M_Landing_LClassFCore

/-! ## Module FactorCounting.Distinct -/
section M_FactorCounting_Distinct

/-!
Many distinct values (unconditional)

* `pair_injective`: the pairs `(F n, F (n+1))` are pairwise distinct.
* `distinct_values_sq`: among `F 0, …, F N` there are at least `√N` distinct values:
  `N ≤ (#{F 0, …, F N})^2`.
-/

end M_FactorCounting_Distinct

/-! ## Module FactorCounting.SmallMass -/
section M_FactorCounting_SmallMass

/-!
Theorem E (small-mass dichotomy) as an exact finite inequality (notes/04 §23.1, §28 L3)

`smallMass`: let `τm` bound the number of divisors of every `F n`, `n ≤ N`, let `Hh` be a
heaviness threshold with `τm · Hh ≤ V`, and `D ≥ 1`. If
`2 · (((N+1)/(Hh+1)) · ((N+1)/D + 1))^2 + 2 ≤ N`, then
(I) `N ≤ 4 · #{n ≤ N : F n ≤ V}`, or (II) some `d < D` has `occ N d > Hh`.
-/

end M_FactorCounting_SmallMass

/-! ## Module FactorCounting.TheoremF -/
section M_FactorCounting_TheoremF

/-!
Theorem F, exact finite form (notes/04 §28 L8)

Window `(T, N]`, `1 ≤ T ≤ N`; `Φ y := Ω y < K`; `X` = #{n ∈ (T, N] : Ω(F n) < K}.
`Hs = ∑_{t ∈ [2, N+1]} 1/t`, `Sb = 2 (E · Hs + 2 (X + 1))`.

`theoremF_core`: under
* the density hypothesis `WindowDensity Φ N E η` with `0 ≤ η ≤ 1/2` and `η/(1−η) · Hs ≤ 1/2`,
* the Theorem E hypotheses (`τ(F n) ≤ τm` for `n ≤ N`, `τm · Hh ≤ V`, `1 ≤ D`, `hbig`),
* `V ≤ N + 1`, `D ≤ N + 2`,
* (H4) `4 ((T + 1) + V · Sb) < N`, (H5) `(T + 1) + D · Sb ≤ Hh`,
we get `False`. In the final file `X < N^{1/10}` is shown to imply (H4), (H5), so `X ≥ N^{1/10}`.
-/

end M_FactorCounting_TheoremF

/-! ## Module FactorCounting.DivisorBound -/
section M_FactorCounting_DivisorBound

/-!
An elementary divisor bound (notes/04 §28 L2)

* `succ_pow_le`: `(a+1)^k ≤ k^k · 2^a` (`k ≥ 1`).
* `card_divisors_pow_le`: `τ(m)^k ≤ (k^k)^{#{p ∣ m prime, p < 2^k}} · m`.
* `card_divisors_pow_le'`: `τ(m)^k ≤ (k^k)^{2^k} · m` for all `m` (`k ≥ 1`).
-/

namespace FactorCounting

open Finset

lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · rw [filter_singleton, if_pos hsmall, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · rw [filter_singleton, if_neg hsmall, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

/-- Existential form (keeps the huge constant hidden). -/
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting

end M_FactorCounting_DivisorBound

/-! ## Module FactorCounting.Final -/
section M_FactorCounting_Final

/-!
The final comparison: Theorem F along `N = M^100`, H6, and the conjecture

Parameters at `N = M^100`: `T = M^80`, `V = M^85`, `Hh = M^84`, `D = M^70`, `E = τm = M`,
`b = M^10`, `K = K M` with `(K M)^5 ≤ 100 log₂ M + 100`.

* `bd_lt`: (H6) for every `J ≥ 1`, eventually `Bd J k < 2^(10 L)` whenever `k^5 ≤ 100 L + 100`.
* `harm_le_log`: `∑_{t ∈ [2, W]} 1/t ≤ log W`.
* `main_of_density`: the density hypothesis (L5, to be supplied by NT/Density.lean) implies `Main`.
-/

namespace FactorCounting

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `∑_{t ∈ [2, W]} 1/t ≤ log W`. -/
lemma harm_le_log (W : ℕ) : ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ Real.log W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp
    · rw [show Icc 2 (W + 1) = insert (W + 1) (Icc 2 W) by
          ext t; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
      have hWr : (0 : ℝ) < W := by exact_mod_cast hW
      have hkey : (1 : ℝ) / ((W + 1 : ℕ) : ℝ) ≤ Real.log ((W + 1 : ℕ) : ℝ) - Real.log W := by
        rw [← Real.log_div (by positivity) hWr.ne']
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (W : ℝ) / ((W + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hWr.ne' (by positivity)] at h
        rw [Real.log_div (by positivity) hWr.ne']
        have : (W : ℝ) / ((W + 1 : ℕ) : ℝ) - 1 = -(1 / ((W + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- `log(M^100 + 1) ≤ 1 + 100 M`. -/
lemma log_pow100_le (M : ℕ) (hM : 1 ≤ M) : Real.log ((M : ℝ) ^ 100 + 1) ≤ 1 + 100 * M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (M : ℝ) ^ 100 + 1 ≤ 2 * (M : ℝ) ^ 100 := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 100 := one_le_pow₀ hMr
    linarith
  have hpos : (0 : ℝ) < (M : ℝ) ^ 100 + 1 := by positivity
  calc Real.log ((M : ℝ) ^ 100 + 1) ≤ Real.log (2 * (M : ℝ) ^ 100) := Real.log_le_log hpos h1
    _ = Real.log 2 + 100 * Real.log M := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 1 + 100 * M := by
        have h2 : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        have h3 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith

/-- The divisor bound with an hidden constant (avoids evaluating huge numerals). -/
lemma exists_tau_const : ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ 200 ≤ C * m :=
  exists_card_divisors_pow_le (by norm_num)

/-- Divisor bound at the scale `N = M^100`: `τ(m) ≤ M` for `m ≤ M^100 + 1`, if `M ≥ 2C`. -/
lemma tau_le_M {C M m : ℕ} (hC1 : 1 ≤ C) (hC : ∀ m : ℕ, m.divisors.card ^ 200 ≤ C * m)
    (hM : 2 * C ≤ M) (hm : m ≤ M ^ 100 + 1) : m.divisors.card ≤ M := by
  have h1 := hC m
  have hM1 : 1 ≤ M := by omega
  have h2 : C * m ≤ M ^ 200 := by
    have : 1 ≤ M ^ 100 := Nat.one_le_pow _ _ (by omega)
    calc C * m ≤ C * (2 * M ^ 100) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * C) * M ^ 100 := by ring
      _ ≤ M ^ 100 * M ^ 100 := Nat.mul_le_mul_right _
          (le_trans hM (Nat.le_self_pow (by norm_num) M))
      _ = M ^ 200 := by rw [← pow_add]
  exact (Nat.pow_le_pow_iff_left (by norm_num : (200 : ℕ) ≠ 0)).mp (h1.trans h2)

end FactorCounting

end M_FactorCounting_Final

/-! ## Module FactorCounting.NT.Rankin -/
section M_FactorCounting_NT_Rankin

/-!
Rankin / Euler-product inequality (notes/04 §28, L4(b))

For a finite set `P` of primes, each `> z ≥ 0`, and any finite set `S` of positive integers all of whose
prime factors lie in `P`:
  `∑ d ∈ S, z ^ Ω d / d ≤ ∏ p ∈ P, p / (p - z)`.
Proof by induction on `P`, splitting `d = p ^ v * e` with `e` coprime to `p`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The weight `z ^ Ω d / d`. -/
noncomputable def rw' (z : ℝ) (d : ℕ) : ℝ := z ^ (Ω d) / (d : ℝ)

lemma rw'_nonneg {z : ℝ} (hz : 0 ≤ z) (d : ℕ) : 0 ≤ rw' z d := by
  unfold rw'; positivity

lemma rw'_split {z : ℝ} {p v e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    rw' z (p ^ v * e) = (z / p) ^ v * rw' z e := by
  unfold rw'
  have hpv : p ^ v ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [cardFactors_mul hpv he, cardFactors_apply_prime_pow hp, pow_add, div_pow]
  push_cast
  field_simp

theorem rankin {z : ℝ} (hz : 0 ≤ z) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < p) :
    ∀ S : Finset ℕ, (∀ d ∈ S, d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ P) →
      ∑ d ∈ S, rw' z d ≤ ∏ p ∈ P, ((p : ℝ) / (p - z)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.prod_empty]
    have hsub : S ⊆ {1} := by
      intro d hd
      obtain ⟨hd0, hq⟩ := hS d hd
      rw [Finset.mem_singleton]
      by_contra h1
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (hq q hq1 hq2) (Finset.notMem_empty q)
    calc ∑ d ∈ S, rw' z d ≤ ∑ d ∈ ({1} : Finset ℕ), rw' z d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => rw'_nonneg hz d)
      _ = 1 := by simp [rw']
  | insert p P hpP ih =>
    intro S hS
    have hp := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime ∧ z < q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    have hr0 : 0 ≤ z / p := div_nonneg hz hpos.le
    have hr1 : z / p < 1 := (div_lt_one hpos).mpr hp.2
    set M := ∏ q ∈ P, ((q : ℝ) / (q - z)) with hM
    have hM0 : 0 ≤ M := Finset.prod_nonneg fun q hq => by
      have := hP' q hq
      have : (0:ℝ) < q - z := by linarith [this.2]
      exact div_nonneg (by positivity) this.le
    -- valuation map
    let g : ℕ → ℕ := fun d => d.factorization p
    let V := S.image g
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := V) (g := g)
      (fun d hd => Finset.mem_image_of_mem g hd)]
    -- bound each fiber
    have hfib : ∀ v ∈ V, ∑ d ∈ S with g d = v, rw' z d ≤ (z / p) ^ v * M := by
      intro v _
      set T := S.filter (fun d => g d = v)
      let c : ℕ → ℕ := fun d => d / p ^ v
      have hcT : ∀ d ∈ T, d = p ^ v * c d := by
        intro d hd
        have hgd : g d = v := (Finset.mem_filter.mp hd).2
        have := Nat.ordProj_mul_ordCompl_eq_self d p
        simp only [g] at hgd
        rw [hgd] at this
        exact this.symm
      have hinj : Set.InjOn c T := by
        intro a ha b hb hab
        rw [hcT a ha, hcT b hb]
        simp only [c] at hab ⊢
        rw [hab]
      have hc0 : ∀ d ∈ T, c d ≠ 0 := by
        intro d hd h0
        have := hcT d hd
        rw [h0, mul_zero] at this
        exact (hS d (Finset.mem_filter.mp hd).1).1 this
      calc ∑ d ∈ T, rw' z d = ∑ d ∈ T, (z / p) ^ v * rw' z (c d) := by
            apply Finset.sum_congr rfl
            intro d hd
            conv_lhs => rw [hcT d hd]
            exact rw'_split hp.1 (hc0 d hd)
        _ = (z / p) ^ v * ∑ e ∈ T.image c, rw' z e := by
            rw [Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ (z / p) ^ v * M := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
            apply ih hP'
            intro e he
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
            refine ⟨hc0 d hd, fun q hq hqd => ?_⟩
            have hdS := (Finset.mem_filter.mp hd).1
            have hd0 := (hS d hdS).1
            have hqd' : q ∣ d := by
              rw [hcT d hd]; exact Dvd.dvd.mul_left hqd _
            rcases Finset.mem_insert.mp ((hS d hdS).2 q hq hqd') with h | h
            · exfalso
              subst h
              have hgd : g d = v := (Finset.mem_filter.mp hd).2
              have hcop := Nat.coprime_ordCompl hp.1 hd0
              simp only [g] at hgd
              rw [hgd] at hcop
              exact hp.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hqd)
            · exact h
    calc ∑ v ∈ V, ∑ d ∈ S with g d = v, rw' z d ≤ ∑ v ∈ V, (z / p) ^ v * M :=
          Finset.sum_le_sum hfib
      _ ≤ ∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v * M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hv))
          · intro _ _ _; exact mul_nonneg (pow_nonneg hr0 _) hM0
      _ = (∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v) * M := by rw [Finset.sum_mul]
      _ ≤ (1 - z / p)⁻¹ * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          have h1 : ∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v ≤ (z / p) ^ 0 / (1 - z / p) := by
            rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0 hr1
          rw [pow_zero, one_div] at h1
          exact h1
      _ = ∏ q ∈ insert p P, ((q : ℝ) / (q - z)) := by
          rw [Finset.prod_insert hpP, hM]
          congr 1
          have : (p : ℝ) - z ≠ 0 := by linarith [hp.2]
          field_simp

end FactorCounting.NT

end M_FactorCounting_NT_Rankin

/-! ## Module FactorCounting.NT.ChebyshevSum -/
section M_FactorCounting_NT_ChebyshevSum

/-!
Chebyshev-strength bounds from `primorial ≤ 4 ^ n` (notes/04 §28, L4(a))

* `cheb_block`: `k * #{p prime : 2^k < p ≤ 2^(k+1)} ≤ 2^(k+2)`.
* `recip_sum_le`: `∑_{p prime, 2 < p ≤ 2^m} 1/p ≤ 4 * harmonic m`.
* `euler_prod_le`: `∏_{p prime, p ≤ 2^m} p/(p - 3/2) ≤ 4 * exp 12 * m ^ 12` for `m ≥ 1`.
-/

namespace FactorCounting.NT

/-- primes in the dyadic block `(2^k, 2^(k+1)]`. -/
def block (k : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime

theorem cheb_block (k : ℕ) : k * (block k).card ≤ 2 ^ (k + 2) := by
  have h1 : (2 ^ k) ^ (block k).card ≤ ∏ p ∈ block k, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => by
      simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp; omega)
  have h2 : ∏ p ∈ block k, p ≤ primorial (2 ^ (k + 1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      exact hp.2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (k + 1))
  have h4 : (4 : ℕ) ^ 2 ^ (k + 1) = 2 ^ 2 ^ (k + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1; rw [pow_succ 2 (k+1)]; ring
  rw [← pow_mul] at h1
  have : 2 ^ (k * (block k).card) ≤ 2 ^ 2 ^ (k + 2) := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = _ := h4
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- every prime `p` with `2 < p ≤ 2^m` lies in `block (Nat.log 2 (p-1))`, with `1 ≤ log < m`. -/
lemma mem_block_log {p m : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : p ≤ 2 ^ m) :
    p ∈ block (Nat.log 2 (p - 1)) ∧ 1 ≤ Nat.log 2 (p - 1) ∧ Nat.log 2 (p - 1) < m := by
  have hpos : p - 1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hpos
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
  refine ⟨?_, ?_, ?_⟩
  · simp only [block, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, hp⟩
    have : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) := hhi
    omega
  · by_contra h
    have h0 : Nat.log 2 (p - 1) = 0 := by omega
    rw [h0] at hhi; norm_num at hhi; omega
  · by_contra h
    have : 2 ^ m ≤ 2 ^ Nat.log 2 (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem block_recip_le {k : ℕ} (hk : 1 ≤ k) : ∑ p ∈ block k, (1 : ℝ) / p ≤ 4 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : ∀ p ∈ block k, (1 : ℝ) / p ≤ 1 / 2 ^ k := by
    intro p hp
    simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp
    have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp.1.1.le
    exact one_div_le_one_div_of_le (by positivity) this
  calc ∑ p ∈ block k, (1 : ℝ) / p ≤ ∑ p ∈ block k, (1 : ℝ) / 2 ^ k := Finset.sum_le_sum hb
    _ = (block k).card / 2 ^ k := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
      have hc : (k : ℝ) * (block k).card ≤ 2 ^ (k + 2) := by exact_mod_cast cheb_block k
      rw [div_le_div_iff₀ (by positivity) hk']
      calc ((block k).card : ℝ) * k = k * (block k).card := by ring
        _ ≤ 2 ^ (k + 2) := hc
        _ = 4 * 2 ^ k := by ring

/-- odd primes up to `2^m`. -/
def oddPrimes (m : ℕ) : Finset ℕ := (Finset.Ioc 2 (2 ^ m)).filter Nat.Prime

theorem recip_sum_le (m : ℕ) : ∑ p ∈ oddPrimes m, (1 : ℝ) / p ≤ 4 * (harmonic m : ℝ) := by
  classical
  have hmaps : ∀ p ∈ oddPrimes m, Nat.log 2 (p - 1) ∈ Finset.Ico 1 m := by
    intro p hp
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    have := mem_block_log hp.2 hp.1.1 hp.1.2
    exact Finset.mem_Ico.mpr ⟨this.2.1, this.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ Finset.Ico 1 m, ∑ p ∈ oddPrimes m with Nat.log 2 (p - 1) = k, (1 : ℝ) / p
      ≤ ∑ k ∈ Finset.Ico 1 m, (4 : ℝ) / k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        refine le_trans ?_ (block_recip_le hk1)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, oddPrimes, Finset.mem_Ioc] at hp
          have := mem_block_log hp.1.2 hp.1.1.1 hp.1.1.2
          rw [hp.2] at this
          exact this.1
        · intro _ _ _; positivity
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) / k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _; positivity
    _ = 4 * (harmonic m : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring

/-- `p/(p - 3/2) ≤ exp (3/p)` for primes `p ≥ 3`. -/
lemma factor_le_exp {p : ℕ} (hp : 3 ≤ p) : (p : ℝ) / (p - 3 / 2) ≤ Real.exp (3 / p) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (0 : ℝ) < p - 3 / 2 := by linarith
  calc (p : ℝ) / (p - 3 / 2) ≤ 1 + 3 / p := by
        rw [div_le_iff₀ hd]
        have hp0 : (0 : ℝ) < p := by linarith
        field_simp
        nlinarith
    _ = 3 / p + 1 := by ring
    _ ≤ Real.exp (3 / p) := Real.add_one_le_exp _

/-- all primes up to `2^m`. -/
def primesUpTo (m : ℕ) : Finset ℕ := (Finset.range (2 ^ m + 1)).filter Nat.Prime

theorem euler_prod_le {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 3 / 2)) ≤ 4 * Real.exp 12 * (m : ℝ) ^ 12 := by
  classical
  have hsplit : primesUpTo m = insert 2 (oddPrimes m) := by
    ext p
    simp only [primesUpTo, oddPrimes, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right; exact ⟨⟨by have := h2.two_le; omega, by omega⟩, h2⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨?_, Nat.prime_two⟩
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      · exact ⟨by omega, h3⟩
  have h2n : (2 : ℕ) ∉ oddPrimes m := by simp [oddPrimes]
  rw [hsplit, Finset.prod_insert h2n]
  have hodd : ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ Real.exp (3 * (4 * (harmonic m : ℝ))) := by
    calc ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ ∏ p ∈ oddPrimes m, Real.exp (3 / p) := by
          apply Finset.prod_le_prod
          · intro p hp
            simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
            have : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
            apply div_nonneg <;> linarith
          · intro p hp
            simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
            exact factor_le_exp (by omega)
      _ = Real.exp (3 * ∑ p ∈ oddPrimes m, (1 : ℝ) / p) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ Real.exp (3 * (4 * (harmonic m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have := recip_sum_le m
          linarith
  have hharm : (harmonic m : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : Real.exp (3 * (4 * (harmonic m : ℝ))) ≤ Real.exp 12 * (m : ℝ) ^ 12 := by
    calc Real.exp (3 * (4 * (harmonic m : ℝ))) ≤ Real.exp (12 + 12 * Real.log m) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp 12 * (m : ℝ) ^ 12 := by
          rw [Real.exp_add]
          congr 1
          rw [show (12 : ℝ) * Real.log m = ((12 : ℕ) : ℝ) * Real.log m by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have h2v : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 3 / 2) = 4 := by norm_num
  rw [h2v]
  calc 4 * ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ 4 * (Real.exp 12 * (m : ℝ) ^ 12) := by
        apply mul_le_mul_of_nonneg_left (le_trans hodd hexp) (by norm_num)
    _ = 4 * Real.exp 12 * (m : ℝ) ^ 12 := by ring

end FactorCounting.NT

end M_FactorCounting_NT_ChebyshevSum

/-! ## Module FactorCounting.NT.Density -/
section M_FactorCounting_NT_Density

/-!
Density lemma (notes/04 §28, L5)

AGREED STATEMENT (to be used verbatim as a hypothesis by the window/TheoremF files):

  def jd (N : ℕ) : ℕ := 40 * Nat.log 2 (Nat.log 2 N)
  def Kd (N : ℕ) : ℕ := 200 * jd N
  def Ed (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 100)
  theorem density_eventually : ∃ N₀, ∀ N, N₀ ≤ N → ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
    4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L

Steps: `small_divisor` (every `m ≠ 0` with `200 j ≤ Ω m` has a divisor `d` with `Ω d = j` and
`d ^ 200 ≤ m`), `count_multiples` (multiples of `d` in `(a, a+L]` are `≤ L/d + 1`), Rankin + Euler product
(`rankin`, `euler_prod_le`), and the final bookkeeping.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma cardFactors_list_prod (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) : Ω l.prod = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ p ∈ l, p.Prime := fun p hp => hl p (by simp [hp])
    have h0 : l.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]; intro h; exact (hl' 0 h).ne_zero rfl
    rw [List.prod_cons, cardFactors_mul ha.ne_zero h0, cardFactors_apply_prime ha, ih hl',
      List.length_cons]; ring

theorem small_divisor {m j : ℕ} (hm : m ≠ 0) (hK : 200 * j ≤ Ω m) :
    ∃ d, d ∣ m ∧ Ω d = j ∧ d ^ 200 ≤ m := by
  set l := m.primeFactorsList with hl
  have hprime : ∀ p ∈ l, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hlen : 200 * j ≤ l.length := by rw [cardFactors_apply] at hK; exact hK
  have hsort : List.Pairwise (· ≤ ·) l := (Nat.primeFactorsList_sorted m).pairwise
  have hprod : l.prod = m := Nat.prod_primeFactorsList hm
  set a := l.take j
  set b := l.drop j
  have hab : a.prod * b.prod = m := by rw [List.prod_take_mul_prod_drop, hprod]
  refine ⟨a.prod, ⟨b.prod, hab.symm⟩, ?_, ?_⟩
  · rw [cardFactors_list_prod a (fun p hp => hprime p (List.mem_of_mem_take hp))]
    simp [a, List.length_take]; omega
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [a]; exact Nat.one_le_iff_ne_zero.mpr hm
    -- q = first element of b
    have hblen : 199 * j ≤ b.length := by simp [b, List.length_drop]; omega
    have hbne : b ≠ [] := by
      intro h; rw [h] at hblen; simp at hblen; omega
    obtain ⟨q, hq⟩ : ∃ q, q ∈ b := List.exists_mem_of_ne_nil b hbne
    -- choose q minimal: use b.head
    set q0 := b.head hbne
    have hq0 : q0 ∈ b := List.head_mem hbne
    have hbsort : List.Pairwise (· ≤ ·) b := hsort.drop
    have hq0le : ∀ y ∈ b, q0 ≤ y := by
      intro y hy
      have hb : b = q0 :: b.tail := (List.cons_head_tail hbne).symm
      rw [hb] at hy hbsort
      rcases List.mem_cons.mp hy with h | h
      · rw [h]
      · exact (List.pairwise_cons.mp hbsort).1 y h
    have hale : ∀ x ∈ a, x ≤ q0 := fun x hx =>
      List.Pairwise.rel_of_mem_take_of_mem_drop hsort hx hq0
    have hq1 : 1 ≤ q0 := (hprime q0 (List.mem_of_mem_drop hq0)).one_lt.le
    have halen : a.length = j := by simp [a, List.length_take]; omega
    have ha1 : a.prod ≤ q0 ^ j := by
      have := List.prod_le_pow_card a q0 hale; rwa [halen] at this
    have hb1 : q0 ^ (199 * j) ≤ b.prod := by
      calc q0 ^ (199 * j) ≤ q0 ^ b.length := Nat.pow_le_pow_right hq1 hblen
        _ ≤ b.prod := List.pow_card_le_prod b q0 hq0le
    calc a.prod ^ 200 = a.prod * (a.prod) ^ 199 := by ring
      _ ≤ a.prod * (q0 ^ j) ^ 199 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha1 _)
      _ = a.prod * q0 ^ (199 * j) := by rw [← pow_mul]; ring_nf
      _ ≤ a.prod * b.prod := Nat.mul_le_mul_left _ hb1
      _ = m := hab

/-- multiples of `d ≥ 1` in `(a, a+L]`. -/
theorem count_multiples (a L d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card ≤ L / d + 1 := by
  have hsplit : (Finset.Ioc 0 (a + L)).filter (fun m => d ∣ m) =
      (Finset.Ioc 0 a).filter (fun m => d ∣ m) ∪ (Finset.Ioc a (a + L)).filter (fun m => d ∣ m) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter (fun m => d ∣ m))
      ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at h
  have hdiv : (a + L) / d ≤ a / d + L / d + 1 := by
    have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod L d
    have h3 := Nat.mod_lt a (by omega : 0 < d)
    have h4 := Nat.mod_lt L (by omega : 0 < d)
    have : (a + L) / d * d ≤ a + L := Nat.div_mul_le_self _ _
    by_contra hc
    have hc' : a / d + L / d + 2 ≤ (a + L) / d := by omega
    have : (a / d + L / d + 2) * d ≤ (a + L) / d * d := Nat.mul_le_mul_right _ hc'
    nlinarith
  omega

/-- divisors with `Ω = j` up to `B`. -/
def Dset (j B : ℕ) : Finset ℕ := (Finset.Icc 1 B).filter (fun d => Ω d = j)

theorem count_le {a L M B j : ℕ} (hM : a + L ≤ M) (hB : M ≤ B ^ 200) :
    ((Finset.Ioc a (a + L)).filter (fun m => 200 * j ≤ Ω m)).card ≤
      ∑ d ∈ Dset j B, (L / d + 1) := by
  classical
  have hsub : (Finset.Ioc a (a + L)).filter (fun m => 200 * j ≤ Ω m) ⊆
      (Dset j B).biUnion (fun d => (Finset.Ioc a (a + L)).filter (fun m => d ∣ m)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨d, hdm, hdj, hd200⟩ := small_divisor hm0 hm.2
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdm; exact hm0 hdm
    have hdB : d ≤ B := by
      have : d ^ 200 ≤ B ^ 200 := le_trans hd200 (le_trans (by omega) hB)
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    simp only [Finset.mem_biUnion, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨d, ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, hdB⟩, hdj⟩, ⟨hm.1, hdm⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Dset j B, ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Dset j B, (L / d + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
        exact count_multiples a L d hd.1.1

theorem recip_Dset_le {j B mm : ℕ} (hmm : 1 ≤ mm) (hB : B ≤ 2 ^ mm) :
    ∑ d ∈ Dset j B, (1 : ℝ) / d ≤ (2 / 3 : ℝ) ^ j * (4 * Real.exp 12 * (mm : ℝ) ^ 12) := by
  classical
  have hR := rankin (z := (3 / 2 : ℝ)) (by norm_num) (primesUpTo mm) (fun p hp => by
      simp only [primesUpTo, Finset.mem_filter] at hp
      refine ⟨hp.2, ?_⟩
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      linarith) (Dset j B) (fun d hd => by
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨by omega, fun q hq hqd => ?_⟩
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hq⟩
      have := Nat.le_of_dvd (by omega) hqd
      omega)
  have hE := euler_prod_le hmm
  have heq : ∑ d ∈ Dset j B, (1 : ℝ) / d = (2 / 3 : ℝ) ^ j * ∑ d ∈ Dset j B, rw' (3 / 2) d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Dset, Finset.mem_filter] at hd
    unfold rw'
    rw [hd.2, mul_div_assoc', ← mul_pow]
    norm_num
  rw [heq]
  apply mul_le_mul_of_nonneg_left (le_trans hR hE) (by positivity)

/-! ### Parameters and the final statement -/

def jd (N : ℕ) : ℕ := 40 * Nat.log 2 (Nat.log 2 N)
def Kd (N : ℕ) : ℕ := 200 * jd N
def Ed (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 100)

lemma exp12_le : Real.exp 12 ≤ 2 ^ 18 := by
  have h := Real.exp_one_lt_d9
  have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc Real.exp 1 ^ 12 ≤ (2.7182818286 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 12
    _ ≤ 2 ^ 18 := by norm_num

lemma two_thirds_pow (t : ℕ) : (2 / 3 : ℝ) ^ (40 * t) ≤ 1 / ((2 : ℝ) ^ t) ^ 23 := by
  calc (2 / 3 : ℝ) ^ (40 * t) = ((2 / 3 : ℝ) ^ 40) ^ t := by rw [pow_mul]
    _ ≤ ((1 / 2 : ℝ) ^ 23) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
    _ = 1 / ((2 : ℝ) ^ t) ^ 23 := by
        rw [← pow_mul, ← pow_mul, one_div_pow, mul_comm]

lemma nat_exp_bound {s : ℕ} (hs : 17 ≤ s) : 3200 * (s + 1) ≤ 2 ^ s := by
  have h1 := Nat.lt_two_pow_self (n := s - 16)
  have h2 : 2 ^ s = 2 ^ (s - 16) * 2 ^ 16 := by rw [← pow_add]; congr 1; omega
  rw [h2]
  have : s - 15 ≤ 2 ^ (s - 16) := by omega
  calc 3200 * (s + 1) ≤ (s - 15) * 2 ^ 16 := by omega
    _ ≤ 2 ^ (s - 16) * 2 ^ 16 := Nat.mul_le_mul_right _ this

/-- The density lemma at an explicit `N ≥ 2^4000`. -/
theorem density_at (N : ℕ) (hN : 2 ^ 4000 ≤ N) : ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
    4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L := by
  intro a L haL hL
  classical
  set ℓ := Nat.log 2 N with hℓ
  set t := Nat.log 2 ℓ with ht
  set s := ℓ / 200 with hs
  have hN0 : N ≠ 0 := by have : 0 < 2 ^ 4000 := by positivity
                         omega
  have hℓ4000 : 4000 ≤ ℓ := by
    rw [hℓ]; exact Nat.le_log_of_pow_le (by norm_num) hN
  have hNlt : N < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have htlt : ℓ < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  -- B and the cover condition
  have hB : N + 1 ≤ (2 ^ (s + 1)) ^ 200 := by
    rw [← pow_mul]
    have : ℓ + 1 ≤ (s + 1) * 200 := by omega
    calc N + 1 ≤ 2 ^ (ℓ + 1) := hNlt
      _ ≤ 2 ^ ((s + 1) * 200) := Nat.pow_le_pow_right (by norm_num) this
  have hcount := count_le (j := jd N) (hM := haL) (hB := hB)
  have hK : Kd N = 200 * jd N := rfl
  rw [hK]
  -- real-valued bound
  set C := ((Finset.Ioc a (a + L)).filter (fun m => 200 * jd N ≤ Ω m)).card with hC
  have hmm : 1 ≤ s + 1 := by omega
  have hrec := recip_Dset_le (j := jd N) (B := 2 ^ (s + 1)) hmm le_rfl
  have hDcard : ((Dset (jd N) (2 ^ (s + 1))).card : ℝ) ≤ 2 ^ (s + 1) := by
    have : (Dset (jd N) (2 ^ (s + 1))).card ≤ 2 ^ (s + 1) := by
      calc _ ≤ (Finset.Icc 1 (2 ^ (s + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (s + 1) := by simp
    exact_mod_cast this
  have hCreal : (C : ℝ) ≤ L * ((2 / 3 : ℝ) ^ jd N * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
      + 2 ^ (s + 1) := by
    have h1 : (C : ℝ) ≤ ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have h2 : ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L / d + 1 : ℕ) : ℝ) ≤
        ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L : ℝ) * (1 / d) + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
      push_cast
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1.1
      have : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / d := Nat.cast_div_le
      rw [mul_one_div]; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc (C : ℝ) ≤ _ := le_trans h1 h2
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrec hL0) hDcard
  -- (i) the density factor
  have hℓr : (4000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ4000
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ ℓ := by
    have : s + 1 ≤ ℓ := by omega
    exact_mod_cast this
  have h2t : (ℓ : ℝ) / 2 ≤ (2 : ℝ) ^ t := by
    have : (ℓ : ℝ) < 2 ^ (t + 1) := by exact_mod_cast htlt
    rw [pow_succ] at this; linarith
  have hX : 4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ jd N * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
      ≤ 1 / 2 := by
    have hj : jd N = 40 * t := rfl
    rw [hj]
    have hp1 := two_thirds_pow t
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have ht23 : ((ℓ : ℝ) / 2) ^ 23 ≤ ((2 : ℝ) ^ t) ^ 23 :=
      pow_le_pow_left₀ (by positivity) h2t 23
    have hp2 : (2 / 3 : ℝ) ^ (40 * t) ≤ 1 / ((ℓ : ℝ) / 2) ^ 23 :=
      le_trans hp1 (one_div_le_one_div_of_le (by positivity) ht23)
    have hm12 : ((s + 1 : ℕ) : ℝ) ^ 12 ≤ (ℓ : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hs1 12
    have he := exp12_le
    have hle : 4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ (40 * t) * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
        ≤ 4 * (2 * (ℓ : ℝ)) * ((1 / ((ℓ : ℝ) / 2) ^ 23) * (4 * 2 ^ 18 * (ℓ : ℝ) ^ 12)) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      apply mul_le_mul hp2 _ (by positivity) (by positivity)
      apply mul_le_mul (by linarith) hm12 (by positivity) (by positivity)
    have hkey : 4 * (2 * (ℓ : ℝ)) * ((1 / ((ℓ : ℝ) / 2) ^ 23) * (4 * 2 ^ 18 * (ℓ : ℝ) ^ 12))
        = 2 ^ 46 / (ℓ : ℝ) ^ 10 := by
      field_simp; ring
    refine le_trans hle (le_of_eq_of_le hkey ?_)
    rw [div_le_iff₀ (by positivity)]
    have : (4000 : ℝ) ^ 10 ≤ (ℓ : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hℓr 10
    nlinarith
  -- (ii) the additive term
  have hEL : (2 : ℝ) ^ (2 * s) ≤ L := by
    have h1 : 2 * s ≤ ℓ / 100 := by omega
    have h2 : 2 ^ (2 * s) ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) h1) hL
    exact_mod_cast h2
  have hY : 4 * ((ℓ : ℝ) + 1) * 2 ^ (s + 1) ≤ (L : ℝ) / 2 := by
    have hs17 : 17 ≤ s := by omega
    have hnb := nat_exp_bound hs17
    have hl1 : ℓ + 1 ≤ 200 * (s + 1) := by omega
    have : 16 * (ℓ + 1) ≤ 2 ^ s := by omega
    have hr : (16 : ℝ) * ((ℓ : ℝ) + 1) ≤ 2 ^ s := by exact_mod_cast this
    have h2s : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
    have hps : (0 : ℝ) < 2 ^ s := by positivity
    rw [pow_succ] at *
    nlinarith
  -- combine
  have hfin : 4 * ((ℓ : ℝ) + 1) * C ≤ L := by
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc 4 * ((ℓ : ℝ) + 1) * C ≤ 4 * ((ℓ : ℝ) + 1) * (L * ((2 / 3 : ℝ) ^ jd N *
          (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12)) + 2 ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hCreal (by positivity)
      _ = L * (4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ jd N *
          (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))) + 4 * ((ℓ : ℝ) + 1) * 2 ^ (s + 1) := by ring
      _ ≤ L * (1 / 2) + (L : ℝ) / 2 := add_le_add (mul_le_mul_of_nonneg_left hX hL0) hY
      _ = L := by ring
  exact_mod_cast hfin

end FactorCounting.NT

end M_FactorCounting_NT_Density

/-! ## Module FactorCounting.NT.DensityWindow -/
section M_FactorCounting_NT_DensityWindow

/-!
Interface: the density lemma in the `WindowDensity` / `smallDiv` forms (L5 → L6, L8)

* `recip_smallDiv_le`: Rankin + Euler product for exactly `∑ d ∈ smallDiv D j, 1/d`
  (plugs into `windowDensity_of_smallDiv`).
* `windowDensity_eventually`: for all large `N`,
  `WindowDensity (fun y => Ω y < Kd N) N (Ed N) η` with `η = 1/(4(log₂N + 1))`, `0 ≤ η`,
  and `η * (1 + Real.log (N + 1)) ≤ 1/4`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- the density constant `η = 1/(4(log₂ N + 1))`. -/
noncomputable def etaD (N : ℕ) : ℝ := 1 / (4 * ((Nat.log 2 N : ℝ) + 1))

lemma etaD_nonneg (N : ℕ) : 0 ≤ etaD N := by unfold etaD; positivity

lemma etaD_log {N : ℕ} (hN : 8 ≤ N) : etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 := by
  unfold etaD
  set ℓ := Nat.log 2 N
  have hlt : N + 1 ≤ 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog : Real.log ((N : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) * Real.log 2 := by
    have h1 : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hlt
    calc Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (ℓ + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = ((ℓ : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hℓ3 : 3 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hℓ3r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hprod : ((ℓ : ℝ) + 1) * Real.log 2 ≤ ((ℓ : ℝ) + 1) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2.le (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- The window density at an explicit `N ≥ 2^4000`. -/
theorem windowDensity_at (N : ℕ) (hN' : 2 ^ 4000 ≤ N) :
    FactorCounting.WindowDensity (fun y => Ω y < Kd N) N (Ed N) (etaD N) ∧ 0 ≤ etaD N ∧
      etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 := by
  have hN₀ := density_at
  have hN : 2 ^ 4000 ≤ N := hN'
  have h8 : 8 ≤ N := le_trans (le_trans (by norm_num : 8 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))) hN'
  refine ⟨?_, etaD_nonneg N, etaD_log h8⟩
  intro a H ha haH hEH
  have hset : (Finset.Ico a (a + H)).filter (fun y => ¬ (Ω y < Kd N)) =
      (Finset.Ioc (a - 1) (a - 1 + H)).filter (fun m => Kd N ≤ Ω m) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, not_lt]; omega
  rw [hset]
  have h := hN₀ N hN (a - 1) H (by omega) hEH
  set C := ((Finset.Ioc (a - 1) (a - 1 + H)).filter (fun m => Kd N ≤ Ω m)).card
  have hr : 4 * ((Nat.log 2 N : ℝ) + 1) * C ≤ H := by exact_mod_cast h
  unfold etaD
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

/-- The bridge in the literal form consumed by `theoremF_core` (`hdens`); note
`etaD N = 1 / (4 * ((Nat.log 2 N : ℝ) + 1))` is definitionally `NT.Sizes.ηp N`, so the remaining
hypotheses `0 ≤ η`, `η ≤ 1/2`, `η/(1-η) * Σ_{t∈[2,N+1]} 1/t ≤ 1/2` come from `NT.Sizes.eta_eventually`. -/
theorem windowDensity_eventually : ∃ N₀, ∀ N, N₀ ≤ N →
    FactorCounting.WindowDensity (fun y => Ω y < Kd N) N (Ed N) (etaD N) ∧ 0 ≤ etaD N ∧
      etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 :=
  ⟨2 ^ 4000, windowDensity_at⟩

end FactorCounting.NT

end M_FactorCounting_NT_DensityWindow

/-! ## Module FactorCounting.NT.ExplicitPoly -/
section M_FactorCounting_NT_ExplicitPoly

/-!
Explicit polynomial-versus-exponential comparison

* `sq_le_two_pow`: `l^2 ≤ 2^l` for `l ≥ 4`.
* `poly_le_two_pow`: if `c ≤ 2^a` and `2^(C + a + 4) ≤ L` then `c (L+1)^C + c ≤ 2^L`.
  (No numeral is evaluated: all thresholds stay symbolic.)
-/

namespace FactorCounting.NT.Explicit

lemma two_mul_le_two_pow (x : ℕ) (hx : 1 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ]; omega

end FactorCounting.NT.Explicit

end M_FactorCounting_NT_ExplicitPoly

/-! ## Module FactorCounting.NT.Growth -/
section M_FactorCounting_NT_Growth

/-!
Growth comparisons for the final step (hgrow)

Mathlib only. `gVb`, `gBd` are verbatim copies of `Vb`, `Bd` in `MainOfF.lean`, so `Vb J k = gVb J k` and `Bd J k = gBd J k`
hold by `rfl`. The density parameter is `Kd N = 200 * (40 * Nat.log 2 (Nat.log 2 N)) = 8000 ℓ`, with `ℓ = log₂ log₂ N`.

* `gVb_le`: `gVb J k ≤ 2 ^ P J k`, where `P J x = x (x + J + 2) + 2`.
* `gBd_le`: `gBd J k ≤ 2 ^ P J (P J k)`.
* `eventually_mul_poly_le_two_pow`: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`.
* `hgrow_eventually`: for every `J`, eventually in `N`, every `k ≤ 8000 · log₂ log₂ N` has
  `gBd J k < 2 ^ (Nat.log 2 N / 10)`.
* `hgrow_Kd`: the same for `k = 200 * (40 * Nat.log 2 (Nat.log 2 N))`, in the `∀ J N0, ∃ N ≥ N0` form of `main_of_F`.
-/

namespace FactorCounting.NT.Growth

open Filter

/-- The polynomial controlling the exponents. -/
def P (J x : ℕ) : ℕ := x * (x + J + 2) + 2

/-- Polynomial versus exponential: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`. -/
lemma eventually_mul_poly_le_two_pow (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hcpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hcpos))
  refine ⟨max L1 (2 * c + 2), fun ℓ hℓ => ?_⟩
  have h1 := hL1 ℓ (le_trans (le_max_left _ _) hℓ)
  have hℓc : 2 * c + 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  -- c (ℓ+1)^C ≤ 2^ℓ / 2
  have hA : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / 2 := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
      rw [pow_succ] at h1
      have e : 1 / (4 * ((c : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * 2) = (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
        field_simp; ring
      linarith
    calc (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (c : ℝ) * ((2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left this hc0
      _ ≤ (2 : ℝ) ^ ℓ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
  -- c ≤ 2^ℓ / 2
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

end FactorCounting.NT.Growth

end M_FactorCounting_NT_Growth

/-! ## Module FactorCounting.NT.FinalDensity -/
section M_FactorCounting_NT_FinalDensity

/-!
Discharging the density hypothesis of `main_of_density` (Final.lean)

Along `N = M ^ 100` with threshold `E = M`:

  def Kf (M : ℕ) : ℕ := if (Kd (M ^ 100)) ^ 5 ≤ 100 * Nat.log 2 M + 100 then Kd (M ^ 100) else 0
  theorem hKf : ∀ M, (Kf M) ^ 5 ≤ 100 * Nat.log 2 M + 100
  theorem hdensf : ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1/2 ∧
      η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) ≤ 1/4 ∧
      WindowDensity (fun y => Ω y < Kf M) (M ^ 100) M η

so that `main_of_density Kf hKf hdensf : Main`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def Kf (M : ℕ) : ℕ :=
  if (Kd (M ^ 100)) ^ 5 ≤ 100 * Nat.log 2 M + 100 then Kd (M ^ 100) else 0

theorem hKf : ∀ M, (Kf M) ^ 5 ≤ 100 * Nat.log 2 M + 100 := by
  intro M
  unfold Kf
  split_ifs with h
  · exact h
  · simp

lemma log_pow100_lt (M : ℕ) : Nat.log 2 (M ^ 100) < 100 * (Nat.log 2 M + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2 : M ^ 100 < 2 ^ (100 * (Nat.log 2 M + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num)
  exact Nat.log_lt_of_lt_pow (by positivity) h2

lemma log_le_log_pow100 (M : ℕ) : Nat.log 2 M ≤ Nat.log 2 (M ^ 100) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  exact Nat.log_mono_right (Nat.le_self_pow (by norm_num) M)

/-- eventually the `if` in `Kf` is taken. -/
lemma Kf_eventually : ∃ M0, ∀ M, M0 ≤ M → Kf M = Kd (M ^ 100) := by
  obtain ⟨T0, hT0⟩ := Growth.eventually_mul_poly_le_two_pow (8000 ^ 5) 5
  refine ⟨2 ^ (2 ^ (T0 + 1)), fun M hM => ?_⟩
  unfold Kf
  rw [if_pos]
  set ℓ := Nat.log 2 (M ^ 100)
  set t := Nat.log 2 ℓ
  have hlogM : 2 ^ (T0 + 1) ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) hM
  have hℓ : 2 ^ (T0 + 1) ≤ ℓ := le_trans hlogM (log_le_log_pow100 M)
  have ht : T0 + 1 ≤ t := Nat.le_log_of_pow_le (by norm_num) hℓ
  have hpos : 0 < 2 ^ (T0 + 1) := by positivity
  have h2t : 2 ^ t ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hpoly := hT0 t (by omega)
  have hKd : Kd (M ^ 100) = 8000 * t := by unfold Kd jd; ring
  rw [hKd]
  have h5 : (8000 * t) ^ 5 ≤ 8000 ^ 5 * (t + 1) ^ 5 := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
  have hlt := log_pow100_lt M
  omega

theorem hdensf : ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / 2 ∧
    η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) ≤ 1 / 4 ∧
    FactorCounting.WindowDensity (fun y => Ω y < Kf M) (M ^ 100) M η := by
  obtain ⟨N0, hN0⟩ := windowDensity_eventually
  obtain ⟨M1, hM1⟩ := Kf_eventually
  refine ⟨N0 + M1 + 8, fun M hM => ?_⟩
  have hMN : N0 ≤ M ^ 100 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
  obtain ⟨hW, hη0, hηlog⟩ := hN0 (M ^ 100) hMN
  have hKf : Kf M = Kd (M ^ 100) := hM1 M (by omega)
  refine ⟨etaD (M ^ 100), hη0, ?_, ?_, ?_⟩
  · have : etaD (M ^ 100) * (1 + Real.log (((M ^ 100 : ℕ) : ℝ) + 1)) ≤ 1 / 4 := hηlog
    have hlog0 : 0 ≤ Real.log (((M ^ 100 : ℕ) : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((M ^ 100 : ℕ) : ℝ) := by positivity
      linarith)
    nlinarith
  · have : etaD (M ^ 100) * (1 + Real.log (((M ^ 100 : ℕ) : ℝ) + 1)) ≤ 1 / 4 := hηlog
    push_cast at this
    exact this
  · -- monotonicity in the threshold: Ed (M^100) ≤ M
    have hEd : Ed (M ^ 100) ≤ M := by
      unfold Ed
      have h1 : Nat.log 2 (M ^ 100) / 100 ≤ Nat.log 2 M := by
        have := log_pow100_lt M; omega
      calc 2 ^ (Nat.log 2 (M ^ 100) / 100) ≤ 2 ^ Nat.log 2 M := Nat.pow_le_pow_right (by norm_num) h1
        _ ≤ M := Nat.pow_log_le_self 2 (by omega)
    rw [hKf]
    intro a H ha haH hMH
    exact hW a H ha haH (le_trans hEd hMH)

end FactorCounting.NT

end M_FactorCounting_NT_FinalDensity

/-! ## Module Landing.LClassFinal -/
section M_Landing_LClassFinal

/-!
Theorem L(a), lag 1, part (i) (notes/03_theorem.md §2): for every divisor map, some class of the
lag-1 sequence is visited infinitely often

`FactorCounting/ClassFinal.lean` (`theoremS1`) with the lag-1 lemmas. Changes: `cl_succ_le` needs `1 ≤ n`
(here `n > M^80`), `cl_theoremF_core` needs `2 ≤ V` (here `V = M^85`).
-/

namespace FactorCounting.Lag

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `3 (k + Q + 2)^4 < 10 L` whenever `k^5 ≤ 100 L + 100` and `L` is large. -/
lemma pow4_lt (Q : ℕ) : ∃ L0, ∀ k L, L0 ≤ L → k ^ 5 ≤ 100 * L + 100 → 3 * (k + Q + 2) ^ 4 < 10 * L := by
  refine ⟨3 * (31 * (Q + 2)) ^ 4 + 1, fun k L hL hk => ?_⟩
  by_cases hsmall : k ≤ 30 * (Q + 2)
  · have : (k + Q + 2) ^ 4 ≤ (31 * (Q + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · push Not at hsmall
    set s := k + Q + 2
    have h1 : 30 * s ≤ 31 * k := by omega
    have hA : 30 ^ 4 * s ^ 4 ≤ 31 ^ 4 * k ^ 4 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h1 4
    have hk61 : 61 ≤ k := by omega
    have hB : 61 * k ^ 4 ≤ k ^ 5 := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hk61
    have hb1 : 1 ≤ (31 * (Q + 2)) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hL1 : 2 ≤ L := by omega
    norm_num at hA
    omega

lemma two_mul_le_two_pow (J : ℕ) : 2 * J ≤ 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos J with h0 | hJ
    · subst h0; simp
    · have : 2 ≤ 2 ^ J := le_trans (by omega) ih
      omega

/-- The total bound of the closing step is at most `2^{3 (k + J + C₀ + 2)^4}`. -/
lemma cl_bound_le (J C₀ T₁ k : ℕ) (hT : T₁ + 1 ≤ C₀) :
    (T₁ + 1) + ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)) *
      (C₀ * (2 * J * ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k))) ^
        (Nat.log 2 ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)))) ≤
      2 ^ (3 * (k + (J + C₀) + 2) ^ 4) := by
  set Vc := (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)
  set A := C₀ + k + (J + k) * k + 1
  have hJ2 := two_mul_le_two_pow J
  have hC2 : C₀ ≤ 2 ^ C₀ := (Nat.lt_two_pow_self).le
  have hV : Vc ≤ 2 ^ A := by
    have h1 : 2 * J * 2 ^ k ≤ 2 ^ (J + k) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hJ2
    have h2 : 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ (k + (J + k) * k) := by
      calc 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ k * (2 ^ (J + k)) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
        _ = 2 ^ (k + (J + k) * k) := by rw [← pow_mul, ← pow_add]
    have h3 : 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := by
      calc 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) = C₀ * (2 ^ k * (2 * J * 2 ^ k) ^ k) := by ring
        _ ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := Nat.mul_le_mul hC2 h2
    have h4 : 2 ^ A = 2 ^ C₀ * 2 ^ (k + (J + k) * k) * 2 := by
      simp only [A]; rw [← pow_add, ← pow_succ]; congr 1; ring
    have h5 : 1 ≤ 2 ^ (k + (J + k) * k) := Nat.one_le_two_pow
    have h6 : T₁ + 1 ≤ 2 ^ C₀ := hT.trans hC2
    have h7 : 2 ^ C₀ ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := Nat.le_mul_of_pos_right _ h5
    show (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) ≤ 2 ^ A
    omega
  have hlogV : Nat.log 2 Vc ≤ A :=
    (Nat.log_mono_right hV).trans (Nat.log_pow (by norm_num) A).le
  have hbase : 2 * J * Vc ≤ 2 ^ (J + A) := by rw [pow_add]; exact Nat.mul_le_mul hJ2 hV
  have hpow : (2 * J * Vc) ^ (Nat.log 2 Vc) ≤ 2 ^ ((J + A) * A) := by
    rw [pow_mul]
    calc (2 * J * Vc) ^ (Nat.log 2 Vc) ≤ (2 ^ (J + A)) ^ (Nat.log 2 Vc) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (J + A)) ^ A := Nat.pow_le_pow_right Nat.one_le_two_pow hlogV
  have hm : Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤ 2 ^ (A + C₀ + (J + A) * A) := by
    rw [pow_add, pow_add]
    calc Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤ 2 ^ A * (2 ^ C₀ * 2 ^ ((J + A) * A)) :=
          Nat.mul_le_mul hV (Nat.mul_le_mul hC2 hpow)
      _ = 2 ^ A * 2 ^ C₀ * 2 ^ ((J + A) * A) := by ring
  have hT2 : T₁ + 1 ≤ 2 ^ (A + C₀ + (J + A) * A) :=
    le_trans (hT.trans hC2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htot : (T₁ + 1) + Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤
      2 ^ (A + C₀ + (J + A) * A + 1) := by
    rw [pow_succ]; omega
  refine htot.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  set s := k + (J + C₀) + 2
  have hs2 : 2 ≤ s := by omega
  have hA : A ≤ s ^ 2 := by simp only [A, s]; ring_nf; nlinarith
  have hJs : J + A ≤ 2 * s ^ 2 := by
    have : J ≤ s ^ 2 := le_trans (by omega : J ≤ s) (Nat.le_self_pow (by norm_num) s)
    omega
  have hCs : C₀ ≤ s := by omega
  have h1 : A + C₀ + (J + A) * A + 1 ≤ s ^ 2 + s + (2 * s ^ 2) * s ^ 2 + 1 := by
    have := Nat.mul_le_mul hJs hA
    omega
  have h2 : s ^ 2 + s + 1 ≤ s ^ 4 := by
    have : 4 ≤ s ^ 2 := by nlinarith
    have : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
    nlinarith
  nlinarith

/-- **Theorem L(a)(i), lag 1**, for every divisor map (`g m ∣ m`). -/
theorem theoremL1 : TheoremL1 := by
  intro g hg
  by_contra hcon
  push Not at hcon
  have h : NoRec g := hcon
  obtain ⟨J, C₀, T₁, hJ, hC₀, hT₁, hT₁C, hocc⟩ := cl_occ_pow hg h
  obtain ⟨L0, hL0⟩ := pow4_lt (J + C₀)
  obtain ⟨M0, hM0⟩ := NT.hdensf
  obtain ⟨M1, hM1⟩ := NT.Kf_eventually
  obtain ⟨Cτ, hC1, hC⟩ := exists_tau_const
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = 2 ^ L0 := ⟨_, rfl⟩
  set M := M0 + M1 + P2 + 2 * Cτ + 30 with hMdef
  have hM30 : 30 ≤ M := by omega
  have hMC : 2 * Cτ ≤ M := by omega
  have hL : L0 ≤ Nat.log 2 M := by
    have : 2 ^ L0 ≤ M := by rw [← hP2]; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  obtain ⟨η, hη0, hη, hηlog, hD⟩ := hM0 M (by omega)
  have hKeq : NT.Kf M = NT.Kd (M ^ 100) := hM1 M (by omega)
  have hk5 := NT.hKf M
  clear_value M
  set N := M ^ 100 with hNdef
  set k := NT.Kf M with hkdef
  have hM1' : 1 ≤ M := by omega
  have hK1 : 1 ≤ k := by
    rw [hKeq]
    have h4 : 2 ^ 2 ≤ N := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
    have hl : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h4
    have hll : 1 ≤ Nat.log 2 (Nat.log 2 N) :=
      Nat.le_log_of_pow_le (by norm_num) (by simpa using hl)
    unfold NT.Kd NT.jd; omega
  set X := ((Ico (M ^ 80 + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < k)).card with hXdef
  -- Theorem F (class form): X ≥ M^10
  have hXbig : M ^ 10 ≤ X := by
    by_contra hlt
    push Not at hlt
    have hMr : (30 : ℝ) ≤ M := by exact_mod_cast hM30
    have hM0r : (0 : ℝ) < M := by linarith
    set Hs := ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t
    have hHs : Hs ≤ Real.log ((M : ℝ) ^ 100 + 1) := by
      have h' := harm_le_log (N + 1)
      have hc' : ((N + 1 : ℕ) : ℝ) = (M : ℝ) ^ 100 + 1 := by
        simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      rw [hc'] at h'; exact h'
    have hHs0 : 0 ≤ Hs := by apply Finset.sum_nonneg; intro t _; positivity
    have hlogM := log_pow100_le M hM1'
    have hκ : η / (1 - η) * Hs ≤ 1 / 2 := by
      have h1η : (1 : ℝ) / 2 ≤ 1 - η := by linarith
      have : η / (1 - η) ≤ 2 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc η / (1 - η) * Hs ≤ 2 * η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) := by
            apply mul_le_mul this (by linarith) hHs0 (by positivity)
        _ ≤ 1 / 2 := by linarith
    have hτ : ∀ n ≤ N, (c g n).divisors.card ≤ M := fun n hn =>
      tau_le_M hC1 hC hMC (by have := c_le (g := g) n; omega)
    have hbig : 2 * (((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1)) ^ 2 + 2 ≤ N := by
      have hq1 : (N + 1) / (M ^ 84 + 1) ≤ M ^ 16 := by
        apply Nat.div_le_of_le_mul
        have : 1 ≤ M ^ 16 := Nat.one_le_pow _ _ (by omega)
        have e : (M ^ 84 + 1) * M ^ 16 = N + M ^ 16 := by rw [hNdef]; ring
        omega
      have hq2 : (N + 1) / M ^ 70 + 1 ≤ 2 * M ^ 30 := by
        have : (N + 1) / M ^ 70 ≤ M ^ 30 + 1 := by
          apply Nat.div_le_of_le_mul
          have e : M ^ 70 * (M ^ 30 + 1) = N + M ^ 70 := by rw [hNdef]; ring
          have : 1 ≤ M ^ 70 := Nat.one_le_pow _ _ (by omega)
          omega
        have : 2 ≤ M ^ 30 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
        omega
      have hprod : ((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1) ≤ 2 * M ^ 46 := by
        calc ((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1) ≤ M ^ 16 * (2 * M ^ 30) :=
              Nat.mul_le_mul hq1 hq2
          _ = 2 * M ^ 46 := by ring
      have hsq := Nat.pow_le_pow_left hprod 2
      have h8 : 9 ≤ M ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
      have e2 : N = M ^ 8 * M ^ 92 := by rw [hNdef, ← pow_add]
      have h92 : 2 ≤ M ^ 92 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
      calc 2 * (((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1)) ^ 2 + 2
          ≤ 2 * (2 * M ^ 46) ^ 2 + 2 := by gcongr
        _ = 8 * M ^ 92 + 2 := by ring
        _ ≤ 9 * M ^ 92 := by omega
        _ ≤ M ^ 8 * M ^ 92 := Nat.mul_le_mul_right _ h8
        _ = N := e2.symm
    have hXr : (X : ℝ) + 1 ≤ (M : ℝ) ^ 10 := by
      have : X + 1 ≤ M ^ 10 := hlt
      exact_mod_cast this
    have hSb : 2 * ((M : ℝ) * Hs + 3 * ((X : ℝ) + 1)) ≤ 8 * (M : ℝ) ^ 10 := by
      have h1 : (M : ℝ) * Hs ≤ M * (1 + 100 * M) :=
        mul_le_mul_of_nonneg_left (hHs.trans hlogM) hM0r.le
      have h2 : (M : ℝ) * (1 + 100 * M) ≤ (M : ℝ) ^ 10 := by
        have : (M : ℝ) ^ 10 = M ^ 2 * M ^ 8 := by ring
        have h8 : (30 : ℝ) ^ 8 ≤ (M : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hMr 8
        nlinarith
      linarith
    have hpow : ∀ a b : ℕ, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b := fun a b hab =>
      pow_le_pow_right₀ (by linarith) hab
    apply cl_theoremF_core hg (N := N) (T := M ^ 80) (K := k) (E := M) (V := M ^ 85)
      (Hh := M ^ 84) (D := M ^ 70) (τm := M) (η := η) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_right (by omega) (by norm_num)) hK1 hD hη0 hη hκ hτ
      (by rw [← pow_succ'])
      (le_trans (by omega) (Nat.le_self_pow (by norm_num) M)) (Nat.one_le_pow _ _ (by omega)) hbig
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 85 ≤ 100 by norm_num); omega)
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 70 ≤ 100 by norm_num); omega)
    · -- (H4')
      push_cast [N]
      have hV0 : (0 : ℝ) ≤ (M : ℝ) ^ 85 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hV0
      have h80 := hpow 80 95 (by norm_num)
      have h10 := hpow 10 95 (by norm_num)
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 95 := one_le_pow₀ (by linarith)
      have h5 : (30 : ℝ) ^ 5 ≤ (M : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hMr 5
      have e : (M : ℝ) ^ 100 = (M : ℝ) ^ 95 * (M : ℝ) ^ 5 := by ring
      have e2 : (M : ℝ) ^ 85 * (8 * (M : ℝ) ^ 10) = 8 * (M : ℝ) ^ 95 := by ring
      nlinarith
    · -- (H5')
      push_cast
      have hD0 : (0 : ℝ) ≤ (M : ℝ) ^ 70 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hD0
      have e : (M : ℝ) ^ 70 * (8 * (M : ℝ) ^ 10) = 8 * (M : ℝ) ^ 80 := by ring
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 80 := one_le_pow₀ (by linarith)
      have h4 : (30 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hMr 4
      have e2 : (M : ℝ) ^ 84 = (M : ℝ) ^ 80 * (M : ℝ) ^ 4 := by ring
      nlinarith
    · -- (H5'')
      show M ^ 80 + 1 + X ≤ M ^ 84
      have h10 : M ^ 10 ≤ M ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h84 : 3 * M ^ 80 ≤ M ^ 84 := by
        have : M ^ 84 = M ^ 80 * M ^ 4 := by rw [← pow_add]
        have : 3 ≤ M ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
        have : 1 ≤ M ^ 80 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have : 1 ≤ M ^ 80 := Nat.one_le_pow _ _ (by omega)
      omega
  -- closing: low times give small successors, but few small terms exist
  set Vc := (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)
  have hmaps : ∀ n ∈ (Ico (M ^ 80 + 1) (N + 1)).filter (fun n => Ω (g (c g n)) < k),
      n + 1 ∈ (range (N + 1 + 1)).filter (fun m => c g m ≤ Vc) := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    simp only [mem_filter, mem_range]
    exact ⟨by omega, cl_succ_le hT₁ hJ hocc (by omega) hn.2 (cl_pos hg n)⟩
  have hcard := card_le_card_of_injOn (fun n => n + 1) hmaps (fun a _ b _ hab => by simpa using hab)
  have hsmall := cl_count_small hg hT₁ hJ hocc (N + 1) Vc
  have hbound : (T₁ + 1) + Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤
      2 ^ (3 * (k + (J + C₀) + 2) ^ 4) := cl_bound_le J C₀ T₁ k hT₁C
  have hexp := hL0 k (Nat.log 2 M) hL hk5
  have h2L : 2 ^ (3 * (k + (J + C₀) + 2) ^ 4) < 2 ^ (10 * Nat.log 2 M) :=
    Nat.pow_lt_pow_right (by norm_num) hexp
  have hM10 : 2 ^ (10 * Nat.log 2 M) ≤ M ^ 10 := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 10
  have hX' : X ≤ ((range (N + 1 + 1)).filter (fun m => c g m ≤ Vc)).card := hcard
  omega

end FactorCounting.Lag

end M_Landing_LClassFinal

/-! ## Bridge to OEIS A384336 (`OMA.S_oeis_a384336.a`) -/
namespace FactorCounting.Lag

/-- The statement's sequence is the lag-1 sequence for the identity class map. -/
theorem a384336_eq_c (n : ℕ) : OMA.S_oeis_a384336.a n = c id n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | m + 2, ih =>
      rw [OMA.R_oeis_a384336_R1.successor_eq (m + 1) (by omega), c_succ (by omega), Dg]
      have hmap : (List.range (m + 1)).map OMA.S_oeis_a384336.a = (List.range (m + 1)).map (c id) :=
        List.map_congr_left (fun j hj => ih j (by simp at hj; omega))
      rw [hmap, ih (m + 1) (by omega), List.filter_map, List.length_map, ← List.countP_eq_length_filter]
      have h1 := countP_range_eq (fun j => c id j ∣ c id (m + 1)) (m + 1)
      have h2 : ((Finset.range (m + 1 + 1)).filter (fun j => id (c id j) ∣ id (c id (m + 1)))).card =
          ((Finset.range (m + 1)).filter (fun j => c id j ∣ c id (m + 1))).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos (dvd_refl _),
          Finset.card_insert_of_notMem (by simp)]
        rfl
      rw [h2, ← h1]
      simp only [Function.comp_def, Nat.add_sub_cancel]

/-- Hypothesis H1 of `oeis-a384336.R1`: some value occurs infinitely often. -/
theorem a384336_H1 : OMA.R_oeis_a384336_R1.H1 := by
  obtain ⟨s, hs⟩ := theoremL1 id ⟨fun _ _ => dvd_rfl⟩
  refine ⟨s, Set.infinite_of_forall_exists_gt fun N => ?_⟩
  obtain ⟨n, hn, h⟩ := hs N
  exact ⟨n, by simpa [a384336_eq_c] using h, hn⟩

end FactorCounting.Lag

theorem OMA.solution : OMA.R_oeis_a384336_R1.H1 := FactorCounting.Lag.a384336_H1
