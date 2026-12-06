import OMAStatements.S_oeis_a299322
import Mathlib

/-!
# Proof of Colin Barker's Generating Function and Recurrence Conjectures for OEIS A299322

Problem: A299322: Ranks of {2,3}-power towers with neither consecutive 2's nor consecutive 3's.
Credit: @ApolloLaboratory
-/

namespace A299322Proof

open OMA.S_oeis_a299322
open PowerSeries

/-- Structural fuel-based enumeration of all `{2, 3}`-power towers in increasing value order. -/
def TAux : ℕ → ℕ → List ℕ
  | _, 0 => []
  | _, 1 => [2]
  | _, 2 => [3]
  | _, 3 => [2, 2]
  | _, 4 => [2, 3]
  | _, 5 => [3, 2]
  | _, 6 => [2, 2, 2]
  | _, 7 => [3, 3]
  | _, 8 => [3, 2, 2]
  | _, 9 => [2, 2, 3]
  | _, 10 => [2, 3, 2]
  | _, 11 => [3, 2, 3]
  | _, 12 => [3, 3, 2]
  | 0, _ + 13 => []
  | fuel + 1, n + 13 =>
    (if n % 2 = 0 then 2 else 3) :: TAux fuel ((n + 12) / 2)

/-- Explicit 1-indexed enumeration of all `{2, 3}`-power towers. -/
def T (r : ℕ) : List ℕ := TAux r r

lemma TAux_irrel : ∀ (f1 f2 r : ℕ), r ≤ f1 → r ≤ f2 → TAux f1 r = TAux f2 r
  | f1, f2, r, h1, h2 => by
    by_cases h12 : r ≤ 12
    · interval_cases r <;> cases f1 <;> cases f2 <;> rfl
    · obtain ⟨n, rfl⟩ : ∃ n, r = n + 13 := ⟨r - 13, by omega⟩
      cases f1 with
      | zero => omega
      | succ f1 =>
        cases f2 with
        | zero => omega
        | succ f2 =>
          simp only [TAux]
          rw [TAux_irrel f1 f2 ((n + 12) / 2) (by omega) (by omega)]

lemma T_odd {k : ℕ} (hk : 6 ≤ k) : T (2 * k + 1) = 2 :: T k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
  change TAux (2 * (m + 6) + 1) (2 * (m + 6) + 1) = 2 :: T (m + 6)
  rw [show TAux (2 * (m + 6) + 1) (2 * (m + 6) + 1) = TAux ((2 * m + 12) + 1) ((2 * m) + 13) by
    congr 1 <;> omega]
  simp only [TAux]
  have h2 : (2 * m + 12) / 2 = m + 6 := by omega
  have h3 : (2 * m) % 2 = 0 := by omega
  rw [h2, if_pos h3, TAux_irrel (2 * m + 12) (m + 6) (m + 6) (by omega) le_rfl]
  rfl

lemma T_even {k : ℕ} (hk : 6 ≤ k) : T (2 * k + 2) = 3 :: T k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
  change TAux (2 * (m + 6) + 2) (2 * (m + 6) + 2) = 3 :: T (m + 6)
  rw [show TAux (2 * (m + 6) + 2) (2 * (m + 6) + 2) = TAux ((2 * m + 13) + 1) ((2 * m + 1) + 13) by
    congr 1 <;> omega]
  simp only [TAux]
  have h2 : (2 * m + 1 + 12) / 2 = m + 6 := by omega
  have h3 : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [h2, if_neg h3, TAux_irrel (2 * m + 13) (m + 6) (m + 6) (by omega) le_rfl]
  rfl

/-- Computable Boolean check for `IsTower`. -/
def isTowerB (t : List ℕ) : Bool :=
  !t.isEmpty && t.all (fun x => x == 2 || x == 3)

lemma isTower_iff_B (t : List ℕ) : IsTower t ↔ isTowerB t = true := by
  unfold IsTower isTowerB
  simp

/-- Computable Boolean check for `Alternating`. -/
def altB : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x != y) && altB (y :: rest)

lemma alternating_cons_cons (b c : ℕ) (rest : List ℕ) :
    Alternating (b :: c :: rest) ↔ b ≠ c ∧ Alternating (c :: rest) := by
  unfold Alternating
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    exact h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
  · rintro ⟨hbc, htail⟩ (_ | i) hi
    · exact hbc
    · exact htail i (by simp only [List.length_cons] at hi ⊢; omega)

lemma alternating_iff_B : ∀ t : List ℕ, Alternating t ↔ altB t = true
  | [] => ⟨fun _ => rfl, fun _ i hi => by simp at hi⟩
  | [x] => ⟨fun _ => rfl, fun _ i hi => by simp at hi⟩
  | x :: y :: rest => by
    rw [alternating_cons_cons, altB, Bool.and_eq_true, bne_iff_ne, alternating_iff_B (y :: rest)]

lemma isTower_T : ∀ {r : ℕ}, 1 ≤ r → IsTower (T r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    by_cases h12 : r ≤ 12
    · interval_cases r <;> { rw [isTower_iff_B]; decide }
    · push Not at h12
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hk6 : 6 ≤ m - 1 := by omega
        have hr_eq : m + m = 2 * (m - 1) + 2 := by omega
        rw [hr_eq, T_even hk6]
        have hsub := ih (m - 1) (by omega) (by omega)
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact Or.inr rfl
        · exact hsub.2 x hxm
      · have hk6 : 6 ≤ m := by omega
        rw [T_odd hk6]
        have hsub := ih m (by omega) (by omega)
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact Or.inl rfl
        · exact hsub.2 x hxm

/-- Inverse rank transition on prepending base `b ∈ {2, 3}` to rank `r ≥ 1`. -/
def consRk (b r : ℕ) : ℕ :=
  match b, r with
  | 2, 1 => 3
  | 3, 1 => 5
  | 2, 2 => 4
  | 3, 2 => 7
  | 2, 3 => 6
  | 3, 3 => 8
  | 2, 4 => 9
  | 3, 4 => 11
  | 2, 5 => 10
  | 3, 5 => 12
  | 2, k => 2 * k + 1
  | _, k => 2 * k + 2

/-- Structural inverse map sending every `{2, 3}`-power tower to its 1-based index. -/
def rk : List ℕ → ℕ
  | [] => 0
  | [x] => if x = 2 then 1 else if x = 3 then 2 else 0
  | x :: y :: rest => consRk x (rk (y :: rest))

lemma T_consRk {b r : ℕ} (hb : b = 2 ∨ b = 3) (hr : 1 ≤ r) :
    1 ≤ consRk b r ∧ T (consRk b r) = b :: T r := by
  by_cases h5 : r ≤ 5
  · interval_cases r <;> rcases hb with rfl | rfl <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 6 := ⟨r - 6, by omega⟩
    rcases hb with rfl | rfl
    · refine ⟨by change 1 ≤ 2 * (m + 6) + 1; omega, ?_⟩
      change T (2 * (m + 6) + 1) = 2 :: T (m + 6)
      exact T_odd (by omega)
    · refine ⟨by change 1 ≤ 2 * (m + 6) + 2; omega, ?_⟩
      change T (2 * (m + 6) + 2) = 3 :: T (m + 6)
      exact T_even (by omega)

lemma rk_spec : ∀ {t : List ℕ}, IsTower t → 1 ≤ rk t ∧ T (rk t) = t
  | [], ht => absurd rfl ht.1
  | [x], ht => by
    have hx := ht.2 x (by simp)
    rcases hx with rfl | rfl <;> decide
  | x :: y :: rest, ht => by
    have hx : x = 2 ∨ x = 3 := ht.2 x (by simp)
    have htail : IsTower (y :: rest) :=
      ⟨by simp, fun z hz => ht.2 z (List.mem_cons_of_mem x hz)⟩
    obtain ⟨hr1, hTr⟩ := rk_spec htail
    simp only [rk]
    obtain ⟨hc1, hTc⟩ := T_consRk hx hr1
    exact ⟨hc1, hTc.trans (congrArg (x :: ·) hTr)⟩

lemma val_cons_of_ne_nil (b : ℕ) {u : List ℕ} (hu : u ≠ []) : val (b :: u) = b ^ val u := by
  cases u with
  | nil => contradiction
  | cons y r => rfl

lemma two_mul_two_pow_le_three_pow {u : ℕ} (hu : 2 ≤ u) : 2 * 2 ^ u ≤ 3 ^ u := by
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 2 := ⟨u - 2, by omega⟩
  clear hu
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 2 * 2 ^ (d + 1 + 2) = 2 * (2 * 2 ^ (d + 2)) := by ring
      _ ≤ 2 * 3 ^ (d + 2) := Nat.mul_le_mul_left 2 ih
      _ ≤ 3 * 3 ^ (d + 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 ^ (d + 1 + 2) := by ring

lemma two_mul_three_pow_le_two_pow_two_mul {u : ℕ} (hu : 3 ≤ u) : 2 * 3 ^ u ≤ 2 ^ (2 * u) := by
  have h4 : 2 ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
  rw [h4]
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 3 := ⟨u - 3, by omega⟩
  clear hu h4
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 2 * 3 ^ (d + 1 + 3) = 3 * (2 * 3 ^ (d + 3)) := by ring
      _ ≤ 3 * 4 ^ (d + 3) := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * 4 ^ (d + 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 4 ^ (d + 1 + 3) := by ring

lemma val_T_ge_16 : ∀ {k : ℕ}, 6 ≤ k → 16 ≤ val (T k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h12 : k ≤ 12
    · interval_cases k <;> decide
    · push Not at h12
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hj6 : 6 ≤ m - 1 := by omega
        have hk_eq : m + m = 2 * (m - 1) + 2 := by omega
        rw [hk_eq, T_even hj6, val_cons_of_ne_nil 3 (isTower_T (by omega)).1]
        have hsub := ih (m - 1) (by omega) hj6
        calc 16 ≤ 3 ^ 16 := by norm_num
          _ ≤ 3 ^ val (T (m - 1)) := Nat.pow_le_pow_right (by decide) hsub
      · have hj6 : 6 ≤ m := by omega
        rw [T_odd hj6, val_cons_of_ne_nil 2 (isTower_T (by omega)).1]
        have hsub := ih m (by omega) hj6
        calc 16 ≤ 2 ^ 16 := by norm_num
          _ ≤ 2 ^ val (T m) := Nat.pow_le_pow_right (by decide) hsub

lemma two_mul_val_T_le : ∀ {k : ℕ}, 7 ≤ k → 2 * val (T k) ≤ val (T (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h14 : k ≤ 14
    · interval_cases k <;> decide
    · push Not at h14
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hj7 : 7 ≤ m - 1 := by omega
        have hk_eq : m + m = 2 * (m - 1) + 2 := by omega
        have hk1_eq : 2 * (m - 1) + 2 + 1 = 2 * m + 1 := by omega
        rw [hk_eq, hk1_eq, T_even (by omega), T_odd (by omega),
            val_cons_of_ne_nil 3 (isTower_T (by omega)).1,
            val_cons_of_ne_nil 2 (isTower_T (by omega)).1]
        have hu16 : 16 ≤ val (T (m - 1)) := val_T_ge_16 (by omega)
        have hih : 2 * val (T (m - 1)) ≤ val (T m) := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using ih (m - 1) (by omega) hj7
        calc 2 * 3 ^ val (T (m - 1))
            ≤ 2 ^ (2 * val (T (m - 1))) := two_mul_three_pow_le_two_pow_two_mul (by omega)
          _ ≤ 2 ^ val (T m) := Nat.pow_le_pow_right (by decide) hih
      · have hj7 : 7 ≤ m := by omega
        have hk1_eq : 2 * m + 1 + 1 = 2 * m + 2 := rfl
        rw [hk1_eq, T_odd (by omega), T_even (by omega),
            val_cons_of_ne_nil 2 (isTower_T (by omega)).1,
            val_cons_of_ne_nil 3 (isTower_T (by omega)).1]
        have hu16 : 16 ≤ val (T m) := val_T_ge_16 (by omega)
        exact two_mul_two_pow_le_three_pow (by omega)

lemma val_T_lt_succ {r : ℕ} (hr : 1 ≤ r) : val (T r) < val (T (r + 1)) := by
  by_cases h6 : r ≤ 6
  · interval_cases r <;> decide
  · have hr7 : 7 ≤ r := by omega
    have h16 : 16 ≤ val (T r) := val_T_ge_16 (by omega)
    have h2 : 2 * val (T r) ≤ val (T (r + 1)) := two_mul_val_T_le hr7
    omega

lemma val_T_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : val (T i) < val (T j) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  clear hij
  induction d with
  | zero => exact val_T_lt_succ hi
  | succ d ih =>
    have hstep : val (T (i + d + 1)) < val (T (i + (d + 1) + 1)) := by
      rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
      exact val_T_lt_succ (by omega)
    exact lt_trans ih hstep

lemma val_T_le_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    val (T i) ≤ val (T j) ↔ i ≤ j := by
  constructor
  · intro hle
    by_contra hgt
    have hlt : val (T j) < val (T i) := val_T_lt_of_lt hj (by omega)
    omega
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (val_T_lt_of_lt hi hlt).le

lemma T_inj_of_pos {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (heq : T i = T j) : i = j := by
  have hv : val (T i) = val (T j) := congrArg val heq
  have h1 : i ≤ j := (val_T_le_iff hi hj).mp hv.le
  have h2 : j ≤ i := (val_T_le_iff hj hi).mp hv.ge
  omega

lemma rank_T {r : ℕ} (hr : 1 ≤ r) : rank (T r) = r := by
  unfold rank
  have hset : {s : List ℕ | IsTower s ∧ val s ≤ val (T r)} =
      ((Finset.Icc 1 r).image T : Set (List ℕ)) := by
    ext s
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    change (IsTower s ∧ val s ≤ val (T r)) ↔ _
    constructor
    · rintro ⟨hs, hv⟩
      obtain ⟨hk1, hTk⟩ := rk_spec hs
      refine ⟨rk s, ⟨hk1, ?_⟩, hTk⟩
      rw [← hTk] at hv
      exact (val_T_le_iff hk1 hr).mp hv
    · rintro ⟨i, ⟨hi1, hir⟩, rfl⟩
      exact ⟨isTower_T hi1, (val_T_le_iff hi1 hr).mpr hir⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact T_inj_of_pos hi.1 hj.1 heq

/-- Structural 1-step state `(seq0 m, seq0 (m + 1))` for kernel reduction. -/
def seqPair : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | 1 => (2, 4)
  | 2 => (4, 5)
  | 3 => (5, 10)
  | 4 => (10, 11)
  | m + 5 =>
    let p := seqPair (m + 4)
    (p.2, if (m + 4) % 4 = 0 ∨ (m + 4) % 4 = 3 then 2 * p.1 + 2 else 2 * p.1 + 1)

/-- Exact 0-indexed sequence of ranks of alternating `{2, 3}`-power towers. -/
def seq0 (m : ℕ) : ℕ := (seqPair m).1

lemma seqPair_snd (m : ℕ) : (seqPair m).2 = seq0 (m + 1) := by
  unfold seq0
  rcases m with _ | _ | _ | _ | _ | m <;> rfl

lemma seq0_step {m : ℕ} (hm : 4 ≤ m) :
    seq0 (m + 2) = if m % 4 = 0 ∨ m % 4 = 3 then 2 * seq0 m + 2 else 2 * seq0 m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [← seqPair_snd (k + 4 + 1)]
  rfl

lemma seq0_pos : ∀ m : ℕ, 1 ≤ seq0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h5 : m ≤ 5
    · interval_cases m <;> decide
    · have hm4 : 4 ≤ m - 2 := by omega
      have h1 := ih (m - 2) (by omega)
      have heq : m = (m - 2) + 2 := by omega
      rw [heq, seq0_step hm4]
      split_ifs <;> omega

lemma seq0_lt_succ : ∀ m : ℕ, seq0 m < seq0 (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h5 : m ≤ 5
    · interval_cases m <;> decide
    · have hk4 : 4 ≤ m - 2 := by omega
      have hsub : seq0 (m - 2) < seq0 (m - 1) := by
        simpa [show m - 2 + 1 = m - 1 by omega] using ih (m - 2) (by omega)
      have he1 : m = (m - 2) + 2 := by omega
      have he2 : (m - 2 + 2) + 1 = (m - 1) + 2 := by omega
      rw [he1, he2, seq0_step hk4, seq0_step (by omega)]
      split_ifs <;> omega

lemma seq0_strictMono : StrictMono seq0 :=
  strictMono_nat_of_lt_succ seq0_lt_succ

lemma seq0_ge_6 {m : ℕ} (hm : 4 ≤ m) : 6 ≤ seq0 m := by
  have h4 : seq0 4 ≤ seq0 m := seq0_strictMono.monotone hm
  have hs4 : seq0 4 = 10 := rfl
  omega

lemma T_seq0_head_and_alt : ∀ {m : ℕ}, 4 ≤ m →
    ∃ rest : List ℕ,
      T (seq0 m) = (if m % 4 = 0 ∨ m % 4 = 3 then 2 else 3) :: rest ∧
      Alternating (T (seq0 m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h5 : m ≤ 5
    · interval_cases m
      · exact ⟨[3, 2], rfl, by rw [alternating_iff_B]; decide⟩
      · exact ⟨[2, 3], rfl, by rw [alternating_iff_B]; decide⟩
    · have hk4 : 4 ≤ m - 2 := by omega
      obtain ⟨rest, hT, halt⟩ := ih (m - 2) (by omega) hk4
      have hk6 : 6 ≤ seq0 (m - 2) := seq0_ge_6 hk4
      have heq : m = (m - 2) + 2 := by omega
      rw [heq, seq0_step hk4]
      by_cases hpar : (m - 2) % 4 = 0 ∨ (m - 2) % 4 = 3
      · rw [if_pos hpar, T_even hk6]
        have hpar2 : ¬ (((m - 2) + 2) % 4 = 0 ∨ ((m - 2) + 2) % 4 = 3) := by omega
        rw [if_neg hpar2]
        refine ⟨T (seq0 (m - 2)), rfl, ?_⟩
        rw [hT, if_pos hpar] at halt ⊢
        exact (alternating_cons_cons 3 2 rest).mpr ⟨by decide, halt⟩
      · rw [if_neg hpar, T_odd hk6]
        have hpar2 : ((m - 2) + 2) % 4 = 0 ∨ ((m - 2) + 2) % 4 = 3 := by omega
        rw [if_pos hpar2]
        refine ⟨T (seq0 (m - 2)), rfl, ?_⟩
        rw [hT, if_neg hpar] at halt ⊢
        exact (alternating_cons_cons 2 3 rest).mpr ⟨by decide, halt⟩

lemma alternating_T_seq0 (m : ℕ) : Alternating (T (seq0 m)) := by
  by_cases hm : m ≤ 3
  · interval_cases m <;> { rw [alternating_iff_B]; decide }
  · exact (T_seq0_head_and_alt (by omega)).choose_spec.2

lemma exists_seq0_of_alternating_T : ∀ {r : ℕ}, 1 ≤ r → Alternating (T r) → ∃ m, seq0 m = r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr halt
    by_cases h12 : r ≤ 12
    · rw [alternating_iff_B] at halt
      interval_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd halt (by decide)
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact absurd halt (by decide)
      · exact absurd halt (by decide)
      · exact absurd halt (by decide)
      · exact absurd halt (by decide)
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact absurd halt (by decide)
    · push Not at h12
      rcases Nat.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hk6 : 6 ≤ q - 1 := by omega
        have hr_eq : q + q = 2 * (q - 1) + 2 := by omega
        rw [hr_eq, T_even hk6] at halt
        obtain ⟨c, rest, hTk⟩ : ∃ c rest, T (q - 1) = c :: rest := by
          cases h : T (q - 1) with
          | nil => exact absurd h (isTower_T (by omega)).1
          | cons c rest => exact ⟨c, rest, rfl⟩
        rw [hTk] at halt
        obtain ⟨h3c, halt_k⟩ := (alternating_cons_cons 3 c rest).mp halt
        rw [← hTk] at halt_k
        obtain ⟨m, hm⟩ := ih (q - 1) (by omega) (by omega) halt_k
        have hm4 : 4 ≤ m := by
          by_contra hlt
          have hle3 : m ≤ 3 := by omega
          have hle5 : seq0 m ≤ seq0 3 := seq0_strictMono.monotone hle3
          have hs3 : seq0 3 = 5 := rfl
          omega
        obtain ⟨rest', hTm, _⟩ := T_seq0_head_and_alt hm4
        rw [hm, hTk] at hTm
        have hc_eq : c = if m % 4 = 0 ∨ m % 4 = 3 then 2 else 3 :=
          (List.cons.inj hTm).1
        have hpar : m % 4 = 0 ∨ m % 4 = 3 := by
          by_contra hnp
          rw [if_neg hnp] at hc_eq
          exact h3c hc_eq.symm
        refine ⟨m + 2, ?_⟩
        rw [seq0_step hm4, if_pos hpar, hm]
        omega
      · have hk6 : 6 ≤ q := by omega
        rw [T_odd hk6] at halt
        obtain ⟨c, rest, hTk⟩ : ∃ c rest, T q = c :: rest := by
          cases h : T q with
          | nil => exact absurd h (isTower_T (by omega)).1
          | cons c rest => exact ⟨c, rest, rfl⟩
        rw [hTk] at halt
        obtain ⟨h2c, halt_k⟩ := (alternating_cons_cons 2 c rest).mp halt
        rw [← hTk] at halt_k
        obtain ⟨m, hm⟩ := ih q (by omega) (by omega) halt_k
        have hm4 : 4 ≤ m := by
          by_contra hlt
          have hle3 : m ≤ 3 := by omega
          have hle5 : seq0 m ≤ seq0 3 := seq0_strictMono.monotone hle3
          have hs3 : seq0 3 = 5 := rfl
          omega
        obtain ⟨rest', hTm, _⟩ := T_seq0_head_and_alt hm4
        rw [hm, hTk] at hTm
        have hc_eq : c = if m % 4 = 0 ∨ m % 4 = 3 then 2 else 3 :=
          (List.cons.inj hTm).1
        have hpar : ¬ (m % 4 = 0 ∨ m % 4 = 3) := by
          intro hp
          rw [if_pos hp] at hc_eq
          exact h2c hc_eq.symm
        refine ⟨m + 2, ?_⟩
        rw [seq0_step hm4, if_neg hpar, hm]

lemma pred_iff_range_seq0 (r : ℕ) :
    (∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r) ↔ ∃ m, seq0 m = r := by
  constructor
  · rintro ⟨t, ht, halt, rfl⟩
    obtain ⟨hk1, hTk⟩ := rk_spec ht
    rw [← hTk] at halt ⊢
    rw [rank_T hk1]
    exact exists_seq0_of_alternating_T hk1 halt
  · rintro ⟨m, rfl⟩
    have hpos : 1 ≤ seq0 m := seq0_pos m
    exact ⟨T (seq0 m), isTower_T hpos, alternating_T_seq0 m, rank_T hpos⟩

lemma nth_eq_of_strictMono_range (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (hf : StrictMono f) (hP : ∀ r, P r ↔ ∃ m, f m = r) (m : ℕ) :
    Nat.nth P m = f m := by
  have hcount : Nat.count P (f m) = m := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.range (f m)).filter P = (Finset.range m).image f := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hP]
      constructor
      · rintro ⟨hlt, k, rfl⟩
        exact ⟨k, hf.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨hf hk, k, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  have hPm : P (f m) := (hP (f m)).mpr ⟨m, rfl⟩
  nth_rw 1 [← hcount]
  exact Nat.nth_count hPm

lemma a_eq_seq0 (m : ℕ) : a (m + 1) = seq0 m := by
  classical
  unfold a
  simpa using nth_eq_of_strictMono_range
    (fun r => ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r)
    seq0 seq0_strictMono pred_iff_range_seq0 m

lemma seq0_barker_rec {k : ℕ} (hk : 4 ≤ k) :
    (seq0 (k + 5) : ℤ) =
      seq0 (k + 4) + seq0 (k + 3) - seq0 (k + 2) + 2 * seq0 (k + 1) - 2 * seq0 k := by
  have s2 := seq0_step hk
  have s3 := seq0_step (show 4 ≤ k + 1 by omega)
  have s4 := seq0_step (show 4 ≤ k + 2 by omega)
  have s5 := seq0_step (show 4 ≤ k + 3 by omega)
  rw [show k + 1 + 2 = k + 3 by omega] at s3
  rw [show k + 2 + 2 = k + 4 by omega] at s4
  rw [show k + 3 + 2 = k + 5 by omega] at s5
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have p0 : k % 4 = 0 ∨ k % 4 = 3 := Or.inl h0
    have p1 : ¬ ((k + 1) % 4 = 0 ∨ (k + 1) % 4 = 3) := by omega
    have p2 : ¬ ((k + 2) % 4 = 0 ∨ (k + 2) % 4 = 3) := by omega
    have p3 : (k + 3) % 4 = 0 ∨ (k + 3) % 4 = 3 := by omega
    rw [if_pos p0] at s2
    rw [if_neg p1] at s3
    rw [if_neg p2, s2] at s4
    rw [if_pos p3, s3] at s5
    omega
  · have p0 : ¬ (k % 4 = 0 ∨ k % 4 = 3) := by omega
    have p1 : ¬ ((k + 1) % 4 = 0 ∨ (k + 1) % 4 = 3) := by omega
    have p2 : (k + 2) % 4 = 0 ∨ (k + 2) % 4 = 3 := by omega
    have p3 : (k + 3) % 4 = 0 ∨ (k + 3) % 4 = 3 := by omega
    rw [if_neg p0] at s2
    rw [if_neg p1] at s3
    rw [if_pos p2, s2] at s4
    rw [if_pos p3, s3] at s5
    omega
  · have p0 : ¬ (k % 4 = 0 ∨ k % 4 = 3) := by omega
    have p1 : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 3 := by omega
    have p2 : (k + 2) % 4 = 0 ∨ (k + 2) % 4 = 3 := by omega
    have p3 : ¬ ((k + 3) % 4 = 0 ∨ (k + 3) % 4 = 3) := by omega
    rw [if_neg p0] at s2
    rw [if_pos p1] at s3
    rw [if_pos p2, s2] at s4
    rw [if_neg p3, s3] at s5
    omega
  · have p0 : k % 4 = 0 ∨ k % 4 = 3 := Or.inr h3
    have p1 : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 3 := by omega
    have p2 : ¬ ((k + 2) % 4 = 0 ∨ (k + 2) % 4 = 3) := by omega
    have p3 : ¬ ((k + 3) % 4 = 0 ∨ (k + 3) % 4 = 3) := by omega
    rw [if_pos p0] at s2
    rw [if_pos p1] at s3
    rw [if_neg p2, s2] at s4
    rw [if_neg p3, s3] at s5
    omega

theorem barker_recurrence (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + 2 * a (n - 4) - 2 * a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have hk4 : 4 ≤ k := by omega
  rw [show k + 6 = (k + 5) + 1 by omega, a_eq_seq0,
      show k + 5 + 1 - 1 = (k + 4) + 1 by omega, a_eq_seq0,
      show k + 5 + 1 - 2 = (k + 3) + 1 by omega, a_eq_seq0,
      show k + 5 + 1 - 3 = (k + 2) + 1 by omega, a_eq_seq0,
      show k + 5 + 1 - 4 = (k + 1) + 1 by omega, a_eq_seq0,
      show k + 5 + 1 - 5 = k + 1 by omega, a_eq_seq0]
  exact seq0_barker_rec hk4

lemma coeff_two_mul (n : ℕ) (G : PowerSeries ℤ) : coeff n (2 * G) = 2 * coeff n G := by
  rw [two_mul, map_add, two_mul]

lemma coeff_shift (d n : ℕ) (G : PowerSeries ℤ) :
    coeff n (X ^ d * G) = if d ≤ n then coeff (n - d) G else 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, coeff_zero_X_mul]
      simp
    | succ n =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih n]
      by_cases h : d ≤ n
      · simp [h]
      · simp [h]

theorem barker_gf :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) := by
  set f : ℕ → ℤ := fun n => if n = 0 then 0 else (a n : ℤ)
  set F : PowerSeries ℤ := PowerSeries.mk f
  have hlhs : F * ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      X ^ 0 * F - X ^ 1 * F - X ^ 2 * F + X ^ 3 * F - 2 * (X ^ 4 * F) + 2 * (X ^ 5 * F) := by
    ring
  have hrhs : (X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) :
      PowerSeries ℤ) =
      X ^ 1 * 1 + X ^ 2 * 1 + X ^ 3 * 1 + X ^ 5 * 1 - 2 * (X ^ 6 * 1) +
        2 * (X ^ 7 * 1) - 2 * (X ^ 8 * 1) + X ^ 9 * 1 := by
    ring
  rw [hlhs, hrhs]
  have hf : ∀ m : ℕ, f (m + 1) = (seq0 m : ℤ) := fun m => by simp [f, a_eq_seq0]
  have hf0 : f 0 = 0 := rfl
  have hf1 : f 1 = 1 := by rw [hf 0]; rfl
  have hf2 : f 2 = 2 := by rw [hf 1]; rfl
  have hf3 : f 3 = 4 := by rw [hf 2]; rfl
  have hf4 : f 4 = 5 := by rw [hf 3]; rfl
  have hf5 : f 5 = 10 := by rw [hf 4]; rfl
  have hf6 : f 6 = 11 := by rw [hf 5]; rfl
  have hf7 : f 7 = 22 := by rw [hf 6]; rfl
  have hf8 : f 8 = 23 := by rw [hf 7]; rfl
  have hf9 : f 9 = 45 := by rw [hf 8]; rfl
  ext n
  dsimp only [F]
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift, coeff_mk, coeff_one]
  by_cases hn10 : 10 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    rw [if_pos (by omega : 0 ≤ k + 10),
        if_pos (by omega : 1 ≤ k + 10),
        if_pos (by omega : 2 ≤ k + 10),
        if_pos (by omega : 3 ≤ k + 10),
        if_pos (by omega : 4 ≤ k + 10),
        if_pos (by omega : 5 ≤ k + 10),
        if_pos (by omega : 6 ≤ k + 10),
        if_pos (by omega : 7 ≤ k + 10),
        if_pos (by omega : 8 ≤ k + 10),
        if_pos (by omega : 9 ≤ k + 10)]
    rw [if_neg (by omega : k + 10 - 1 ≠ 0),
        if_neg (by omega : k + 10 - 2 ≠ 0),
        if_neg (by omega : k + 10 - 3 ≠ 0),
        if_neg (by omega : k + 10 - 5 ≠ 0),
        if_neg (by omega : k + 10 - 6 ≠ 0),
        if_neg (by omega : k + 10 - 7 ≠ 0),
        if_neg (by omega : k + 10 - 8 ≠ 0),
        if_neg (by omega : k + 10 - 9 ≠ 0)]
    rw [show k + 10 - 0 = (k + 9) + 1 by omega,
        show k + 10 - 1 = (k + 8) + 1 by omega,
        show k + 10 - 2 = (k + 7) + 1 by omega,
        show k + 10 - 3 = (k + 6) + 1 by omega,
        show k + 10 - 4 = (k + 5) + 1 by omega,
        show k + 10 - 5 = (k + 4) + 1 by omega,
        hf, hf, hf, hf, hf, hf]
    have hrec := seq0_barker_rec (k := k + 4) (by omega)
    rw [show k + 4 + 5 = k + 9 by omega,
        show k + 4 + 4 = k + 8 by omega,
        show k + 4 + 3 = k + 7 by omega,
        show k + 4 + 2 = k + 6 by omega,
        show k + 4 + 1 = k + 5 by omega] at hrec
    simp only [ite_self]
    linarith
  · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]

end A299322Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main :=
  ⟨A299322Proof.barker_gf, A299322Proof.barker_recurrence⟩
