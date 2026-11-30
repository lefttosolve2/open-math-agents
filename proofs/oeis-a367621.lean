import OMAStatements.S_oeis_a367621
import Mathlib

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.A367621Proof

open OMA.S_oeis_a367621

/-! ### 1. Leading base-3 digit and `commaChild` helpers -/

private lemma lead_one {k y : ℕ} (h1 : 3 ^ k ≤ y) (h2 : y < 2 * 3 ^ k) :
    y / 3 ^ Nat.log 3 y = 1 := by
  have hpow : 0 < 3 ^ k := by positivity
  have hy0 : y ≠ 0 := by omega
  have hlt : y < 3 ^ (k + 1) := by rw [pow_succ]; omega
  have hlog : Nat.log 3 y = k := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hy0⟩)).2 ⟨h1, hlt⟩
  rw [hlog]
  have hge : 1 ≤ y / 3 ^ k := (Nat.le_div_iff_mul_le hpow).2 (by omega)
  have hlt2 : y / 3 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpow).2 (by omega)
  omega

private lemma lead_two {k y : ℕ} (h1 : 2 * 3 ^ k ≤ y) (h2 : y < 3 ^ (k + 1)) :
    y / 3 ^ Nat.log 3 y = 2 := by
  have hpow : 0 < 3 ^ k := by positivity
  have hy0 : y ≠ 0 := by omega
  have hle : 3 ^ k ≤ y := by omega
  have hlog : Nat.log 3 y = k := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hy0⟩)).2 ⟨hle, h2⟩
  rw [hlog]
  have hge : 2 ≤ y / 3 ^ k := (Nat.le_div_iff_mul_le hpow).2 (by omega)
  have hlt3 : y / 3 ^ k < 3 := (Nat.div_lt_iff_lt_mul hpow).2 (by rw [pow_succ] at h2; omega)
  omega

private lemma commaChild_of_lead1 {k x y : ℕ} (h1 : 3 ^ k ≤ y) (h2 : y < 2 * 3 ^ k)
    (heq : y = x + 3 * (x % 3) + 1) : commaChild x y := by
  refine ⟨?_, ?_⟩
  · have : 0 < 3 ^ k := by positivity
    omega
  · rw [lead_one h1 h2]; exact heq

private lemma commaChild_of_lead2 {k x y : ℕ} (h1 : 2 * 3 ^ k ≤ y) (h2 : y < 3 ^ (k + 1))
    (heq : y = x + 3 * (x % 3) + 2) : commaChild x y := by
  refine ⟨?_, ?_⟩
  · have : 0 < 3 ^ k := by positivity
    omega
  · rw [lead_two h1 h2]; exact heq

/-! ### 2. Finite `commaChild` paths and zone-march lemmas -/

private def Reach0 (x y : ℕ) : Prop :=
  ∃ (L : ℕ) (g : ℕ → ℕ), g 0 = x ∧ g L = y ∧ ∀ i < L, commaChild (g i) (g (i + 1))

private def Reach (x y : ℕ) : Prop :=
  ∃ (L : ℕ) (g : ℕ → ℕ), 0 < L ∧ g 0 = x ∧ g L = y ∧ ∀ i < L, commaChild (g i) (g (i + 1))

private lemma Reach0.refl (x : ℕ) : Reach0 x x :=
  ⟨0, fun _ => x, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private lemma Reach.single {x y : ℕ} (h : commaChild x y) : Reach x y := by
  refine ⟨1, fun i => if i = 0 then x else y, Nat.one_pos, by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using h

private lemma Reach.toReach0 {x y : ℕ} (h : Reach x y) : Reach0 x y := by
  rcases h with ⟨L, g, _, h0, hL, hs⟩
  exact ⟨L, g, h0, hL, hs⟩

private lemma reach_concat {x y z L1 L2 : ℕ} {g1 g2 : ℕ → ℕ}
    (h10 : g1 0 = x) (h1L : g1 L1 = y) (h1s : ∀ i < L1, commaChild (g1 i) (g1 (i + 1)))
    (h20 : g2 0 = y) (h2L : g2 L2 = z) (h2s : ∀ i < L2, commaChild (g2 i) (g2 (i + 1))) :
    ∃ g : ℕ → ℕ, g 0 = x ∧ g (L1 + L2) = z ∧ ∀ i < L1 + L2, commaChild (g i) (g (i + 1)) := by
  refine ⟨fun i => if i ≤ L1 then g1 i else g2 (i - L1), ?_, ?_, ?_⟩
  · simp [h10]
  · by_cases hL2 : L2 = 0
    · subst hL2; simp [h1L, ← h20, h2L]
    · have hgt : ¬ (L1 + L2 ≤ L1) := by omega
      simp [hgt, h2L]
  · intro i hi
    by_cases h1 : i + 1 ≤ L1
    · have hiL : i ≤ L1 := by omega
      simp only [hiL, h1, ↓reduceIte]
      exact h1s i (by omega)
    · by_cases h2 : i ≤ L1
      · have hiL : i = L1 := by omega
        subst hiL
        have hlt2 : 0 < L2 := by omega
        simp only [le_refl, ↓reduceIte, h1, Nat.add_sub_cancel_left]
        rw [h1L, ← h20]
        exact h2s 0 hlt2
      · simp only [h2, h1, ↓reduceIte]
        have hsub : i + 1 - L1 = (i - L1) + 1 := by omega
        rw [hsub]
        exact h2s (i - L1) (by omega)

private lemma Reach0.trans {x y z : ℕ} (h1 : Reach0 x y) (h2 : Reach0 y z) : Reach0 x z := by
  rcases h1 with ⟨L1, g1, h10, h1L, h1s⟩
  rcases h2 with ⟨L2, g2, h20, h2L, h2s⟩
  rcases reach_concat h10 h1L h1s h20 h2L h2s with ⟨g, hg0, hgL, hgs⟩
  exact ⟨L1 + L2, g, hg0, hgL, hgs⟩

private lemma Reach.trans_reach0 {x y z : ℕ} (h1 : Reach x y) (h2 : Reach0 y z) : Reach x z := by
  rcases h1 with ⟨L1, g1, hL1, h10, h1L, h1s⟩
  rcases h2 with ⟨L2, g2, h20, h2L, h2s⟩
  rcases reach_concat h10 h1L h1s h20 h2L h2s with ⟨g, hg0, hgL, hgs⟩
  exact ⟨L1 + L2, g, by omega, hg0, hgL, hgs⟩

private lemma Reach0.trans_reach {x y z : ℕ} (h1 : Reach0 x y) (h2 : Reach y z) : Reach x z := by
  rcases h1 with ⟨L1, g1, h10, h1L, h1s⟩
  rcases h2 with ⟨L2, g2, hL2, h20, h2L, h2s⟩
  rcases reach_concat h10 h1L h1s h20 h2L h2s with ⟨g, hg0, hgL, hgs⟩
  exact ⟨L1 + L2, g, by omega, hg0, hgL, hgs⟩

private lemma Reach.trans {x y z : ℕ} (h1 : Reach x y) (h2 : Reach y z) : Reach x z :=
  h1.trans_reach0 h2.toReach0

private lemma reach0_step_zone1 {k x : ℕ} (hx0 : x % 3 = 0)
    (hlo : 3 ^ k ≤ x) (hhi : x + 12 < 2 * 3 ^ k) : Reach0 x (x + 12) := by
  have s1 : commaChild x (x + 1) :=
    commaChild_of_lead1 (k := k) (by omega) (by omega) (by omega)
  have s2 : commaChild (x + 1) (x + 5) :=
    commaChild_of_lead1 (k := k) (by omega) (by omega) (by omega)
  have s3 : commaChild (x + 5) (x + 12) :=
    commaChild_of_lead1 (k := k) (by omega) (by omega) (by omega)
  exact ((Reach.single s1).trans (Reach.single s2)).trans (Reach.single s3) |>.toReach0

private lemma reach0_zone1 {k x t : ℕ} (hx0 : x % 3 = 0)
    (hlo : 3 ^ k ≤ x) (hhi : x + 12 * t < 2 * 3 ^ k) : Reach0 x (x + 12 * t) := by
  induction t with
  | zero => simpa using Reach0.refl x
  | succ t ih =>
    have h1 : Reach0 x (x + 12 * t) := ih (by omega)
    have h2 : Reach0 (x + 12 * t) ((x + 12 * t) + 12) :=
      reach0_step_zone1 (k := k) (by omega) (by omega) (by omega)
    have heq : (x + 12 * t) + 12 = x + 12 * (t + 1) := by ring
    rw [heq] at h2
    exact h1.trans h2

private lemma reach0_step_zone2 {k x : ℕ} (hx0 : x % 3 = 0)
    (hlo : 2 * 3 ^ k ≤ x) (hhi : x + 15 < 3 ^ (k + 1)) : Reach0 x (x + 15) := by
  have s1 : commaChild x (x + 2) :=
    commaChild_of_lead2 (k := k) (by omega) (by omega) (by omega)
  have s2 : commaChild (x + 2) (x + 10) :=
    commaChild_of_lead2 (k := k) (by omega) (by omega) (by omega)
  have s3 : commaChild (x + 10) (x + 15) :=
    commaChild_of_lead2 (k := k) (by omega) (by omega) (by omega)
  exact ((Reach.single s1).trans (Reach.single s2)).trans (Reach.single s3) |>.toReach0

private lemma reach0_zone2 {k x t : ℕ} (hx0 : x % 3 = 0)
    (hlo : 2 * 3 ^ k ≤ x) (hhi : x + 15 * t < 3 ^ (k + 1)) : Reach0 x (x + 15 * t) := by
  induction t with
  | zero => simpa using Reach0.refl x
  | succ t ih =>
    have h1 : Reach0 x (x + 15 * t) := ih (by omega)
    have h2 : Reach0 (x + 15 * t) ((x + 15 * t) + 15) :=
      reach0_step_zone2 (k := k) (by omega) (by omega) (by omega)
    have heq : (x + 15 * t) + 15 = x + 15 * (t + 1) := by ring
    rw [heq] at h2
    exact h1.trans h2

/-! ### 3. Exact base-3 values of the target expressions -/

private lemma ofDigits_rep2 (m : ℕ) :
    Nat.ofDigits 3 (List.replicate m 2 ++ [1]) = 2 * 3 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma ofDigits_rep0 (m : ℕ) :
    Nat.ofDigits 3 (List.replicate m 0 ++ [2]) = 2 * 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    ring

/-! ### 4. The base steps and the 8-zone period-4 cycle -/

private lemma reach_1_5 : Reach 1 5 := by
  exact Reach.single (commaChild_of_lead1 (k := 1) (by norm_num) (by norm_num) (by norm_num))

private lemma reach_5_18 : Reach 5 18 := by
  have s1 : commaChild 5 12 :=
    commaChild_of_lead1 (k := 2) (by norm_num) (by norm_num) (by norm_num)
  have s2 : commaChild 12 13 :=
    commaChild_of_lead1 (k := 2) (by norm_num) (by norm_num) (by norm_num)
  have s3 : commaChild 13 18 :=
    commaChild_of_lead2 (k := 2) (by norm_num) (by norm_num) (by norm_num)
  exact ((Reach.single s1).trans (Reach.single s2)).trans (Reach.single s3)

private lemma pow_mod_60 (j : ℕ) : ∃ r : ℕ, 3 ^ (2 + 4 * j) = 60 * r + 9 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨81 * r + 12, ?_⟩
    have hpow : 3 ^ (2 + 4 * (j + 1)) = 81 * 3 ^ (2 + 4 * j) := by
      have : 2 + 4 * (j + 1) = (2 + 4 * j) + 4 := by omega
      rw [this, pow_add]
      ring
    omega

private lemma cycle_A (j : ℕ) :
    Reach (2 * 3 ^ (2 + 4 * j)) (54 * 3 ^ (2 + 4 * j) - 1) := by
  set k := 2 + 4 * j
  set Q := 3 ^ k
  rcases pow_mod_60 j with ⟨r, hr⟩
  change Q = 60 * r + 9 at hr
  have p1 : 3 ^ (k + 1) = 3 * Q := by rw [pow_succ]; ring
  have p2 : 3 ^ (k + 2) = 9 * Q := by rw [pow_add]; ring
  have p3 : 3 ^ (k + 3) = 27 * Q := by rw [pow_add]; ring
  have p4 : 3 ^ (k + 4) = 81 * Q := by rw [pow_add]; ring
  -- Zone 1: k (2-zone [2Q, 3Q)): 2Q -> 3Q-9 -> 3Q-7 -> 3Q
  have z1m : Reach0 (2 * Q) (3 * Q - 9) := by
    have h := reach0_zone2 (k := k) (x := 2 * Q) (t := 4 * r) (by omega) (by omega) (by omega)
    have heq : 2 * Q + 15 * (4 * r) = 3 * Q - 9 := by omega
    rwa [heq] at h
  have z1a : commaChild (3 * Q - 9) (3 * Q - 7) :=
    commaChild_of_lead2 (k := k) (by omega) (by omega) (by omega)
  have z1b : commaChild (3 * Q - 7) (3 * Q) :=
    commaChild_of_lead1 (k := k + 1) (by omega) (by omega) (by omega)
  have seg1 : Reach (2 * Q) (3 * Q) :=
    (z1m.trans_reach (Reach.single z1a)).trans (Reach.single z1b)
  -- Zone 2: k+1 (1-zone [3Q, 6Q)): 3Q -> 6Q-3 -> 6Q-2 -> 6Q+3
  have z2m : Reach0 (3 * Q) (6 * Q - 3) := by
    have h := reach0_zone1 (k := k + 1) (x := 3 * Q) (t := 15 * r + 2) (by omega) (by omega) (by omega)
    have heq : 3 * Q + 12 * (15 * r + 2) = 6 * Q - 3 := by omega
    rwa [heq] at h
  have z2a : commaChild (6 * Q - 3) (6 * Q - 2) :=
    commaChild_of_lead1 (k := k + 1) (by omega) (by omega) (by omega)
  have z2b : commaChild (6 * Q - 2) (6 * Q + 3) :=
    commaChild_of_lead2 (k := k + 1) (by omega) (by omega) (by omega)
  have seg2 : Reach (3 * Q) (6 * Q + 3) :=
    (z2m.trans_reach (Reach.single z2a)).trans (Reach.single z2b)
  -- Zone 3: k+1 (2-zone [6Q, 9Q)): 6Q+3 -> 9Q-9 -> 9Q-7 -> 9Q
  have z3m : Reach0 (6 * Q + 3) (9 * Q - 9) := by
    have h := reach0_zone2 (k := k + 1) (x := 6 * Q + 3) (t := 12 * r + 1) (by omega) (by omega) (by omega)
    have heq : (6 * Q + 3) + 15 * (12 * r + 1) = 9 * Q - 9 := by omega
    rwa [heq] at h
  have z3a : commaChild (9 * Q - 9) (9 * Q - 7) :=
    commaChild_of_lead2 (k := k + 1) (by omega) (by omega) (by omega)
  have z3b : commaChild (9 * Q - 7) (9 * Q) :=
    commaChild_of_lead1 (k := k + 2) (by omega) (by omega) (by omega)
  have seg3 : Reach (6 * Q + 3) (9 * Q) :=
    (z3m.trans_reach (Reach.single z3a)).trans (Reach.single z3b)
  -- Zone 4: k+2 (1-zone [9Q, 18Q)): 9Q -> 18Q-9 -> 18Q-8 -> 18Q-4 -> 18Q+4
  have z4m : Reach0 (9 * Q) (18 * Q - 9) := by
    have h := reach0_zone1 (k := k + 2) (x := 9 * Q) (t := 45 * r + 6) (by omega) (by omega) (by omega)
    have heq : 9 * Q + 12 * (45 * r + 6) = 18 * Q - 9 := by omega
    rwa [heq] at h
  have z4a : commaChild (18 * Q - 9) (18 * Q - 8) :=
    commaChild_of_lead1 (k := k + 2) (by omega) (by omega) (by omega)
  have z4b : commaChild (18 * Q - 8) (18 * Q - 4) :=
    commaChild_of_lead1 (k := k + 2) (by omega) (by omega) (by omega)
  have z4c : commaChild (18 * Q - 4) (18 * Q + 4) :=
    commaChild_of_lead2 (k := k + 2) (by omega) (by omega) (by omega)
  have seg4 : Reach (9 * Q) (18 * Q + 4) :=
    ((z4m.trans_reach (Reach.single z4a)).trans (Reach.single z4b)).trans (Reach.single z4c)
  -- Zone 5: k+2 (2-zone [18Q, 27Q)): 18Q+4 -> 18Q+9 -> 27Q-12 -> 27Q-10 -> 27Q-2 -> 27Q+2
  have z5a : commaChild (18 * Q + 4) (18 * Q + 9) :=
    commaChild_of_lead2 (k := k + 2) (by omega) (by omega) (by omega)
  have z5m : Reach0 (18 * Q + 9) (27 * Q - 12) := by
    have h := reach0_zone2 (k := k + 2) (x := 18 * Q + 9) (t := 36 * r + 4) (by omega) (by omega) (by omega)
    have heq : (18 * Q + 9) + 15 * (36 * r + 4) = 27 * Q - 12 := by omega
    rwa [heq] at h
  have z5b : commaChild (27 * Q - 12) (27 * Q - 10) :=
    commaChild_of_lead2 (k := k + 2) (by omega) (by omega) (by omega)
  have z5c : commaChild (27 * Q - 10) (27 * Q - 2) :=
    commaChild_of_lead2 (k := k + 2) (by omega) (by omega) (by omega)
  have z5d : commaChild (27 * Q - 2) (27 * Q + 2) :=
    commaChild_of_lead1 (k := k + 3) (by omega) (by omega) (by omega)
  have seg5 : Reach (18 * Q + 4) (27 * Q + 2) :=
    ((((Reach.single z5a).trans_reach0 z5m).trans (Reach.single z5b)).trans
      (Reach.single z5c)).trans (Reach.single z5d)
  -- Zone 6: k+3 (1-zone [27Q, 54Q)): 27Q+2 -> 27Q+9 -> 54Q-6 -> 54Q-5 -> 54Q-1
  have z6a : commaChild (27 * Q + 2) (27 * Q + 9) :=
    commaChild_of_lead1 (k := k + 3) (by omega) (by omega) (by omega)
  have z6m : Reach0 (27 * Q + 9) (54 * Q - 6) := by
    have h := reach0_zone1 (k := k + 3) (x := 27 * Q + 9) (t := 135 * r + 19) (by omega) (by omega) (by omega)
    have heq : (27 * Q + 9) + 12 * (135 * r + 19) = 54 * Q - 6 := by omega
    rwa [heq] at h
  have z6b : commaChild (54 * Q - 6) (54 * Q - 5) :=
    commaChild_of_lead1 (k := k + 3) (by omega) (by omega) (by omega)
  have z6c : commaChild (54 * Q - 5) (54 * Q - 1) :=
    commaChild_of_lead1 (k := k + 3) (by omega) (by omega) (by omega)
  have seg6 : Reach (27 * Q + 2) (54 * Q - 1) :=
    (((Reach.single z6a).trans_reach0 z6m).trans (Reach.single z6b)).trans (Reach.single z6c)
  exact ((((seg1.trans seg2).trans seg3).trans seg4).trans seg5).trans seg6

private lemma cycle_B (j : ℕ) :
    Reach (54 * 3 ^ (2 + 4 * j) - 1) (162 * 3 ^ (2 + 4 * j)) := by
  set k := 2 + 4 * j
  set Q := 3 ^ k
  rcases pow_mod_60 j with ⟨r, hr⟩
  change Q = 60 * r + 9 at hr
  have p3 : 3 ^ (k + 3) = 27 * Q := by rw [pow_add]; ring
  have p4 : 3 ^ (k + 4) = 81 * Q := by rw [pow_add]; ring
  have p5 : 3 ^ (k + 5) = 243 * Q := by rw [pow_add]; ring
  -- Boundary 6->7 and Zone 7: k+3 (2-zone [54Q, 81Q)): 54Q-1 -> 54Q+7 -> 54Q+12 -> 81Q-6 -> 81Q-4 -> 81Q+3
  have z7a : commaChild (54 * Q - 1) (54 * Q + 7) :=
    commaChild_of_lead2 (k := k + 3) (by omega) (by omega) (by omega)
  have z7b : commaChild (54 * Q + 7) (54 * Q + 12) :=
    commaChild_of_lead2 (k := k + 3) (by omega) (by omega) (by omega)
  have z7m : Reach0 (54 * Q + 12) (81 * Q - 6) := by
    have h := reach0_zone2 (k := k + 3) (x := 54 * Q + 12) (t := 108 * r + 15) (by omega) (by omega) (by omega)
    have heq : (54 * Q + 12) + 15 * (108 * r + 15) = 81 * Q - 6 := by omega
    rwa [heq] at h
  have z7c : commaChild (81 * Q - 6) (81 * Q - 4) :=
    commaChild_of_lead2 (k := k + 3) (by omega) (by omega) (by omega)
  have z7d : commaChild (81 * Q - 4) (81 * Q + 3) :=
    commaChild_of_lead1 (k := k + 4) (by omega) (by omega) (by omega)
  have seg7 : Reach (54 * Q - 1) (81 * Q + 3) :=
    ((((Reach.single z7a).trans (Reach.single z7b)).trans_reach0 z7m).trans
      (Reach.single z7c)).trans (Reach.single z7d)
  -- Zone 8: k+4 (1-zone [81Q, 162Q)): 81Q+3 -> 162Q-6 -> 162Q-5 -> 162Q
  have z8m : Reach0 (81 * Q + 3) (162 * Q - 6) := by
    have h := reach0_zone1 (k := k + 4) (x := 81 * Q + 3) (t := 405 * r + 60) (by omega) (by omega) (by omega)
    have heq : (81 * Q + 3) + 12 * (405 * r + 60) = 162 * Q - 6 := by omega
    rwa [heq] at h
  have z8a : commaChild (162 * Q - 6) (162 * Q - 5) :=
    commaChild_of_lead1 (k := k + 4) (by omega) (by omega) (by omega)
  have z8b : commaChild (162 * Q - 5) (162 * Q) :=
    commaChild_of_lead2 (k := k + 4) (by omega) (by omega) (by omega)
  have seg8 : Reach (81 * Q + 3) (162 * Q) :=
    (z8m.trans_reach (Reach.single z8a)).trans (Reach.single z8b)
  exact seg7.trans seg8

/-! ### 5. Milestones and stitching into an infinite path -/

private def M : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    if n % 2 = 0 then 2 * 3 ^ (1 + 4 * (n / 2)) - 1
    else 2 * 3 ^ (2 + 4 * (n / 2))

private lemma M_zero : M 0 = 1 := rfl

private lemma M_odd (j : ℕ) : M (2 * j + 1) = 2 * 3 ^ (1 + 4 * j) - 1 := by
  simp [M]

private lemma M_even_succ (j : ℕ) : M (2 * j + 2) = 2 * 3 ^ (2 + 4 * j) := by
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [M, hmod, hdiv]

private lemma reach_M_step (m : ℕ) : Reach (M m) (M (m + 1)) := by
  match m with
  | 0 =>
    simpa [M] using reach_1_5
  | 1 =>
    simpa [M] using reach_5_18
  | n + 2 =>
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : j + j + 2 = 2 * j + 2 := by omega
      rw [h1, M_even_succ]
      have h2 : 2 * j + 2 + 1 = 2 * (j + 1) + 1 := by omega
      rw [h2, M_odd]
      have hpow : 2 * 3 ^ (1 + 4 * (j + 1)) = 54 * 3 ^ (2 + 4 * j) := by
        have : 1 + 4 * (j + 1) = (2 + 4 * j) + 3 := by omega
        rw [this, pow_add]; ring
      rw [hpow]
      exact cycle_A j
    · have h1 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by omega
      rw [h1, M_odd]
      have h2 : 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 := by omega
      rw [h2, M_even_succ]
      have hpow1 : 2 * 3 ^ (1 + 4 * (j + 1)) = 54 * 3 ^ (2 + 4 * j) := by
        have : 1 + 4 * (j + 1) = (2 + 4 * j) + 3 := by omega
        rw [this, pow_add]; ring
      have hpow2 : 2 * 3 ^ (2 + 4 * (j + 1)) = 162 * 3 ^ (2 + 4 * j) := by
        have : 2 + 4 * (j + 1) = (2 + 4 * j) + 4 := by omega
        rw [this, pow_add]; ring
      rw [hpow1, hpow2]
      exact cycle_B j

theorem main_proof : type_of% @OMA.S_oeis_a367621.main := by
  classical
  let L : ℕ → ℕ := fun m => Classical.choose (reach_M_step m)
  let seg : ℕ → ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (reach_M_step m))
  have hspec : ∀ m, 0 < L m ∧ seg m 0 = M m ∧ seg m (L m) = M (m + 1) ∧
      ∀ i < L m, commaChild (seg m i) (seg m (i + 1)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (reach_M_step m))
  let off : ℕ → ℕ := Nat.rec 0 (fun m acc => acc + L m)
  have hoff_zero : off 0 = 0 := rfl
  have hoff_succ : ∀ m, off (m + 1) = off m + L m := fun _ => rfl
  have hoff_strictMono : StrictMono off :=
    strictMono_nat_of_lt_succ fun m => by rw [hoff_succ]; linarith [(hspec m).1]
  have hle_off : ∀ m, m ≤ off m := by
    intro m
    induction m with
    | zero => simp [hoff_zero]
    | succ m ih =>
      rw [hoff_succ]
      have := (hspec m).1
      omega
  have hex : ∀ n, ∃ m, n < off (m + 1) := fun n => ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hle_off (n + 1))⟩
  let idx : ℕ → ℕ := fun n => Nat.find (hex n)
  have hidx_lt : ∀ n, n < off (idx n + 1) := fun n => Nat.find_spec (hex n)
  have hidx_le : ∀ n, off (idx n) ≤ n := by
    intro n
    cases h : idx n with
    | zero => simp [hoff_zero]
    | succ k =>
      have hlt : k < Nat.find (hex n) := by change k < idx n; omega
      have hnot : ¬ (n < off (k + 1)) := Nat.find_min (hex n) hlt
      omega
  have hidx_eq : ∀ {n m}, off m ≤ n → n < off (m + 1) → idx n = m := by
    intro n m hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : idx n + 1 ≤ m := hlt
      have h2 : off (idx n + 1) ≤ off m := hoff_strictMono.monotone h1
      have h3 := hidx_lt n
      omega
    · have h1 : m + 1 ≤ idx n := hgt
      have h2 : off (m + 1) ≤ off (idx n) := hoff_strictMono.monotone h1
      have h3 := hidx_le n
      omega
  let f : ℕ → ℕ := fun n => seg (idx n) (n - off (idx n))
  have hf_off : ∀ m, f (off m) = M m := by
    intro m
    have hlt : off m < off (m + 1) := hoff_strictMono (Nat.lt_succ_self m)
    have hidx : idx (off m) = m := hidx_eq le_rfl hlt
    simp [f, hidx, (hspec m).2.1]
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [hoff_zero, M_zero] using hf_off 0
  · intro n
    set m := idx n
    have hlo : off m ≤ n := hidx_le n
    have hhi : n < off (m + 1) := hidx_lt n
    have hi_lt : n - off m < L m := by rw [hoff_succ] at hhi; omega
    have hfn : f n = seg m (n - off m) := rfl
    have hfn1 : f (n + 1) = seg m ((n - off m) + 1) := by
      by_cases hlt : n + 1 < off (m + 1)
      · have hidx1 : idx (n + 1) = m := hidx_eq (by omega) hlt
        simp only [f, hidx1]
        congr 1
        omega
      · have heq : n + 1 = off (m + 1) := by omega
        rw [heq, hf_off (m + 1)]
        have hlen : (n - off m) + 1 = L m := by rw [hoff_succ] at heq; omega
        rw [hlen, (hspec m).2.2.1]
    rw [hfn, hfn1]
    exact (hspec m).2.2.2 (n - off m) hi_lt
  · intro j
    refine ⟨off (2 * j + 1), off (2 * j + 2), hoff_strictMono (show 2 * j + 1 < 2 * j + 2 by omega), ?_, ?_⟩
    · exact (hf_off (2 * j + 1)).trans (by rw [M_odd, ofDigits_rep2])
    · exact (hf_off (2 * j + 2)).trans (by rw [M_even_succ, ofDigits_rep0])

end OMA.A367621Proof

open OMA.A367621Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a367621.main := main_proof
