import OMAStatements.S_oeis_a315687
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OeisA315687Proof

open Finset PowerSeries OMA.S_oeis_a315687

private abbrev q0 := ℤ × ℤ × Fin 12

private def q1 : Fin 12 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (-8, -5, -4)
  | ⟨1, _⟩ => (3, 2, 2)
  | ⟨2, _⟩ => (2, 1, 1)
  | ⟨3, _⟩ => (-7, -3, -4)
  | ⟨4, _⟩ => (1, 1, 0)
  | ⟨5, _⟩ => (-6, -3, -3)
  | ⟨6, _⟩ => (0, 0, 0)
  | ⟨7, _⟩ => (-5, -2, -3)
  | ⟨8, _⟩ => (-1, 0, -1)
  | ⟨9, _⟩ => (-4, -2, -2)
  | ⟨10, _⟩ => (-2, -1, -1)
  | ⟨11, _⟩ => (-3, -1, -2)

private def q2 (z : ℤ) : ℤ := max z (-z)

private def q3 (v : q0) : ℤ :=
  let (x, y, s) := v
  let (c0, c1, c2) := q1 s
  max (q2 (12 * y + c0)) (max (q2 (x + 8 * y + c1)) (q2 (-x + 7 * y + c2)))

private lemma q4 (v : q0) : 0 ≤ q3 v := by
  rcases v with ⟨x, y, s⟩
  dsimp only [q3, q2]; omega

private lemma q5 : q3 v0 = 0 := by
  decide

private lemma q6 (v : q0) : q3 v ≤ 0 ↔ v = v0 := by
  constructor
  · rcases v with ⟨x, y, s⟩
    intro h
    fin_cases s <;> simp only [q3, q2, q1, max_le_iff] at h
    all_goals first
      | omega
      | (have hx : x = 0 := by omega
         have hy : y = 0 := by omega
         subst hx; subst hy; rfl)
  · rintro rfl
    simp [q5]

private lemma q7 :
    ∀ e ∈ OMA.S_oeis_a315687.E,
      let (c0, c1, c2) := q1 e.1
      let (d0, d1, d2) := q1 e.2.1
      let dx := e.2.2.1
      let dy := e.2.2.2;
      -1 ≤ 12 * dy + d0 - c0 ∧ 12 * dy + d0 - c0 ≤ 1 ∧
      -1 ≤ dx + 8 * dy + d1 - c1 ∧ dx + 8 * dy + d1 - c1 ≤ 1 ∧
      -1 ≤ -dx + 7 * dy + d2 - c2 ∧ -dx + 7 * dy + d2 - c2 ≤ 1 := by
  decide

private lemma q8 {a b : ℤ} (h1 : a - b ≤ 1) (h2 : b - a ≤ 1) :
    q2 a ≤ q2 b + 1 := by
  dsimp [q2]; omega

private lemma q9 {a1 a2 a3 b1 b2 b3 : ℤ}
    (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) (h3 : a3 ≤ b3 + 1) :
    max a1 (max a2 a3) ≤ max b1 (max b2 b3) + 1 := by
  omega

private lemma q10 {u v : q0} (h : R u v) :
    q3 v ≤ q3 u + 1 ∧ q3 u ≤ q3 v + 1 := by
  rcases u with ⟨ux, uy, us⟩
  rcases v with ⟨vx, vy, vs⟩
  rcases h with ⟨e, he, hus, hvs, hvx, hvy⟩
  have hlip := q7 e he
  dsimp only at hus hvs hvx hvy hlip
  subst hus; subst hvs; subst hvx; subst hvy
  dsimp only [q3]
  constructor
  · exact q9
      (q8 (by omega) (by omega))
      (q8 (by omega) (by omega))
      (q8 (by omega) (by omega))
  · exact q9
      (q8 (by omega) (by omega))
      (q8 (by omega) (by omega))
      (q8 (by omega) (by omega))

private lemma q11 {u v : q0} (h : G.Adj u v) : q3 v ≤ q3 u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  rcases h.2 with hr | hr
  · exact (q10 hr).1
  · exact (q10 hr).2

private lemma q12 {u v : q0} (p : G.Walk u v) :
    q3 v ≤ q3 u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have h1 := q11 hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma q13 (x y : ℤ) (s : Fin 12) :
    let (c0, c1, c2) := q1 s
    let d := q3 (x, y, s)
    12 * y + c0 ≤ d ∧ -(12 * y + c0) ≤ d ∧
    x + 8 * y + c1 ≤ d ∧ -(x + 8 * y + c1) ≤ d ∧
    -x + 7 * y + c2 ≤ d ∧ -(-x + 7 * y + c2) ≤ d := by
  dsimp only [q3, q2]
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private lemma q14 {x y : ℤ} {s t : Fin 12} {dx dy : ℤ}
    (he : (s, t, dx, dy) ∈ OMA.S_oeis_a315687.E)
    (hne : (x, y, s) ≠ (x + dx, y + dy, t)) :
    G.Adj (x + dx, y + dy, t) (x, y, s) := by
  rw [G, SimpleGraph.fromRel_adj]
  exact ⟨hne.symm, Or.inr ⟨(s, t, dx, dy), he, rfl, rfl, rfl, rfl⟩⟩

private def q15 : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
  | ⟨0, _⟩ => ((0, -1, 1), (0, -1, 1))
  | ⟨1, _⟩ => ((0, 0, 2), (0, 0, 2))
  | ⟨2, _⟩ => ((-1, 0, 4), (0, 0, 4))
  | ⟨3, _⟩ => ((1, 0, 0), (1, 0, 0))
  | ⟨4, _⟩ => ((0, 0, 6), (1, 0, 6))
  | ⟨5, _⟩ => ((-1, 0, 3), (0, 0, 3))
  | ⟨6, _⟩ => ((-1, 0, 8), (0, 0, 8))
  | ⟨7, _⟩ => ((0, 0, 5), (1, 0, 5))
  | ⟨8, _⟩ => ((0, 0, 10), (1, 0, 10))
  | ⟨9, _⟩ => ((-1, 0, 7), (0, 0, 7))
  | ⟨10, _⟩ => ((-1, 0, 11), (0, 0, 11))
  | ⟨11, _⟩ => ((0, 0, 9), (1, 0, 9))

private def q16 : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
  | ⟨0, _⟩ => ((-1, 0, 3), (-1, 0, 3))
  | ⟨1, _⟩ => ((0, 1, 0), (0, 1, 0))
  | ⟨2, _⟩ => ((0, 0, 1), (0, 0, 1))
  | ⟨3, _⟩ => ((0, 0, 5), (1, 0, 5))
  | ⟨4, _⟩ => ((0, 0, 2), (1, 0, 2))
  | ⟨5, _⟩ => ((-1, 0, 7), (0, 0, 7))
  | ⟨6, _⟩ => ((-1, 0, 4), (0, 0, 4))
  | ⟨7, _⟩ => ((0, 0, 9), (1, 0, 9))
  | ⟨8, _⟩ => ((0, 0, 6), (1, 0, 6))
  | ⟨9, _⟩ => ((-1, 0, 11), (0, 0, 11))
  | ⟨10, _⟩ => ((-1, 0, 8), (0, 0, 8))
  | ⟨11, _⟩ => ((0, 0, 10), (1, 0, 10))

private lemma q17 : ∀ s : Fin 12,
    (s, s, -1, 0) ∈ OMA.S_oeis_a315687.E ∧ (s, s, 1, 0) ∈ OMA.S_oeis_a315687.E := by
  decide

private lemma q18 : ∀ s : Fin 12,
    let u := q15 s
    (s, u.1.2.2, u.1.1, u.1.2.1) ∈ OMA.S_oeis_a315687.E ∧
    (s, u.2.2.2, u.2.1, u.2.2.1) ∈ OMA.S_oeis_a315687.E ∧
    (u.1.2.2 ≠ s ∨ u.1.1 ≠ 0 ∨ u.1.2.1 ≠ 0) ∧
    (u.2.2.2 ≠ s ∨ u.2.1 ≠ 0 ∨ u.2.2.1 ≠ 0) := by
  decide

private lemma q19 : ∀ s : Fin 12,
    let d := q16 s
    (s, d.1.2.2, d.1.1, d.1.2.1) ∈ OMA.S_oeis_a315687.E ∧
    (s, d.2.2.2, d.2.1, d.2.2.1) ∈ OMA.S_oeis_a315687.E ∧
    (d.1.2.2 ≠ s ∨ d.1.1 ≠ 0 ∨ d.1.2.1 ≠ 0) ∧
    (d.2.2.2 ≠ s ∨ d.2.1 ≠ 0 ∨ d.2.2.1 ≠ 0) := by
  decide

private lemma q20 (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q1 s).1) :
    (x + 8 * y + (q1 s).2.1) + (-x + 7 * y + (q1 s).2.2) < 2 * (12 * y + (q1 s).1) ∧
    0 < (x + 8 * y + (q1 s).2.1) + (-x + 7 * y + (q1 s).2.2) := by
  fin_cases s <;> dsimp only [q1] at h0 ⊢ <;> omega

private lemma q21 (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q1 s).1 < 0) :
    2 * (12 * y + (q1 s).1) < (x + 8 * y + (q1 s).2.1) + (-x + 7 * y + (q1 s).2.2) ∧
    (x + 8 * y + (q1 s).2.1) + (-x + 7 * y + (q1 s).2.2) < 0 := by
  fin_cases s <;> dsimp only [q1] at h0 ⊢ <;> omega

private lemma q22 (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q1 s).1)
    (h1 : x + 8 * y + (q1 s).2.1 ≤ 12 * y + (q1 s).1)
    (h2 : -x + 7 * y + (q1 s).2.2 ≤ 12 * y + (q1 s).1)
    (h12 : -x + 7 * y + (q1 s).2.2 ≤ x + 8 * y + (q1 s).2.1) :
    let u := (q15 s).1
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := q13 x y s
  dsimp only [q3, q2] at hgf ⊢
  fin_cases s <;> simp only [q15, q1, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma q23 (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q1 s).1)
    (h1 : x + 8 * y + (q1 s).2.1 ≤ 12 * y + (q1 s).1)
    (h2 : -x + 7 * y + (q1 s).2.2 ≤ 12 * y + (q1 s).1)
    (h12 : x + 8 * y + (q1 s).2.1 < -x + 7 * y + (q1 s).2.2) :
    let u := (q15 s).2
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := q13 x y s
  dsimp only [q3, q2] at hgf ⊢
  fin_cases s <;> simp only [q15, q1, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma q24 (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q1 s).1 < 0)
    (h1 : -(x + 8 * y + (q1 s).2.1) ≤ -(12 * y + (q1 s).1))
    (h2 : -(-x + 7 * y + (q1 s).2.2) ≤ -(12 * y + (q1 s).1))
    (h12 : -(x + 8 * y + (q1 s).2.1) ≤ -(-x + 7 * y + (q1 s).2.2)) :
    let u := (q16 s).1
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := q13 x y s
  dsimp only [q3, q2] at hgf ⊢
  fin_cases s <;> simp only [q16, q1, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma q25 (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q1 s).1 < 0)
    (h1 : -(x + 8 * y + (q1 s).2.1) ≤ -(12 * y + (q1 s).1))
    (h2 : -(-x + 7 * y + (q1 s).2.2) ≤ -(12 * y + (q1 s).1))
    (h12 : -(-x + 7 * y + (q1 s).2.2) < -(x + 8 * y + (q1 s).2.1)) :
    let u := (q16 s).2
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := q13 x y s
  dsimp only [q3, q2] at hgf ⊢
  fin_cases s <;> simp only [q16, q1, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma q26 (v : q0) (hv : 0 < q3 v) :
    ∃ w : q0, G.Adj w v ∧ q3 w < q3 v := by
  rcases v with ⟨x, y, s⟩
  have hgf := q13 x y s
  dsimp only at hgf
  have hneL : (x, y, s) ≠ (x + (-1), y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hneR : (x, y, s) ≠ (x + 1, y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  by_cases hf0p : 0 < 12 * y + (q1 s).1
  · have hcone := q20 x y s hf0p
    by_cases hL : 12 * y + (q1 s).1 < x + 8 * y + (q1 s).2.1
    · refine ⟨(x + (-1), y + 0, s), q14 (q17 s).1 hneL, ?_⟩
      simp only [q3, q2, max_lt_iff]
      rcases hsp : q1 s with ⟨c0, c1, c2⟩
      simp only [hsp] at hf0p hcone hL hgf ⊢
      omega
    · by_cases hR : 12 * y + (q1 s).1 < -x + 7 * y + (q1 s).2.2
      · refine ⟨(x + 1, y + 0, s), q14 (q17 s).2 hneR, ?_⟩
        simp only [q3, q2, max_lt_iff]
        rcases hsp : q1 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0p hcone hL hR hgf ⊢
        omega
      · by_cases h12 : -x + 7 * y + (q1 s).2.2 ≤ x + 8 * y + (q1 s).2.1
        · have hu := q18 s
          have hne : (x, y, s) ≠ (x + (q15 s).1.1, y + (q15 s).1.2.1, (q15 s).1.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.1 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, q14 hu.1 hne, q22 x y s hf0p (by omega) (by omega) h12⟩
        · have hu := q18 s
          have hne : (x, y, s) ≠ (x + (q15 s).2.1, y + (q15 s).2.2.1, (q15 s).2.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.2 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, q14 hu.2.1 hne, q23 x y s hf0p (by omega) (by omega) (by omega)⟩
  · by_cases hf0n : 12 * y + (q1 s).1 < 0
    · have hcone := q21 x y s hf0n
      by_cases hR : -(12 * y + (q1 s).1) < -(x + 8 * y + (q1 s).2.1)
      · refine ⟨(x + 1, y + 0, s), q14 (q17 s).2 hneR, ?_⟩
        simp only [q3, q2, max_lt_iff]
        rcases hsp : q1 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0n hcone hR hgf ⊢
        omega
      · by_cases hL : -(12 * y + (q1 s).1) < -(-x + 7 * y + (q1 s).2.2)
        · refine ⟨(x + (-1), y + 0, s), q14 (q17 s).1 hneL, ?_⟩
          simp only [q3, q2, max_lt_iff]
          rcases hsp : q1 s with ⟨c0, c1, c2⟩
          simp only [hsp] at hf0n hcone hR hL hgf ⊢
          omega
        · by_cases h12 : -(x + 8 * y + (q1 s).2.1) ≤ -(-x + 7 * y + (q1 s).2.2)
          · have hd := q19 s
            have hne : (x, y, s) ≠ (x + (q16 s).1.1, y + (q16 s).1.2.1, (q16 s).1.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.1 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, q14 hd.1 hne, q24 x y s hf0n (by omega) (by omega) h12⟩
          · have hd := q19 s
            have hne : (x, y, s) ≠ (x + (q16 s).2.1, y + (q16 s).2.2.1, (q16 s).2.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.2 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, q14 hd.2.1 hne, q25 x y s hf0n (by omega) (by omega) (by omega)⟩
    · have hc0_eq : 12 * y + (q1 s).1 = 0 := by omega
      have hs6 : s = 6 ∧ y = 0 := by
        fin_cases s <;> dsimp only [q1] at hc0_eq
        all_goals first | omega | exact ⟨rfl, by omega⟩
      rcases hs6 with ⟨rfl, rfl⟩
      have hxne : x ≠ 0 := by
        intro hx0; subst hx0
        have : q3 (0, 0, (6 : Fin 12)) = 0 := q5
        omega
      by_cases hxp : x > 0
      · refine ⟨(x + (-1), 0 + 0, 6), q14 (q17 6).1 hneL, ?_⟩
        simp only [q3, q2, q1, max_lt_iff] at hv ⊢
        dsimp only [q1] at hgf
        omega
      · refine ⟨(x + 1, 0 + 0, 6), q14 (q17 6).2 hneR, ?_⟩
        simp only [q3, q2, q1, max_lt_iff] at hv ⊢
        dsimp only [q1] at hgf
        omega

private lemma q27 (k : ℕ) :
    ∀ v : q0, q3 v = (k : ℤ) → ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ q3 v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hfk
    cases k with
    | zero =>
      have hv0 : v = v0 := (q6 v).mp (by omega)
      subst hv0
      exact ⟨SimpleGraph.Walk.nil, by simp [q5]⟩
    | succ m =>
      have hpos : 0 < q3 v := by omega
      obtain ⟨w, hadj, hlt⟩ := q26 v hpos
      have hwnn := q4 w
      have hwlt : (q3 w).toNat < m + 1 := by omega
      obtain ⟨p, hp⟩ := ih (q3 w).toNat hwlt w (Int.toNat_of_nonneg hwnn).symm
      refine ⟨p.concat hadj, ?_⟩
      simp only [SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one]
      omega

private lemma q28 (v : q0) :
    ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ q3 v :=
  q27 (q3 v).toNat v (Int.toNat_of_nonneg (q4 v)).symm

private lemma q29 (v : q0) : (G.dist v0 v : ℤ) = q3 v := by
  obtain ⟨p, hp⟩ := q28 v
  have hreach : G.Reachable v0 v := ⟨p⟩
  have hle : (G.dist v0 v : ℤ) ≤ q3 v := le_trans (Nat.cast_le.mpr (G.dist_le p)) hp
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge := q12 q
  rw [q5, zero_add, hq] at hge
  omega

/-- Fibered ball counting via 2-piece linear bounds. -/
private def q30 (s : Fin 12) (n : ℕ) : ℤ := (-(n : ℤ) - (q1 s).1 + 11) / 12
private def q31 (s : Fin 12) (n : ℕ) : ℤ := ((n : ℤ) - (q1 s).1) / 12

private def q32 (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q1 s
  min ((n : ℤ) - c1 - 8 * y) ((n : ℤ) + c2 + 7 * y)

private def q33 (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q1 s
  min ((n : ℤ) - c2 - 7 * y) ((n : ℤ) + c1 + 8 * y)

private lemma q34 (s : Fin 12) (n : ℕ) (x y : ℤ) :
    q3 (x, y, s) ≤ (n : ℤ) ↔
      (q30 s n ≤ y ∧ y ≤ q31 s n) ∧ (-q33 s n y ≤ x ∧ x ≤ q32 s n y) := by
  simp only [q3, q2, q30, q31, q32, q33, max_le_iff, le_min_iff, neg_le]
  fin_cases s <;> dsimp only [q1] <;> omega

private noncomputable def q35 (s : Fin 12) (n : ℕ) : Finset q0 :=
  ((Finset.Icc (q30 s n) (q31 s n)).sigma (fun y =>
    Finset.Icc (-q33 s n y) (q32 s n y))).image (fun p => (p.2, p.1, s))

private lemma q36 (s : Fin 12) (n : ℕ) (v : q0) :
    v ∈ q35 s n ↔ v.2.2 = s ∧ q3 v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s'⟩
  simp only [q35, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨y', x'⟩, ⟨hy, hx⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, (q34 s n x' y').mpr ⟨hy, hx⟩⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨⟨y, x⟩, (q34 s' n x y).mp hd, rfl, rfl, rfl⟩

private lemma q37 (s : Fin 12) (n : ℕ) :
    (q35 s n).card =
      ∑ y ∈ Finset.Icc (q30 s n) (q31 s n),
        (q32 s n y + q33 s n y + 1).toNat := by
  rw [q35, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.card_Icc]
    congr 1; omega
  · intro p1 p2 h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2.1 (heq_of_eq h.1)

private def q38 : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private noncomputable def q39 (n : ℕ) : Finset q0 :=
  q35 0 n ∪ (q35 1 n ∪ (q35 2 n ∪ (q35 3 n ∪
  (q35 4 n ∪ (q35 5 n ∪ (q35 6 n ∪ (q35 7 n ∪
  (q35 8 n ∪ (q35 9 n ∪ (q35 10 n ∪ q35 11 n))))))))))

private lemma q40 (n : ℕ) (v : q0) :
    v ∈ q39 n ↔ q3 v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s⟩
  simp only [q39, Finset.mem_union, q36]
  fin_cases s <;> simp

private lemma q41 (n : ℕ) :
    (q39 n).card = (q38.map (fun s => (q35 s n).card)).sum := by
  have hdisj : ∀ s1 s2 : Fin 12, s1 ≠ s2 → Disjoint (q35 s1 n) (q35 s2 n) := by
    intro s1 s2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [q36] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)
  simp only [q39, q38, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  repeat' rw [Finset.card_union_of_disjoint]
  all_goals
    try simp only [Finset.disjoint_union_right]
    repeat' constructor
    all_goals exact hdisj _ _ (by decide)

private def q42 (a b m k : ℤ) : ℤ :=
  (b - a + 1) * (2 * m + k * (a + b))

private lemma q43 (a b m k : ℤ) (hab : a ≤ b + 1) :
    2 * ∑ y ∈ Finset.Icc a b, (m + k * y) = q42 a b m k := by
  by_cases hle : a ≤ b
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp [q42]; ring
    | succ d ih =>
      have hsucc : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hstep : Finset.Icc a (a + (d : ℤ) + 1) =
          insert (a + (d : ℤ) + 1) (Finset.Icc a (a + (d : ℤ))) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc, hstep, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        mul_add, ih (by omega) (by omega)]
      dsimp [q42]; ring
  · have heq : b + 1 = a := by omega
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero, q42]
    rw [← heq]; ring

private lemma q44 (a m b : ℤ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℤ → ℤ) :
    ∑ y ∈ Finset.Icc a b, f y =
      ∑ y ∈ Finset.Icc a m, f y + ∑ y ∈ Finset.Icc (m + 1) b, f y := by
  have hunion : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_Icc] at hy1 hy2
    omega
  rw [hunion, Finset.sum_union hdisj]

private def q45 (s : Fin 12) : ℤ :=
  let (_, c1, c2) := q1 s
  (-c1 - c2) / 15

private def q46 (s : Fin 12) (n : ℕ) : ℤ :=
  let (_, c1, c2) := q1 s
  let A := q30 s n
  let B := q31 s n
  let yb := q45 s
  q42 A yb (2 * (n : ℤ) + c1 + c2 + 1) 15 +
  q42 (yb + 1) B (2 * (n : ℤ) - c1 - c2 + 1) (-15)

private lemma q47 (s : Fin 12) (n : ℕ) :
    2 * ((q35 s n).card : ℤ) = q46 s n := by
  rw [q37, Nat.cast_sum]
  have hnonneg : ∀ y ∈ Finset.Icc (q30 s n) (q31 s n),
      0 ≤ q32 s n y + q33 s n y + 1 := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    dsimp [q30, q31, q32, q33] at hy ⊢
    fin_cases s <;> dsimp [q1] at hy ⊢ <;> omega
  have h1 : ∀ y ∈ Finset.Icc (q30 s n) (q31 s n),
      ((q32 s n y + q33 s n y + 1).toNat : ℤ) = q32 s n y + q33 s n y + 1 :=
    fun y hy => Int.toNat_of_nonneg (hnonneg y hy)
  rw [Finset.sum_congr rfl h1]
  have hord1 : q30 s n ≤ q45 s + 1 := by
    fin_cases s <;> dsimp [q30, q45, q1] <;> omega
  have hord2 : q45 s ≤ q31 s n := by
    fin_cases s <;> dsimp [q31, q45, q1] <;> omega
  rw [q44 (q30 s n) (q45 s) (q31 s n) hord1 hord2, mul_add]
  have hp1 : ∑ y ∈ Finset.Icc (q30 s n) (q45 s), (q32 s n y + q33 s n y + 1) =
      ∑ y ∈ Finset.Icc (q30 s n) (q45 s),
        ((2 * (n : ℤ) + (q1 s).2.1 + (q1 s).2.2 + 1) + 15 * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [q32, q33, q45, q1] at hy ⊢ <;> omega
  have hp2 : ∑ y ∈ Finset.Icc (q45 s + 1) (q31 s n), (q32 s n y + q33 s n y + 1) =
      ∑ y ∈ Finset.Icc (q45 s + 1) (q31 s n),
        ((2 * (n : ℤ) - (q1 s).2.1 - (q1 s).2.2 + 1) + (-15) * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [q32, q33, q45, q1] at hy ⊢ <;> omega
  rw [hp1, hp2, q43 _ _ _ _ hord1, q43 _ _ _ _ (by omega)]
  rfl

private def q48 (r : ℕ) : ℤ :=
  match r with
  | 0 => 1 | 1 => 7 | 2 => 19 | 3 => 36 | 4 => 58 | 5 => 85
  | 6 => 118 | 7 => 157 | 8 => 201 | 9 => 250 | 10 => 304 | 11 => 364
  | _ => 0

private def q49 (n : ℕ) : ℤ :=
  let q : ℤ := (n / 12 : ℕ)
  let r : ℕ := n % 12
  396 * q * q + (66 * (r : ℤ) + 33) * q + q48 r

private def q50 (s : Fin 12) (q r : ℤ) : ℤ :=
  let (c0, c1, c2) := q1 s
  let A := -q + (-r - c0 + 11) / 12
  let B := q + (r - c0) / 12
  let yb := (-c1 - c2) / 15
  q42 A yb (2 * (12 * q + r) + c1 + c2 + 1) 15 +
  q42 (yb + 1) B (2 * (12 * q + r) - c1 - c2 + 1) (-15)

private lemma q51 (s : Fin 12) (q r : ℕ) :
    q46 s (12 * q + r) = q50 s (q : ℤ) (r : ℤ) := by
  have hA : q30 s (12 * q + r) = -(q : ℤ) + (-(r : ℤ) - (q1 s).1 + 11) / 12 := by
    dsimp [q30]; omega
  have hB : q31 s (12 * q + r) = (q : ℤ) + ((r : ℤ) - (q1 s).1) / 12 := by
    dsimp [q31]; omega
  dsimp only [q46, q50, q45]
  rw [hA, hB]
  push_cast
  rfl

private lemma q52 (f g : ℤ → ℤ)
    (hquad : ∀ q : ℤ,
      (f (q + 3) - g (q + 3)) - 3 * (f (q + 2) - g (q + 2)) +
      3 * (f (q + 1) - g (q + 1)) - (f q - g q) = 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    ∀ q : ℕ, f (q : ℤ) = g (q : ℤ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hk2 := ih (k + 2) (by omega)
      have hq := hquad (k : ℤ)
      push_cast at hk0 hk1 hk2 ⊢
      linarith

private lemma q53 (s : Fin 12) (r q : ℤ) :
    q50 s (q + 3) r - 3 * q50 s (q + 2) r +
    3 * q50 s (q + 1) r - q50 s q r = 0 := by
  dsimp only [q50, q42]
  ring

private lemma q54 :
    ∀ r : Fin 12, ∀ q : Fin 3,
      (q38.map (fun s => q50 s (q.val : ℤ) (r.val : ℤ))).sum =
        2 * (396 * (q.val : ℤ) * (q.val : ℤ) + (66 * (r.val : ℤ) + 33) * (q.val : ℤ) + q48 r.val) := by
  decide

private lemma q55 (n : ℕ) : ((q39 n).card : ℤ) = q49 n := by
  have h2 : 2 * ((q39 n).card : ℤ) = 2 * q49 n := by
    rw [q41]
    have hmap : 2 * ((q38.map (fun s => (q35 s n).card)).sum : ℤ) =
        (q38.map (fun s => q46 s n)).sum := by
      simp only [q38, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Nat.cast_add, mul_add, q47]
    rw [hmap]
    set q := n / 12
    set r := n % 12
    have hr : r < 12 := Nat.mod_lt n (by decide)
    have hnr : n = 12 * q + r := (Nat.div_add_mod n 12).symm
    have hsum : (q38.map (fun s => q46 s (12 * q + r))).sum =
        2 * (396 * (q : ℤ) * (q : ℤ) + (66 * (r : ℤ) + 33) * (q : ℤ) + q48 r) := by
      simp_rw [q51]
      refine q52
        (fun t => (q38.map (fun s => q50 s t (r : ℤ))).sum)
        (fun t => 2 * (396 * t * t + (66 * (r : ℤ) + 33) * t + q48 r))
        ?_
        (q54 ⟨r, hr⟩ 0)
        (q54 ⟨r, hr⟩ 1)
        (q54 ⟨r, hr⟩ 2)
        q
      intro t
      have hlin :
          (q38.map (fun s => q50 s (t + 3) (r : ℤ))).sum -
          3 * (q38.map (fun s => q50 s (t + 2) (r : ℤ))).sum +
          3 * (q38.map (fun s => q50 s (t + 1) (r : ℤ))).sum -
          (q38.map (fun s => q50 s t (r : ℤ))).sum = 0 := by
        simp only [q38, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h0 := q53 0 (r : ℤ) t
        have h1 := q53 1 (r : ℤ) t
        have h2 := q53 2 (r : ℤ) t
        have h3 := q53 3 (r : ℤ) t
        have h4 := q53 4 (r : ℤ) t
        have h5 := q53 5 (r : ℤ) t
        have h6 := q53 6 (r : ℤ) t
        have h7 := q53 7 (r : ℤ) t
        have h8 := q53 8 (r : ℤ) t
        have h9 := q53 9 (r : ℤ) t
        have h10 := q53 10 (r : ℤ) t
        have h11 := q53 11 (r : ℤ) t
        linarith
      linarith
    rw [q49]
    simpa only [← hnr] using hsum
  omega

private lemma q56 (n : ℕ) :
    (a n : ℤ) = if n = 0 then 1 else q49 n - q49 (n - 1) := by
  cases n with
  | zero =>
    have hset : {v : q0 | G.dist v0 v = 0} = {v0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [← q6]
      have hge := q4 v
      have hgd := q29 v
      omega
    rw [a, hset, Set.ncard_singleton]
    rfl
  | succ m =>
    have hsub : q39 m ⊆ q39 (m + 1) := by
      intro v hv
      rw [q40] at hv ⊢
      omega
    have hset : {v : q0 | G.dist v0 v = m + 1} = ((q39 (m + 1) \ q39 m : Finset q0) : Set q0) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, q40]
      have hgd := q29 v
      omega
    rw [a, hset, Set.ncard_coe_finset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle : (q39 m).card ≤ (q39 (m + 1)).card := Finset.card_le_card hsub
    rw [Nat.cast_sub hle, q55, q55]

private def q57 (k : ℕ) (q : ℤ) : ℤ :=
  let q' := q + (k / 12 : ℕ)
  396 * q' * q' + (66 * ((k % 12 : ℕ) : ℤ) + 33) * q' + q48 (k % 12)

private lemma q58 (q k : ℕ) :
    q49 (12 * q + k) = q57 k (q : ℤ) := by
  dsimp only [q49, q57]
  have h1 : (12 * q + k) / 12 = q + k / 12 := by omega
  have h2 : (12 * q + k) % 12 = k % 12 := by omega
  rw [h1, h2]
  push_cast
  rfl

private def q59 (r : ℕ) (q : ℤ) : ℤ :=
  (q57 (r + 11) q - q57 (r + 10) q) -
  3 * (q57 (r + 10) q - q57 (r + 9) q) +
  4 * (q57 (r + 9) q - q57 (r + 8) q) -
  3 * (q57 (r + 8) q - q57 (r + 7) q) +
  (q57 (r + 7) q - q57 (r + 6) q) +
  (q57 (r + 5) q - q57 (r + 4) q) -
  3 * (q57 (r + 4) q - q57 (r + 3) q) +
  4 * (q57 (r + 3) q - q57 (r + 2) q) -
  3 * (q57 (r + 2) q - q57 (r + 1) q) +
  (q57 (r + 1) q - q57 r q)

private lemma q60 : ∀ r : Fin 12, ∀ q : Fin 3, q59 r.val (q.val : ℤ) = 0 := by
  decide

private lemma q61 (r : ℕ) (hr : r < 12) (q : ℕ) : q59 r (q : ℤ) = 0 := by
  refine q52 (q59 r) (fun _ => 0) ?_
    (q60 ⟨r, hr⟩ 0) (q60 ⟨r, hr⟩ 1) (q60 ⟨r, hr⟩ 2) q
  intro t
  dsimp only [q59, q57]
  ring

private lemma q62 (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) -
      a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  simp only [q56, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, Nat.one_ne_zero, and_false, ↓reduceIte,
    show m + 11 - 1 = m + 10 by omega,
    show m + 11 - 2 = m + 9 by omega,
    show m + 11 - 3 = m + 8 by omega,
    show m + 11 - 4 = m + 7 by omega,
    show m + 11 - 6 = m + 5 by omega,
    show m + 11 - 7 = m + 4 by omega,
    show m + 11 - 8 = m + 3 by omega,
    show m + 11 - 9 = m + 2 by omega,
    show m + 11 - 10 = m + 1 by omega,
    show m + 10 - 1 = m + 9 by omega,
    show m + 9 - 1 = m + 8 by omega,
    show m + 8 - 1 = m + 7 by omega,
    show m + 7 - 1 = m + 6 by omega,
    show m + 5 - 1 = m + 4 by omega,
    show m + 4 - 1 = m + 3 by omega,
    show m + 3 - 1 = m + 2 by omega,
    show m + 2 - 1 = m + 1 by omega,
    show m + 1 - 1 = m by omega]
  set q := m / 12
  set r := m % 12
  have hr : r < 12 := Nat.mod_lt m (by decide)
  have hm : m = 12 * q + r := (Nat.div_add_mod m 12).symm
  rw [hm]
  simp only [Nat.add_assoc, q58]
  have hz := q61 r hr q
  dsimp only [q59] at hz
  linarith

private lemma q63 :
    (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 6 ∧ (a 2 : ℤ) = 12 ∧ (a 3 : ℤ) = 17 ∧ (a 4 : ℤ) = 22 ∧
    (a 5 : ℤ) = 27 ∧ (a 6 : ℤ) = 33 ∧ (a 7 : ℤ) = 39 ∧ (a 8 : ℤ) = 44 ∧ (a 9 : ℤ) = 49 ∧
    (a 10 : ℤ) = 54 := by
  simp only [q56, q49, q48]
  decide

private lemma q64 :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + 3 * X ^ 9 - 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + 3 * X + 1 := by
  set S : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat _ 2
  have hC3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat _ 3
  have hC4 : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := map_ofNat _ 4
  have hlhs : S * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      S - PowerSeries.C (3 : ℚ) * (X * S) + PowerSeries.C (4 : ℚ) * (X ^ 2 * S) -
      PowerSeries.C (3 : ℚ) * (X ^ 3 * S) + X ^ 4 * S +
      X ^ 6 * S - PowerSeries.C (3 : ℚ) * (X ^ 7 * S) +
      PowerSeries.C (4 : ℚ) * (X ^ 8 * S) - PowerSeries.C (3 : ℚ) * (X ^ 9 * S) +
      X ^ 10 * S := by
    simp only [hC3, hC4]; ring
  have hrhs : (X ^ 10 + 3 * X ^ 9 - 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 - X ^ 5 +
      2 * X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) =
      1 + PowerSeries.C (3 : ℚ) * X ^ 1 - PowerSeries.C (2 : ℚ) * X ^ 2 +
      PowerSeries.C (2 : ℚ) * X ^ 3 + PowerSeries.C (2 : ℚ) * X ^ 4 - X ^ 5 +
      PowerSeries.C (2 : ℚ) * X ^ 6 + PowerSeries.C (2 : ℚ) * X ^ 7 -
      PowerSeries.C (2 : ℚ) * X ^ 8 + PowerSeries.C (3 : ℚ) * X ^ 9 + X ^ 10 := by
    simp only [hC2, hC3]; ring
  rw [hlhs, hrhs]
  ext n
  have hS : ∀ k, coeff k S = (a k : ℚ) := fun k => by simp [S]
  have hpow : ∀ d k, coeff k (X ^ d * S) = if d ≤ k then (a (k - d) : ℚ) else 0 := fun d k => by
    rw [coeff_X_pow_mul']
    by_cases h : d ≤ k
    · rw [if_pos h, if_pos h, hS]
    · rw [if_neg h, if_neg h]
  have hX1 : ∀ k, coeff k (X * S) = if 1 ≤ k then (a (k - 1) : ℚ) else 0 := fun k => by
    simpa only [pow_one] using hpow 1 k
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X_pow, hS, hX1, hpow]
  rcases q63 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have h0Q : (a 0 : ℚ) = 1 := by exact_mod_cast h0
  have h1Q : (a 1 : ℚ) = 6 := by exact_mod_cast h1
  have h2Q : (a 2 : ℚ) = 12 := by exact_mod_cast h2
  have h3Q : (a 3 : ℚ) = 17 := by exact_mod_cast h3
  have h4Q : (a 4 : ℚ) = 22 := by exact_mod_cast h4
  have h5Q : (a 5 : ℚ) = 27 := by exact_mod_cast h5
  have h6Q : (a 6 : ℚ) = 33 := by exact_mod_cast h6
  have h7Q : (a 7 : ℚ) = 39 := by exact_mod_cast h7
  have h8Q : (a 8 : ℚ) = 44 := by exact_mod_cast h8
  have h9Q : (a 9 : ℚ) = 49 := by exact_mod_cast h9
  have h10Q : (a 10 : ℚ) = 54 := by exact_mod_cast h10
  by_cases hn : n ≤ 10
  · interval_cases n <;> simp [h0Q, h1Q, h2Q, h3Q, h4Q, h5Q, h6Q, h7Q, h8Q, h9Q, h10Q] <;> norm_num
  · have hgt : 10 < n := by omega
    have hrecQ : (a n : ℚ) =
        3 * (a (n - 1) : ℚ) - 4 * (a (n - 2) : ℚ) + 3 * (a (n - 3) : ℚ) - (a (n - 4) : ℚ) -
        (a (n - 6) : ℚ) + 3 * (a (n - 7) : ℚ) - 4 * (a (n - 8) : ℚ) + 3 * (a (n - 9) : ℚ) -
        (a (n - 10) : ℚ) := by
      exact_mod_cast q62 n hgt
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    have hn8 : n ≠ 8 := by omega
    have hn9 : n ≠ 9 := by omega
    have hn10 : n ≠ 10 := by omega
    have hl1 : 1 ≤ n := by omega
    have hl2 : 2 ≤ n := by omega
    have hl3 : 3 ≤ n := by omega
    have hl4 : 4 ≤ n := by omega
    have hl6 : 6 ≤ n := by omega
    have hl7 : 7 ≤ n := by omega
    have hl8 : 8 ≤ n := by omega
    have hl9 : 9 ≤ n := by omega
    have hl10 : 10 ≤ n := by omega
    simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10,
      hl1, hl2, hl3, hl4, hl6, hl7, hl8, hl9, hl10, ↓reduceIte]
    linarith

theorem main_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + 3 * X ^ 9 - 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) - a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) :=
  ⟨q64, q62⟩

end OeisA315687Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a315687.main :=
  OeisA315687Proof.main_proof
