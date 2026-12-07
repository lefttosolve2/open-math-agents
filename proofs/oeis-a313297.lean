import OMAStatements.S_oeis_a313297

namespace P

open Finset PowerSeries OMA.S_oeis_a313297

abbrev V := ℤ × ℤ × Fin 12

def q0 : Fin 12 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (11, 7, 6)
  | ⟨2, _⟩ => (10, 6, 5)
  | ⟨3, _⟩ => (1, 2, 0)
  | ⟨4, _⟩ => (9, 6, 4)
  | ⟨5, _⟩ => (2, 2, 1)
  | ⟨6, _⟩ => (8, 5, 4)
  | ⟨7, _⟩ => (3, 3, 1)
  | ⟨8, _⟩ => (7, 5, 3)
  | ⟨9, _⟩ => (4, 3, 2)
  | ⟨10, _⟩ => (6, 4, 3)
  | ⟨11, _⟩ => (5, 4, 2)

def ab (z : ℤ) : ℤ := max z (-z)

def Q (v : V) : ℤ :=
  let (x, y, s) := v
  let (c0, c1, c2) := q0 s
  max (ab (12 * y + c0)) (max (ab (x + 8 * y + c1)) (ab (-x + 7 * y + c2)))

lemma Qn (v : V) : 0 ≤ Q v := by
  rcases v with ⟨x, y, s⟩
  dsimp only [Q, ab]; omega

lemma Q0 : Q v0 = 0 := by
  decide

lemma Qz (v : V) : Q v ≤ 0 ↔ v = v0 := by
  constructor
  · rcases v with ⟨x, y, s⟩
    intro h
    fin_cases s <;> simp only [Q, ab, q0, max_le_iff] at h
    all_goals first
      | omega
      | (have hx : x = 0 := by omega
         have hy : y = 0 := by omega
         subst hx; subst hy; rfl)
  · rintro rfl
    simp [Q0]

lemma el :
    ∀ e ∈ E,
      let (c0, c1, c2) := q0 e.1
      let (d0, d1, d2) := q0 e.2.1
      let dx := e.2.2.1
      let dy := e.2.2.2;
      -1 ≤ 12 * dy + d0 - c0 ∧ 12 * dy + d0 - c0 ≤ 1 ∧
      -1 ≤ dx + 8 * dy + d1 - c1 ∧ dx + 8 * dy + d1 - c1 ≤ 1 ∧
      -1 ≤ -dx + 7 * dy + d2 - c2 ∧ -dx + 7 * dy + d2 - c2 ≤ 1 := by
  decide

lemma q6 {a b : ℤ} (h1 : a - b ≤ 1) (h2 : b - a ≤ 1) :
    ab a ≤ ab b + 1 := by
  dsimp [ab]; omega

lemma m3 {a1 a2 a3 b1 b2 b3 : ℤ}
    (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) (h3 : a3 ≤ b3 + 1) :
    max a1 (max a2 a3) ≤ max b1 (max b2 b3) + 1 := by
  omega

lemma fR {u v : V} (h : R u v) :
    Q v ≤ Q u + 1 ∧ Q u ≤ Q v + 1 := by
  rcases u with ⟨ux, uy, us⟩
  rcases v with ⟨vx, vy, vs⟩
  rcases h with ⟨e, he, hus, hvs, hvx, hvy⟩
  have hlip := el e he
  dsimp only at hus hvs hvx hvy hlip
  subst hus; subst hvs; subst hvx; subst hvy
  dsimp only [Q]
  constructor
  · exact m3
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
  · exact m3
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))

lemma fA {u v : V} (h : G.Adj u v) : Q v ≤ Q u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  rcases h.2 with hr | hr
  · exact (fR hr).1
  · exact (fR hr).2

lemma fW {u v : V} (p : G.Walk u v) :
    Q v ≤ Q u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have h1 := fA hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma fg (x y : ℤ) (s : Fin 12) :
    let (c0, c1, c2) := q0 s
    let d := Q (x, y, s)
    12 * y + c0 ≤ d ∧ -(12 * y + c0) ≤ d ∧
    x + 8 * y + c1 ≤ d ∧ -(x + 8 * y + c1) ≤ d ∧
    -x + 7 * y + c2 ≤ d ∧ -(-x + 7 * y + c2) ≤ d := by
  dsimp only [Q, ab]
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

lemma ad {x y : ℤ} {s t : Fin 12} {dx dy : ℤ}
    (he : (s, t, dx, dy) ∈ E)
    (hne : (x, y, s) ≠ (x + dx, y + dy, t)) :
    G.Adj (x + dx, y + dy, t) (x, y, s) := by
  rw [G, SimpleGraph.fromRel_adj]
  exact ⟨hne.symm, Or.inr ⟨(s, t, dx, dy), he, rfl, rfl, rfl, rfl⟩⟩

def U : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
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

def W : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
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

lemma lE : ∀ s : Fin 12,
    (s, s, -1, 0) ∈ E ∧ (s, s, 1, 0) ∈ E := by
  decide

lemma uE : ∀ s : Fin 12,
    let u := U s
    (s, u.1.2.2, u.1.1, u.1.2.1) ∈ E ∧
    (s, u.2.2.2, u.2.1, u.2.2.1) ∈ E ∧
    (u.1.2.2 ≠ s ∨ u.1.1 ≠ 0 ∨ u.1.2.1 ≠ 0) ∧
    (u.2.2.2 ≠ s ∨ u.2.1 ≠ 0 ∨ u.2.2.1 ≠ 0) := by
  decide

lemma dE : ∀ s : Fin 12,
    let d := W s
    (s, d.1.2.2, d.1.1, d.1.2.1) ∈ E ∧
    (s, d.2.2.2, d.2.1, d.2.2.1) ∈ E ∧
    (d.1.2.2 ≠ s ∨ d.1.1 ≠ 0 ∨ d.1.2.1 ≠ 0) ∧
    (d.2.2.2 ≠ s ∨ d.2.1 ≠ 0 ∨ d.2.2.1 ≠ 0) := by
  decide

lemma cp (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1) :
    (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) ≤ 2 * (12 * y + (q0 s).1) ∧
    0 < (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) := by
  fin_cases s <;> dsimp only [q0] at h0 ⊢ <;> omega

lemma cn (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0) :
    2 * (12 * y + (q0 s).1) ≤ (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) ∧
    (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) < 0 := by
  fin_cases s <;> dsimp only [q0] at h0 ⊢ <;> omega

lemma u1 (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1)
    (h1 : x + 8 * y + (q0 s).2.1 ≤ 12 * y + (q0 s).1)
    (h2 : -x + 7 * y + (q0 s).2.2 ≤ 12 * y + (q0 s).1)
    (h12 : -x + 7 * y + (q0 s).2.2 ≤ x + 8 * y + (q0 s).2.1) :
    let u := (U s).1
    Q (x + u.1, y + u.2.1, u.2.2) < Q (x, y, s) := by
  have hgf := fg x y s
  dsimp only [Q, ab] at hgf ⊢
  fin_cases s <;> simp only [U, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

lemma u2 (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1)
    (h1 : x + 8 * y + (q0 s).2.1 ≤ 12 * y + (q0 s).1)
    (h2 : -x + 7 * y + (q0 s).2.2 ≤ 12 * y + (q0 s).1)
    (h12 : x + 8 * y + (q0 s).2.1 < -x + 7 * y + (q0 s).2.2) :
    let u := (U s).2
    Q (x + u.1, y + u.2.1, u.2.2) < Q (x, y, s) := by
  have hgf := fg x y s
  dsimp only [Q, ab] at hgf ⊢
  fin_cases s <;> simp only [U, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

lemma d1 (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0)
    (h1 : -(x + 8 * y + (q0 s).2.1) ≤ -(12 * y + (q0 s).1))
    (h2 : -(-x + 7 * y + (q0 s).2.2) ≤ -(12 * y + (q0 s).1))
    (h12 : -(x + 8 * y + (q0 s).2.1) ≤ -(-x + 7 * y + (q0 s).2.2)) :
    let u := (W s).1
    Q (x + u.1, y + u.2.1, u.2.2) < Q (x, y, s) := by
  have hgf := fg x y s
  dsimp only [Q, ab] at hgf ⊢
  fin_cases s <;> simp only [W, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

lemma d2 (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0)
    (h1 : -(x + 8 * y + (q0 s).2.1) ≤ -(12 * y + (q0 s).1))
    (h2 : -(-x + 7 * y + (q0 s).2.2) ≤ -(12 * y + (q0 s).1))
    (h12 : -(-x + 7 * y + (q0 s).2.2) < -(x + 8 * y + (q0 s).2.1)) :
    let u := (W s).2
    Q (x + u.1, y + u.2.1, u.2.2) < Q (x, y, s) := by
  have hgf := fg x y s
  dsimp only [Q, ab] at hgf ⊢
  fin_cases s <;> simp only [W, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

lemma ea (v : V) (hv : 0 < Q v) :
    ∃ w : V, G.Adj w v ∧ Q w < Q v := by
  rcases v with ⟨x, y, s⟩
  have hgf := fg x y s
  dsimp only at hgf
  have hneL : (x, y, s) ≠ (x + (-1), y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hneR : (x, y, s) ≠ (x + 1, y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  by_cases hf0p : 0 < 12 * y + (q0 s).1
  · have hcone := cp x y s hf0p
    by_cases hL : 12 * y + (q0 s).1 < x + 8 * y + (q0 s).2.1
    · refine ⟨(x + (-1), y + 0, s), ad (lE s).1 hneL, ?_⟩
      simp only [Q, ab, max_lt_iff]
      rcases hsp : q0 s with ⟨c0, c1, c2⟩
      simp only [hsp] at hf0p hcone hL hgf ⊢
      omega
    · by_cases hR : 12 * y + (q0 s).1 < -x + 7 * y + (q0 s).2.2
      · refine ⟨(x + 1, y + 0, s), ad (lE s).2 hneR, ?_⟩
        simp only [Q, ab, max_lt_iff]
        rcases hsp : q0 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0p hcone hL hR hgf ⊢
        omega
      · by_cases h12 : -x + 7 * y + (q0 s).2.2 ≤ x + 8 * y + (q0 s).2.1
        · have hu := uE s
          have hne : (x, y, s) ≠ (x + (U s).1.1, y + (U s).1.2.1, (U s).1.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.1 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, ad hu.1 hne, u1 x y s hf0p (by omega) (by omega) h12⟩
        · have hu := uE s
          have hne : (x, y, s) ≠ (x + (U s).2.1, y + (U s).2.2.1, (U s).2.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.2 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, ad hu.2.1 hne, u2 x y s hf0p (by omega) (by omega) (by omega)⟩
  · by_cases hf0n : 12 * y + (q0 s).1 < 0
    · have hcone := cn x y s hf0n
      by_cases hR : -(12 * y + (q0 s).1) < -(x + 8 * y + (q0 s).2.1)
      · refine ⟨(x + 1, y + 0, s), ad (lE s).2 hneR, ?_⟩
        simp only [Q, ab, max_lt_iff]
        rcases hsp : q0 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0n hcone hR hgf ⊢
        omega
      · by_cases hL : -(12 * y + (q0 s).1) < -(-x + 7 * y + (q0 s).2.2)
        · refine ⟨(x + (-1), y + 0, s), ad (lE s).1 hneL, ?_⟩
          simp only [Q, ab, max_lt_iff]
          rcases hsp : q0 s with ⟨c0, c1, c2⟩
          simp only [hsp] at hf0n hcone hR hL hgf ⊢
          omega
        · by_cases h12 : -(x + 8 * y + (q0 s).2.1) ≤ -(-x + 7 * y + (q0 s).2.2)
          · have hd := dE s
            have hne : (x, y, s) ≠ (x + (W s).1.1, y + (W s).1.2.1, (W s).1.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.1 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, ad hd.1 hne, d1 x y s hf0n (by omega) (by omega) h12⟩
          · have hd := dE s
            have hne : (x, y, s) ≠ (x + (W s).2.1, y + (W s).2.2.1, (W s).2.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.2 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, ad hd.2.1 hne, d2 x y s hf0n (by omega) (by omega) (by omega)⟩
    · have hc0_eq : 12 * y + (q0 s).1 = 0 := by omega
      have hs0 : s = 0 ∧ y = 0 := by
        fin_cases s <;> dsimp only [q0] at hc0_eq
        all_goals first | omega | exact ⟨rfl, by omega⟩
      rcases hs0 with ⟨rfl, rfl⟩
      have hxne : x ≠ 0 := by
        intro hx0; subst hx0
        have : Q (0, 0, (0 : Fin 12)) = 0 := Q0
        omega
      by_cases hxp : x > 0
      · refine ⟨(x + (-1), 0 + 0, 0), ad (lE 0).1 hneL, ?_⟩
        simp only [Q, ab, q0, max_lt_iff] at hv ⊢
        dsimp only [q0] at hgf
        omega
      · refine ⟨(x + 1, 0 + 0, 0), ad (lE 0).2 hneR, ?_⟩
        simp only [Q, ab, q0, max_lt_iff] at hv ⊢
        dsimp only [q0] at hgf
        omega

lemma wa (k : ℕ) :
    ∀ v : V, Q v = (k : ℤ) → ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ Q v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hfk
    cases k with
    | zero =>
      have hv0 : v = v0 := (Qz v).mp (by omega)
      subst hv0
      exact ⟨SimpleGraph.Walk.nil, by simp [Q0]⟩
    | succ m =>
      have hpos : 0 < Q v := by omega
      obtain ⟨w, hadj, hlt⟩ := ea v hpos
      have hwnn := Qn w
      have hwlt : (Q w).toNat < m + 1 := by omega
      obtain ⟨p, hp⟩ := ih (Q w).toNat hwlt w (Int.toNat_of_nonneg hwnn).symm
      refine ⟨p.concat hadj, ?_⟩
      simp only [SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one]
      omega

lemma wl (v : V) :
    ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ Q v :=
  wa (Q v).toNat v (Int.toNat_of_nonneg (Qn v)).symm

lemma gd (v : V) : (G.dist v0 v : ℤ) = Q v := by
  obtain ⟨p, hp⟩ := wl v
  have hreach : G.Reachable v0 v := ⟨p⟩
  have hle : (G.dist v0 v : ℤ) ≤ Q v := le_trans (Nat.cast_le.mpr (G.dist_le p)) hp
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge := fW q
  rw [Q0, zero_add, hq] at hge
  omega

def yL (s : Fin 12) (n : ℕ) : ℤ := (-(n : ℤ) - (q0 s).1 + 11) / 12
def yH (s : Fin 12) (n : ℕ) : ℤ := ((n : ℤ) - (q0 s).1) / 12

def uB (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q0 s
  min ((n : ℤ) - c1 - 8 * y) ((n : ℤ) + c2 + 7 * y)

def vB (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q0 s
  min ((n : ℤ) - c2 - 7 * y) ((n : ℤ) + c1 + 8 * y)

lemma fb (s : Fin 12) (n : ℕ) (x y : ℤ) :
    Q (x, y, s) ≤ (n : ℤ) ↔
      (yL s n ≤ y ∧ y ≤ yH s n) ∧ (-vB s n y ≤ x ∧ x ≤ uB s n y) := by
  simp only [Q, ab, yL, yH, uB, vB, max_le_iff, le_min_iff, neg_le]
  fin_cases s <;> dsimp only [q0] <;> omega

noncomputable def sS (s : Fin 12) (n : ℕ) : Finset V :=
  ((Finset.Icc (yL s n) (yH s n)).sigma (fun y =>
    Finset.Icc (-vB s n y) (uB s n y))).image (fun p => (p.2, p.1, s))

lemma msS (s : Fin 12) (n : ℕ) (v : V) :
    v ∈ sS s n ↔ v.2.2 = s ∧ Q v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s'⟩
  simp only [sS, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨y', x'⟩, ⟨hy, hx⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, (fb s n x' y').mpr ⟨hy, hx⟩⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨⟨y, x⟩, (fb s' n x y).mp hd, rfl, rfl, rfl⟩

lemma csS (s : Fin 12) (n : ℕ) :
    (sS s n).card =
      ∑ y ∈ Finset.Icc (yL s n) (yH s n),
        (uB s n y + vB s n y + 1).toNat := by
  rw [sS, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.card_Icc]
    congr 1; omega
  · intro p1 p2 h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2.1 (heq_of_eq h.1)

def AS : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

noncomputable def BF (n : ℕ) : Finset V :=
  sS 0 n ∪ (sS 1 n ∪ (sS 2 n ∪ (sS 3 n ∪ (sS 4 n ∪ (sS 5 n ∪ (sS 6 n ∪ (sS 7 n ∪ (sS 8 n ∪ (sS 9 n ∪ (sS 10 n ∪ (sS 11 n)))))))))))

lemma mBF (n : ℕ) (v : V) :
    v ∈ BF n ↔ Q v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s⟩
  simp only [BF, Finset.mem_union, msS]
  fin_cases s <;> simp

lemma BFc (n : ℕ) :
    (BF n).card = (AS.map (fun s => (sS s n).card)).sum := by
  have hdisj : ∀ s1 s2 : Fin 12, s1 ≠ s2 → Disjoint (sS s1 n) (sS s2 n) := by
    intro s1 s2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [msS] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)
  simp only [BF, AS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  repeat' rw [Finset.card_union_of_disjoint]
  all_goals
    try simp only [Finset.disjoint_union_right]
    repeat' constructor
    all_goals exact hdisj _ _ (by decide)

def tA (a b m k : ℤ) : ℤ :=
  (b - a + 1) * (2 * m + k * (a + b))

lemma tsl (a b m k : ℤ) (hab : a ≤ b + 1) :
    2 * ∑ y ∈ Finset.Icc a b, (m + k * y) = tA a b m k := by
  by_cases hle : a ≤ b
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp [tA]; ring
    | succ d ih =>
      have hsucc : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hstep : Finset.Icc a (a + (d : ℤ) + 1) =
          insert (a + (d : ℤ) + 1) (Finset.Icc a (a + (d : ℤ))) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc, hstep, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        mul_add, ih (by omega) (by omega)]
      dsimp [tA]; ring
  · have heq : b + 1 = a := by omega
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero, tA]
    rw [← heq]; ring

lemma sis (a m b : ℤ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℤ → ℤ) :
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

def yb (s : Fin 12) : ℤ :=
  let (_, c1, c2) := q0 s
  (-c1 - c2) / 15

def tSC (s : Fin 12) (n : ℕ) : ℤ :=
  let (_, c1, c2) := q0 s
  let A := yL s n
  let B := yH s n
  let yb := yb s
  tA A yb (2 * (n : ℤ) + c1 + c2 + 1) 15 +
  tA (yb + 1) B (2 * (n : ℤ) - c1 - c2 + 1) (-15)

lemma tcs (s : Fin 12) (n : ℕ) :
    2 * ((sS s n).card : ℤ) = tSC s n := by
  rw [csS, Nat.cast_sum]
  have hnonneg : ∀ y ∈ Finset.Icc (yL s n) (yH s n),
      0 ≤ uB s n y + vB s n y + 1 := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    dsimp [yL, yH, uB, vB] at hy ⊢
    fin_cases s <;> dsimp [q0] at hy ⊢ <;> omega
  have h1 : ∀ y ∈ Finset.Icc (yL s n) (yH s n),
      ((uB s n y + vB s n y + 1).toNat : ℤ) = uB s n y + vB s n y + 1 :=
    fun y hy => Int.toNat_of_nonneg (hnonneg y hy)
  rw [Finset.sum_congr rfl h1]
  have hord1 : yL s n ≤ yb s + 1 := by
    fin_cases s <;> dsimp [yL, yb, q0] <;> omega
  have hord2 : yb s ≤ yH s n := by
    fin_cases s <;> dsimp [yH, yb, q0] <;> omega
  rw [sis (yL s n) (yb s) (yH s n) hord1 hord2, mul_add]
  have hp1 : ∑ y ∈ Finset.Icc (yL s n) (yb s), (uB s n y + vB s n y + 1) =
      ∑ y ∈ Finset.Icc (yL s n) (yb s),
        ((2 * (n : ℤ) + (q0 s).2.1 + (q0 s).2.2 + 1) + 15 * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [uB, vB, yb, q0] at hy ⊢ <;> omega
  have hp2 : ∑ y ∈ Finset.Icc (yb s + 1) (yH s n), (uB s n y + vB s n y + 1) =
      ∑ y ∈ Finset.Icc (yb s + 1) (yH s n),
        ((2 * (n : ℤ) - (q0 s).2.1 - (q0 s).2.2 + 1) + (-15) * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [uB, vB, yb, q0] at hy ⊢ <;> omega
  rw [hp1, hp2, tsl _ _ _ _ hord1, tsl _ _ _ _ (by omega)]
  rfl

def bB (r : ℕ) : ℤ :=
  match r with
  | 0 => 33 | 1 => 99 | 2 => 165 | 3 => 231 | 4 => 297 | 5 => 363 | 6 => 429 | 7 => 495 | 8 => 561 | 9 => 627 | 10 => 693 | 11 => 759
  | _ => 0

def bC (r : ℕ) : ℤ :=
  match r with
  | 0 => 1 | 1 => 5 | 2 => 14 | 3 => 29 | 4 => 50 | 5 => 77 | 6 => 110 | 7 => 149 | 8 => 194 | 9 => 245 | 10 => 302 | 11 => 364
  | _ => 0

def bF (n : ℕ) : ℤ :=
  let q : ℤ := (n / 12 : ℕ)
  let r : ℕ := n % 12
  396 * q * q + bB r * q + bC r

def q2 (s : Fin 12) (q r : ℤ) : ℤ :=
  let (c0, c1, c2) := q0 s
  let A := -q + (-r - c0 + 11) / 12
  let B := q + (r - c0) / 12
  let yb := (-c1 - c2) / 15
  tA A yb (2 * (12 * q + r) + c1 + c2 + 1) 15 +
  tA (yb + 1) B (2 * (12 * q + r) - c1 - c2 + 1) (-15)

lemma tse (s : Fin 12) (q r : ℕ) :
    tSC s (12 * q + r) = q2 s (q : ℤ) (r : ℤ) := by
  have hA : yL s (12 * q + r) = -(q : ℤ) + (-(r : ℤ) - (q0 s).1 + 11) / 12 := by
    dsimp [yL]; omega
  have hB : yH s (12 * q + r) = (q : ℤ) + ((r : ℤ) - (q0 s).1) / 12 := by
    dsimp [yH]; omega
  dsimp only [tSC, q2, yb]
  rw [hA, hB]
  push_cast
  rfl

lemma qe3 (f g : ℤ → ℤ)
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

lemma q1 (s : Fin 12) (r q : ℤ) :
    q2 s (q + 3) r - 3 * q2 s (q + 2) r +
    3 * q2 s (q + 1) r - q2 s q r = 0 := by
  dsimp only [q2, tA]
  ring

lemma tss :
    ∀ r : Fin 12, ∀ q : Fin 3,
      (AS.map (fun s => q2 s (q.val : ℤ) (r.val : ℤ))).sum =
        2 * (396 * (q.val : ℤ) * (q.val : ℤ) + bB r.val * (q.val : ℤ) + bC r.val) := by
  decide

lemma BFe (n : ℕ) : ((BF n).card : ℤ) = bF n := by
  have h2 : 2 * ((BF n).card : ℤ) = 2 * bF n := by
    rw [BFc]
    have hmap : 2 * ((AS.map (fun s => (sS s n).card)).sum : ℤ) =
        (AS.map (fun s => tSC s n)).sum := by
      simp only [AS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Nat.cast_add, mul_add, tcs]
    rw [hmap]
    set q := n / 12
    set r := n % 12
    have hr : r < 12 := Nat.mod_lt n (by decide)
    have hnr : n = 12 * q + r := (Nat.div_add_mod n 12).symm
    have hsum : (AS.map (fun s => tSC s (12 * q + r))).sum =
        2 * (396 * (q : ℤ) * (q : ℤ) + bB r * (q : ℤ) + bC r) := by
      simp_rw [tse]
      refine qe3
        (fun t => (AS.map (fun s => q2 s t (r : ℤ))).sum)
        (fun t => 2 * (396 * t * t + bB r * t + bC r))
        ?_
        (tss ⟨r, hr⟩ 0)
        (tss ⟨r, hr⟩ 1)
        (tss ⟨r, hr⟩ 2)
        q
      intro t
      have hlin :
          (AS.map (fun s => q2 s (t + 3) (r : ℤ))).sum -
          3 * (AS.map (fun s => q2 s (t + 2) (r : ℤ))).sum +
          3 * (AS.map (fun s => q2 s (t + 1) (r : ℤ))).sum -
          (AS.map (fun s => q2 s t (r : ℤ))).sum = 0 := by
        simp only [AS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h0 := q1 0 (r : ℤ) t
        have h1 := q1 1 (r : ℤ) t
        have h2 := q1 2 (r : ℤ) t
        have h3 := q1 3 (r : ℤ) t
        have h4 := q1 4 (r : ℤ) t
        have h5 := q1 5 (r : ℤ) t
        have h6 := q1 6 (r : ℤ) t
        have h7 := q1 7 (r : ℤ) t
        have h8 := q1 8 (r : ℤ) t
        have h9 := q1 9 (r : ℤ) t
        have h10 := q1 10 (r : ℤ) t
        have h11 := q1 11 (r : ℤ) t
        linarith
      linarith
    rw [bF]
    simpa only [← hnr] using hsum
  omega

lemma aed (n : ℕ) :
    (a n : ℤ) = if n = 0 then 1 else bF n - bF (n - 1) := by
  cases n with
  | zero =>
    have hset : {v : V | G.dist v0 v = 0} = {v0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [← Qz]
      have hge := Qn v
      have hgd := gd v
      omega
    rw [a, hset, Set.ncard_singleton]
    rfl
  | succ m =>
    have hsub : BF m ⊆ BF (m + 1) := by
      intro v hv
      rw [mBF] at hv ⊢
      omega
    have hset : {v : V | G.dist v0 v = m + 1} = ((BF (m + 1) \ BF m : Finset V) : Set V) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, mBF]
      have hgd := gd v
      omega
    rw [a, hset, Set.ncard_coe_finset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle : (BF m).card ≤ (BF (m + 1)).card := Finset.card_le_card hsub
    rw [Nat.cast_sub hle, BFe, BFe]

def q4 (k : ℕ) (q : ℤ) : ℤ :=
  let q' := q + (k / 12 : ℕ)
  396 * q' * q' + bB (k % 12) * q' + bC (k % 12)

lemma bFs (q k : ℕ) :
    bF (12 * q + k) = q4 k (q : ℤ) := by
  dsimp only [bF, q4]
  have h1 : (12 * q + k) / 12 = q + k / 12 := by omega
  have h2 : (12 * q + k) % 12 = k % 12 := by omega
  rw [h1, h2]
  push_cast
  rfl

def rS (r : ℕ) (q : ℤ) : ℤ :=
  (q4 (r + 11) q - q4 (r + 10) q)
   - 3 * (q4 (r + 10) q - q4 (r + 9) q)
   + 4 * (q4 (r + 9) q - q4 (r + 8) q)
   - 3 * (q4 (r + 8) q - q4 (r + 7) q)
   + (q4 (r + 7) q - q4 (r + 6) q)
   + (q4 (r + 5) q - q4 (r + 4) q)
   - 3 * (q4 (r + 4) q - q4 (r + 3) q)
   + 4 * (q4 (r + 3) q - q4 (r + 2) q)
   - 3 * (q4 (r + 2) q - q4 (r + 1) q)
   + (q4 (r + 1) q - q4 r q)

lemma rS3 : ∀ r : Fin 12, ∀ q : Fin 3, rS r.val (q.val : ℤ) = 0 := by
  decide

lemma rS0 (r : ℕ) (hr : r < 12) (q : ℕ) : rS r (q : ℤ) = 0 := by
  refine qe3 (rS r) (fun _ => 0) ?_
    (rS3 ⟨r, hr⟩ 0) (rS3 ⟨r, hr⟩ 1) (rS3 ⟨r, hr⟩ 2) q
  intro t
  dsimp only [rS, q4]
  ring

lemma arec (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) - a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  simp only [aed, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.reduceSubDiff, Nat.add_one_sub_one]
  set q := m / 12
  set r := m % 12
  have hr : r < 12 := Nat.mod_lt m (by decide)
  have hm : m = 12 * q + r := (Nat.div_add_mod m 12).symm
  rw [hm]
  simp only [Nat.add_assoc, bFs]
  have hz := rS0 r hr q
  dsimp only [rS] at hz
  linarith

lemma gfp :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  set S : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hC3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat _ 3
  have hC4 : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := map_ofNat _ 4
  have hlhs : S * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      S - PowerSeries.C (3 : ℚ) * (X * S) + PowerSeries.C (4 : ℚ) * (X ^ 2 * S) - PowerSeries.C (3 : ℚ) * (X ^ 3 * S) + X ^ 4 * S + X ^ 6 * S - PowerSeries.C (3 : ℚ) * (X ^ 7 * S) + PowerSeries.C (4 : ℚ) * (X ^ 8 * S) - PowerSeries.C (3 : ℚ) * (X ^ 9 * S) + X ^ 10 * S := by
    simp only [hC3, hC4]; ring
  have hrhs : (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℚ) =
      1 + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 := by
    ring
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
  by_cases hn : n ≤ 10
  · have e : ∀ k, (a k : ℚ) = ((if k = 0 then 1 else bF k - bF (k-1) : ℤ) : ℚ) := fun k => by
      rw [← aed]; simp
    interval_cases n <;> simp [e, bF, bB, bC] <;> norm_num
  · have hrecQ : (a n : ℚ) = 3 * (a (n - 1) : ℚ) - 4 * (a (n - 2) : ℚ) + 3 * (a (n - 3) : ℚ) - (a (n - 4) : ℚ) - (a (n - 6) : ℚ) + 3 * (a (n - 7) : ℚ) - 4 * (a (n - 8) : ℚ) + 3 * (a (n - 9) : ℚ) - (a (n - 10) : ℚ) := by
      exact_mod_cast arec n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linarith

theorem mp :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) - a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) :=
  ⟨gfp, arec⟩

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a313297.main :=
  P.mp
