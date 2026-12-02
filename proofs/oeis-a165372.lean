import OMAStatements.S_oeis_a165372

/-!
Proof of Barker's conjectures for A165372 (slanted n X 3 arrays with entries 1..4 whose four
value classes are connected, with 1, 2, 3, 4 in the four corners).

The cell `(i, k)` lies on the layer `2i + k`, and every edge of the array joins two consecutive
layers. The odd layer `2i + 1` holds only the middle cell `(i, 1)`, so a path inside one value
class meets the middle cell of every odd layer between its ends (`q4`, `q22`). The
middle cells form the spine; the even layer `2i + 2` holds the side cells `(i + 1, 0)` and
`(i, 2)`, and both are adjacent exactly to the middle cells of rows `i` and `i + 1`.

For `n ≥ 3` this gives a local characterization (`q45`): an array is counted iff its corners
are right, the spine never decreases, a step 1 → 2 along the spine happens only between rows
0 and 1, a step 3 → 4 only between rows n - 2 and n - 1, and every side cell that is not a
corner holds the value of one of its two middle neighbours. Counting spine by spine
(`q54`), the side cells contribute a product of q37 weights, and the sum over spines
is a product of 4 × 4 transfer matrices: `Tf` for the first q37, `Tm` for the inner ones,
`Tl` for the last one. The partial sums are (1, 3, 5 + 16t, 5 + 16t) (`q69`), which gives
a(n) = 40 + 64 (n - 3) = 8 (8n - 19) for n ≥ 3 (`q71`). The 2 × 3 array is handled
directly (`q75`): exactly the 9 arrays whose middle cells hold x ≠ 4 (top) and y ≠ 1 (bottom)
are counted. The generating function follows by comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a165372 Finset

open Relation

abbrev F4 : Type := Fin 4
abbrev F3 : Type := Fin 3
abbrev C3 (n : ℕ) : Type := Fin n × Fin 3

/-! ### Layers -/

/-- The layer of a cell: twice its row plus its position in the row. -/
def q0 {n : ℕ} (u : C3 n) : ℕ := 2 * (u.1 : ℕ) + (u.2 : ℕ)

theorem q1 {n : ℕ} {u v : C3 n} (h : Adj u v) : Adj v u := by
  unfold Adj at *
  omega

theorem q2 {n : ℕ} {u v : C3 n} (h : Adj u v) :
    q0 u + 1 = q0 v ∨ q0 v + 1 = q0 u := by
  have h1 := u.2.isLt
  have h2 := v.2.isLt
  unfold Adj at h
  unfold q0
  omega

theorem q3 {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

/-- A path inside one colour class meets every layer between its ends. -/
theorem q4 {n : ℕ} {f : C3 n → F4} {c : F4} {u v : C3 n}
    (h : ReflTransGen (fun x y => Adj x y ∧ f x = c ∧ f y = c) u v) (hu : f u = c) :
    ∀ p : ℕ, (q0 u ≤ p ∧ p ≤ q0 v) ∨ (q0 v ≤ p ∧ p ≤ q0 u) →
      ∃ w, f w = c ∧ q0 w = p := by
  induction h with
  | refl =>
    intro p hp
    exact ⟨u, hu, by omega⟩
  | tail _ hbd ih =>
    rename_i b d _
    obtain ⟨had, _, hfd⟩ := hbd
    have hl := q2 had
    intro p hp
    by_cases hq : (q0 u ≤ p ∧ p ≤ q0 b) ∨ (q0 b ≤ p ∧ p ≤ q0 u)
    · exact ih p hq
    · exact ⟨d, hfd, by omega⟩

/-- The only cell of an odd layer `2m + 1` is the middle cell of row `m`. -/
theorem q5 {n : ℕ} {w : C3 n} {m : ℕ} (h : q0 w = 2 * m + 1) :
    (w.1 : ℕ) = m ∧ w.2 = 1 := by
  have h1 := w.2.isLt
  unfold q0 at h
  refine ⟨by omega, ?_⟩
  rw [Fin.ext_iff]
  simp only [Fin.val_one]
  omega

theorem q6 {n : ℕ} {m : ℕ} (hm : m < n) :
    q0 ((⟨m, hm⟩ : Fin n), (1 : F3)) = 2 * m + 1 := by
  simp [q0]

/-! ### Neighbours -/

theorem q7 {n : ℕ} {u w : C3 n} (hu : u.2 = 0) (h : Adj u w) :
    w.2 = 1 ∧ ((w.1 : ℕ) = u.1 ∨ (w.1 : ℕ) + 1 = u.1) := by
  have h1 := w.2.isLt
  have hu' : (u.2 : ℕ) = 0 := by rw [hu]; rfl
  unfold Adj at h
  have hw : (w.2 : ℕ) = 1 := by omega
  exact ⟨Fin.ext hw, by omega⟩

theorem q8 {n : ℕ} {u w : C3 n} (hu : u.2 = 2) (h : Adj u w) :
    w.2 = 1 ∧ ((w.1 : ℕ) = u.1 ∨ (w.1 : ℕ) = u.1 + 1) := by
  have h1 := w.2.isLt
  have hu' : (u.2 : ℕ) = 2 := by rw [hu]; rfl
  unfold Adj at h
  have hw : (w.2 : ℕ) = 1 := by omega
  exact ⟨Fin.ext hw, by omega⟩

theorem q9 {n i : ℕ} (hi : i < n) :
    Adj ((⟨i, hi⟩ : Fin n), (0 : F3)) (⟨i, hi⟩, 1) := by
  unfold Adj
  simp

theorem q10 {n i : ℕ} (hi : i < n) :
    Adj ((⟨i, hi⟩ : Fin n), (1 : F3)) (⟨i, hi⟩, 2) := by
  unfold Adj
  simp

theorem q11 {n i : ℕ} (hi : i < n) (hi' : i + 1 < n) :
    Adj ((⟨i, hi⟩ : Fin n), (1 : F3)) (⟨i + 1, hi'⟩, 0) := by
  unfold Adj
  simp

theorem q12 {n i : ℕ} (hi : i < n) (hi' : i + 1 < n) :
    Adj ((⟨i, hi⟩ : Fin n), (2 : F3)) (⟨i + 1, hi'⟩, 1) := by
  unfold Adj
  simp only [Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add]
  omega

theorem q13 {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : j = i + 1) :
    Adj ((⟨i, hi⟩ : Fin n), (1 : F3)) (⟨j, hj⟩, 0) := by
  subst hij
  exact q11 hi hj

theorem q14 {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : j = i + 1) :
    Adj ((⟨i, hi⟩ : Fin n), (2 : F3)) (⟨j, hj⟩, 1) := by
  subst hij
  exact q12 hi hj

theorem q15 : ∀ c : F4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide

theorem q16 : ∀ k : F3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

/-! ### Spine and corners -/

/-- The colours along a spine, indexed by `ℕ` (0 outside the array). -/
def g {n : ℕ} (s : Fin n → F4) (m : ℕ) : F4 := if h : m < n then s ⟨m, h⟩ else 0

/-- The spine of an array: its middle cells. -/
def sp {n : ℕ} (f : C3 n → F4) : Fin n → F4 := fun i => f (i, 1)

theorem q17 {n : ℕ} (f : C3 n → F4) {m : ℕ} (hm : m < n) :
    g (sp f) m = f (⟨m, hm⟩, 1) := by
  simp [g, sp, hm]

theorem q18 {n : ℕ} (f : C3 n → F4) {w : C3 n} (hw : w.2 = 1) :
    g (sp f) (w.1 : ℕ) = f w := by
  obtain ⟨w1, w2⟩ := w
  simp only at hw
  subst hw
  simp [g, sp]

/-- The corner holding the colour `c`. -/
def K {n : ℕ} (hn : 0 < n) (c : F4) : C3 n :=
  (⟨if (c : ℕ) < 2 then 0 else n - 1, by split_ifs <;> omega⟩,
    if (c : ℕ) % 2 = 0 then 0 else 2)

theorem q19 {n : ℕ} (hn : 0 < n) {f : C3 n → F4} (h : CornersOK f) (c : F4) :
    f (K hn c) = c := by
  have hc := h (K hn c)
  fin_cases c <;> simp [K] at hc ⊢ <;> tauto

theorem q20 {n : ℕ} (hn : 0 < n) (c : F4) :
    q0 (K hn c) =
      (if (c : ℕ) < 2 then 0 else 2 * n - 2) + (if (c : ℕ) % 2 = 0 then 0 else 2) := by
  simp only [q0, K]
  split_ifs <;> simp <;> omega

theorem K0 {n : ℕ} (hn : 0 < n) : K hn 0 = (⟨0, hn⟩, 0) := rfl

theorem K1 {n : ℕ} (hn : 0 < n) : K hn 1 = (⟨0, hn⟩, 2) := rfl

theorem K2 {n : ℕ} (hn : 0 < n) : K hn 2 = (⟨n - 1, by omega⟩, 0) := rfl

theorem K3 {n : ℕ} (hn : 0 < n) : K hn 3 = (⟨n - 1, by omega⟩, 2) := rfl

theorem q21 {n : ℕ} (hn : 0 < n) (c : F4) :
    ((K hn c).1 : ℕ) = 0 ∨ ((K hn c).1 : ℕ) = n - 1 := by
  simp only [K]
  split_ifs <;> simp

/-- Two cells of the same colour joined inside their class: the middle cell of every odd layer
between them has that colour too. -/
theorem q22 {n : ℕ} {f : C3 n → F4} (hconn : ∀ c, ClassConnected f c) {c : F4}
    {u v : C3 n} (hu : f u = c) (hv : f v = c) {m : ℕ} (hm : m < n)
    (h1 : q0 u ≤ 2 * m + 1) (h2 : 2 * m + 1 ≤ q0 v) : f (⟨m, hm⟩, 1) = c := by
  obtain ⟨w, hw, hlw⟩ := q4 (hconn c u v hu hv) hu (2 * m + 1) (Or.inl ⟨h1, h2⟩)
  obtain ⟨h3, h4⟩ := q5 hlw
  have hw' : w = (⟨m, hm⟩, 1) := Prod.ext (Fin.ext h3) h4
  rw [← hw']
  exact hw

theorem q23 {n : ℕ} (hn : 3 ≤ n) (hn0 : 0 < n) {x y : F4} (hxy : y < x) {m : ℕ}
    (hm : m + 1 < n) :
    q0 (K hn0 y) ≤ 2 * m + 1 ∨ 2 * (m + 1) + 1 ≤ q0 (K hn0 x) := by
  rw [q20, q20]
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> omega

/-! ### The local conditions -/

/-- The allowed pairs of consecutive spine colours at the q37 after row `m`. -/
def ok (n m : ℕ) (x y : F4) : Prop :=
  x ≤ y ∧ (1 ≤ m → ¬ (x = 0 ∧ y = 1)) ∧ (m + 3 ≤ n → ¬ (x = 2 ∧ y = 3))

instance ok_dec (n m : ℕ) (x y : F4) : Decidable (ok n m x y) := by
  unfold ok
  infer_instance

/-- A spine all of whose consecutive pairs are allowed. -/
def q24 {n : ℕ} (s : Fin n → F4) : Prop :=
  ∀ m : ℕ, m + 1 < n → ok n m (g s m) (g s (m + 1))

/-- The allowed colours of a cell, given the spine. -/
def A {n : ℕ} (s : Fin n → F4) (u : C3 n) : Finset (F4) :=
  if u.2 = 1 then {g s u.1}
  else if (u.1 : ℕ) = 0 then (if u.2 = 0 then {0} else {1})
  else if (u.1 : ℕ) = n - 1 then (if u.2 = 0 then {2} else {3})
  else if u.2 = 0 then {g s ((u.1 : ℕ) - 1), g s u.1}
  else {g s u.1, g s ((u.1 : ℕ) + 1)}

/-! ### Forward direction -/

section forward

variable {n : ℕ} {f : C3 n → F4}

theorem q25 (hn : 3 ≤ n) (hf : IsCounted f) {m : ℕ} (hm : m + 1 < n) :
    g (sp f) m ≤ g (sp f) (m + 1) := by
  obtain ⟨hconn, hcor⟩ := hf
  have hn0 : 0 < n := by omega
  have hm0 : m < n := by omega
  rw [q17 f hm0, q17 f hm]
  by_contra hlt
  rw [not_le] at hlt
  rcases q23 hn hn0 hlt hm with h | h
  · have := q22 hconn (q19 hn0 hcor _) rfl hm0 h (by rw [q6]; omega)
    exact absurd this (ne_of_gt hlt)
  · have := q22 hconn rfl (q19 hn0 hcor _) hm (by rw [q6]; omega) h
    exact absurd this (ne_of_lt hlt)

theorem q26 (hn : 3 ≤ n) (hf : IsCounted f) {m : ℕ} (hm : m + 1 < n) (h1 : 1 ≤ m) :
    ¬ (g (sp f) m = 0 ∧ g (sp f) (m + 1) = 1) := by
  obtain ⟨hconn, hcor⟩ := hf
  have hn0 : 0 < n := by omega
  have hm0 : m < n := by omega
  rw [q17 f hm0, q17 f hm]
  rintro ⟨h0, h1'⟩
  have := q22 hconn (q19 hn0 hcor 1) h1' hm0 (by rw [q20]; simp; omega)
    (by rw [q6]; omega)
  rw [h0] at this
  exact absurd this (by decide)

theorem q27 (hn : 3 ≤ n) (hf : IsCounted f) {m : ℕ} (hm : m + 1 < n) (h3 : m + 3 ≤ n) :
    ¬ (g (sp f) m = 2 ∧ g (sp f) (m + 1) = 3) := by
  obtain ⟨hconn, hcor⟩ := hf
  have hn0 : 0 < n := by omega
  have hm0 : m < n := by omega
  rw [q17 f hm0, q17 f hm]
  rintro ⟨h2, h3'⟩
  have := q22 hconn h2 (q19 hn0 hcor 2) hm (by rw [q6]; omega)
    (by rw [q20]; simp; omega)
  rw [h3'] at this
  exact absurd this (by decide)

theorem q28 (hn : 3 ≤ n) (hf : IsCounted f) : q24 (sp f) :=
  fun _ hm => ⟨q25 hn hf hm, fun h1 => q26 hn hf hm h1, fun h3 => q27 hn hf hm h3⟩

theorem q29 (hn0 : 0 < n) (u : C3 n) (h1 : 1 ≤ (u.1 : ℕ))
    (h2 : (u.1 : ℕ) + 2 ≤ n) (c : F4) : u ≠ K hn0 c := by
  intro h
  have := q21 hn0 c
  rw [← h] at this
  omega

/-- A side cell that is not a corner has the colour of one of its two middle neighbours. -/
theorem q30 (hn : 3 ≤ n) (hf : IsCounted f) (u : C3 n) (hu : u.2 ≠ 1)
    (h1 : 1 ≤ (u.1 : ℕ)) (h2 : (u.1 : ℕ) + 2 ≤ n) :
    ∃ b : C3 n, Adj u b ∧ b.2 = 1 ∧ f b = f u := by
  obtain ⟨hconn, hcor⟩ := hf
  have hn0 : 0 < n := by omega
  have hr := hconn (f u) u (K hn0 (f u)) rfl (q19 hn0 hcor _)
  rcases hr.cases_head with h | ⟨b, ⟨hab, _, hfb⟩, _⟩
  · exact absurd h (q29 hn0 u h1 h2 _)
  · refine ⟨b, hab, ?_, hfb⟩
    have h3 := u.2.isLt
    have h4 : (u.2 : ℕ) ≠ 1 := fun h => hu (Fin.ext h)
    rcases Nat.lt_or_ge (u.2 : ℕ) 1 with h5 | h5
    · exact (q7 (Fin.ext (by simp; omega)) hab).1
    · exact (q8 (Fin.ext (by simp; omega)) hab).1

theorem q31 (hn : 3 ≤ n) (hf : IsCounted f) (u : C3 n) : f u ∈ A (sp f) u := by
  have hcor := hf.2 u
  have hk := u.2.isLt
  unfold A
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [mem_singleton, q18 f h1]
  · rw [mem_singleton]; exact hcor.1 h2 h3
  · have h3' : u.2 = 2 := Fin.ext (by
      have := fun h => h1 (Fin.ext h)
      have := fun h => h3 (Fin.ext h)
      simp at *; omega)
    rw [mem_singleton]; exact hcor.2.1 h2 h3'
  · rw [mem_singleton]; exact hcor.2.2.1 h4 h5
  · have h5' : u.2 = 2 := Fin.ext (by
      have := fun h => h1 (Fin.ext h)
      have := fun h => h5 (Fin.ext h)
      simp at *; omega)
    rw [mem_singleton]; exact hcor.2.2.2 h4 h5'
  · have hu1 : 1 ≤ (u.1 : ℕ) := by omega
    have hu2 : (u.1 : ℕ) + 2 ≤ n := by have := u.1.isLt; omega
    obtain ⟨b, hab, hb1, hfb⟩ := q30 hn hf u h1 hu1 hu2
    have hgb := q18 f hb1
    rw [hfb] at hgb
    rw [mem_insert, mem_singleton, ← hgb]
    rcases (q7 h6 hab).2 with h | h
    · right; rw [h]
    · left; rw [← h, Nat.add_sub_cancel]
  · have hu1 : 1 ≤ (u.1 : ℕ) := by omega
    have hu2 : (u.1 : ℕ) + 2 ≤ n := by have := u.1.isLt; omega
    have h6' : u.2 = 2 := Fin.ext (by
      have := fun h => h1 (Fin.ext h)
      have := fun h => h6 (Fin.ext h)
      simp at *; omega)
    obtain ⟨b, hab, hb1, hfb⟩ := q30 hn hf u h1 hu1 hu2
    have hgb := q18 f hb1
    rw [hfb] at hgb
    rw [mem_insert, mem_singleton, ← hgb]
    rcases (q8 h6' hab).2 with h | h
    · left; rw [h]
    · right; rw [h]

end forward

/-! ### Backward direction -/

/-- Adjacent cells both holding `c`. -/
def R {n : ℕ} (f : C3 n → F4) (c : F4) (x y : C3 n) : Prop :=
  Adj x y ∧ f x = c ∧ f y = c

theorem q32 {n : ℕ} {f : C3 n → F4} {c : F4} :
    ∀ a b, R f c a b → R f c b a :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨q1 h1, h3, h2⟩

section backward

variable {n : ℕ} {f : C3 n → F4}

theorem q33 (hn : 3 ≤ n) (hA : ∀ u, f u ∈ A (sp f) u) : CornersOK f := by
  intro u
  have h := hA u
  unfold A at h
  have hn1 : n - 1 ≠ 0 := by omega
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [if_neg (by rw [h2]; decide), if_pos h1, if_pos h2] at h
    exact mem_singleton.1 h
  · rw [if_neg (by rw [h2]; decide), if_pos h1, if_neg (by rw [h2]; decide)] at h
    exact mem_singleton.1 h
  · rw [if_neg (by rw [h2]; decide), if_neg (by rw [h1]; exact hn1), if_pos h1, if_pos h2] at h
    exact mem_singleton.1 h
  · rw [if_neg (by rw [h2]; decide), if_neg (by rw [h1]; exact hn1), if_pos h1,
      if_neg (by rw [h2]; decide)] at h
    exact mem_singleton.1 h

theorem q34 (hA : ∀ u, f u ∈ A (sp f) u) {i : ℕ} (hi : i < n) (h1 : 1 ≤ i)
    (h2 : i + 2 ≤ n) :
    f (⟨i, hi⟩, 0) = g (sp f) (i - 1) ∨ f (⟨i, hi⟩, 0) = g (sp f) i := by
  have h := hA (⟨i, hi⟩, 0)
  unfold A at h
  rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl] at h
  simpa using h

theorem q35 (hA : ∀ u, f u ∈ A (sp f) u) {i : ℕ} (hi : i < n) (h1 : 1 ≤ i)
    (h2 : i + 2 ≤ n) :
    f (⟨i, hi⟩, 2) = g (sp f) i ∨ f (⟨i, hi⟩, 2) = g (sp f) (i + 1) := by
  have h := hA (⟨i, hi⟩, 2)
  unfold A at h
  rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp)] at h
  simpa using h

theorem q36 (hG : q24 (sp f)) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    g (sp f) a ≤ g (sp f) b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact le_trans (ih (by omega)) (hG b hb).1

theorem q37 (hn : 3 ≤ n) (hA : ∀ u, f u ∈ A (sp f) u) {c : F4} {b : ℕ} (hb : b < n)
    (hb' : b + 1 < n) (h1 : g (sp f) b = c) (h2 : g (sp f) (b + 1) = c) :
    ReflTransGen (R f c) (⟨b, hb⟩, 1) (⟨b + 1, hb'⟩, 1) := by
  by_cases hb3 : b + 3 ≤ n
  · have hs := q34 hA hb' (by omega) (by omega)
    rw [Nat.add_sub_cancel, h1, h2, or_self] at hs
    rw [q17 f hb] at h1
    rw [q17 f hb'] at h2
    exact ReflTransGen.head ⟨q11 hb hb', h1, hs⟩
      (ReflTransGen.single ⟨q9 hb', hs, h2⟩)
  · have hs := q35 hA hb (by omega) (by omega)
    rw [h1, h2, or_self] at hs
    rw [q17 f hb] at h1
    rw [q17 f hb'] at h2
    exact ReflTransGen.head ⟨q10 hb, h1, hs⟩
      (ReflTransGen.single ⟨q12 hb hb', hs, h2⟩)

theorem q38 (hn : 3 ≤ n) (hG : q24 (sp f)) (hA : ∀ u, f u ∈ A (sp f) u) {c : F4}
    {a : ℕ} (ha : a < n) (hca : g (sp f) a = c) :
    ∀ b (hb : b < n), a ≤ b → g (sp f) b = c →
      ReflTransGen (R f c) (⟨a, ha⟩, 1) (⟨b, hb⟩, 1) := by
  intro b
  induction b with
  | zero =>
    intro hb hab _
    have : a = 0 := by omega
    subst this
    exact ReflTransGen.refl
  | succ b ih =>
    intro hb hab hcb
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h
      exact ReflTransGen.refl
    · have hbn : b < n := by omega
      have hcb' : g (sp f) b = c := by
        apply le_antisymm
        · rw [← hcb]; exact (hG b hb).1
        · rw [← hca]; exact q36 hG (by omega) hbn
      exact (ih hbn (by omega) hcb').trans (q37 hn hA hbn hb hcb' hcb)

theorem q39 (hn : 3 ≤ n) (hG : q24 (sp f)) (hA : ∀ u, f u ∈ A (sp f) u) {c : F4}
    {a b : ℕ} (ha : a < n) (hb : b < n) (hca : g (sp f) a = c) (hcb : g (sp f) b = c) :
    ReflTransGen (R f c) (⟨a, ha⟩, 1) (⟨b, hb⟩, 1) := by
  rcases le_total a b with h | h
  · exact q38 hn hG hA ha hca b hb h hcb
  · exact q3 q32 (q38 hn hG hA hb hcb a ha h hca)

theorem q40 (hG : q24 (sp f)) :
    ∀ t, 1 ≤ t → t < n → g (sp f) t = 1 → g (sp f) 1 = 1 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h1 ht h
    rcases Nat.eq_or_lt_of_le h1 with h' | h'
    · rw [h']; exact h
    · have hok := hG t ht
      rw [h] at hok
      obtain ⟨hle, h12, _⟩ := hok
      have hne : g (sp f) t ≠ 0 := fun h0 => h12 (by omega) ⟨h0, rfl⟩
      have q22 : ∀ x : F4, x ≤ 1 → x ≠ 0 → x = 1 := by decide
      exact ih (by omega) (by omega) (q22 _ hle hne)

theorem q41 (hG : q24 (sp f)) :
    ∀ d t, t + 2 + d = n → g (sp f) t = 2 → g (sp f) (n - 2) = 2 := by
  intro d
  induction d with
  | zero =>
    intro t ht h
    rw [show n - 2 = t by omega]
    exact h
  | succ d ih =>
    intro t ht h
    have hok := hG t (by omega)
    rw [h] at hok
    obtain ⟨hle, _, h34⟩ := hok
    have hne : g (sp f) (t + 1) ≠ 3 := fun h3 => h34 (by omega) ⟨rfl, h3⟩
    have q22 : ∀ x : F4, 2 ≤ x → x ≠ 3 → x = 2 := by decide
    exact ih (t + 1) (by omega) (q22 _ hle hne)

theorem q42 (hn : 3 ≤ n) (hn0 : 0 < n) (hG : q24 (sp f))
    (hA : ∀ u, f u ∈ A (sp f) u) {j : ℕ} (hj : j < n) {c : F4} (hc : g (sp f) j = c) :
    ReflTransGen (R f c) (⟨j, hj⟩, 1) (K hn0 c) := by
  have hcor := q33 hn hA
  have hKc := q19 hn0 hcor c
  rcases q15 c with rfl | rfl | rfl | rfl
  · have hs : g (sp f) 0 = 0 := by
      have := q36 hG (Nat.zero_le j) hj
      rw [hc] at this
      have q22 : ∀ x : F4, x ≤ 0 → x = 0 := by decide
      exact q22 _ this
    refine (q39 hn hG hA hj hn0 hc hs).tail ⟨?_, ?_, hKc⟩
    · rw [K0]; exact q1 (q9 hn0)
    · rw [← q17 f hn0]; exact hs
  · by_cases hj0 : j = 0
    · subst hj0
      refine ReflTransGen.single ⟨?_, ?_, hKc⟩
      · rw [K1]; exact q10 hj
      · rw [← q17 f hj]; exact hc
    · have h1n : 1 < n := by omega
      have hs : g (sp f) 1 = 1 := q40 hG j (by omega) hj hc
      refine (q39 hn hG hA hj h1n hc hs).tail ⟨?_, ?_, hKc⟩
      · rw [K1]; exact q1 (q14 hn0 h1n rfl)
      · rw [← q17 f h1n]; exact hs
  · by_cases hjn : j = n - 1
    · subst hjn
      refine ReflTransGen.single ⟨?_, ?_, hKc⟩
      · rw [K2]; exact q1 (q9 hj)
      · rw [← q17 f hj]; exact hc
    · have hn2 : n - 2 < n := by omega
      have hs : g (sp f) (n - 2) = 2 := q41 hG (n - 2 - j) j (by omega) hc
      refine (q39 hn hG hA hj hn2 hc hs).tail ⟨?_, ?_, hKc⟩
      · rw [K2]; exact q13 hn2 _ (by omega)
      · rw [← q17 f hn2]; exact hs
  · have hn1 : n - 1 < n := by omega
    have hs : g (sp f) (n - 1) = 3 := by
      have := q36 hG (show j ≤ n - 1 by omega) hn1
      rw [hc] at this
      have q22 : ∀ x : F4, 3 ≤ x → x = 3 := by decide
      exact q22 _ this
    refine (q39 hn hG hA hj hn1 hc hs).tail ⟨?_, ?_, hKc⟩
    · rw [K3]; exact q10 hn1
    · rw [← q17 f hn1]; exact hs

theorem q43 (hn : 3 ≤ n) (hn0 : 0 < n) (hG : q24 (sp f))
    (hA : ∀ u, f u ∈ A (sp f) u) (w : C3 n) :
    ReflTransGen (R f (f w)) w (K hn0 (f w)) := by
  have hcor := q33 hn hA
  obtain ⟨⟨i, hi⟩, k⟩ := w
  rcases q16 k with rfl | rfl | rfl
  · by_cases hi0 : i = 0
    · subst hi0
      have h00 : f (⟨0, hi⟩, 0) = 0 := (hcor _).1 rfl rfl
      rw [h00, K0]
    · by_cases hin : i = n - 1
      · subst hin
        have h10 : f (⟨n - 1, hi⟩, 0) = 2 := (hcor _).2.2.1 rfl rfl
        rw [h10, K2]
      · have hi1 : i - 1 < n := by omega
        rcases q34 hA hi (by omega) (by omega) with h | h
        · refine ReflTransGen.head ⟨?_, rfl, ?_⟩
            (q42 hn hn0 hG hA hi1 h.symm)
          · exact q1 (q13 hi1 hi (by omega))
          · rw [← q17 f hi1]; exact h.symm
        · refine ReflTransGen.head ⟨q9 hi, rfl, ?_⟩
            (q42 hn hn0 hG hA hi h.symm)
          rw [← q17 f hi]; exact h.symm
  · exact q42 hn hn0 hG hA hi (q17 f hi)
  · by_cases hi0 : i = 0
    · subst hi0
      have h02 : f (⟨0, hi⟩, 2) = 1 := (hcor _).2.1 rfl rfl
      rw [h02, K1]
    · by_cases hin : i = n - 1
      · subst hin
        have h12 : f (⟨n - 1, hi⟩, 2) = 3 := (hcor _).2.2.2 rfl rfl
        rw [h12, K3]
      · have hi1 : i + 1 < n := by omega
        rcases q35 hA hi (by omega) (by omega) with h | h
        · refine ReflTransGen.head ⟨q1 (q10 hi), rfl, ?_⟩
            (q42 hn hn0 hG hA hi h.symm)
          rw [← q17 f hi]; exact h.symm
        · refine ReflTransGen.head ⟨q12 hi hi1, rfl, ?_⟩
            (q42 hn hn0 hG hA hi1 h.symm)
          rw [← q17 f hi1]; exact h.symm

theorem q44 (hn : 3 ≤ n) (hG : q24 (sp f)) (hA : ∀ u, f u ∈ A (sp f) u) :
    ∀ c, ClassConnected f c := by
  intro c u v hu hv
  have hn0 : 0 < n := by omega
  have h1 := q43 hn hn0 hG hA u
  have h2 := q43 hn hn0 hG hA v
  rw [hu] at h1
  rw [hv] at h2
  exact h1.trans (q3 q32 h2)

end backward

/-- The local characterization of the counted arrays, for `n ≥ 3`. -/
theorem q45 {n : ℕ} (hn : 3 ≤ n) (f : C3 n → F4) :
    IsCounted f ↔ q24 (sp f) ∧ ∀ u, f u ∈ A (sp f) u :=
  ⟨fun hf => ⟨q28 hn hf, q31 hn hf⟩,
    fun ⟨hG, hA⟩ => ⟨q44 hn hG hA, q33 hn hA⟩⟩

/-! ### Counting the arrays with a given spine -/

/-- The number of colours among `x, y`. -/
def D (x y : F4) : ℕ := ({x, y} : Finset (F4)).card

theorem q46 (x y : F4) : D x y = if x = y then 1 else 2 := by
  unfold D
  split_ifs with h
  · subst h
    simp
  · exact card_pair h

/-- The weight of the q37 after row `m`: zero for a forbidden pair of spine colours,
otherwise the number of colourings of its side cells that are not corners. -/
def W (n m : ℕ) (x y : F4) : ℕ :=
  if ok n m x y then (if m + 2 = n then 1 else D x y) * (if m = 0 then 1 else D x y) else 0

/-- The number of allowed colours of the cell `(i, 0)`. -/
def a0 {n : ℕ} (s : Fin n → F4) (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = n - 1 then 1 else D (g s (i - 1)) (g s i)

/-- The number of allowed colours of the cell `(i, 2)`. -/
def a2 {n : ℕ} (s : Fin n → F4) (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = n - 1 then 1 else D (g s i) (g s (i + 1))

theorem q47 {n : ℕ} (s : Fin n → F4) (i : Fin n) : (A s (i, 0)).card = a0 s i := by
  unfold A a0
  rw [if_neg (by simp)]
  dsimp only
  split_ifs <;> first | rfl | simp_all

theorem q48 {n : ℕ} (s : Fin n → F4) (i : Fin n) : (A s (i, 1)).card = 1 := by
  unfold A
  rw [if_pos rfl]
  rfl

theorem q49 {n : ℕ} (s : Fin n → F4) (i : Fin n) : (A s (i, 2)).card = a2 s i := by
  unfold A a2
  rw [if_neg (by simp)]
  dsimp only
  split_ifs <;> first | rfl | simp_all

theorem q50 {n : ℕ} (hn : 3 ≤ n) (s : Fin n → F4) :
    ∏ u, (A s u).card = ∏ m ∈ range (n - 1),
      (if m + 2 = n then 1 else D (g s m) (g s (m + 1))) *
        (if m = 0 then 1 else D (g s m) (g s (m + 1))) := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, q47, q48, q49, mul_one]
  rw [prod_mul_distrib, Fin.prod_univ_eq_prod_range (a0 s) n,
    Fin.prod_univ_eq_prod_range (a2 s) n]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, prod_range_succ', prod_range_succ]
  have e0 : a0 s 0 = 1 := by simp [a0]
  have eN : a2 s N = 1 := by simp [a2]
  rw [e0, eN, mul_one, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl (fun m hm => ?_)
  rw [mem_range] at hm
  simp only [a0, a2, Nat.add_sub_cancel]
  rw [if_neg (by omega : m + 1 ≠ 0), if_neg (by omega : m ≠ N)]
  congr 1
  by_cases h : m + 1 = N
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem q51 {n : ℕ} (hn : 3 ≤ n) (s : Fin n → F4) (hG : q24 s) :
    ∏ u, (A s u).card = ∏ m ∈ range (n - 1), W n m (g s m) (g s (m + 1)) := by
  rw [q50 hn s]
  refine prod_congr rfl (fun m hm => ?_)
  rw [mem_range] at hm
  rw [W, if_pos (hG m (by omega))]

theorem q52 {n : ℕ} (s : Fin n → F4) (hG : ¬ q24 s) :
    ∏ m ∈ range (n - 1), W n m (g s m) (g s (m + 1)) = 0 := by
  by_contra hne
  apply hG
  intro m hm
  by_contra hok
  exact hne (prod_eq_zero (i := m) (mem_range.2 (by omega)) (by rw [W, if_neg hok]))

theorem q53 {n : ℕ} {f : C3 n → F4} {s : Fin n → F4}
    (h : ∀ u, f u ∈ A s u) : sp f = s := by
  funext i
  have h1 := h (i, 1)
  unfold A at h1
  rw [if_pos rfl, mem_singleton] at h1
  show f (i, 1) = s i
  rw [h1]
  simp [g]

/-- For `n ≥ 3`, the count is a sum over spines of products of q37 weights. -/
theorem q54 {n : ℕ} (hn : 3 ≤ n) :
    a n = ∑ s : Fin n → F4, ∏ m ∈ range (n - 1), W n m (g s m) (g s (m + 1)) := by
  classical
  have h1 : a n = (univ.filter (fun f : C3 n → F4 => IsCounted f)).card := by
    unfold a
    rw [Fintype.card_subtype]
  rw [h1, card_eq_sum_card_fiberwise (f := sp) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun s _ => ?_)
  by_cases hG : q24 s
  · rw [← q51 hn s hG, ← Fintype.card_piFinset]
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hf, rfl⟩
      exact ((q45 hn f).1 hf).2
    · intro hf
      have hs := q53 hf
      subst hs
      exact ⟨(q45 hn f).2 ⟨hG, hf⟩, rfl⟩
  · rw [q52 s hG, card_eq_zero, filter_eq_empty_iff]
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    rintro rfl
    exact hG ((q45 hn f).1 hf).1

/-! ### The transfer recursion along the spine -/

/-- The weighted number of spines of length `j + 1` ending with the colour `y`. -/
def Q (n j : ℕ) (y : F4) : ℕ :=
  ∑ s : Fin (j + 1) → F4,
    if s (Fin.last j) = y then ∏ m ∈ range j, W n m (g s m) (g s (m + 1)) else 0

theorem q55 {j : ℕ} (s : Fin (j + 1) → F4) (z : F4) {m : ℕ} (hm : m < j + 1) :
    g (Fin.snoc s z : Fin (j + 2) → F4) m = g s m := by
  rw [g, dif_pos (by omega : m < j + 2), g, dif_pos hm]
  exact Fin.snoc_castSucc (α := fun _ => F4) (p := s) (x := z) (i := ⟨m, hm⟩)

theorem q56 {j : ℕ} (s : Fin (j + 1) → F4) (z : F4) :
    g (Fin.snoc s z : Fin (j + 2) → F4) (j + 1) = z := by
  rw [g, dif_pos (by omega : j + 1 < j + 2)]
  exact Fin.snoc_last (α := fun _ => F4) (p := s) (x := z)

theorem q57 {j : ℕ} (s : Fin (j + 1) → F4) : g s j = s (Fin.last j) := by
  rw [g, dif_pos (by omega : j < j + 1)]
  rfl

theorem q58 (n j : ℕ) :
    ∑ s : Fin (j + 1) → F4, ∏ m ∈ range j, W n m (g s m) (g s (m + 1)) =
      ∑ y, Q n j y := by
  unfold Q
  rw [sum_comm]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sum_ite_eq]
  simp

theorem q59 (n : ℕ) (y : F4) : Q n 0 y = 1 := by
  unfold Q
  simp only [range_zero, prod_empty]
  rw [← (Equiv.funUnique (Fin 1) (F4)).symm.sum_comp]
  simp

theorem q60 (n j : ℕ) (y : F4) : Q n (j + 1) y = ∑ x, Q n j x * W n j x y := by
  have q22 : ∀ (s : Fin (j + 1) → F4) (z : F4),
      ∏ m ∈ range (j + 1), W n m (g (Fin.snoc s z : Fin (j + 2) → F4) m)
          (g (Fin.snoc s z : Fin (j + 2) → F4) (m + 1)) =
        (∏ m ∈ range j, W n m (g s m) (g s (m + 1))) * W n j (s (Fin.last j)) z := by
    intro s z
    rw [prod_range_succ, q55 s z (by omega : j < j + 1), q56, q57]
    congr 1
    refine prod_congr rfl (fun m hm => ?_)
    rw [mem_range] at hm
    rw [q55 s z (by omega), q55 s z (by omega)]
  have e : ∀ p : F4 × (Fin (j + 1) → F4),
      (Fin.snocEquiv (fun _ : Fin (j + 2) => F4)) p = Fin.snoc p.2 p.1 := fun _ => rfl
  unfold Q
  rw [← (Fin.snocEquiv (fun _ : Fin (j + 2) => F4)).sum_comp, Fintype.sum_prod_type]
  simp only [e, Fin.snoc_last, q22]
  rw [Fintype.sum_eq_single y (fun z hz => by simp [hz])]
  simp only [if_true, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun x s => if s (Fin.last j) = x then
    (∏ m ∈ range j, W n m (g s m) (g s (m + 1))) * W n j x y else 0)]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sum_ite_eq]
  simp

/-- The q37 weight as a function of four boolean features of its position. -/
def Wf (p q r t : Bool) (x y : F4) : ℕ :=
  if x ≤ y ∧ (p = true → ¬ (x = 0 ∧ y = 1)) ∧ (q = true → ¬ (x = 2 ∧ y = 3)) then
    (if r = true then 1 else if x = y then 1 else 2) *
      (if t = true then 1 else if x = y then 1 else 2)
  else 0

theorem q61 (n m : ℕ) (x y : F4) :
    W n m x y =
      Wf (decide (1 ≤ m)) (decide (m + 3 ≤ n)) (decide (m + 2 = n)) (decide (m = 0)) x y := by
  simp only [W, Wf, ok, q46, decide_eq_true_eq]

/-- The first q37 (`m = 0`, `n ≥ 3`). -/
def Tf : F4 → F4 → ℕ := ![![1, 2, 2, 2], ![0, 1, 2, 2], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- An inner q37 (`1 ≤ m`, `m + 3 ≤ n`). -/
def Tm : F4 → F4 → ℕ := ![![1, 0, 4, 4], ![0, 1, 4, 4], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- The last q37 (`1 ≤ m`, `m + 2 = n`). -/
def Tl : F4 → F4 → ℕ := ![![1, 0, 2, 2], ![0, 1, 2, 2], ![0, 0, 1, 2], ![0, 0, 0, 1]]

theorem q62 : ∀ x y, Wf false true false true x y = Tf x y := by decide

theorem q63 : ∀ x y, Wf true true false false x y = Tm x y := by decide

theorem q64 : ∀ x y, Wf true false true false x y = Tl x y := by decide

theorem q65 {n : ℕ} (hn : 3 ≤ n) (x y : F4) : W n 0 x y = Tf x y := by
  have e2 : decide (0 + 3 ≤ n) = true := decide_eq_true (by omega)
  have e3 : decide (0 + 2 = n) = false := decide_eq_false (by omega)
  rw [q61, e2, e3, ← q62 x y]
  rfl

theorem q66 {n m : ℕ} (h1 : 1 ≤ m) (h2 : m + 3 ≤ n) (x y : F4) : W n m x y = Tm x y := by
  have e1 : decide (1 ≤ m) = true := decide_eq_true h1
  have e2 : decide (m + 3 ≤ n) = true := decide_eq_true h2
  have e3 : decide (m + 2 = n) = false := decide_eq_false (by omega)
  have e4 : decide (m = 0) = false := decide_eq_false (by omega)
  rw [q61, e1, e2, e3, e4, q63]

theorem q67 {n m : ℕ} (h1 : 1 ≤ m) (h2 : m + 2 = n) (x y : F4) : W n m x y = Tl x y := by
  have e1 : decide (1 ≤ m) = true := decide_eq_true h1
  have e2 : decide (m + 3 ≤ n) = false := decide_eq_false (by omega)
  have e3 : decide (m + 2 = n) = true := decide_eq_true h2
  have e4 : decide (m = 0) = false := decide_eq_false (by omega)
  rw [q61, e1, e2, e3, e4, q64]

theorem q68 {n : ℕ} (hn : 3 ≤ n) (y : F4) : Q n 1 y = ![1, 3, 5, 5] y := by
  rw [q60, Fin.sum_univ_four]
  simp only [q59, one_mul, q65 hn]
  fin_cases y <;> rfl

theorem q69 (k : ℕ) :
    ∀ t, t ≤ k → ∀ y, Q (k + 3) (t + 1) y = ![1, 3, 5 + 16 * t, 5 + 16 * t] y := by
  intro t
  induction t with
  | zero =>
    intro _ y
    rw [q68 (by omega)]
  | succ t ih =>
    intro ht y
    rw [q60, Fin.sum_univ_four, ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
    simp only [q66 (by omega : 1 ≤ t + 1) (by omega : t + 1 + 3 ≤ k + 3)]
    fin_cases y <;> simp [Tm] <;> ring

theorem q70 (k : ℕ) :
    ∑ s : Fin (k + 3) → F4, ∏ m ∈ range (k + 2), W (k + 3) m (g s m) (g s (m + 1)) =
      64 * k + 40 := by
  have h := q58 (k + 3) (k + 2)
  refine h.trans ?_
  have hq : ∀ y, Q (k + 3) (k + 2) y = ∑ x, Q (k + 3) (k + 1) x * W (k + 3) (k + 1) x y :=
    fun y => q60 (k + 3) (k + 1) y
  simp only [hq, Fin.sum_univ_four, q69 k k le_rfl,
    q67 (by omega : 1 ≤ k + 1) (by omega : k + 1 + 2 = k + 3)]
  simp [Tl]
  ring

theorem q71 (k : ℕ) : a (k + 3) = 64 * k + 40 := by
  rw [q54 (by omega), show k + 3 - 1 = k + 2 by omega]
  exact q70 k

/-! ### The case n = 2 -/

instance decAdj {n : ℕ} (u v : C3 n) : Decidable (Adj u v) :=
  inferInstanceAs (Decidable (_ = 1))

/-- The allowed colours of the cells of the `2 × 3` array. -/
def B (u : Fin 2 × F3) : Finset (F4) :=
  if u.2 = 1 then (if (u.1 : ℕ) = 0 then {0, 1, 2} else {1, 2, 3})
  else if (u.1 : ℕ) = 0 then (if u.2 = 0 then {0} else {1})
  else (if u.2 = 0 then {2} else {3})

theorem q72 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem q73 {f : Fin 2 × F3 → F4} (hf : IsCounted f) (u : Fin 2 × F3) :
    f u ∈ B u := by
  obtain ⟨hconn, hcor⟩ := hf
  have c00 : f (0, 0) = 0 := (hcor (0, 0)).1 rfl rfl
  have c02 : f (0, 2) = 1 := (hcor (0, 2)).2.1 rfl rfl
  have c10 : f (1, 0) = 2 := (hcor (1, 0)).2.2.1 rfl rfl
  have c12 : f (1, 2) = 3 := (hcor (1, 2)).2.2.2 rfl rfl
  have lay2 : ∀ w : Fin 2 × F3, q0 w = 2 → w = (1, 0) ∨ w = (0, 2) := by decide
  have h01 : f (0, 1) ≠ 3 := by
    intro h
    obtain ⟨w, hw, hlw⟩ :=
      q4 (hconn 3 (0, 1) (1, 2) h c12) h 2 (Or.inl ⟨by decide, by decide⟩)
    rcases lay2 w hlw with rfl | rfl
    · rw [c10] at hw; exact absurd hw (by decide)
    · rw [c02] at hw; exact absurd hw (by decide)
  have h11 : f (1, 1) ≠ 0 := by
    intro h
    obtain ⟨w, hw, hlw⟩ :=
      q4 (hconn 0 (1, 1) (0, 0) h c00) h 2 (Or.inr ⟨by decide, by decide⟩)
    rcases lay2 w hlw with rfl | rfl
    · rw [c10] at hw; exact absurd hw (by decide)
    · rw [c02] at hw; exact absurd hw (by decide)
  have m3 : ∀ x : F4, x ≠ 3 → x ∈ ({0, 1, 2} : Finset (F4)) := by decide
  have m0 : ∀ x : F4, x ≠ 0 → x ∈ ({1, 2, 3} : Finset (F4)) := by decide
  obtain ⟨i, k⟩ := u
  rcases q72 i with rfl | rfl <;> rcases q16 k with rfl | rfl | rfl
  · rw [c00]; decide
  · exact m3 _ h01
  · rw [c02]; decide
  · rw [c10]; decide
  · exact m0 _ h11
  · rw [c12]; decide

theorem q74 {f : Fin 2 × F3 → F4} (hB : ∀ u, f u ∈ B u) : IsCounted f := by
  have c00 : f (0, 0) = 0 := mem_singleton.1 (hB (0, 0))
  have c02 : f (0, 2) = 1 := mem_singleton.1 (hB (0, 2))
  have c10 : f (1, 0) = 2 := mem_singleton.1 (hB (1, 0))
  have c12 : f (1, 2) = 3 := mem_singleton.1 (hB (1, 2))
  have h01 : f (0, 1) = 0 ∨ f (0, 1) = 1 ∨ f (0, 1) = 2 := by
    have := hB (0, 1)
    simpa [B] using this
  have h11 : f (1, 1) = 1 ∨ f (1, 1) = 2 ∨ f (1, 1) = 3 := by
    have := hB (1, 1)
    simpa [B] using this
  have hcor : CornersOK f := by
    intro u
    obtain ⟨i, k⟩ := u
    rcases q72 i with rfl | rfl <;> rcases q16 k with rfl | rfl | rfl <;>
      simp [c00, c02, c10, c12]
  refine ⟨?_, hcor⟩
  have hn0 : 0 < 2 := by norm_num
  have K0' : K hn0 0 = (0, 0) := rfl
  have K1' : K hn0 1 = (0, 2) := rfl
  have K2' : K hn0 2 = (1, 0) := rfl
  have K3' : K hn0 3 = (1, 2) := rfl
  have cell : ∀ w : Fin 2 × F3, ReflTransGen (R f (f w)) w (K hn0 (f w)) := by
    intro w
    obtain ⟨i, k⟩ := w
    rcases q72 i with rfl | rfl <;> rcases q16 k with rfl | rfl | rfl
    · rw [c00, K0']
    · rcases h01 with h | h | h
      · rw [h, K0']; exact ReflTransGen.single ⟨by decide, h, c00⟩
      · rw [h, K1']; exact ReflTransGen.single ⟨by decide, h, c02⟩
      · rw [h, K2']; exact ReflTransGen.single ⟨by decide, h, c10⟩
    · rw [c02, K1']
    · rw [c10, K2']
    · rcases h11 with h | h | h
      · rw [h, K1']; exact ReflTransGen.single ⟨by decide, h, c02⟩
      · rw [h, K2']; exact ReflTransGen.single ⟨by decide, h, c10⟩
      · rw [h, K3']; exact ReflTransGen.single ⟨by decide, h, c12⟩
    · rw [c12, K3']
  intro c u v hu hv
  have h1 := cell u
  have h2 := cell v
  rw [hu] at h1
  rw [hv] at h2
  exact h1.trans (q3 q32 h2)

theorem q75 : a 2 = 9 := by
  classical
  have h1 : a 2 = (univ.filter (fun f : Fin 2 × F3 → F4 => IsCounted f)).card := by
    unfold a
    rw [Fintype.card_subtype]
  have h2 : univ.filter (fun f : Fin 2 × F3 → F4 => IsCounted f) = Fintype.piFinset B := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨q73, q74⟩
  rw [h1, h2, Fintype.card_piFinset]
  decide

/-! ### The conjectures -/

theorem q76 {n : ℕ} (hn : 3 ≤ n) : (a n : ℚ) = 64 * n - 152 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [q71]
  push_cast
  ring

theorem closed_form (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 8 * (8 * n - 19) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [q71]
  push_cast
  ring

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 2 =
      X ^ 2 * (9 + 22 * X + 33 * X ^ 2) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) with hA
  have hsq : ((1 : ℚ⟦X⟧) - X) ^ 2 = 1 - X ^ 1 - X ^ 1 + X ^ 2 := by ring
  have hrhs : (X : ℚ⟦X⟧) ^ 2 * (9 + 22 * X + 33 * X ^ 2) =
      C (9 : ℚ) * X ^ 2 + C (22 : ℚ) * X ^ 3 + C (33 : ℚ) * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hsq, hrhs]
  ext k
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', hA, coeff_mk]
  have h2 : (a 2 : ℚ) = 9 := by rw [q75]; norm_num
  rcases k with _ | _ | _ | _ | _ | j
  · simp
  · simp
  · norm_num [h2]
  · norm_num [h2, q76]
  · norm_num [h2, q76]
  · have e : j + 1 + 1 + 1 + 1 + 1 = j + 5 := rfl
    simp only [e, show ¬ (j + 5 < 2) by omega, show 1 ≤ j + 5 by omega,
      show 2 ≤ j + 5 by omega, show j + 5 - 1 = j + 4 by omega, show j + 5 - 2 = j + 3 by omega,
      show ¬ (j + 4 < 2) by omega, show ¬ (j + 3 < 2) by omega, show ¬ (j + 5 = 2) by omega,
      show ¬ (j + 5 = 3) by omega, show ¬ (j + 5 = 4) by omega, if_true, if_false]
    rw [q76 (by omega : 3 ≤ j + 5), q76 (by omega : 3 ≤ j + 4),
      q76 (by omega : 3 ≤ j + 3)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a165372.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.closed_form⟩
