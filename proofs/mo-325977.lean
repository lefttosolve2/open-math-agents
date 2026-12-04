import OMAStatements.S_mo_325977
import Mathlib

namespace OMA.MO325977

/-- Vertices of the layered graph. -/
inductive W (t : ℕ) where
  | v : W t
  | wl : Fin t → W t
  | wr : Fin t → W t
  | yl : Fin t → Fin t → W t
  | yr : Fin t → Fin t → W t
  | xl : Fin t → Fin t → W t
  deriving DecidableEq, Fintype

open W

/-- Oriented edges (lower layer to upper layer). -/
def R {t : ℕ} : W t → W t → Prop
  | xl a _, wl a' => a = a'
  | wl a, yl a' _ => a = a'
  | wr b, yr b' _ => b = b'
  | yl _ _, v => True
  | yr _ _, v => True
  | _, _ => False

/-- Layer of a vertex. -/
def L {t : ℕ} : W t → ℕ
  | xl _ _ => 0
  | wl _ => 1
  | wr _ => 1
  | yl _ _ => 2
  | yr _ _ => 2
  | v => 3

/-- Height of a vertex inside its layer. -/
def Y {t : ℕ} : W t → ℕ
  | xl a j => a * t + j
  | wl a => a
  | wr b => t + b
  | yl a l => a * t + l
  | yr b l => t * t + b * t + l
  | v => 0

lemma R_layer {t : ℕ} {u w : W t} (h : R u w) : L w = L u + 1 := by
  cases u <;> cases w <;> simp_all [R, L]

lemma key_lt {t a j a' _j' : ℕ} (hj : j < t) (h : a < a') : a * t + j < a' * t := by
  have : (a + 1) * t ≤ a' * t := Nat.mul_le_mul_right _ h
  nlinarith

lemma key_inj {t a j a' j' : ℕ} (hj : j < t) (hj' : j' < t) (h : a * t + j = a' * t + j') :
    a = a' ∧ j = j' := by
  rcases lt_trichotomy a a' with h1 | h1 | h1
  · have := key_lt (_j' := j') hj h1; omega
  · subst h1; omega
  · have := key_lt (_j' := j) hj' h1; omega

lemma Y_inj {t : ℕ} {u w : W t} (hL : L u = L w) (hY : Y u = Y w) : u = w := by
  cases u with
  | v => cases w <;> simp_all [L, Y]
  | wl a => cases w with
    | wl a' => simp only [Y] at hY; rw [Fin.ext hY]
    | wr b => simp only [Y] at hY; have := a.2; omega
    | _ => simp_all [L, Y]
  | wr b => cases w with
    | wl a' => simp only [Y] at hY; have := a'.2; omega
    | wr b' => simp only [Y] at hY; rw [Fin.ext (by omega : (b : ℕ) = b')]
    | _ => simp_all [L, Y]
  | yl a l => cases w with
    | yl a' l' =>
      simp only [Y] at hY
      obtain ⟨h1, h2⟩ := key_inj l.2 l'.2 hY
      rw [Fin.ext h1, Fin.ext h2]
    | yr b l' =>
      simp only [Y] at hY
      have := key_lt (_j' := 0) l.2 a.2
      nlinarith
    | _ => simp_all [L, Y]
  | yr b l => cases w with
    | yl a' l' =>
      simp only [Y] at hY
      have := key_lt (_j' := 0) l'.2 a'.2
      nlinarith
    | yr b' l' =>
      simp only [Y] at hY
      obtain ⟨h1, h2⟩ := key_inj l.2 l'.2 (by omega : (b : ℕ) * t + l = b' * t + l')
      rw [Fin.ext h1, Fin.ext h2]
    | _ => simp_all [L, Y]
  | xl a j => cases w with
    | xl a' j' =>
      simp only [Y] at hY
      obtain ⟨h1, h2⟩ := key_inj j.2 j'.2 hY
      rw [Fin.ext h1, Fin.ext h2]
    | _ => simp_all [L, Y]

/-- Monotonicity of oriented edges inside a strip. -/
lemma R_cases {t : ℕ} {u w : W t} (h : R u w) :
    (∃ a j, u = xl a j ∧ w = wl a) ∨ (∃ a l, u = wl a ∧ w = yl a l) ∨
    (∃ b l, u = wr b ∧ w = yr b l) ∨ (∃ a l, u = yl a l ∧ w = v) ∨
    (∃ b l, u = yr b l ∧ w = v) := by
  cases u <;> cases w <;> simp_all [R]

lemma R_mono {t : ℕ} {u w u' w' : W t} (h : R u w) (h' : R u' w') (hL : L u = L u')
    (hlt : Y u < Y u') : Y w ≤ Y w' := by
  rcases R_cases h with ⟨a, j, rfl, rfl⟩ | ⟨a, l, rfl, rfl⟩ | ⟨b, l, rfl, rfl⟩ | ⟨a, l, rfl, rfl⟩ |
      ⟨b, l, rfl, rfl⟩ <;>
    rcases R_cases h' with ⟨a', j', rfl, rfl⟩ | ⟨a', l', rfl, rfl⟩ | ⟨b', l', rfl, rfl⟩ |
      ⟨a', l', rfl, rfl⟩ | ⟨b', l', rfl, rfl⟩ <;>
    simp only [L] at hL <;> simp only [Y] at hlt ⊢ <;> try omega
  · by_contra hc
    have := key_lt (_j' := j) j'.2 (by omega : (a' : ℕ) < a)
    omega
  · have := key_lt (_j' := l') l.2 hlt
    nlinarith
  · have := key_lt (_j' := 0) l.2 a.2
    nlinarith
  · have := key_lt (_j' := l') l.2 (by omega : (b : ℕ) < b')
    nlinarith

/-- Straight-line positions. -/
noncomputable def pos {t : ℕ} (w : W t) : ℝ × ℝ := ((L w : ℝ), (Y w : ℝ))

lemma seg_param {t : ℕ} {u w : W t} (h : R u w) {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (pos u) (pos w)) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z.1 = L u + b ∧ z.2 = (1 - b) * Y u + b * Y w := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hL : (L w : ℝ) = L u + 1 := by rw [R_layer h]; push_cast; ring
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · simp only [pos, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hL]
    have : a = 1 - b := by linarith
    subst this; ring
  · simp only [pos, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have : a = 1 - b := by linarith
    subst this; ring

lemma nat_between {m k : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (h : (m : ℝ) = k + b) : False := by
  have h1 : (k : ℝ) < m := by linarith
  have h2 : (m : ℝ) < k + 1 := by linarith
  have h1' : k < m := by exact_mod_cast h1
  have h2' : m < k + 1 := by exact_mod_cast h2
  omega

lemma vertex_not_on {t : ℕ} {u w : W t} (h : R u w) (x : W t) :
    pos x ∉ openSegment ℝ (pos u) (pos w) := by
  intro hx
  obtain ⟨b, hb0, hb1, h1, -⟩ := seg_param h hx
  exact nat_between hb0 hb1 h1

lemma seg_disj {t : ℕ} {u w u' w' : W t} (h : R u w) (h' : R u' w') (hne : (u, w) ≠ (u', w')) :
    Disjoint (openSegment ℝ (pos u) (pos w)) (openSegment ℝ (pos u') (pos w')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨b, hb0, hb1, h1, h2⟩ := seg_param h hz
  obtain ⟨b', hb0', hb1', h1', h2'⟩ := seg_param h' hz'
  have hLL : L u = L u' := by
    rcases lt_trichotomy (L u) (L u') with hl | hl | hl
    · exfalso
      have : ((L u : ℕ) : ℝ) + 1 ≤ L u' := by exact_mod_cast hl
      linarith
    · exact hl
    · exfalso
      have : ((L u' : ℕ) : ℝ) + 1 ≤ L u := by exact_mod_cast hl
      linarith
  have hbb : b = b' := by
    have : ((L u : ℕ) : ℝ) = L u' := by exact_mod_cast hLL
    linarith
  subst hbb
  have heq : (1 - b) * (Y u : ℝ) + b * Y w = (1 - b) * Y u' + b * Y w' := by linarith
  rcases lt_trichotomy (Y u) (Y u') with hy | hy | hy
  · have hm := R_mono h h' hLL hy
    have hy' : (Y u : ℝ) < Y u' := by exact_mod_cast hy
    have hm' : (Y w : ℝ) ≤ Y w' := by exact_mod_cast hm
    nlinarith
  · have huu : u = u' := Y_inj hLL hy
    subst huu
    have hw : (Y w : ℝ) = Y w' := by
      have : b * ((Y w : ℝ) - Y w') = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    have hw' : Y w = Y w' := by exact_mod_cast hw
    have hLw : L w = L w' := by rw [R_layer h, R_layer h']
    exact hne (by rw [Y_inj hLw hw'])
  · have hm := R_mono h' h hLL.symm hy
    have hy' : (Y u' : ℝ) < Y u := by exact_mod_cast hy
    have hm' : (Y w' : ℝ) ≤ Y w := by exact_mod_cast hm
    nlinarith

/-- The graph. -/
def H (t : ℕ) : SimpleGraph (W t) := SimpleGraph.fromRel R

lemma pos_inj {t : ℕ} : Function.Injective (pos : W t → ℝ × ℝ) := by
  intro u w h
  simp only [pos, Prod.mk.injEq] at h
  have h1 : L u = L w := by exact_mod_cast h.1
  have h2 : Y u = Y w := by exact_mod_cast h.2
  exact Y_inj h1 h2

lemma H_orient {t : ℕ} {u w : W t} (h : (H t).Adj u w) :
    ∃ lo hi, R lo hi ∧ s(u, w) = s(lo, hi) ∧
      openSegment ℝ (pos u) (pos w) = openSegment ℝ (pos lo) (pos hi) := by
  rcases h with ⟨-, h | h⟩
  · exact ⟨u, w, h, rfl, rfl⟩
  · exact ⟨w, u, h, Sym2.eq_swap, openSegment_symm _ _ _⟩

lemma H_vertex {t : ℕ} (u w x : W t) (h : (H t).Adj u w) :
    pos x ∉ openSegment ℝ (pos u) (pos w) := by
  obtain ⟨lo, hi, hR, -, hs⟩ := H_orient h
  rw [hs]; exact vertex_not_on hR x

lemma H_disj {t : ℕ} (u w a b : W t) (h : (H t).Adj u w) (h' : (H t).Adj a b)
    (hne : s(u, w) ≠ s(a, b)) :
    Disjoint (openSegment ℝ (pos u) (pos w)) (openSegment ℝ (pos a) (pos b)) := by
  obtain ⟨lo, hi, hR, he, hs⟩ := H_orient h
  obtain ⟨lo', hi', hR', he', hs'⟩ := H_orient h'
  rw [hs, hs']
  refine seg_disj hR hR' ?_
  intro hc
  simp only [Prod.mk.injEq] at hc
  rw [he, he', hc.1, hc.2] at hne
  exact hne rfl

abbrev Par (t : ℕ) := Fin t × Fin t × Fin t × Fin t × Fin t

/-- The six-vertex path with parameters `P = (i1, j1, l1, i2, l2)`. -/
def pathW {t : ℕ} (P : Par t) : Fin 6 → W t :=
  ![xl P.1 P.2.1, wl P.1, yl P.1 P.2.2.1, v, yr P.2.2.2.1 P.2.2.2.2, wr P.2.2.2.1]

/-- Its vertex set. -/
def S {t : ℕ} (P : Par t) : Finset (W t) :=
  {xl P.1 P.2.1, wl P.1, yl P.1 P.2.2.1, v, yr P.2.2.2.1 P.2.2.2.2, wr P.2.2.2.1}

lemma image_path {t : ℕ} (P : Par t) : Finset.univ.image (pathW P) = S P := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [pathW]
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, by simp [pathW, h]⟩
    · exact ⟨1, by simp [pathW, h]⟩
    · exact ⟨2, by simp [pathW, h]⟩
    · exact ⟨3, by simp [pathW, h]⟩
    · exact ⟨4, by simp [pathW, h]⟩
    · exact ⟨5, by simp [pathW, h]⟩

lemma path_inj {t : ℕ} (P : Par t) : Function.Injective (pathW P) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pathW]

lemma path_adj {t : ℕ} (P : Par t) (i : ℕ) (h : i + 1 < 6) :
    (H t).Adj (pathW P ⟨i, Nat.lt_of_succ_lt h⟩) (pathW P ⟨i + 1, h⟩) := by
  have : i < 5 := by omega
  interval_cases i <;> simp [pathW, H, SimpleGraph.fromRel_adj, R]

lemma four_pairs {t : ℕ} (P : Par t) (Q : Finset (W t)) (hQ : Q ⊆ S P) (hc : Q.card = 4) :
    (xl P.1 P.2.1 ∈ Q ∧ yl P.1 P.2.2.1 ∈ Q) ∨ (xl P.1 P.2.1 ∈ Q ∧ yr P.2.2.2.1 P.2.2.2.2 ∈ Q) ∨
    (xl P.1 P.2.1 ∈ Q ∧ wr P.2.2.2.1 ∈ Q) ∨ (yl P.1 P.2.2.1 ∈ Q ∧ yr P.2.2.2.1 P.2.2.2.2 ∈ Q) ∨
    (yl P.1 P.2.2.1 ∈ Q ∧ wr P.2.2.2.1 ∈ Q) ∨ (yr P.2.2.2.1 P.2.2.2.2 ∈ Q ∧ wl P.1 ∈ Q) := by
  obtain ⟨i1, j1, l1, i2, l2⟩ := P
  simp only at hQ ⊢
  by_contra hno
  simp only [not_or, not_and] at hno
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hno
  have mem : ∀ q ∈ Q, q = xl i1 j1 ∨ q = wl i1 ∨ q = yl i1 l1 ∨ q = v ∨ q = yr i2 l2 ∨
      q = wr i2 := by
    intro q hq
    have := hQ hq
    simpa [S] using this
  have card3 : ∀ a b c : W t, Q ⊆ {a, b, c} → False := by
    intro a b c h
    have h1 := Finset.card_le_card h
    have h2 : ({a, b, c} : Finset (W t)).card ≤ 3 := Finset.card_le_three
    omega
  by_cases hx : xl i1 j1 ∈ Q
  · apply card3 (xl i1 j1) (wl i1) v
    intro q hq
    rcases mem q hq with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hq (n1 hx)
    · simp
    · exact absurd hq (n2 hx)
    · exact absurd hq (n3 hx)
  · by_cases hy : yl i1 l1 ∈ Q
    · apply card3 (wl i1) (yl i1 l1) v
      intro q hq
      rcases mem q hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hq hx
      · simp
      · simp
      · simp
      · exact absurd hq (n4 hy)
      · exact absurd hq (n5 hy)
    · by_cases hyr : yr i2 l2 ∈ Q
      · apply card3 (yr i2 l2) v (wr i2)
        intro q hq
        rcases mem q hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hq hx
        · exact absurd hq (n6 hyr)
        · exact absurd hq hy
        · simp
        · simp
        · simp
      · apply card3 (wl i1) v (wr i2)
        intro q hq
        rcases mem q hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hq hx
        · simp
        · exact absurd hq hy
        · simp
        · exact absurd hq hyr
        · simp

lemma fiber_le_of {t : ℕ} (Q : Finset (W t)) (g : Fin t × Fin t → Par t)
    (hg : ∀ P, Q ⊆ S P → ∃ u, g u = P) :
    (Finset.univ.filter (fun P => Q ⊆ S P)).card ≤ t * t := by
  have hsub : Finset.univ.filter (fun P => Q ⊆ S P) ⊆ Finset.univ.image g := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨u, hu⟩ := hg P hP
    exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
  calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin t × Fin t)).card := Finset.card_image_le
    _ = t * t := by simp

lemma fiber_le {t : ℕ} (Q : Finset (W t)) (hc : Q.card = 4) :
    (Finset.univ.filter (fun P => Q ⊆ S P)).card ≤ t * t := by
  by_cases hne : (Finset.univ.filter (fun P => Q ⊆ S P)).Nonempty
  · obtain ⟨P0, hP0⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP0
    obtain ⟨a, j, l, b, l'⟩ := P0
    rcases four_pairs _ Q hP0 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩
    · refine fiber_le_of Q (fun u => (a, j, l, u.1, u.2)) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      obtain ⟨-, rfl⟩ := m2
      exact ⟨(i2, l2), rfl⟩
    · refine fiber_le_of Q (fun u => (a, j, u.1, b, l')) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      obtain ⟨rfl, rfl⟩ := m2
      exact ⟨(l1, l1), rfl⟩
    · refine fiber_le_of Q (fun u => (a, j, u.1, b, u.2)) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      subst m2
      exact ⟨(l1, l2), rfl⟩
    · refine fiber_le_of Q (fun u => (a, u.1, l, b, l')) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      obtain ⟨rfl, rfl⟩ := m2
      exact ⟨(j1, j1), rfl⟩
    · refine fiber_le_of Q (fun u => (a, u.1, l, b, u.2)) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      subst m2
      exact ⟨(j1, l2), rfl⟩
    · refine fiber_le_of Q (fun u => (a, u.1, u.2, b, l')) ?_
      rintro ⟨i1, j1, l1, i2, l2⟩ hP
      have m1 := hP h1; have m2 := hP h2
      simp [S] at m1 m2
      obtain ⟨rfl, rfl⟩ := m1
      subst m2
      exact ⟨(j1, l1), rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp


lemma card_lower (t : ℕ) : t ≤ Fintype.card (W t) := by
  have h := Fintype.card_le_of_injective (fun a : Fin t => (W.wl a : W t))
    (fun a b h => by simpa using h)
  simpa using h

/-- An injective code used to bound the number of vertices. -/
def code {t : ℕ} : W t → Option (Fin 5 × Fin t × Fin t)
  | W.v => none
  | W.wl a => some (0, a, a)
  | W.wr b => some (1, b, b)
  | W.yl a l => some (2, a, l)
  | W.yr b l => some (3, b, l)
  | W.xl a j => some (4, a, j)

lemma card_upper (t : ℕ) : Fintype.card (W t) ≤ 5 * (t * t) + 1 := by
  have hinj : Function.Injective (code : W t → Option (Fin 5 × Fin t × Fin t)) := by
    intro x y h
    cases x <;> cases y <;> simp_all [code]
  have h := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_option, Fintype.card_prod, mul_assoc] using h

end OMA.MO325977

open OMA.MO325977 in
theorem OMA.solution : type_of% @OMA.S_mo_325977.main := by
  intro Hyp
  obtain ⟨C, N, hCN⟩ := Hyp 4 (by norm_num)
  set t := N + 6 * C + 1 with ht
  have htpos : 0 < t := by omega
  set n := Fintype.card (W t) with hn
  let e : W t ≃ Fin n := Fintype.equivFin (W t)
  have hnN : N ≤ n := le_trans (by omega) (card_lower t)
  have hnU : n ≤ 6 * (t * t) := by
    have := card_upper t
    have : 1 ≤ t * t := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  let G : SimpleGraph (Fin n) := (H t).comap e.symm
  have hG : ∀ u w, G.Adj u w ↔ (H t).Adj (e.symm u) (e.symm w) := fun u w => Iff.rfl
  have hplanar : OMA.S_mo_325977.IsPlanar G := by
    refine ⟨fun u => pos (e.symm u), pos_inj.comp e.symm.injective, ?_, ?_⟩
    · intro u w x h
      exact H_vertex _ _ _ ((hG u w).1 h)
    · intro u w a b h h' hne
      refine H_disj _ _ _ _ ((hG u w).1 h) ((hG a b).1 h') ?_
      intro hc
      apply hne
      have := congrArg (Sym2.map e) hc
      simpa using this
  obtain ⟨F, hFcard, hFk, hFcov⟩ := hCN n hnN G hplanar
  have hpath : ∀ P : Par t, OMA.S_mo_325977.IsVertexPath G (fun k : Fin 6 => e (pathW P k)) := by
    intro P
    refine ⟨e.injective.comp (path_inj P), ?_⟩
    intro i h
    rw [hG]
    simpa using path_adj P i h
  have hcov : ∀ P : Par t, ∃ Q ∈ F, Q.image e.symm ⊆ S P := by
    intro P
    obtain ⟨Q, hQ, hsub⟩ := hFcov (fun k : Fin 6 => e (pathW P k)) (hpath P)
    refine ⟨Q, hQ, ?_⟩
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hsub hq')
    rw [← image_path]
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [← hk]; simp⟩
  have hunion : (Finset.univ : Finset (Par t)) ⊆
      F.biUnion (fun Q => Finset.univ.filter (fun P => Q.image e.symm ⊆ S P)) := by
    intro P _
    obtain ⟨Q, hQ, hs⟩ := hcov P
    exact Finset.mem_biUnion.2 ⟨Q, hQ, by simpa using hs⟩
  have hcount : t * (t * (t * (t * t))) ≤ F.card * (t * t) := by
    have h1 := Finset.card_le_card hunion
    have h2 := Finset.card_biUnion_le (s := F)
      (t := fun Q => Finset.univ.filter (fun P => Q.image e.symm ⊆ S P))
    have h3 : ∀ Q ∈ F, (Finset.univ.filter (fun P => Q.image e.symm ⊆ S P)).card ≤ t * t := by
      intro Q hQ
      apply fiber_le
      rw [Finset.card_image_of_injective _ e.symm.injective]
      exact hFk Q hQ
    have h4 := Finset.sum_le_card_nsmul F _ (t * t) h3
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h1 h4
    omega
  have hF : F.card * (t * t) ≤ 6 * C * (t * t) * (t * t) := by
    have : F.card ≤ C * n := hFcard
    have : F.card ≤ 6 * C * (t * t) := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have hfin : (t * t * t) * t * t ≤ (t * t * t) * (6 * C) * t := by nlinarith
  have hpos : 0 < t * t * t := by positivity
  have h5 : t * t ≤ (6 * C) * t := by
    have := Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using hfin) hpos
    simpa [mul_assoc] using this
  have h6 : t ≤ 6 * C := Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using h5) htpos
  omega
