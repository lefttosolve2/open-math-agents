import OMAStatements.S_oeis_a308359

/-!
# Proof of OEIS A308359 for width w = n - 2

We prove that for all n >= 5, the number T(n, n - 2) of normalized fixed
n-ominoes of bounding-box width w = n - 2 equals 8*n^2 - 51*n + 86.

## Strategy
1. Every column x in {0, ..., w - 1} of S in polySet (w + 2) w is nonempty,
   and the column sizes sum to w + 2. Thus either:
   - Profile 1: one column i has size 3 and all others have size 1,
   - Profile 2a: two non-adjacent columns i + 1 < j have size 2 and all others have size 1,
   - Profile 2b: two adjacent columns i, i + 1 have size 2 and all others have size 1.
2. Using a general cut lemma on 4-connectedness, every column in all three profiles
   is a contiguous vertical interval, consecutive columns share a y-coordinate,
   and every 1-cell column adjacent to another 1-cell column has the same y-coordinate.
3. We construct an explicit finite parameter type Param w as the disjoint union
   of the three profiles, define a bijection toPoly : Param w -> polySet (w + 2) w,
   and compute Fintype.card (Param w) = 8*w^2 - 19*w + 16 = 8*n^2 - 51*n + 86.
-/

namespace OMA.S_oeis_a308359

section

/-- Reachability inside a finite set of cells via 4-adjacency. -/
private def Reach (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ S ∧ Adj a b) p q

private lemma adj_symm {a b : ℤ × ℤ} (h : Adj a b) : Adj b a := by
  unfold Adj at h ⊢
  rw [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2]
  exact h

private lemma adj_cases {a b : ℤ × ℤ} (h : Adj a b) :
    (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨
    (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  unfold Adj at h
  rcases abs_cases (a.1 - b.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (a.2 - b.2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

private lemma reach_mem_right {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S) (h : Reach S p q) :
    q ∈ S := by
  induction h with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.1

/-- Cut lemma: any path from a cell satisfying P to one not satisfying P crosses an edge. -/
private lemma reach_cut {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (P : ℤ × ℤ → Prop)
    (hp : p ∈ S) (hPp : P p) (hPq : ¬ P q) (h : Reach S p q) :
    ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b ∧ Adj a b := by
  induction h with
  | refl => exact absurd hPp hPq
  | tail hab hbc ih =>
    rename_i b c
    by_cases hPb : P b
    · exact ⟨b, reach_mem_right hp hab, c, hbc.1, hPb, hPq, hbc.2⟩
    · exact ih hPb

private lemma reach_trans {S : Finset (ℤ × ℤ)} {a b c : ℤ × ℤ}
    (h1 : Reach S a b) (h2 : Reach S b c) : Reach S a c :=
  Relation.ReflTransGen.trans h1 h2

private lemma reach_single {S : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (hb : b ∈ S) (hadj : Adj a b) : Reach S a b :=
  Relation.ReflTransGen.single ⟨hb, hadj⟩

/-- Column x of S, as the finset of y-coordinates of cells with first coordinate x. -/
private def col (S : Finset (ℤ × ℤ)) (x : ℕ) : Finset ℤ :=
  (S.filter (fun p => p.1 = (x : ℤ))).image Prod.snd

private lemma mem_col {S : Finset (ℤ × ℤ)} {x : ℕ} {y : ℤ} :
    y ∈ col S x ↔ ((x : ℤ), y) ∈ S := by
  simp only [col, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, ha⟩, rfl⟩
    rwa [← ha]
  · intro h
    exact ⟨(x : ℤ), y, ⟨h, rfl⟩, rfl⟩

private lemma mem_col_of_fst {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} {x : ℕ}
    (hp : p ∈ S) (hx : p.1 = (x : ℤ)) : p.2 ∈ col S x :=
  mem_col.mpr (by rwa [← hx, Prod.mk.eta])

private lemma col_card_eq_filter_card (S : Finset (ℤ × ℤ)) (x : ℕ) :
    (col S x).card = (S.filter (fun p => p.1 = (x : ℤ))).card := by
  unfold col
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) hpq

private lemma sum_col_card {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w) :
    ∑ x ∈ Finset.range w, (col S x).card = n := by
  rcases hS with ⟨hcard, hnonneg, _, _, _, hlt, _⟩
  rw [← hcard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range w) : Set ℕ)
      (fun x => S.filter (fun p => p.1 = (x : ℤ))) := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [Finset.mem_filter] at hpx hpy
    apply hxy
    omega
  have hunion : (Finset.range w).biUnion (fun x => S.filter (fun p => p.1 = (x : ℤ))) = S := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      have h1 := (hnonneg p hp).1
      have h2 := hlt p hp
      exact ⟨p.1.toNat, by omega, hp, by omega⟩
  conv_rhs => rw [← hunion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro x _
  exact col_card_eq_filter_card S x

private lemma col_nonempty {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {x : ℕ} (hx : x < w) : (col S x).Nonempty := by
  rcases hS with ⟨_, _, ⟨p0, hp0, hp0x⟩, _, hconn, _, ⟨pw, hpw, hpwx⟩⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨p0.2, mem_col_of_fst hp0 hp0x⟩
  · have hcut := reach_cut (fun p => p.1 < (x : ℤ)) hp0 (by omega) (by omega)
      (hconn p0 hp0 pw hpw)
    rcases hcut with ⟨a, _, b, hb, ha, hb', hadj⟩
    have hcases := adj_cases hadj
    have hbx : b.1 = (x : ℤ) := by omega
    exact ⟨b.2, mem_col_of_fst hb hbx⟩

private lemma col_card_pos {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {x : ℕ} (hx : x < w) : 1 ≤ (col S x).card :=
  Finset.card_pos.mpr (col_nonempty hS hx)

private lemma adj_col_inter_nonempty {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {x : ℕ} (hx : x + 1 < w) : ∃ y, y ∈ col S x ∧ y ∈ col S (x + 1) := by
  rcases hS with ⟨_, _, ⟨p0, hp0, hp0x⟩, _, hconn, _, ⟨pw, hpw, hpwx⟩⟩
  have hcut := reach_cut (fun p => p.1 ≤ (x : ℤ)) hp0 (by omega) (by omega)
    (hconn p0 hp0 pw hpw)
  rcases hcut with ⟨a, ha, b, hb, ha1, hb1, hadj⟩
  have hcases := adj_cases hadj
  have hax : a.1 = (x : ℤ) := by omega
  have hbx : b.1 = ((x + 1 : ℕ) : ℤ) := by omega
  have hab2 : a.2 = b.2 := by omega
  exact ⟨a.2, mem_col_of_fst ha hax, by rw [hab2]; exact mem_col_of_fst hb hbx⟩

/-- No-gap lemma for a single column surrounded by columns of size at most 1. -/
private lemma col_no_gap {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {x : ℕ}
    (hL : 0 < x → (col S (x - 1)).card ≤ 1)
    (hR : x + 1 < w → (col S (x + 1)).card ≤ 1)
    {a b : ℤ} (ha : a ∈ col S x) (hb : b ∈ col S x)
    (hgap : ∀ c ∈ col S x, c ≤ a ∨ b ≤ c) : ¬ (a + 1 < b) := by
  intro hab
  rcases hS with ⟨_, hnonneg, _, _, hconn, hlt, _⟩
  let P : ℤ × ℤ → Prop := fun p =>
    if p.1 = (x : ℤ) then p.2 ≤ a
    else if p.1 < (x : ℤ) then ∃ y ∈ col S (x - 1), y ≤ a
    else ∃ y ∈ col S (x + 1), y ≤ a
  have hpa : ((x : ℤ), a) ∈ S := mem_col.mp ha
  have hpb : ((x : ℤ), b) ∈ S := mem_col.mp hb
  have hPa : P ((x : ℤ), a) := by simp [P]
  have hPb : ¬ P ((x : ℤ), b) := by simp [P]; omega
  have hcut := reach_cut P hpa hPa hPb (hconn _ hpa _ hpb)
  rcases hcut with ⟨u, hu, v, hv, hPu, hPv, hadj⟩
  have hcases := adj_cases hadj
  have hu0 := (hnonneg u hu).1
  have hv0 := (hnonneg v hv).1
  have huw := hlt u hu
  have hvw := hlt v hv
  by_cases hux : u.1 = (x : ℤ)
  · by_cases hvx : v.1 = (x : ℤ)
    · simp only [P, hux, hvx, ↓reduceIte] at hPu hPv
      have hv_col : v.2 ∈ col S x := mem_col_of_fst hv hvx
      rcases hgap v.2 hv_col with hle | hge
      · exact hPv hle
      · omega
    · by_cases hvlt : v.1 < (x : ℤ)
      · have hv1 : v.1 = ((x - 1 : ℕ) : ℤ) := by omega
        have huv2 : u.2 = v.2 := by omega
        simp only [P, hux, ↓reduceIte] at hPu
        simp only [P, hvx, hvlt, ↓reduceIte] at hPv
        exact hPv ⟨v.2, mem_col_of_fst hv hv1, by omega⟩
      · have hv1 : v.1 = ((x + 1 : ℕ) : ℤ) := by omega
        have huv2 : u.2 = v.2 := by omega
        simp only [P, hux, ↓reduceIte] at hPu
        simp only [P, hvx, hvlt, ↓reduceIte] at hPv
        exact hPv ⟨v.2, mem_col_of_fst hv hv1, by omega⟩
  · by_cases hult : u.1 < (x : ℤ)
    · by_cases hvx : v.1 = (x : ℤ)
      · have hu1 : u.1 = ((x - 1 : ℕ) : ℤ) := by omega
        have huv2 : u.2 = v.2 := by omega
        have hxpos : 0 < x := by omega
        simp only [P, hux, hult, ↓reduceIte] at hPu
        simp only [P, hvx, ↓reduceIte] at hPv
        rcases hPu with ⟨y, hy, hya⟩
        have hu_col : u.2 ∈ col S (x - 1) := mem_col_of_fst hu hu1
        have hyeq : y = u.2 := Finset.card_le_one.mp (hL hxpos) y hy u.2 hu_col
        omega
      · have hvlt : v.1 < (x : ℤ) := by omega
        simp only [P, hux, hult, hvx, hvlt, ↓reduceIte] at hPu hPv
        exact hPv hPu
    · by_cases hvx : v.1 = (x : ℤ)
      · have hu1 : u.1 = ((x + 1 : ℕ) : ℤ) := by omega
        have huv2 : u.2 = v.2 := by omega
        have hxlt : x + 1 < w := by omega
        simp only [P, hux, hult, ↓reduceIte] at hPu
        simp only [P, hvx, ↓reduceIte] at hPv
        rcases hPu with ⟨y, hy, hya⟩
        have hu_col : u.2 ∈ col S (x + 1) := mem_col_of_fst hu hu1
        have hyeq : y = u.2 := Finset.card_le_one.mp (hR hxlt) y hy u.2 hu_col
        omega
      · have hvlt : ¬ (v.1 < (x : ℤ)) := by omega
        simp only [P, hux, hult, hvx, hvlt, ↓reduceIte] at hPu hPv
        exact hPv hPu

/-- Helper: if a 2-element finset has no gap, it is {y, y + 1}. -/
private lemma col_card_two_eq {C : Finset ℤ} (hcard : C.card = 2)
    (hng : ∀ a ∈ C, ∀ b ∈ C, (∀ c ∈ C, c ≤ a ∨ b ≤ c) → ¬ (a + 1 < b)) :
    ∃ y : ℤ, C = {y, y + 1} := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 : ¬ (a + 1 < b) := hng a (by simp) b (by simp) (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> omega)
    exact ⟨a, by ext z; simp; omega⟩
  · have h1 : ¬ (b + 1 < a) := hng b (by simp) a (by simp) (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> omega)
    exact ⟨b, by ext z; simp; omega⟩

/-- Helper: if a 3-element finset has no gap, it is {y, y + 1, y + 2}. -/
private lemma col_card_three_eq {C : Finset ℤ} (hcard : C.card = 3)
    (hng : ∀ a ∈ C, ∀ b ∈ C, (∀ c ∈ C, c ≤ a ∨ b ≤ c) → ¬ (a + 1 < b)) :
    ∃ y : ℤ, C = {y, y + 1, y + 2} := by
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsort : ∃ x1 x2 x3 : ℤ, x1 < x2 ∧ x2 < x3 ∧ ({a, b, c} : Finset ℤ) = {x1, x2, x3} := by
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact ⟨a, b, c, h1, h2, rfl⟩
      · by_cases h3 : a < c
        · exact ⟨a, c, b, h3, by omega, by ext z; simp; tauto⟩
        · exact ⟨c, a, b, by omega, h1, by ext z; simp; tauto⟩
    · by_cases h2 : a < c
      · exact ⟨b, a, c, by omega, h2, by ext z; simp; tauto⟩
      · by_cases h3 : b < c
        · exact ⟨b, c, a, h3, by omega, by ext z; simp; tauto⟩
        · exact ⟨c, b, a, by omega, by omega, by ext z; simp; tauto⟩
  rcases hsort with ⟨x1, x2, x3, h12, h23, heq⟩
  rw [heq] at hng ⊢
  have hng1 : ¬ (x1 + 1 < x2) := hng x1 (by simp) x2 (by simp) (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega)
  have hng2 : ¬ (x2 + 1 < x3) := hng x2 (by simp) x3 (by simp) (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega)
  exact ⟨x1, by ext z; simp; omega⟩

/-- No-gap lemma for a pair of adjacent 2-cell columns surrounded by <= 1-cell columns. -/
private lemma adj_pair_no_gap {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {i : ℕ}
    (hc1 : (col S i).card = 2) (hc2 : (col S (i + 1)).card = 2)
    (hL : 0 < i → (col S (i - 1)).card ≤ 1)
    (hR : i + 2 < w → (col S (i + 2)).card ≤ 1) :
    (∃ y1 : ℤ, col S i = {y1, y1 + 1}) ∧ (∃ y2 : ℤ, col S (i + 1) = {y2, y2 + 1}) := by
  have hex2 : ∀ {C : Finset ℤ}, C.card = 2 → ∃ u v : ℤ, u < v ∧ C = {u, v} := by
    intro C hC
    rcases Finset.card_eq_two.mp hC with ⟨u, v, huv, rfl⟩
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, by ext z; simp; tauto⟩
  rcases hex2 hc1 with ⟨a, b, hab, hcol1⟩
  rcases hex2 hc2 with ⟨c, d, hcd, hcol2⟩
  have hcut_pair : ∀ (A : ℤ × ℤ → Prop) (p q : ℤ × ℤ),
      p ∈ S → q ∈ S → (p.1 = (i : ℤ) ∨ p.1 = ((i + 1 : ℕ) : ℤ)) →
      (q.1 = (i : ℤ) ∨ q.1 = ((i + 1 : ℕ) : ℤ)) →
      A p → ¬ A q →
      (∀ u ∈ S, ∀ v ∈ S,
        (u.1 = (i : ℤ) ∨ u.1 = ((i + 1 : ℕ) : ℤ)) →
        (v.1 = (i : ℤ) ∨ v.1 = ((i + 1 : ℕ) : ℤ)) →
        Adj u v → A u → A v) → False := by
    intro A p q hp hq hp1 hq1 hAp hAq hclosed
    rcases hS with ⟨_, hnonneg, _, _, hconn, hlt, _⟩
    let P : ℤ × ℤ → Prop := fun z =>
      if z.1 = (i : ℤ) ∨ z.1 = ((i + 1 : ℕ) : ℤ) then A z
      else if z.1 < (i : ℤ) then ∃ y ∈ col S (i - 1), A ((i : ℤ), y)
      else ∃ y ∈ col S (i + 2), A (((i + 1 : ℕ) : ℤ), y)
    have hPp : P p := by simp only [P, hp1, ↓reduceIte, hAp]
    have hPq : ¬ P q := by simp only [P, hq1, ↓reduceIte, hAq, not_false_eq_true]
    rcases reach_cut P hp hPp hPq (hconn p hp q hq) with ⟨u, hu, v, hv, hPu, hPv, hadj⟩
    have hcases := adj_cases hadj
    have hu0 := (hnonneg u hu).1
    have hv0 := (hnonneg v hv).1
    have huw := hlt u hu
    have hvw := hlt v hv
    by_cases huM : u.1 = (i : ℤ) ∨ u.1 = ((i + 1 : ℕ) : ℤ)
    · by_cases hvM : v.1 = (i : ℤ) ∨ v.1 = ((i + 1 : ℕ) : ℤ)
      · simp only [P, huM, hvM, ↓reduceIte] at hPu hPv
        exact hPv (hclosed u hu v hv huM hvM hadj hPu)
      · by_cases hvlt : v.1 < (i : ℤ)
        · have hv1 : v.1 = ((i - 1 : ℕ) : ℤ) := by omega
          have hu1 : u.1 = (i : ℤ) := by omega
          have huv2 : u.2 = v.2 := by omega
          simp only [P, huM, ↓reduceIte] at hPu
          simp only [P, hvM, hvlt, ↓reduceIte] at hPv
          have hu_eq : u = ((i : ℤ), v.2) := Prod.ext hu1 huv2
          exact hPv ⟨v.2, mem_col_of_fst hv hv1, by rwa [← hu_eq]⟩
        · have hv1 : v.1 = ((i + 2 : ℕ) : ℤ) := by omega
          have hu1 : u.1 = ((i + 1 : ℕ) : ℤ) := by omega
          have huv2 : u.2 = v.2 := by omega
          simp only [P, huM, ↓reduceIte] at hPu
          simp only [P, hvM, hvlt, ↓reduceIte] at hPv
          have hu_eq : u = (((i + 1 : ℕ) : ℤ), v.2) := Prod.ext hu1 huv2
          exact hPv ⟨v.2, mem_col_of_fst hv hv1, by rwa [← hu_eq]⟩
    · by_cases hult : u.1 < (i : ℤ)
      · by_cases hvM : v.1 = (i : ℤ) ∨ v.1 = ((i + 1 : ℕ) : ℤ)
        · have hu1 : u.1 = ((i - 1 : ℕ) : ℤ) := by omega
          have hv1 : v.1 = (i : ℤ) := by omega
          have huv2 : u.2 = v.2 := by omega
          have hipos : 0 < i := by omega
          simp only [P, huM, hult, ↓reduceIte] at hPu
          simp only [P, hvM, ↓reduceIte] at hPv
          rcases hPu with ⟨y, hy, hAy⟩
          have hu_col : u.2 ∈ col S (i - 1) := mem_col_of_fst hu hu1
          have hyeq : y = u.2 := Finset.card_le_one.mp (hL hipos) y hy u.2 hu_col
          have hv_eq : ((i : ℤ), y) = v := Prod.ext hv1.symm (by omega)
          exact hPv (by rwa [← hv_eq])
        · have hvlt : v.1 < (i : ℤ) := by omega
          simp only [P, huM, hult, hvM, hvlt, ↓reduceIte] at hPu hPv
          exact hPv hPu
      · by_cases hvM : v.1 = (i : ℤ) ∨ v.1 = ((i + 1 : ℕ) : ℤ)
        · have hu1 : u.1 = ((i + 2 : ℕ) : ℤ) := by omega
          have hv1 : v.1 = ((i + 1 : ℕ) : ℤ) := by omega
          have huv2 : u.2 = v.2 := by omega
          have hilt : i + 2 < w := by omega
          simp only [P, huM, hult, ↓reduceIte] at hPu
          simp only [P, hvM, ↓reduceIte] at hPv
          rcases hPu with ⟨y, hy, hAy⟩
          have hu_col : u.2 ∈ col S (i + 2) := mem_col_of_fst hu hu1
          have hyeq : y = u.2 := Finset.card_le_one.mp (hR hilt) y hy u.2 hu_col
          have hv_eq : (((i + 1 : ℕ) : ℤ), y) = v := Prod.ext hv1.symm (by omega)
          exact hPv (by rwa [← hv_eq])
        · have hvlt : ¬ (v.1 < (i : ℤ)) := by omega
          simp only [P, huM, hult, hvM, hvlt, ↓reduceIte] at hPu hPv
          exact hPv hPu
  have haS : ((i : ℤ), a) ∈ S := mem_col.mp (by rw [hcol1]; simp)
  have hbS : ((i : ℤ), b) ∈ S := mem_col.mp (by rw [hcol1]; simp)
  have hcS : (((i + 1 : ℕ) : ℤ), c) ∈ S := mem_col.mp (by rw [hcol2]; simp)
  have hdS : (((i + 1 : ℕ) : ℤ), d) ∈ S := mem_col.mp (by rw [hcol2]; simp)
  have hmem_col1 : ∀ u ∈ S, u.1 = (i : ℤ) → u.2 = a ∨ u.2 = b := by
    intro u hu hu1
    have : u.2 ∈ col S i := mem_col_of_fst hu hu1
    rw [hcol1] at this; simpa using this
  have hmem_col2 : ∀ u ∈ S, u.1 = ((i + 1 : ℕ) : ℤ) → u.2 = c ∨ u.2 = d := by
    intro u hu hu1
    have : u.2 ∈ col S (i + 1) := mem_col_of_fst hu hu1
    rw [hcol2] at this; simpa using this
  have hba : b = a + 1 := by
    by_contra hne
    have hgap : a + 1 < b := by omega
    by_cases hcd1 : c + 1 < d
    · apply hcut_pair (fun z => z.2 = a) ((i : ℤ), a) ((i : ℤ), b) haS hbS
        (Or.inl rfl) (Or.inl rfl) rfl (by omega)
      intro u hu v hv huM hvM hadj hAu
      have hcases := adj_cases hadj
      rcases huM with hu1 | hu1 <;> rcases hvM with hv1 | hv1
      · have := hmem_col1 v hv hv1; omega
      · omega
      · omega
      · have := hmem_col2 u hu hu1; have := hmem_col2 v hv hv1; omega
    · have hdc : d = c + 1 := by omega
      by_cases ha_in : a = c ∨ a = d
      · apply hcut_pair (fun z => z ≠ ((i : ℤ), b)) ((i : ℤ), a) ((i : ℤ), b) haS hbS
          (Or.inl rfl) (Or.inl rfl) (by intro h; simp at h; omega) (by simp)
        intro u hu v hv huM hvM hadj hAu hvb
        subst hvb
        have hcases := adj_cases hadj
        rcases huM with hu1 | hu1
        · have := hmem_col1 u hu hu1
          rcases this with h | h
          · omega
          · exact hAu (Prod.ext hu1 h)
        · have := hmem_col2 u hu hu1; omega
      · apply hcut_pair (fun z => z = ((i : ℤ), a)) ((i : ℤ), a) ((i : ℤ), b) haS hbS
          (Or.inl rfl) (Or.inl rfl) rfl (by intro h; simp at h; omega)
        intro u hu v hv huM hvM hadj hAu
        subst hAu
        have hcases := adj_cases hadj
        rcases hvM with hv1 | hv1
        · have := hmem_col1 v hv hv1; omega
        · have := hmem_col2 v hv hv1; omega
  have hdc : d = c + 1 := by
    by_contra hne
    have hgap : c + 1 < d := by omega
    by_cases hc_in : c = a ∨ c = b
    · apply hcut_pair (fun z => z ≠ (((i + 1 : ℕ) : ℤ), d)) (((i + 1 : ℕ) : ℤ), c)
        (((i + 1 : ℕ) : ℤ), d) hcS hdS (Or.inr rfl) (Or.inr rfl)
        (by intro h; simp at h; omega) (by simp)
      intro u hu v hv huM hvM hadj hAu hvd
      subst hvd
      have hcases := adj_cases hadj
      rcases huM with hu1 | hu1
      · have := hmem_col1 u hu hu1; omega
      · have := hmem_col2 u hu hu1
        rcases this with h | h
        · omega
        · exact hAu (Prod.ext hu1 h)
    · apply hcut_pair (fun z => z = (((i + 1 : ℕ) : ℤ), c)) (((i + 1 : ℕ) : ℤ), c)
        (((i + 1 : ℕ) : ℤ), d) hcS hdS (Or.inr rfl) (Or.inr rfl)
        rfl (by intro h; simp at h; omega)
      intro u hu v hv huM hvM hadj hAu
      subst hAu
      have hcases := adj_cases hadj
      rcases hvM with hv1 | hv1
      · have := hmem_col1 v hv hv1; omega
      · have := hmem_col2 v hv hv1; omega
  exact ⟨⟨a, by rw [hcol1, hba]⟩, ⟨c, by rw [hcol2, hdc]⟩⟩

/-- Pure arithmetic decomposition of a sum of positive naturals equal to w + 2. -/
private lemma sum_eq_add_two {w : ℕ} {f : ℕ → ℕ}
    (hpos : ∀ x < w, 1 ≤ f x) (hsum : ∑ x ∈ Finset.range w, f x = w + 2) :
    (∃ i < w, f i = 3 ∧ ∀ x < w, x ≠ i → f x = 1) ∨
    (∃ i < w, ∃ j < w, i < j ∧ f i = 2 ∧ f j = 2 ∧ ∀ x < w, x ≠ i → x ≠ j → f x = 1) := by
  have hgsum : ∑ x ∈ Finset.range w, (f x - 1) = 2 := by
    have h1 : ∑ x ∈ Finset.range w, (f x - 1 + 1) = ∑ x ∈ Finset.range w, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      have := hpos x (Finset.mem_range.mp hx)
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    omega
  by_cases h2 : ∃ i ∈ Finset.range w, 2 ≤ f i - 1
  · left
    rcases h2 with ⟨i, hi, hgi⟩
    have hsplit := Finset.add_sum_erase (Finset.range w) (fun x => f x - 1) hi
    rw [hgsum] at hsplit
    have hgi2 : f i - 1 = 2 := by omega
    have hrest : ∑ x ∈ (Finset.range w).erase i, (f x - 1) = 0 := by omega
    have hzero := Finset.sum_eq_zero_iff.mp hrest
    refine ⟨i, Finset.mem_range.mp hi, ?_, ?_⟩
    · have := hpos i (Finset.mem_range.mp hi); omega
    · intro x hx hxi
      have hgx : f x - 1 = 0 := hzero x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_range.mpr hx⟩)
      have := hpos x hx; omega
  · right
    push Not at h2
    have hex1 : ∃ i ∈ Finset.range w, f i - 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ x ∈ Finset.range w, (f x - 1) = 0 := Finset.sum_eq_zero hall
      omega
    rcases hex1 with ⟨i, hi, hgi0⟩
    have hgi1 : f i - 1 = 1 := by have := h2 i hi; omega
    have hsplit1 := Finset.add_sum_erase (Finset.range w) (fun x => f x - 1) hi
    rw [hgsum, hgi1] at hsplit1
    have hrest1 : ∑ x ∈ (Finset.range w).erase i, (f x - 1) = 1 := by omega
    have hex2 : ∃ j ∈ (Finset.range w).erase i, f j - 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ x ∈ (Finset.range w).erase i, (f x - 1) = 0 := Finset.sum_eq_zero hall
      omega
    rcases hex2 with ⟨j, hj, hgj0⟩
    have hjr : j ∈ Finset.range w := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hgj1 : f j - 1 = 1 := by have := h2 j hjr; omega
    have hsplit2 := Finset.add_sum_erase ((Finset.range w).erase i) (fun x => f x - 1) hj
    rw [hrest1, hgj1] at hsplit2
    have hrest2 : ∑ x ∈ ((Finset.range w).erase i).erase j, (f x - 1) = 0 := by omega
    have hzero := Finset.sum_eq_zero_iff.mp hrest2
    have hother : ∀ x < w, x ≠ i → x ≠ j → f x = 1 := by
      intro x hx hxi hxj
      have hgx : f x - 1 = 0 := hzero x (Finset.mem_erase.mpr ⟨hxj,
        Finset.mem_erase.mpr ⟨hxi, Finset.mem_range.mpr hx⟩⟩)
      have := hpos x hx; omega
    have hfi : f i = 2 := by have := hpos i (Finset.mem_range.mp hi); omega
    have hfj : f j = 2 := by have := hpos j (Finset.mem_range.mp hjr); omega
    rcases lt_or_gt_of_ne hji.symm with hlt | hgt
    · exact ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hjr, hlt, hfi, hfj, hother⟩
    · exact ⟨j, Finset.mem_range.mp hjr, i, Finset.mem_range.mp hi, hgt, hfj, hfi,
        fun x hx h1 h2 => hother x hx h2 h1⟩

/-- Vertical segment of length len at column x starting at y. -/
private def vseg (x : ℕ) (y : ℤ) (len : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range len).image (fun (k : ℕ) => ((x : ℤ), y + (k : ℤ)))

/-- Grid built from column bottoms and column heights. -/
private def mkGrid (w : ℕ) (bot : ℕ → ℤ) (ht : ℕ → ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range w).biUnion (fun x => vseg x (bot x) (ht x))

private lemma mem_vseg {x : ℕ} {y : ℤ} {len : ℕ} {p : ℤ × ℤ} :
    p ∈ vseg x y len ↔ p.1 = (x : ℤ) ∧ y ≤ p.2 ∧ p.2 < y + (len : ℤ) := by
  simp only [vseg, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(p.2 - y).toNat, by omega, Prod.ext (by omega) (by omega)⟩

private lemma mem_mkGrid {w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ} {p : ℤ × ℤ} :
    p ∈ mkGrid w bot ht ↔ ∃ x < w, p.1 = (x : ℤ) ∧ bot x ≤ p.2 ∧ p.2 < bot x + (ht x : ℤ) := by
  simp only [mkGrid, Finset.mem_biUnion, Finset.mem_range, mem_vseg]

private lemma col_mkGrid {w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ} {x : ℕ} (hx : x < w) :
    col (mkGrid w bot ht) x = (Finset.range (ht x)).image (fun (k : ℕ) => bot x + (k : ℤ)) := by
  ext y
  rw [mem_col, mem_mkGrid]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x', hx', hxx', h1, h2⟩
    have hxeq : x' = x := by omega
    rw [hxeq] at h1 h2
    exact ⟨(y - bot x).toNat, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨x, hx, rfl, by omega, by omega⟩

private lemma col_mkGrid_card {w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ} {x : ℕ} (hx : x < w) :
    (col (mkGrid w bot ht) x).card = ht x := by
  rw [col_mkGrid hx, Finset.card_image_of_injective]
  · exact Finset.card_range (ht x)
  · intro a b h; dsimp only at h; omega

private lemma col_mkGrid_min {w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ} {x : ℕ} (hx : x < w) (hpos : 0 < ht x) :
    (col (mkGrid w bot ht) x).min'
      (by rw [col_mkGrid hx]; exact ⟨bot x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, by simp⟩⟩) =
      bot x := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [col_mkGrid hx]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, by simp⟩
  · apply Finset.le_min'
    intro y hy
    rw [col_mkGrid hx, Finset.mem_image] at hy
    rcases hy with ⟨k, _, rfl⟩
    omega

private lemma card_mkGrid (w : ℕ) (bot : ℕ → ℤ) (ht : ℕ → ℕ) :
    (mkGrid w bot ht).card = ∑ x ∈ Finset.range w, ht x := by
  unfold mkGrid
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    unfold vseg
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (ht x)
    · intro a b h; simp at h; omega
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    rw [mem_vseg] at hpx hpy
    apply hxy; omega

private lemma vseg_reach_up {S : Finset (ℤ × ℤ)} {x : ℕ} {y1 y2 : ℤ}
    (hseg : ∀ y, y1 ≤ y → y ≤ y2 → ((x : ℤ), y) ∈ S) (hle : y1 ≤ y2) :
    Reach S ((x : ℤ), y1) ((x : ℤ), y2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, y2 = y1 + k := ⟨(y2 - y1).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    apply reach_trans (ih (fun y h1 h2 => hseg y h1 (by omega)) (by omega))
    apply reach_single (hseg (y1 + (k + 1 : ℕ)) (by omega) (by omega))
    unfold Adj; simp

private lemma vseg_reach_down {S : Finset (ℤ × ℤ)} {x : ℕ} {y1 y2 : ℤ}
    (hseg : ∀ y, y2 ≤ y → y ≤ y1 → ((x : ℤ), y) ∈ S) (hle : y2 ≤ y1) :
    Reach S ((x : ℤ), y1) ((x : ℤ), y2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, y1 = y2 + k := ⟨(y1 - y2).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : Reach S ((x : ℤ), y2 + (k + 1 : ℕ)) ((x : ℤ), y2 + (k : ℕ)) := by
      apply reach_single (hseg (y2 + (k : ℕ)) (by omega) (by omega))
      unfold Adj; simp
    exact reach_trans hstep (ih (fun y h1 h2 => hseg y h1 (by omega)) (by omega))

private lemma mkGrid_col_reach {w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ}
    {x : ℕ} (hx : x < w) {y1 y2 : ℤ}
    (h1 : bot x ≤ y1 ∧ y1 < bot x + ht x) (h2 : bot x ≤ y2 ∧ y2 < bot x + ht x) :
    Reach (mkGrid w bot ht) ((x : ℤ), y1) ((x : ℤ), y2) := by
  rcases le_total y1 y2 with hle | hle
  · exact vseg_reach_up (fun y ha hb => mem_mkGrid.mpr ⟨x, hx, rfl, by omega, by omega⟩) hle
  · exact vseg_reach_down (fun y ha hb => mem_mkGrid.mpr ⟨x, hx, rfl, by omega, by omega⟩) hle

private lemma mkGrid_mem_polySet {n w : ℕ} {bot : ℕ → ℤ} {ht : ℕ → ℕ}
    (hw : 1 ≤ w)
    (hsum : ∑ x ∈ Finset.range w, ht x = n)
    (hpos : ∀ x < w, 1 ≤ ht x)
    (hnonneg : ∀ x < w, 0 ≤ bot x)
    (hzero : ∃ x < w, bot x = 0)
    (hoverlap : ∀ x, x + 1 < w →
      ∃ y, bot x ≤ y ∧ y < bot x + ht x ∧ bot (x + 1) ≤ y ∧ y < bot (x + 1) + ht (x + 1)) :
    mkGrid w bot ht ∈ polySet n w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mkGrid, hsum]
  · intro p hp
    rcases mem_mkGrid.mp hp with ⟨x, hx, h1, h2, _⟩
    have := hnonneg x hx
    omega
  · refine ⟨(0, bot 0), mem_mkGrid.mpr ⟨0, by omega, rfl, le_refl _, ?_⟩, rfl⟩
    have := hpos 0 (by omega); omega
  · rcases hzero with ⟨x, hx, hbx⟩
    refine ⟨((x : ℤ), 0), mem_mkGrid.mpr ⟨x, hx, rfl, by omega, ?_⟩, rfl⟩
    have := hpos x hx; omega
  · have hbot_step : ∀ x, x + 1 < w →
        Reach (mkGrid w bot ht) ((x : ℤ), bot x) (((x + 1 : ℕ) : ℤ), bot (x + 1)) ∧
        Reach (mkGrid w bot ht) (((x + 1 : ℕ) : ℤ), bot (x + 1)) ((x : ℤ), bot x) := by
      intro x hx
      rcases hoverlap x hx with ⟨y, h1, h2, h3, h4⟩
      have hx1 : x < w := by omega
      have hx2 : x + 1 < w := hx
      have hpx := hpos x hx1
      have hpx2 := hpos (x + 1) hx2
      have hr1 : Reach (mkGrid w bot ht) ((x : ℤ), bot x) ((x : ℤ), y) :=
        mkGrid_col_reach hx1 ⟨le_refl _, by omega⟩ ⟨h1, h2⟩
      have hr2 : Reach (mkGrid w bot ht) ((x : ℤ), y) (((x + 1 : ℕ) : ℤ), y) :=
        reach_single (mem_mkGrid.mpr ⟨x + 1, hx2, rfl, h3, h4⟩) (by unfold Adj; simp)
      have hr3 : Reach (mkGrid w bot ht) (((x + 1 : ℕ) : ℤ), y) (((x + 1 : ℕ) : ℤ), bot (x + 1)) :=
        mkGrid_col_reach hx2 ⟨h3, h4⟩ ⟨le_refl _, by omega⟩
      have hl1 : Reach (mkGrid w bot ht) (((x + 1 : ℕ) : ℤ), bot (x + 1)) (((x + 1 : ℕ) : ℤ), y) :=
        mkGrid_col_reach hx2 ⟨le_refl _, by omega⟩ ⟨h3, h4⟩
      have hl2 : Reach (mkGrid w bot ht) (((x + 1 : ℕ) : ℤ), y) ((x : ℤ), y) :=
        reach_single (mem_mkGrid.mpr ⟨x, hx1, rfl, h1, h2⟩) (by unfold Adj; simp)
      have hl3 : Reach (mkGrid w bot ht) ((x : ℤ), y) ((x : ℤ), bot x) :=
        mkGrid_col_reach hx1 ⟨h1, h2⟩ ⟨le_refl _, by omega⟩
      exact ⟨reach_trans hr1 (reach_trans hr2 hr3), reach_trans hl1 (reach_trans hl2 hl3)⟩
    have hbot_reach_le : ∀ x1 x2, x1 ≤ x2 → x2 < w →
        Reach (mkGrid w bot ht) ((x1 : ℤ), bot x1) ((x2 : ℤ), bot x2) ∧
        Reach (mkGrid w bot ht) ((x2 : ℤ), bot x2) ((x1 : ℤ), bot x1) := by
      intro x1 x2 hle hx2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction k with
      | zero => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | succ k ih =>
        have hstep := hbot_step (x1 + k) (by omega)
        have hprev := ih (by omega) (by omega)
        exact ⟨reach_trans hprev.1 hstep.1, reach_trans hstep.2 hprev.2⟩
    intro p hp q hq
    rcases mem_mkGrid.mp hp with ⟨x1, hx1, hp1, hp2, hp3⟩
    rcases mem_mkGrid.mp hq with ⟨x2, hx2, hq1, hq2, hq3⟩
    have hpx1 := hpos x1 hx1
    have hpx2 := hpos x2 hx2
    have h1 : Reach (mkGrid w bot ht) p ((x1 : ℤ), bot x1) := by
      have : p = ((x1 : ℤ), p.2) := Prod.ext hp1 rfl
      rw [this]
      exact mkGrid_col_reach hx1 ⟨hp2, hp3⟩ ⟨le_refl _, by omega⟩
    have h3 : Reach (mkGrid w bot ht) ((x2 : ℤ), bot x2) q := by
      have : q = ((x2 : ℤ), q.2) := Prod.ext hq1 rfl
      rw [this]
      exact mkGrid_col_reach hx2 ⟨le_refl _, by omega⟩ ⟨hq2, hq3⟩
    have h2 : Reach (mkGrid w bot ht) ((x1 : ℤ), bot x1) ((x2 : ℤ), bot x2) := by
      rcases le_total x1 x2 with hle | hle
      · exact (hbot_reach_le x1 x2 hle hx2).1
      · exact (hbot_reach_le x2 x1 hle hx1).2
    exact reach_trans h1 (reach_trans h2 h3)
  · intro p hp
    rcases mem_mkGrid.mp hp with ⟨x, hx, h1, _, _⟩
    omega
  · refine ⟨(((w - 1 : ℕ) : ℤ), bot (w - 1)),
      mem_mkGrid.mpr ⟨w - 1, by omega, rfl, le_refl _, ?_⟩, by omega⟩
    have := hpos (w - 1) (by omega); omega

/-! ### Parameter types for the three profiles -/

/-- Profile 1: one column i of height 3, all others of height 1. -/
private abbrev P1 (w : ℕ) :=
  (i : Fin w) × Fin (if i.val = 0 then 1 else 3) × Fin (if i.val + 1 = w then 1 else 3)

/-- Profile 2a: two non-adjacent columns i + 1 < j of height 2, all others of height 1. -/
private abbrev P2a (w : ℕ) :=
  (i : Fin w) × (j : {j : Fin w // i.val + 1 < j.val}) ×
  Fin (if i.val = 0 then 1 else 2) × Fin 2 × Fin 2 ×
  Fin (if j.val.val + 1 = w then 1 else 2)

/-- Profile 2b: two adjacent columns i, i + 1 of height 2, all others of height 1. -/
private abbrev P2b (w : ℕ) :=
  (i : Fin (w - 1)) × Fin 3 × Fin (if i.val = 0 then 1 else 2) ×
  Fin (if i.val + 2 = w then 1 else 2)

/-- Combined finite parameter type for width w. -/
private inductive Param (w : ℕ) where
  | p1 : P1 w → Param w
  | p2a : P2a w → Param w
  | p2b : P2b w → Param w
  deriving DecidableEq

private instance (w : ℕ) : Fintype (Param w) :=
  Fintype.ofEquiv (P1 w ⊕ P2a w ⊕ P2b w)
    { toFun := fun
        | Sum.inl x => Param.p1 x
        | Sum.inr (Sum.inl x) => Param.p2a x
        | Sum.inr (Sum.inr x) => Param.p2b x
      invFun := fun
        | Param.p1 x => Sum.inl x
        | Param.p2a x => Sum.inr (Sum.inl x)
        | Param.p2b x => Sum.inr (Sum.inr x)
      left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
      right_inv := fun x => by rcases x with _ | _ | _ <;> rfl }

private lemma card_param (w : ℕ) :
    Fintype.card (Param w) = Fintype.card (P1 w) + Fintype.card (P2a w) + Fintype.card (P2b w) := by
  have h : Fintype.card (Param w) = Fintype.card (P1 w ⊕ P2a w ⊕ P2b w) := by
    apply Fintype.card_congr
    exact
      { toFun := fun
          | Param.p1 x => Sum.inl x
          | Param.p2a x => Sum.inr (Sum.inl x)
          | Param.p2b x => Sum.inr (Sum.inr x)
        invFun := fun
          | Sum.inl x => Param.p1 x
          | Sum.inr (Sum.inl x) => Param.p2a x
          | Sum.inr (Sum.inr x) => Param.p2b x
        left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
        right_inv := fun x => by rcases x with _ | _ | _ <;> rfl }
  rw [h, Fintype.card_sum, Fintype.card_sum]
  omega

/-! ### Cardinality formulas for P1, P2a, P2b -/

private lemma card_P1 {w : ℕ} (hw : 3 ≤ w) :
    (Fintype.card (P1 w) : ℤ) = 9 * (w : ℤ) - 12 := by
  have h1 : Fintype.card (P1 w) =
      ∑ i ∈ Finset.range w, (if i = 0 then 1 else 3) * (if i + 1 = w then 1 else 3) := by
    simp only [P1, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i => (if i = 0 then 1 else 3) * (if i + 1 = w then 1 else 3)) w
  rw [h1]
  have hsplit : ∑ i ∈ Finset.range w, (if i = 0 then 1 else 3) * (if i + 1 = w then 1 else 3) =
      3 + 3 + ∑ _i ∈ (Finset.range (w - 1)).erase 0, 9 := by
    have hlast : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hlast, Finset.sum_range_succ]
    have h0 : 0 ∈ Finset.range (w - 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hterm0 : (if 0 = 0 then 1 else 3) * (if 0 + 1 = w - 1 + 1 then 1 else 3) = 3 := by
      have : w - 1 ≠ 0 := by omega
      simp [this]
    have htermlast : (if w - 1 = 0 then 1 else 3) * (if w - 1 + 1 = w - 1 + 1 then 1 else 3) = 3 := by
      have : w - 1 ≠ 0 := by omega
      simp [this]
    rw [hterm0, htermlast]
    have hmid : ∑ x ∈ (Finset.range (w - 1)).erase 0,
        (if x = 0 then 1 else 3) * (if x + 1 = w - 1 + 1 then 1 else 3) =
        ∑ _x ∈ (Finset.range (w - 1)).erase 0, 9 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hxw : x ≠ w - 1 := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      simp [hx0, hxw]
    rw [hmid]; omega
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
    Finset.card_range, smul_eq_mul]
  omega

private lemma card_P2b {w : ℕ} (hw : 3 ≤ w) :
    (Fintype.card (P2b w) : ℤ) = 12 * (w : ℤ) - 24 := by
  have h1 : Fintype.card (P2b w) =
      ∑ i ∈ Finset.range (w - 1), 3 * ((if i = 0 then 1 else 2) * (if i + 2 = w then 1 else 2)) := by
    simp only [P2b, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range
      (fun i => 3 * ((if i = 0 then 1 else 2) * (if i + 2 = w then 1 else 2))) (w - 1)
  rw [h1]
  have hsplit : ∑ i ∈ Finset.range (w - 1),
        3 * ((if i = 0 then 1 else 2) * (if i + 2 = w then 1 else 2)) =
      6 + 6 + ∑ _i ∈ (Finset.range (w - 2)).erase 0, 12 := by
    have hlast : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [hlast, Finset.sum_range_succ]
    have h0 : 0 ∈ Finset.range (w - 2) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hterm0 : 3 * ((if 0 = 0 then 1 else 2) * (if 0 + 2 = w then 1 else 2)) = 6 := by
      have : 0 + 2 ≠ w := by omega
      simp [this]
    have htermlast : 3 * ((if w - 2 = 0 then 1 else 2) * (if w - 2 + 2 = w then 1 else 2)) = 6 := by
      have hne : w - 2 ≠ 0 := by omega
      have heq : w - 2 + 2 = w := by omega
      simp [hne, heq]
    rw [hterm0, htermlast]
    have hmid : ∑ x ∈ (Finset.range (w - 2)).erase 0,
        3 * ((if x = 0 then 1 else 2) * (if x + 2 = w then 1 else 2)) =
        ∑ _x ∈ (Finset.range (w - 2)).erase 0, 12 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hxw : x + 2 ≠ w := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      simp [hx0, hxw]
    rw [hmid]; omega
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
    Finset.card_range, smul_eq_mul]
  omega

private lemma card_P2a_eq_sum (w : ℕ) :
    Fintype.card (P2a w) =
      ∑ i ∈ Finset.range w, ∑ j ∈ (Finset.range w).filter (fun j => i + 1 < j),
        (if i = 0 then 1 else 2) * (2 * (2 * (if j + 1 = w then 1 else 2))) := by
  simp only [P2a, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ∑ j : {j : Fin w // i + 1 < j.val},
      (if i = 0 then 1 else 2) * (2 * (2 * (if j.val.val + 1 = w then 1 else 2))))]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_bij (fun (j : {j : Fin w // i + 1 < j.val}) _ => j.val.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.val.isLt, j.property⟩
  · intro a _ b _ h
    exact Subtype.ext (Fin.ext h)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨⟨b, hb.1⟩, hb.2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma sum_left_weight (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, (if i = 0 then 1 else 2) = 2 * m - 1 := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ i ∈ (Finset.range m).erase 0, (if i = 0 then 1 else 2) =
      ∑ _i ∈ (Finset.range m).erase 0, 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [hi0]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_range, smul_eq_mul]
  simp; omega

private lemma sum_P2a_eval {w : ℕ} (hw : 3 ≤ w) :
    ((∑ j ∈ Finset.range w,
      (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = w then 1 else 2))) : ℕ) : ℤ) =
    8 * (w : ℤ) ^ 2 - 40 * (w : ℤ) + 52 := by
  induction w, hw using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k,
        (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = k + 1 then 1 else 2))) =
        (∑ j ∈ Finset.range k,
          (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = k then 1 else 2)))) +
        (2 * (k - 2) - 1) * 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hprefix : ∑ j ∈ Finset.range m,
          (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = m + 1 + 1 then 1 else 2))) =
          ∑ j ∈ Finset.range m,
          (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = m + 1 then 1 else 2))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have h1 : j + 1 ≠ m + 1 + 1 := by omega
        have h2 : j + 1 ≠ m + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [hprefix]
      have hnot2 : ¬ (m < 2) := by omega
      have hne1 : m + 1 ≠ m + 1 + 1 := by omega
      have hsub : m + 1 - 2 = m - 1 := by omega
      simp only [hnot2, ↓reduceIte, hne1, hsub]
      omega
    rw [hsplit]
    have hknot2 : ¬ (k < 2) := by omega
    simp only [hknot2, ↓reduceIte]
    rw [Nat.cast_add, Nat.cast_add, ih]
    have h2k2 : ((2 * (k - 2) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 5 := by omega
    have h2k1 : ((2 * (k - 1) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 3 := by omega
    push_cast
    rw [h2k2, h2k1]
    ring

private lemma card_P2a {w : ℕ} (hw : 3 ≤ w) :
    (Fintype.card (P2a w) : ℤ) = 8 * (w : ℤ) ^ 2 - 40 * (w : ℤ) + 52 := by
  rw [card_P2a_eq_sum]
  have hswap :
      ∑ i ∈ Finset.range w, ∑ j ∈ (Finset.range w).filter (fun j => i + 1 < j),
        (if i = 0 then 1 else 2) * (2 * (2 * (if j + 1 = w then 1 else 2))) =
      ∑ j ∈ Finset.range w, ∑ i ∈ (Finset.range w).filter (fun i => i + 1 < j),
        (if i = 0 then 1 else 2) * (2 * (2 * (if j + 1 = w then 1 else 2))) := by
    trans (∑ p ∈ (Finset.range w ×ˢ Finset.range w).filter (fun p => p.1 + 1 < p.2),
      (if p.1 = 0 then 1 else 2) * (2 * (2 * (if p.2 + 1 = w then 1 else 2))))
    · rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
    · rw [Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ j ∈ Finset.range w,
      ∑ i ∈ (Finset.range w).filter (fun i => i + 1 < j),
        (if i = 0 then 1 else 2) * (2 * (2 * (if j + 1 = w then 1 else 2))) =
      (if j < 2 then 0 else (2 * (j - 1) - 1) * (4 * (if j + 1 = w then 1 else 2))) := by
    intro j hj
    have hjw : j < w := Finset.mem_range.mp hj
    by_cases hj2 : j < 2
    · have hempty : (Finset.range w).filter (fun i => i + 1 < j) = ∅ := by
        ext i; simp; omega
      rw [hempty]; simp [hj2]
    · have hfilt : (Finset.range w).filter (fun i => i + 1 < j) = Finset.range (j - 1) := by
        ext i; simp; omega
      rw [hfilt, ← Finset.sum_mul, sum_left_weight (j - 1) (by omega)]
      simp only [hj2, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl hinner]
  exact sum_P2a_eval hw

/-! ### Map from Param w to polySet (w + 2) w -/

private def p1Bot {w : ℕ} (p : P1 w) (x : ℕ) : ℤ :=
  if x < p.1.val then (p.2.1.val : ℤ)
  else if x = p.1.val then 0
  else (p.2.2.val : ℤ)

private def p1Ht {w : ℕ} (p : P1 w) (x : ℕ) : ℕ :=
  if x = p.1.val then 3 else 1

private def p2aBot {w : ℕ} : P2a w → ℕ → ℤ
  | ⟨i, ⟨j, _⟩, a, c, d, b⟩, x =>
    if x < i.val then max (c.val : ℤ) (d.val : ℤ) - (c.val : ℤ) + (a.val : ℤ)
    else if x = i.val then max (c.val : ℤ) (d.val : ℤ) - (c.val : ℤ)
    else if x < j.val then max (c.val : ℤ) (d.val : ℤ)
    else if x = j.val then max (c.val : ℤ) (d.val : ℤ) - (d.val : ℤ)
    else max (c.val : ℤ) (d.val : ℤ) - (d.val : ℤ) + (b.val : ℤ)

private def p2aHt {w : ℕ} : P2a w → ℕ → ℕ
  | ⟨i, ⟨j, _⟩, _, _, _, _⟩, x => if x = i.val ∨ x = j.val then 2 else 1

private def p2bBot {w : ℕ} (p : P2b w) (x : ℕ) : ℤ :=
  if x < p.1.val then (if p.2.1.val = 0 then (1 : ℤ) else 0) + (p.2.2.1.val : ℤ)
  else if x = p.1.val then (if p.2.1.val = 0 then (1 : ℤ) else 0)
  else if x = p.1.val + 1 then (if p.2.1.val = 2 then (1 : ℤ) else 0)
  else (if p.2.1.val = 2 then (1 : ℤ) else 0) + (p.2.2.2.val : ℤ)

private def p2bHt {w : ℕ} (p : P2b w) (x : ℕ) : ℕ :=
  if x = p.1.val ∨ x = p.1.val + 1 then 2 else 1

private def toPoly {w : ℕ} : Param w → Finset (ℤ × ℤ)
  | Param.p1 p => mkGrid w (p1Bot p) (p1Ht p)
  | Param.p2a p => mkGrid w (p2aBot p) (p2aHt p)
  | Param.p2b p => mkGrid w (p2bBot p) (p2bHt p)

private lemma sum_ht_one_three {w i : ℕ} (hi : i < w) :
    ∑ x ∈ Finset.range w, (if x = i then 3 else 1) = w + 2 := by
  have him : i ∈ Finset.range w := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ him]
  simp only [↓reduceIte]
  have hrest : ∑ x ∈ (Finset.range w).erase i, (if x = i then 3 else 1) =
      ∑ _x ∈ (Finset.range w).erase i, 1 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [(Finset.mem_erase.mp hx).1]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem him, Finset.card_range, smul_eq_mul]
  omega

private lemma sum_ht_two_two {w i j : ℕ} (hi : i < w) (hj : j < w) (hij : i ≠ j) :
    ∑ x ∈ Finset.range w, (if x = i ∨ x = j then 2 else 1) = w + 2 := by
  have him : i ∈ Finset.range w := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ him]
  simp only [true_or, ↓reduceIte]
  have hjm : j ∈ (Finset.range w).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩
  rw [← Finset.add_sum_erase _ _ hjm]
  simp only [or_true, ↓reduceIte]
  have hrest : ∑ x ∈ ((Finset.range w).erase i).erase j, (if x = i ∨ x = j then 2 else 1) =
      ∑ _x ∈ ((Finset.range w).erase i).erase j, 1 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
    simp [hxi, hxj]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hjm, Finset.card_erase_of_mem him,
    Finset.card_range, smul_eq_mul]
  omega

private lemma toPoly_mem {w : ℕ} (hw : 3 ≤ w) (p : Param w) : toPoly p ∈ polySet (w + 2) w := by
  cases p with
  | p1 p =>
    rcases p with ⟨i, a, b⟩
    apply mkGrid_mem_polySet (by omega)
    · exact sum_ht_one_three i.isLt
    · intro x _; simp only [p1Ht]; split_ifs <;> omega
    · intro x _; simp only [p1Bot]; split_ifs <;> omega
    · exact ⟨i.val, i.isLt, by simp [p1Bot]⟩
    · intro x hx
      simp only [p1Bot, p1Ht]
      by_cases h1 : x + 1 < i.val
      · have hxi : x < i.val := by omega
        have hxne : x ≠ i.val := by omega
        have hx1ne : x + 1 ≠ i.val := by omega
        exact ⟨(a.val : ℤ), by simp [hxi], by simp [hxi, hxne], by simp [h1], by simp [h1, hx1ne]⟩
      · by_cases h2 : x + 1 = i.val
        · have hi0 : i.val ≠ 0 := by omega
          have ha3 : a.val < 3 := by simpa [hi0] using a.isLt
          have hxi : x < i.val := by omega
          have hxne : x ≠ i.val := by omega
          exact ⟨(a.val : ℤ), by simp [hxi], by simp [hxi, hxne],
            by simp [h2], by simp [h2]; omega⟩
        · by_cases h3 : x = i.val
          · have hiw : i.val + 1 ≠ w := by omega
            have hb3 : b.val < 3 := by simpa [hiw] using b.isLt
            have h1lt : ¬ (x + 1 < i.val) := by omega
            have h1ne : x + 1 ≠ i.val := by omega
            exact ⟨(b.val : ℤ), by simp [h3], by simp [h3]; omega,
              by simp [h1lt, h1ne], by simp [h1lt, h1ne]⟩
          · have hlt1 : ¬ (x < i.val) := by omega
            have hlt2 : ¬ (x + 1 < i.val) := by omega
            exact ⟨(b.val : ℤ), by simp [hlt1, h3], by simp [hlt1, h3],
              by simp [hlt2, h2], by simp [hlt2, h2]⟩
  | p2a p =>
    rcases p with ⟨i, ⟨j, hij⟩, a, c, d, b⟩
    apply mkGrid_mem_polySet (by omega)
    · exact sum_ht_two_two i.isLt j.isLt (by omega)
    · intro x _; simp only [p2aHt]; split_ifs <;> omega
    · intro x _; simp only [p2aBot]; split_ifs <;> omega
    · by_cases hcd : d.val ≤ c.val
      · exact ⟨i.val, i.isLt, by simp only [p2aBot]; split_ifs <;> omega⟩
      · exact ⟨j.val, j.isLt, by simp only [p2aBot]; split_ifs <;> omega⟩
    · intro x hx
      simp only [p2aBot, p2aHt, Nat.cast_ite, Nat.cast_ofNat]
      have hc2 : c.val < 2 := c.isLt
      have hd2 : d.val < 2 := d.isLt
      by_cases h1 : x + 1 < i.val
      · refine ⟨max (c.val : ℤ) (d.val : ℤ) - c.val + a.val, ?_, ?_, ?_, ?_⟩ <;>
          (split_ifs <;> omega)
      · by_cases h2 : x + 1 = i.val
        · have hi0 : i.val ≠ 0 := by omega
          have ha2 : a.val < 2 := by simpa [hi0] using a.isLt
          refine ⟨max (c.val : ℤ) (d.val : ℤ) - c.val + a.val, ?_, ?_, ?_, ?_⟩ <;>
            (split_ifs <;> omega)
        · by_cases h3 : x = i.val
          · refine ⟨max (c.val : ℤ) (d.val : ℤ), ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
          · by_cases h4 : x + 1 < j.val
            · refine ⟨max (c.val : ℤ) (d.val : ℤ), ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
            · by_cases h5 : x + 1 = j.val
              · refine ⟨max (c.val : ℤ) (d.val : ℤ), ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
              · by_cases h6 : x = j.val
                · have hjw : j.val + 1 ≠ w := by omega
                  have hb2 : b.val < 2 := by simpa [hjw] using b.isLt
                  refine ⟨max (c.val : ℤ) (d.val : ℤ) - d.val + b.val, ?_, ?_, ?_, ?_⟩ <;>
                    (split_ifs <;> omega)
                · refine ⟨max (c.val : ℤ) (d.val : ℤ) - d.val + b.val, ?_, ?_, ?_, ?_⟩ <;>
                    (split_ifs <;> omega)
  | p2b p =>
    rcases p with ⟨i, s, a, b⟩
    apply mkGrid_mem_polySet (by omega)
    · exact sum_ht_two_two (by omega) (by omega) (by omega)
    · intro x _; simp only [p2bHt]; split_ifs <;> omega
    · intro x _; simp only [p2bBot]; split_ifs <;> omega
    · by_cases hs0 : s.val = 0
      · exact ⟨i.val + 1, by omega, by simp only [p2bBot]; split_ifs <;> omega⟩
      · exact ⟨i.val, by omega, by simp only [p2bBot]; split_ifs <;> omega⟩
    · intro x hx
      simp only [p2bBot, p2bHt, Nat.cast_ite, Nat.cast_ofNat]
      have hs3 : s.val < 3 := s.isLt
      by_cases h1 : x + 1 < i.val
      · refine ⟨(if s.val = 0 then (1 : ℤ) else 0) + a.val, ?_, ?_, ?_, ?_⟩ <;>
          (split_ifs <;> omega)
      · by_cases h2 : x + 1 = i.val
        · have hi0 : i.val ≠ 0 := by omega
          have ha2 : a.val < 2 := by simpa [hi0] using a.isLt
          refine ⟨(if s.val = 0 then (1 : ℤ) else 0) + a.val, ?_, ?_, ?_, ?_⟩ <;>
            (split_ifs <;> omega)
        · by_cases h3 : x = i.val
          · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
          · by_cases h4 : x = i.val + 1
            · have hiw : i.val + 2 ≠ w := by omega
              have hb2 : b.val < 2 := by simpa [hiw] using b.isLt
              refine ⟨(if s.val = 2 then (1 : ℤ) else 0) + b.val, ?_, ?_, ?_, ?_⟩ <;>
                (split_ifs <;> omega)
            · refine ⟨(if s.val = 2 then (1 : ℤ) else 0) + b.val, ?_, ?_, ?_, ?_⟩ <;>
                (split_ifs <;> omega)

/-! ### Injectivity of toPoly -/

private lemma toPoly_col_card_p1 {w : ℕ} (p : P1 w) {x : ℕ} (hx : x < w) :
    (col (toPoly (Param.p1 p)) x).card = p1Ht p x :=
  col_mkGrid_card hx

private lemma toPoly_col_card_p2a {w : ℕ} (p : P2a w) {x : ℕ} (hx : x < w) :
    (col (toPoly (Param.p2a p)) x).card = p2aHt p x :=
  col_mkGrid_card hx

private lemma toPoly_col_card_p2b {w : ℕ} (p : P2b w) {x : ℕ} (hx : x < w) :
    (col (toPoly (Param.p2b p)) x).card = p2bHt p x :=
  col_mkGrid_card hx

private lemma toPoly_bot_eq {w : ℕ} {bot1 bot2 : ℕ → ℤ} {ht1 ht2 : ℕ → ℕ}
    (h : mkGrid w bot1 ht1 = mkGrid w bot2 ht2)
    {x : ℕ} (hx : x < w) (h1 : 0 < ht1 x) (h2 : 0 < ht2 x) :
    bot1 x = bot2 x := by
  have hm1 := col_mkGrid_min hx h1 (bot := bot1)
  have hm2 := col_mkGrid_min hx h2 (bot := bot2)
  rw [← hm1, ← hm2]
  congr 1
  rw [h]

private lemma toPoly_injective {w : ℕ} (hw : 3 ≤ w) : Function.Injective (@toPoly w) := by
  intro p q hpq
  cases p with
  | p1 p =>
    cases q with
    | p1 q =>
      rcases p with ⟨i1, a1, b1⟩
      rcases q with ⟨i2, a2, b2⟩
      have hi : i1 = i2 := by
        have h1 := congrArg (fun S => (col S i1.val).card) hpq
        rw [toPoly_col_card_p1 _ i1.isLt, toPoly_col_card_p1 _ i1.isLt] at h1
        simp only [p1Ht, ↓reduceIte] at h1
        split_ifs at h1 with h
        · exact Fin.ext h
        · omega
      subst hi
      have ha : a1 = a2 := by
        by_cases hi0 : i1.val = 0
        · apply Fin.ext; have h1 := a1.isLt; have h2 := a2.isLt; simp [hi0] at h1 h2; omega
        · have hb := toPoly_bot_eq hpq (x := 0) (by omega)
            (by simp only [p1Ht]; split_ifs <;> omega) (by simp only [p1Ht]; split_ifs <;> omega)
          simp only [p1Bot] at hb
          have h0i : 0 < i1.val := by omega
          simp only [h0i, ↓reduceIte] at hb
          exact Fin.ext (by omega)
      have hb : b1 = b2 := by
        by_cases hiw : i1.val + 1 = w
        · apply Fin.ext; have h1 := b1.isLt; have h2 := b2.isLt; simp [hiw] at h1 h2; omega
        · have hbot := toPoly_bot_eq hpq (x := w - 1) (by omega)
            (by simp only [p1Ht]; split_ifs <;> omega) (by simp only [p1Ht]; split_ifs <;> omega)
          simp only [p1Bot] at hbot
          have h1 : ¬ (w - 1 < i1.val) := by omega
          have h2 : w - 1 ≠ i1.val := by omega
          simp only [h1, h2, ↓reduceIte] at hbot
          exact Fin.ext (by omega)
      subst ha; subst hb; rfl
    | p2a q =>
      have h1 := congrArg (fun S => (col S p.1.val).card) hpq
      rw [toPoly_col_card_p1 _ p.1.isLt, toPoly_col_card_p2a _ p.1.isLt] at h1
      simp only [p1Ht, p2aHt, ↓reduceIte] at h1
      by_cases h : p.1.val = q.1.val ∨ p.1.val = q.2.1.val.val <;> simp [h] at h1
    | p2b q =>
      have h1 := congrArg (fun S => (col S p.1.val).card) hpq
      rw [toPoly_col_card_p1 _ p.1.isLt, toPoly_col_card_p2b _ p.1.isLt] at h1
      simp only [p1Ht, p2bHt, ↓reduceIte] at h1
      by_cases h : p.1.val = q.1.val ∨ p.1.val = q.1.val + 1 <;> simp [h] at h1
  | p2a p =>
    cases q with
    | p1 q =>
      have h1 := congrArg (fun S => (col S q.1.val).card) hpq
      rw [toPoly_col_card_p2a _ q.1.isLt, toPoly_col_card_p1 _ q.1.isLt] at h1
      simp only [p2aHt, p1Ht, ↓reduceIte] at h1
      by_cases h : q.1.val = p.1.val ∨ q.1.val = p.2.1.val.val <;> simp [h] at h1
    | p2a q =>
      rcases p with ⟨i1, ⟨j1, hij1⟩, a1, c1, d1, b1⟩
      rcases q with ⟨i2, ⟨j2, hij2⟩, a2, c2, d2, b2⟩
      have hcard_eq : ∀ x < w, (x = i1.val ∨ x = j1.val) ↔ (x = i2.val ∨ x = j2.val) := by
        intro x hx
        have h1 := congrArg (fun S => (col S x).card) hpq
        rw [toPoly_col_card_p2a _ hx, toPoly_col_card_p2a _ hx] at h1
        simp only [p2aHt] at h1
        split_ifs at h1 with hA hB hB <;> simp_all
      have hi1_in := (hcard_eq i1.val i1.isLt).mp (Or.inl rfl)
      have hj1_in := (hcard_eq j1.val j1.isLt).mp (Or.inr rfl)
      have hi : i1 = i2 := Fin.ext (by omega)
      have hj : j1 = j2 := Fin.ext (by omega)
      subst hi; subst hj
      have hbi := toPoly_bot_eq hpq i1.isLt
        (by simp only [p2aHt]; split_ifs <;> omega) (by simp only [p2aHt]; split_ifs <;> omega)
      have hbj := toPoly_bot_eq hpq j1.isLt
        (by simp only [p2aHt]; split_ifs <;> omega) (by simp only [p2aHt]; split_ifs <;> omega)
      have hbm := toPoly_bot_eq hpq (x := i1.val + 1) (by omega)
        (by simp only [p2aHt]; split_ifs <;> omega) (by simp only [p2aHt]; split_ifs <;> omega)
      simp only [p2aBot] at hbi hbj hbm
      have hc : c1 = c2 := by
        apply Fin.ext
        split_ifs at hbi hbm <;> omega
      have hd : d1 = d2 := by
        apply Fin.ext
        split_ifs at hbj hbm <;> omega
      subst hc; subst hd
      have ha : a1 = a2 := by
        by_cases hi0 : i1.val = 0
        · apply Fin.ext; have h1 := a1.isLt; have h2 := a2.isLt; simp [hi0] at h1 h2; omega
        · have hb0 := toPoly_bot_eq hpq (x := 0) (by omega)
            (by simp only [p2aHt]; split_ifs <;> omega) (by simp only [p2aHt]; split_ifs <;> omega)
          simp only [p2aBot] at hb0
          have h0i : 0 < i1.val := by omega
          simp only [h0i, ↓reduceIte] at hb0
          exact Fin.ext (by omega)
      have hb : b1 = b2 := by
        by_cases hjw : j1.val + 1 = w
        · apply Fin.ext; have h1 := b1.isLt; have h2 := b2.isLt; simp [hjw] at h1 h2; omega
        · have hbw := toPoly_bot_eq hpq (x := w - 1) (by omega)
            (by simp only [p2aHt]; split_ifs <;> omega) (by simp only [p2aHt]; split_ifs <;> omega)
          simp only [p2aBot] at hbw
          split_ifs at hbw <;> omega
      subst ha; subst hb; rfl
    | p2b q =>
      rcases p with ⟨i1, ⟨j1, hij1⟩, _, _, _, _⟩
      rcases q with ⟨i2, _, _, _⟩
      have hcard_eq : ∀ x < w, (x = i1.val ∨ x = j1.val) ↔ (x = i2.val ∨ x = i2.val + 1) := by
        intro x hx
        have h1 := congrArg (fun S => (col S x).card) hpq
        rw [toPoly_col_card_p2a _ hx, toPoly_col_card_p2b _ hx] at h1
        simp only [p2aHt, p2bHt] at h1
        split_ifs at h1 with hA hB hB <;> simp_all
      have hi1_in := (hcard_eq i1.val i1.isLt).mp (Or.inl rfl)
      have hj1_in := (hcard_eq j1.val j1.isLt).mp (Or.inr rfl)
      omega
  | p2b p =>
    cases q with
    | p1 q =>
      have h1 := congrArg (fun S => (col S q.1.val).card) hpq
      rw [toPoly_col_card_p2b _ q.1.isLt, toPoly_col_card_p1 _ q.1.isLt] at h1
      simp only [p2bHt, p1Ht, ↓reduceIte] at h1
      by_cases h : q.1.val = p.1.val ∨ q.1.val = p.1.val + 1 <;> simp [h] at h1
    | p2a q =>
      rcases p with ⟨i1, _, _, _⟩
      rcases q with ⟨i2, ⟨j2, hij2⟩, _, _, _, _⟩
      have hcard_eq : ∀ x < w, (x = i1.val ∨ x = i1.val + 1) ↔ (x = i2.val ∨ x = j2.val) := by
        intro x hx
        have h1 := congrArg (fun S => (col S x).card) hpq
        rw [toPoly_col_card_p2b _ hx, toPoly_col_card_p2a _ hx] at h1
        simp only [p2bHt, p2aHt] at h1
        split_ifs at h1 with hA hB hB <;> simp_all
      have hi2_in := (hcard_eq i2.val i2.isLt).mpr (Or.inl rfl)
      have hj2_in := (hcard_eq j2.val j2.isLt).mpr (Or.inr rfl)
      omega
    | p2b q =>
      rcases p with ⟨i1, s1, a1, b1⟩
      rcases q with ⟨i2, s2, a2, b2⟩
      have hcard_eq : ∀ x < w, (x = i1.val ∨ x = i1.val + 1) ↔ (x = i2.val ∨ x = i2.val + 1) := by
        intro x hx
        have h1 := congrArg (fun S => (col S x).card) hpq
        rw [toPoly_col_card_p2b _ hx, toPoly_col_card_p2b _ hx] at h1
        simp only [p2bHt] at h1
        split_ifs at h1 with hA hB hB <;> simp_all
      have hi1_in := (hcard_eq i1.val (by omega)).mp (Or.inl rfl)
      have hj1_in := (hcard_eq (i1.val + 1) (by omega)).mp (Or.inr rfl)
      have hi : i1 = i2 := Fin.ext (by omega)
      subst hi
      have hbi := toPoly_bot_eq hpq (x := i1.val) (by omega)
        (by simp only [p2bHt]; split_ifs <;> omega) (by simp only [p2bHt]; split_ifs <;> omega)
      have hbj := toPoly_bot_eq hpq (x := i1.val + 1) (by omega)
        (by simp only [p2bHt]; split_ifs <;> omega) (by simp only [p2bHt]; split_ifs <;> omega)
      simp only [p2bBot] at hbi hbj
      have hs : s1 = s2 := by
        apply Fin.ext
        have h1 := s1.isLt; have h2 := s2.isLt
        split_ifs at hbi hbj <;> omega
      subst hs
      have ha : a1 = a2 := by
        by_cases hi0 : i1.val = 0
        · apply Fin.ext; have h1 := a1.isLt; have h2 := a2.isLt; simp [hi0] at h1 h2; omega
        · have hb0 := toPoly_bot_eq hpq (x := 0) (by omega)
            (by simp only [p2bHt]; split_ifs <;> omega) (by simp only [p2bHt]; split_ifs <;> omega)
          simp only [p2bBot] at hb0
          have h0i : 0 < i1.val := by omega
          simp only [h0i, ↓reduceIte] at hb0
          exact Fin.ext (by omega)
      have hb : b1 = b2 := by
        by_cases hiw : i1.val + 2 = w
        · apply Fin.ext; have h1 := b1.isLt; have h2 := b2.isLt; simp [hiw] at h1 h2; omega
        · have hbw := toPoly_bot_eq hpq (x := w - 1) (by omega)
            (by simp only [p2bHt]; split_ifs <;> omega) (by simp only [p2bHt]; split_ifs <;> omega)
          simp only [p2bBot] at hbw
          split_ifs at hbw <;> omega
      subst ha; subst hb; rfl

/-! ### Surjectivity of toPoly onto polySet (w + 2) w -/

/-- If a range of consecutive columns all have size 1, they all have the same unique y-value. -/
private lemma col_one_const {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {a b : ℕ} (hb : b < w)
    (h1 : ∀ x, a ≤ x → x ≤ b → (col S x).card = 1) :
    ∀ x, a ≤ x → x ≤ b → col S x = col S a := by
  intro x hax hxb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hax
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    rcases Finset.card_eq_one.mp (h1 (a + k) (by omega) (by omega)) with ⟨y1, hy1⟩
    rcases Finset.card_eq_one.mp (h1 (a + k + 1) (by omega) (by omega)) with ⟨y2, hy2⟩
    rcases adj_col_inter_nonempty hS (x := a + k) (by omega) with ⟨y, hya, hyb⟩
    rw [hy1, Finset.mem_singleton] at hya
    rw [hy2, Finset.mem_singleton] at hyb
    rw [← Nat.add_assoc, hy2, ← hyb, hya, ← hy1, hprev]

private lemma image_range_one (y : ℤ) :
    (Finset.range 1).image (fun (k : ℕ) => y + (k : ℤ)) = {y} := by
  ext z; simp

private lemma image_range_two (y : ℤ) :
    (Finset.range 2).image (fun (k : ℕ) => y + (k : ℤ)) = {y, y + 1} := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩

private lemma image_range_three (y : ℤ) :
    (Finset.range 3).image (fun (k : ℕ) => y + (k : ℤ)) = {y, y + 1, y + 2} := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, by simp⟩

/-- Extensionality for S in polySet via its columns. -/
private lemma poly_eq_mkGrid {n w : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet n w)
    {bot : ℕ → ℤ} {ht : ℕ → ℕ}
    (hcol : ∀ x < w, col S x = (Finset.range (ht x)).image (fun (k : ℕ) => bot x + (k : ℤ))) :
    S = mkGrid w bot ht := by
  rcases hS with ⟨_, hnonneg, _, _, _, hlt, _⟩
  ext p
  rw [mem_mkGrid]
  constructor
  · intro hp
    have hx0 := (hnonneg p hp).1
    have hxw := hlt p hp
    refine ⟨p.1.toNat, by omega, by omega, ?_⟩
    have hmem : p.2 ∈ col S p.1.toNat := mem_col_of_fst hp (by omega)
    rw [hcol p.1.toNat (by omega), Finset.mem_image] at hmem
    rcases hmem with ⟨k, hk, hk2⟩
    rw [Finset.mem_range] at hk
    omega
  · rintro ⟨x, hx, hp1, h1, h2⟩
    have hmem : p.2 ∈ col S x := by
      rw [hcol x hx, Finset.mem_image]
      exact ⟨(p.2 - bot x).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have := mem_col.mp hmem
    have heq : ((x : ℤ), p.2) = p := Prod.ext hp1.symm rfl
    rwa [← heq]

private lemma toPoly_surjective {w : ℕ} (hw : 3 ≤ w) {S : Finset (ℤ × ℤ)} (hS : S ∈ polySet (w + 2) w) :
    ∃ p : Param w, toPoly p = S := by
  have hpos : ∀ x < w, 1 ≤ (col S x).card := fun x hx => col_card_pos hS hx
  have hsum : ∑ x ∈ Finset.range w, (col S x).card = w + 2 := sum_col_card hS
  rcases hS with ⟨hcard, hnonneg, hminx, ⟨pz, hpz, hpz2⟩, hconn, hlt, hmaxx⟩
  have hS' : S ∈ polySet (w + 2) w :=
    ⟨hcard, hnonneg, hminx, ⟨pz, hpz, hpz2⟩, hconn, hlt, hmaxx⟩
  have hpzx : pz.1.toNat < w ∧ pz.1 = (pz.1.toNat : ℤ) := by
    have := (hnonneg pz hpz).1; have := hlt pz hpz; omega
  have h0in : (0 : ℤ) ∈ col S pz.1.toNat := by
    rw [← hpz2]
    exact mem_col_of_fst hpz hpzx.2
  rcases sum_eq_add_two hpos hsum with
    ⟨i, hi, hci, hother⟩ | ⟨i, hi, j, hj, hij, hci, hcj, hother⟩
  · -- Case 1: Profile 1
    have hcoli_eq : ∃ yi : ℤ, col S i = {yi, yi + 1, yi + 2} :=
      col_card_three_eq hci (fun a ha b hb hgap =>
        col_no_gap hS'
          (fun h => by rw [hother (i - 1) (by omega) (by omega)])
          (fun h => by rw [hother (i + 1) (by omega) (by omega)])
          ha hb hgap)
    rcases hcoli_eq with ⟨yi, hcoli⟩
    have hL_exists : ∃ yL : ℤ, (∀ x < i, col S x = {yL}) ∧ (0 < i → yi ≤ yL ∧ yL ≤ yi + 2) := by
      by_cases hi0 : i = 0
      · exact ⟨yi, fun x hx => by omega, fun h => by omega⟩
      · rcases Finset.card_eq_one.mp (hother 0 (by omega) (by omega)) with ⟨yL, hyL⟩
        have hconst : ∀ x < i, col S x = {yL} := by
          intro x hx
          rw [col_one_const hS' (a := 0) (b := i - 1) (by omega)
            (fun z _ hz => hother z (by omega) (by omega)) x (by omega) (by omega), hyL]
        rcases adj_col_inter_nonempty hS' (x := i - 1) (by omega) with ⟨y, hy1, hy2⟩
        rw [hconst (i - 1) (by omega), Finset.mem_singleton] at hy1
        have hsucc : i - 1 + 1 = i := by omega
        rw [hsucc, hcoli] at hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        exact ⟨yL, hconst, fun _ => by omega⟩
    rcases hL_exists with ⟨yL, hL_col, hL_bd⟩
    have hR_exists : ∃ yR : ℤ, (∀ x, i < x → x < w → col S x = {yR}) ∧
        (i + 1 < w → yi ≤ yR ∧ yR ≤ yi + 2) := by
      by_cases hiw : i + 1 = w
      · exact ⟨yi, fun x h1 h2 => by omega, fun h => by omega⟩
      · rcases Finset.card_eq_one.mp (hother (i + 1) (by omega) (by omega)) with ⟨yR, hyR⟩
        have hconst : ∀ x, i < x → x < w → col S x = {yR} := by
          intro x hx1 hx2
          rw [col_one_const hS' (a := i + 1) (b := w - 1) (by omega)
            (fun z hz _ => hother z (by omega) (by omega)) x (by omega) (by omega), hyR]
        rcases adj_col_inter_nonempty hS' (x := i) (by omega) with ⟨y, hy1, hy2⟩
        rw [hcoli] at hy1
        rw [hconst (i + 1) (by omega) (by omega), Finset.mem_singleton] at hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        exact ⟨yR, hconst, fun _ => by omega⟩
    rcases hR_exists with ⟨yR, hR_col, hR_bd⟩
    have hyi_nonneg : 0 ≤ yi := (hnonneg ((i : ℤ), yi) (mem_col.mp (by rw [hcoli]; simp))).2
    have hyi_zero : yi = 0 := by
      have hx := hpzx.1
      by_cases h1 : pz.1.toNat < i
      · rw [hL_col _ h1, Finset.mem_singleton] at h0in
        have := hL_bd (by omega); omega
      · by_cases h2 : pz.1.toNat = i
        · rw [h2, hcoli] at h0in
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0in; omega
        · rw [hR_col _ (by omega) hx, Finset.mem_singleton] at h0in
          have := hR_bd (by omega); omega
    subst hyi_zero
    let a : Fin (if i = 0 then 1 else 3) :=
      if h : i = 0 then ⟨0, by simp [h]⟩
      else ⟨yL.toNat, by have := hL_bd (by omega); simp [h]; omega⟩
    let b : Fin (if i + 1 = w then 1 else 3) :=
      if h : i + 1 = w then ⟨0, by simp [h]⟩
      else ⟨yR.toNat, by have := hR_bd (by omega); simp [h]; omega⟩
    refine ⟨Param.p1 ⟨⟨i, hi⟩, a, b⟩, ?_⟩
    symm
    apply poly_eq_mkGrid hS'
    intro x hx
    simp only [p1Bot, p1Ht]
    by_cases h1 : x < i
    · have hi0 : i ≠ 0 := by omega
      have hxi : x ≠ i := by omega
      have hbd := hL_bd (by omega)
      have ha_val : (a.val : ℤ) = yL := by simp [a, hi0]; omega
      rw [hL_col x h1]; simp only [h1, hxi, ↓reduceIte, ha_val, image_range_one]
    · by_cases h2 : x = i
      · subst h2; rw [hcoli]
        simp only [lt_irrefl, ↓reduceIte, image_range_three]
      · have hiw : i + 1 ≠ w := by omega
        have hbd := hR_bd (by omega)
        have hb_val : (b.val : ℤ) = yR := by simp [b, hiw]; omega
        rw [hR_col x (by omega) hx]; simp only [h1, h2, ↓reduceIte, hb_val, image_range_one]
  · -- Case 2: Profile 2a (i + 1 < j) or Profile 2b (j = i + 1)
    by_cases hij2 : i + 1 < j
    · -- Profile 2a
      have hcoli_eq : ∃ yi : ℤ, col S i = {yi, yi + 1} :=
        col_card_two_eq hci (fun a ha b hb hgap =>
          col_no_gap hS'
            (fun h => by rw [hother (i - 1) (by omega) (by omega) (by omega)])
            (fun h => by rw [hother (i + 1) (by omega) (by omega) (by omega)])
            ha hb hgap)
      have hcolj_eq : ∃ yj : ℤ, col S j = {yj, yj + 1} :=
        col_card_two_eq hcj (fun a ha b hb hgap =>
          col_no_gap hS'
            (fun h => by rw [hother (j - 1) (by omega) (by omega) (by omega)])
            (fun h => by rw [hother (j + 1) (by omega) (by omega) (by omega)])
            ha hb hgap)
      rcases hcoli_eq with ⟨yi, hcoli⟩
      rcases hcolj_eq with ⟨yj, hcolj⟩
      rcases Finset.card_eq_one.mp (hother (i + 1) (by omega) (by omega) (by omega)) with ⟨yM, hyM⟩
      have hM_col : ∀ x, i < x → x < j → col S x = {yM} := by
        intro x hx1 hx2
        rw [col_one_const hS' (a := i + 1) (b := j - 1) (by omega)
          (fun z hz1 hz2 => hother z (by omega) (by omega) (by omega)) x (by omega) (by omega), hyM]
      have hM_bd_i : yi ≤ yM ∧ yM ≤ yi + 1 := by
        rcases adj_col_inter_nonempty hS' (x := i) (by omega) with ⟨y, hy1, hy2⟩
        rw [hcoli] at hy1; rw [hM_col (i + 1) (by omega) (by omega), Finset.mem_singleton] at hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1; omega
      have hM_bd_j : yj ≤ yM ∧ yM ≤ yj + 1 := by
        rcases adj_col_inter_nonempty hS' (x := j - 1) (by omega) with ⟨y, hy1, hy2⟩
        rw [hM_col (j - 1) (by omega) (by omega), Finset.mem_singleton] at hy1
        have hsucc : j - 1 + 1 = j := by omega
        rw [hsucc, hcolj] at hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2; omega
      have hL_exists : ∃ yL : ℤ, (∀ x < i, col S x = {yL}) ∧ (0 < i → yi ≤ yL ∧ yL ≤ yi + 1) := by
        by_cases hi0 : i = 0
        · exact ⟨yi, fun x hx => by omega, fun h => by omega⟩
        · rcases Finset.card_eq_one.mp (hother 0 (by omega) (by omega) (by omega)) with ⟨yL, hyL⟩
          have hconst : ∀ x < i, col S x = {yL} := by
            intro x hx
            rw [col_one_const hS' (a := 0) (b := i - 1) (by omega)
              (fun z _ hz => hother z (by omega) (by omega) (by omega)) x (by omega) (by omega), hyL]
          rcases adj_col_inter_nonempty hS' (x := i - 1) (by omega) with ⟨y, hy1, hy2⟩
          rw [hconst (i - 1) (by omega), Finset.mem_singleton] at hy1
          have hsucc : i - 1 + 1 = i := by omega
          rw [hsucc, hcoli] at hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
          exact ⟨yL, hconst, fun _ => by omega⟩
      rcases hL_exists with ⟨yL, hL_col, hL_bd⟩
      have hR_exists : ∃ yR : ℤ, (∀ x, j < x → x < w → col S x = {yR}) ∧
          (j + 1 < w → yj ≤ yR ∧ yR ≤ yj + 1) := by
        by_cases hjw : j + 1 = w
        · exact ⟨yj, fun x h1 h2 => by omega, fun h => by omega⟩
        · rcases Finset.card_eq_one.mp (hother (j + 1) (by omega) (by omega) (by omega)) with ⟨yR, hyR⟩
          have hconst : ∀ x, j < x → x < w → col S x = {yR} := by
            intro x hx1 hx2
            rw [col_one_const hS' (a := j + 1) (b := w - 1) (by omega)
              (fun z hz _ => hother z (by omega) (by omega) (by omega)) x (by omega) (by omega), hyR]
          rcases adj_col_inter_nonempty hS' (x := j) (by omega) with ⟨y, hy1, hy2⟩
          rw [hcolj] at hy1
          rw [hconst (j + 1) (by omega) (by omega), Finset.mem_singleton] at hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
          exact ⟨yR, hconst, fun _ => by omega⟩
      rcases hR_exists with ⟨yR, hR_col, hR_bd⟩
      have hyi_nn : 0 ≤ yi := (hnonneg ((i : ℤ), yi) (mem_col.mp (by rw [hcoli]; simp))).2
      have hyj_nn : 0 ≤ yj := (hnonneg ((j : ℤ), yj) (mem_col.mp (by rw [hcolj]; simp))).2
      have hmin_zero : min yi yj = 0 := by
        have hx := hpzx.1
        by_cases h1 : pz.1.toNat < i
        · rw [hL_col _ h1, Finset.mem_singleton] at h0in
          have := hL_bd (by omega); omega
        · by_cases h2 : pz.1.toNat = i
          · rw [h2, hcoli] at h0in
            simp only [Finset.mem_insert, Finset.mem_singleton] at h0in; omega
          · by_cases h3 : pz.1.toNat < j
            · rw [hM_col _ (by omega) h3, Finset.mem_singleton] at h0in; omega
            · by_cases h4 : pz.1.toNat = j
              · rw [h4, hcolj] at h0in
                simp only [Finset.mem_insert, Finset.mem_singleton] at h0in; omega
              · rw [hR_col _ (by omega) hx, Finset.mem_singleton] at h0in
                have := hR_bd (by omega); omega
      let c : Fin 2 := ⟨(yM - yi).toNat, by omega⟩
      let d : Fin 2 := ⟨(yM - yj).toNat, by omega⟩
      let a : Fin (if i = 0 then 1 else 2) :=
        if h : i = 0 then ⟨0, by simp [h]⟩
        else ⟨(yL - yi).toNat, by have := hL_bd (by omega); simp [h]; omega⟩
      let b : Fin (if j + 1 = w then 1 else 2) :=
        if h : j + 1 = w then ⟨0, by simp [h]⟩
        else ⟨(yR - yj).toNat, by have := hR_bd (by omega); simp [h]; omega⟩
      refine ⟨Param.p2a ⟨⟨i, hi⟩, ⟨⟨j, hj⟩, hij2⟩, a, c, d, b⟩, ?_⟩
      symm
      apply poly_eq_mkGrid hS'
      have hM_eq : max (c.val : ℤ) (d.val : ℤ) = yM := by
        simp only [c, d]; omega
      intro x hx
      simp only [p2aBot, p2aHt]
      by_cases h1 : x < i
      · have hi0 : i ≠ 0 := by omega
        have hxne : ¬ (x = i ∨ x = j) := by omega
        have hbd := hL_bd (by omega)
        have ha_val : (a.val : ℤ) = yL - yi := by simp [a, hi0]; omega
        have hyL_eq : yM - (c.val : ℤ) + (a.val : ℤ) = yL := by simp only [c]; omega
        rw [hL_col x h1]; simp only [h1, hxne, ↓reduceIte, hM_eq, hyL_eq, image_range_one]
      · by_cases h2 : x = i
        · subst h2; rw [hcoli]
          have hyi_eq : yM - (c.val : ℤ) = yi := by simp only [c]; omega
          simp only [lt_irrefl, ↓reduceIte, true_or, hM_eq, hyi_eq, image_range_two]
        · by_cases h3 : x < j
          · rw [hM_col x (by omega) h3]
            have hxj : x ≠ j := by omega
            simp only [h1, h2, h3, hxj, or_self, ↓reduceIte, hM_eq, image_range_one]
          · by_cases h4 : x = j
            · subst h4; rw [hcolj]
              have hyj_eq : yM - (d.val : ℤ) = yj := by simp only [d]; omega
              simp only [h1, h2, lt_irrefl, ↓reduceIte, or_true, hM_eq, hyj_eq, image_range_two]
            · have hjw : j + 1 ≠ w := by omega
              have hbd := hR_bd (by omega)
              have hb_val : (b.val : ℤ) = yR - yj := by simp [b, hjw]; omega
              have hyR_eq : yM - (d.val : ℤ) + (b.val : ℤ) = yR := by simp only [d]; omega
              rw [hR_col x (by omega) hx]
              simp only [h1, h2, h3, h4, or_self, ↓reduceIte, hM_eq, hyR_eq, image_range_one]
    · -- Profile 2b (j = i + 1)
      have hji : j = i + 1 := by omega
      subst hji
      rcases adj_pair_no_gap hS' hci hcj
        (fun h => by rw [hother (i - 1) (by omega) (by omega) (by omega)])
        (fun h => by rw [hother (i + 2) (by omega) (by omega) (by omega)]) with
        ⟨⟨yi, hcoli⟩, ⟨yj, hcolj⟩⟩
      have hdiff : yi - 1 ≤ yj ∧ yj ≤ yi + 1 := by
        rcases adj_col_inter_nonempty hS' (x := i) (by omega) with ⟨y, hy1, hy2⟩
        rw [hcoli] at hy1; rw [hcolj] at hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2; omega
      have hL_exists : ∃ yL : ℤ, (∀ x < i, col S x = {yL}) ∧ (0 < i → yi ≤ yL ∧ yL ≤ yi + 1) := by
        by_cases hi0 : i = 0
        · exact ⟨yi, fun x hx => by omega, fun h => by omega⟩
        · rcases Finset.card_eq_one.mp (hother 0 (by omega) (by omega) (by omega)) with ⟨yL, hyL⟩
          have hconst : ∀ x < i, col S x = {yL} := by
            intro x hx
            rw [col_one_const hS' (a := 0) (b := i - 1) (by omega)
              (fun z _ hz => hother z (by omega) (by omega) (by omega)) x (by omega) (by omega), hyL]
          rcases adj_col_inter_nonempty hS' (x := i - 1) (by omega) with ⟨y, hy1, hy2⟩
          rw [hconst (i - 1) (by omega), Finset.mem_singleton] at hy1
          have hsucc : i - 1 + 1 = i := by omega
          rw [hsucc, hcoli] at hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
          exact ⟨yL, hconst, fun _ => by omega⟩
      rcases hL_exists with ⟨yL, hL_col, hL_bd⟩
      have hR_exists : ∃ yR : ℤ, (∀ x, i + 1 < x → x < w → col S x = {yR}) ∧
          (i + 2 < w → yj ≤ yR ∧ yR ≤ yj + 1) := by
        by_cases hiw : i + 2 = w
        · exact ⟨yj, fun x h1 h2 => by omega, fun h => by omega⟩
        · rcases Finset.card_eq_one.mp (hother (i + 2) (by omega) (by omega) (by omega)) with ⟨yR, hyR⟩
          have hconst : ∀ x, i + 1 < x → x < w → col S x = {yR} := by
            intro x hx1 hx2
            rw [col_one_const hS' (a := i + 2) (b := w - 1) (by omega)
              (fun z hz _ => hother z (by omega) (by omega) (by omega)) x (by omega) (by omega), hyR]
          rcases adj_col_inter_nonempty hS' (x := i + 1) (by omega) with ⟨y, hy1, hy2⟩
          rw [hcolj] at hy1
          rw [hconst (i + 2) (by omega) (by omega), Finset.mem_singleton] at hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
          exact ⟨yR, hconst, fun _ => by omega⟩
      rcases hR_exists with ⟨yR, hR_col, hR_bd⟩
      have hyi_nn : 0 ≤ yi := (hnonneg ((i : ℤ), yi) (mem_col.mp (by rw [hcoli]; simp))).2
      have hyj_nn : 0 ≤ yj := (hnonneg (((i + 1 : ℕ) : ℤ), yj) (mem_col.mp (by rw [hcolj]; simp))).2
      have hmin_zero : min yi yj = 0 := by
        have hx := hpzx.1
        by_cases h1 : pz.1.toNat < i
        · rw [hL_col _ h1, Finset.mem_singleton] at h0in
          have := hL_bd (by omega); omega
        · by_cases h2 : pz.1.toNat = i
          · rw [h2, hcoli] at h0in
            simp only [Finset.mem_insert, Finset.mem_singleton] at h0in; omega
          · by_cases h3 : pz.1.toNat = i + 1
            · rw [h3, hcolj] at h0in
              simp only [Finset.mem_insert, Finset.mem_singleton] at h0in; omega
            · rw [hR_col _ (by omega) hx, Finset.mem_singleton] at h0in
              have := hR_bd (by omega); omega
      let s : Fin 3 := ⟨(yj - yi + 1).toNat, by omega⟩
      let a : Fin (if i = 0 then 1 else 2) :=
        if h : i = 0 then ⟨0, by simp [h]⟩
        else ⟨(yL - yi).toNat, by have := hL_bd (by omega); simp [h]; omega⟩
      let b : Fin (if i + 2 = w then 1 else 2) :=
        if h : i + 2 = w then ⟨0, by simp [h]⟩
        else ⟨(yR - yj).toNat, by have := hR_bd (by omega); simp [h]; omega⟩
      refine ⟨Param.p2b ⟨⟨i, by omega⟩, s, a, b⟩, ?_⟩
      symm
      apply poly_eq_mkGrid hS'
      have hyi_eq : (if s.val = 0 then (1 : ℤ) else 0) = yi := by
        simp only [s]; split_ifs <;> omega
      have hyj_eq : (if s.val = 2 then (1 : ℤ) else 0) = yj := by
        simp only [s]; split_ifs <;> omega
      intro x hx
      simp only [p2bBot, p2bHt]
      by_cases h1 : x < i
      · have hi0 : i ≠ 0 := by omega
        have hxne : ¬ (x = i ∨ x = i + 1) := by omega
        have hbd := hL_bd (by omega)
        have ha_val : (a.val : ℤ) = yL - yi := by simp [a, hi0]; omega
        have hyL_eq : yi + (a.val : ℤ) = yL := by omega
        rw [hL_col x h1]; simp only [h1, hxne, ↓reduceIte, hyi_eq, hyL_eq, image_range_one]
      · by_cases h2 : x = i
        · subst h2; rw [hcoli]
          simp only [lt_irrefl, ↓reduceIte, true_or, hyi_eq, image_range_two]
        · by_cases h3 : x = i + 1
          · subst h3; rw [hcolj]
            simp only [h1, h2, ↓reduceIte, or_true, hyj_eq, image_range_two]
          · have hiw : i + 2 ≠ w := by omega
            have hbd := hR_bd (by omega)
            have hb_val : (b.val : ℤ) = yR - yj := by simp [b, hiw]; omega
            have hyR_eq : yj + (b.val : ℤ) = yR := by omega
            rw [hR_col x (by omega) hx]
            simp only [h1, h2, h3, or_self, ↓reduceIte, hyj_eq, hyR_eq, image_range_one]

private lemma T_eq_formula {n : ℕ} (hn : 5 ≤ n) :
    (T n (n - 2) : ℤ) = 8 * (n : ℤ) ^ 2 - 51 * (n : ℤ) + 86 := by
  let w := n - 2
  have hw : 3 ≤ w := by omega
  have hnw : n = w + 2 := by omega
  have hrange : polySet (w + 2) w = Set.range (@toPoly w) := by
    ext S
    simp only [Set.mem_range]
    exact ⟨fun hS => toPoly_surjective hw hS, fun ⟨p, hp⟩ => hp ▸ toPoly_mem hw p⟩
  have hT : T n w = Fintype.card (Param w) := by
    unfold T
    rw [hnw, hrange, Set.ncard_range_of_injective (toPoly_injective hw), Nat.card_eq_fintype_card]
  rw [hT, card_param]
  push_cast
  rw [card_P1 hw, card_P2a hw, card_P2b hw]
  have hwz : (w : ℤ) = (n : ℤ) - 2 := by omega
  rw [hwz]
  ring

end

end OMA.S_oeis_a308359

theorem OMA.solution : type_of% @OMA.S_oeis_a308359.main := by
  intro n hn
  exact OMA.S_oeis_a308359.T_eq_formula hn
