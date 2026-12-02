import OMAStatements.S_oeis_a226978

/-!
Proof that the number of fully symmetric dissections of an n x n square into integer squares is
divisible by 4 for n > 3 (Walter Trump's conjecture in OEIS A226978).

Idea. Every piece meeting a diagonal is centred on it, so the dissection is governed by the
pieces along the diagonal. Two moves, each a bijection between two classes of dissections:
* Z (centre move): either the centre is a grid vertex where four t x t squares meet (n even),
  resp. the centre cell is a unit square surrounded by four t x t squares and four arms of
  unit squares (n odd); or one centred square covers the central block. Merging the central
  block into one square, or splitting it, is a bijection between these two classes.
* C (corner move), inside the first class: the corner piece is a unit square (then the next
  diagonal piece is a k x k square and the 2k cells between them along the edges are forced
  unit squares), or a (k+1) x (k+1) square. Merging or splitting at the four corners at once
  is a bijection between these two subclasses.
So the count is 2 * 2 * (size of one subclass).
All piece sets are described in folded coordinates (distance to the nearest side), which makes
them invariant under the symmetry group automatically.
-/

namespace OMA.A226978P
open OMA.S_oeis_a226978

abbrev Pc := ℕ × ℕ × ℕ

def rot (n : ℕ) (q : Pc) : Pc := (q.2.1, n - q.1 - q.2.2, q.2.2)
def swp (q : Pc) : Pc := (q.2.1, q.1, q.2.2)
def fold (n x t : ℕ) : ℕ := min x (n - x - t)
def fpc (n : ℕ) (q : Pc) : Pc := (fold n q.1 q.2.2, fold n q.2.1 q.2.2, q.2.2)

open Classical in
noncomputable def X (n : ℕ) : Finset (Finset Pc) :=
  (pieces n).powerset.filter (fun D => IsSymDissection n D)

theorem a_eq (n : ℕ) : a n = (X n).card := rfl

theorem mem_X {n : ℕ} {D : Finset Pc} : D ∈ X n ↔ D ⊆ pieces n ∧ IsSymDissection n D := by
  unfold X; simp only [Finset.mem_filter, Finset.mem_powerset]

theorem mem_pieces {n : ℕ} {q : Pc} : q ∈ pieces n ↔ q.1 < n ∧ q.2.1 < n ∧ 1 ≤ q.2.2 ∧
    q.2.2 ≤ n ∧ q.1 + q.2.2 ≤ n ∧ q.2.1 + q.2.2 ≤ n := by
  unfold pieces
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_Icc]
  tauto

theorem cov_unique {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {i j : ℕ} (hi : i < n) (hj : j < n)
    {q q' : Pc} (hq : q ∈ D) (hq' : q' ∈ D) (c : Covers q i j) (c' : Covers q' i j) : q = q' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((mem_X.1 hD).2.1 i hi j hj)
  have e1 : q ∈ ({a} : Finset Pc) := by rw [← ha]; exact Finset.mem_filter.2 ⟨hq, c⟩
  have e2 : q' ∈ ({a} : Finset Pc) := by rw [← ha]; exact Finset.mem_filter.2 ⟨hq', c'⟩
  rw [Finset.mem_singleton] at e1 e2
  rw [e1, e2]

theorem cov_exists {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∃ q ∈ D, Covers q i j := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((mem_X.1 hD).2.1 i hi j hj)
  have e1 : a ∈ ({a} : Finset Pc) := Finset.mem_singleton_self a
  rw [← ha] at e1
  exact ⟨a, (Finset.mem_filter.1 e1).1, (Finset.mem_filter.1 e1).2⟩

theorem sym_rot {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ D) : rot n q ∈ D :=
  ((mem_X.1 hD).2.2 q hq).1

theorem sym_swp {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ D) : swp q ∈ D :=
  ((mem_X.1 hD).2.2 q hq).2

theorem sub_pieces {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ D) :
    q ∈ pieces n := (mem_X.1 hD).1 hq

theorem rot_pieces {n : ℕ} {q : Pc} (hq : q ∈ pieces n) : rot n q ∈ pieces n := by
  rw [mem_pieces] at *; simp only [rot]; omega

theorem swp_pieces {n : ℕ} {q : Pc} (hq : q ∈ pieces n) : swp q ∈ pieces n := by
  rw [mem_pieces] at *; simp only [swp]; omega

theorem cov_rot {n : ℕ} {q : Pc} (hq : q ∈ pieces n) {i j : ℕ} (hi : i < n) (c : Covers q i j) :
    Covers (rot n q) j (n - 1 - i) := by
  rw [mem_pieces] at hq; simp only [Covers, rot] at *; omega

theorem cov_swp {q : Pc} {i j : ℕ} (c : Covers q i j) : Covers (swp q) j i := by
  simp only [Covers, swp] at *; omega

theorem fold_spec (n x t : ℕ) (h : x + t ≤ n) :
    (fold n x t = x ∧ 2 * x + t ≤ n) ∨ (fold n x t + x + t = n ∧ n ≤ 2 * x + t) := by
  unfold fold
  rcases Nat.le_total x (n - x - t) with hx | hx
  · left; rw [min_eq_left hx]; omega
  · right; rw [min_eq_right hx]; omega

theorem orb {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ pieces n)
    (hb : fpc n q ∈ D) : q ∈ D := by
  obtain ⟨x, y, t⟩ := q
  have h2 := sym_rot hD (sym_rot hD hb)
  have h4 := sym_swp hD (sym_rot hD hb)
  have h5 := sym_swp hD (sym_rot hD (sym_rot hD (sym_rot hD hb)))
  simp only [mem_pieces] at hq
  rcases fold_spec n x t (by omega) with ⟨ex, hx⟩ | ⟨ex, hx⟩ <;>
    rcases fold_spec n y t (by omega) with ⟨ey, hy⟩ | ⟨ey, hy⟩
  · have e : (x, y, t) = fpc n (x, y, t) := by
      simp only [fpc, Prod.mk.injEq, and_true]; omega
    rw [e]; exact hb
  · have e : (x, y, t) = swp (rot n (rot n (rot n (fpc n (x, y, t))))) := by
      simp only [fpc, rot, swp, Prod.mk.injEq, and_true]; omega
    rw [e]; exact h5
  · have e : (x, y, t) = swp (rot n (fpc n (x, y, t))) := by
      simp only [fpc, rot, swp, Prod.mk.injEq, and_true]; omega
    rw [e]; exact h4
  · have e : (x, y, t) = rot n (rot n (fpc n (x, y, t))) := by
      simp only [fpc, rot, Prod.mk.injEq, and_true]; omega
    rw [e]; exact h2

theorem diag {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ D) {i : ℕ} (hi : i < n)
    (c : Covers q i i) : q.1 = q.2.1 := by
  have := cov_unique hD hi hi hq (sym_swp hD hq) c (cov_swp c)
  have h := congrArg Prod.fst this
  simpa [swp] using h

def Pr (n u t : ℕ) : Prop := 2 * u + 2 * t ≤ n ∨ 2 * u + t = n

open Classical in
noncomputable def fset (n : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Finset Pc :=
  (pieces n).filter (fun q => P (fold n q.1 q.2.2) (fold n q.2.1 q.2.2) q.2.2)

theorem mem_fset {n : ℕ} {P : ℕ → ℕ → ℕ → Prop} {q : Pc} :
    q ∈ fset n P ↔ q ∈ pieces n ∧ P (fold n q.1 q.2.2) (fold n q.2.1 q.2.2) q.2.2 := by
  unfold fset; simp only [Finset.mem_filter]

theorem fold_rot2 {n : ℕ} {q : Pc} (hq : q ∈ pieces n) :
    fold n (n - q.1 - q.2.2) q.2.2 = fold n q.1 q.2.2 := by
  rw [mem_pieces] at hq
  have h1 := fold_spec n q.1 q.2.2 (by omega)
  have h2 := fold_spec n (n - q.1 - q.2.2) q.2.2 (by omega)
  omega

theorem fset_sym {n : ℕ} {P : ℕ → ℕ → ℕ → Prop} (hP : ∀ u v t, P u v t → P v u t) {q : Pc}
    (hq : q ∈ fset n P) : rot n q ∈ fset n P ∧ swp q ∈ fset n P := by
  rw [mem_fset] at hq
  obtain ⟨hp, h⟩ := hq
  refine ⟨mem_fset.2 ⟨rot_pieces hp, ?_⟩, mem_fset.2 ⟨swp_pieces hp, ?_⟩⟩
  · simp only [rot]; rw [fold_rot2 hp]; exact hP _ _ _ h
  · simp only [swp]; exact hP _ _ _ h

theorem fset_back {n : ℕ} {P : ℕ → ℕ → ℕ → Prop} (hP : ∀ u v t, P u v t → P v u t) {q : Pc}
    (hq : q ∈ pieces n) :
    (rot n q ∈ fset n P → q ∈ fset n P) ∧ (swp q ∈ fset n P → q ∈ fset n P) := by
  constructor
  · intro h
    rw [mem_fset] at h ⊢
    refine ⟨hq, ?_⟩
    have := h.2
    simp only [rot] at this
    rw [fold_rot2 hq] at this
    exact hP _ _ _ this
  · intro h
    rw [mem_fset] at h ⊢
    have := h.2
    simp only [swp] at this
    exact ⟨hq, hP _ _ _ this⟩

theorem fset_sub {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ u v t, P u v t → (u, v, t) ∈ D) : fset n P ⊆ D := by
  intro q hq
  rw [mem_fset] at hq
  exact orb hD hq.1 (h _ _ _ hq.2)

theorem cov_fold {n : ℕ} {q : Pc} (hq : q ∈ pieces n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (c : Covers q i j) : Covers (fpc n q) (fold n i 1) (fold n j 1) := by
  rw [mem_pieces] at hq
  have h1 := fold_spec n q.1 q.2.2 (by omega)
  have h2 := fold_spec n q.2.1 q.2.2 (by omega)
  have h3 := fold_spec n i 1 (by omega)
  have h4 := fold_spec n j 1 (by omega)
  simp only [Covers, fpc] at c ⊢
  omega

theorem cov_unfold {n u v t : ℕ} (hu : Pr n u t) (hv : Pr n v t) (ht : 1 ≤ t) {i j : ℕ}
    (hi : i < n) (hj : j < n) (c : Covers (u, v, t) (fold n i 1) (fold n j 1)) :
    ∃ q ∈ pieces n, fpc n q = (u, v, t) ∧ Covers q i j := by
  have h3 := fold_spec n i 1 (by omega)
  have h4 := fold_spec n j 1 (by omega)
  unfold Pr at hu hv
  simp only [Covers] at c
  refine ⟨(if 2 * i + 1 ≤ n then u else n - u - t, if 2 * j + 1 ≤ n then v else n - v - t, t),
    ?_, ?_, ?_⟩
  · rw [mem_pieces]; simp only; split_ifs <;> omega
  · have f1 := fold_spec n u t (by omega)
    have f2 := fold_spec n v t (by omega)
    have f3 := fold_spec n (n - u - t) t (by omega)
    have f4 := fold_spec n (n - v - t) t (by omega)
    simp only [fpc, Prod.mk.injEq, and_true]
    split_ifs <;> omega
  · simp only [Covers]; split_ifs <;> omega

theorem cov_inj {n : ℕ} {q q' : Pc} (hq : q ∈ pieces n) (hq' : q' ∈ pieces n)
    (he : fpc n q = fpc n q') (hu : Pr n (fpc n q).1 q.2.2) (hv : Pr n (fpc n q).2.1 q.2.2)
    {i j : ℕ} (c : Covers q i j) (c' : Covers q' i j) : q = q' := by
  obtain ⟨x, y, t⟩ := q
  obtain ⟨x', y', t'⟩ := q'
  simp only [fpc, Prod.mk.injEq] at he hu hv
  simp only [mem_pieces] at hq hq'
  obtain ⟨h1, h2, h3⟩ := he
  subst h3
  have f1 := fold_spec n x t (by omega)
  have f2 := fold_spec n y t (by omega)
  have f3 := fold_spec n x' t (by omega)
  have f4 := fold_spec n y' t (by omega)
  unfold Pr at hu hv
  simp only [Covers] at c c'
  simp only [Prod.mk.injEq, and_true]
  omega

theorem fset_cov_iff {n : ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (hPr : ∀ u v t, P u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t) {i j : ℕ} (hi : i < n) (hj : j < n) :
    (∃ a ∈ fset n P, Covers a i j) ↔
      ∃ u v t, P u v t ∧ Covers (u, v, t) (fold n i 1) (fold n j 1) := by
  constructor
  · rintro ⟨a, ha, c⟩
    rw [mem_fset] at ha
    exact ⟨_, _, _, ha.2, cov_fold ha.1 hi hj c⟩
  · rintro ⟨u, v, t, hp, c⟩
    obtain ⟨h1, h2, h3⟩ := hPr u v t hp
    obtain ⟨q, hq, he, hc⟩ := cov_unfold h2 h3 h1 hi hj c
    refine ⟨q, mem_fset.2 ⟨hq, ?_⟩, hc⟩
    simp only [fpc, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    rw [e1, e2, e3]; exact hp

theorem fset_uniq {n : ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (hPr : ∀ u v t, P u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t)
    (hfu : ∀ u v t u' v' t' a b, P u v t → P u' v' t' → 2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
      Covers (u, v, t) a b → Covers (u', v', t') a b → u = u' ∧ v = v' ∧ t = t')
    {i j : ℕ} (hi : i < n) (hj : j < n) {q q' : Pc} (hq : q ∈ fset n P) (hq' : q' ∈ fset n P)
    (c : Covers q i j) (c' : Covers q' i j) : q = q' := by
  rw [mem_fset] at hq hq'
  have d1 := cov_fold hq.1 hi hj c
  have d2 := cov_fold hq'.1 hi hj c'
  have f3 := fold_spec n i 1 (by omega)
  have f4 := fold_spec n j 1 (by omega)
  obtain ⟨e1, e2, e3⟩ := hfu (fold n q.1 q.2.2) (fold n q.2.1 q.2.2) q.2.2
    (fold n q'.1 q'.2.2) (fold n q'.2.1 q'.2.2) q'.2.2 (fold n i 1) (fold n j 1)
    hq.2 hq'.2 (by omega) (by omega) d1 d2
  obtain ⟨_, hu, hv⟩ := hPr _ _ _ hq.2
  apply cov_inj hq.1 hq'.1 _ hu hv c c'
  simp only [fpc, Prod.mk.injEq]; exact ⟨e1, e2, e3⟩

theorem bm {n : ℕ} {D A B : Finset Pc} (hD : D ∈ X n) (hA : A ⊆ D) (hBp : B ⊆ pieces n)
    (hBs : ∀ q ∈ B, rot n q ∈ B ∧ swp q ∈ B)
    (hAb : ∀ q ∈ pieces n, (rot n q ∈ A → q ∈ A) ∧ (swp q ∈ A → q ∈ A))
    (hcov : ∀ i < n, ∀ j < n, (∃ a ∈ A, Covers a i j) ↔ (∃ b ∈ B, Covers b i j))
    (hu : ∀ i < n, ∀ j < n, ∀ b ∈ B, ∀ b' ∈ B, Covers b i j → Covers b' i j → b = b') :
    (D \ A) ∪ B ∈ X n := by
  rw [mem_X]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_union, Finset.mem_sdiff] at hq
    rcases hq with ⟨h1, _⟩ | h1
    · exact sub_pieces hD h1
    · exact hBp h1
  · intro i hi j hj
    rw [Finset.card_eq_one]
    by_cases hc : ∃ a ∈ A, Covers a i j
    · obtain ⟨b, hb, cb⟩ := (hcov i hi j hj).1 hc
      obtain ⟨a, ha, ca⟩ := hc
      refine ⟨b, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, cx⟩
        · have e := cov_unique hD hi hj hx.1 (hA ha) cx ca
          exact absurd (by rw [e]; exact ha) hx.2
        · exact hu i hi j hj x hx b hb cx cb
      · rintro rfl; exact ⟨Or.inr hb, cb⟩
    · obtain ⟨q, hq, cq⟩ := cov_exists hD hi hj
      refine ⟨q, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, cx⟩
        · exact cov_unique hD hi hj hx.1 hq cx cq
        · exact absurd ((hcov i hi j hj).2 ⟨x, hx, cx⟩) hc
      · rintro rfl
        exact ⟨Or.inl ⟨hq, fun h => hc ⟨x, h, cq⟩⟩, cq⟩
  · intro q hq
    rw [Finset.mem_union, Finset.mem_sdiff] at hq
    rcases hq with ⟨h1, h2⟩ | h1
    · have hp := sub_pieces hD h1
      exact ⟨Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2
          ⟨sym_rot hD h1, fun h => h2 ((hAb q hp).1 h)⟩)),
        Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2
          ⟨sym_swp hD h1, fun h => h2 ((hAb q hp).2 h)⟩))⟩
    · exact ⟨Finset.mem_union.2 (Or.inr (hBs q h1).1), Finset.mem_union.2 (Or.inr (hBs q h1).2)⟩

theorem bm_disj {n : ℕ} {D A B : Finset Pc} (hD : D ∈ X n) (hA : A ⊆ D) (hBp : B ⊆ pieces n)
    (hcov : ∀ i < n, ∀ j < n, (∃ a ∈ A, Covers a i j) ↔ (∃ b ∈ B, Covers b i j)) :
    ∀ b ∈ B, b ∉ D \ A := by
  intro b hb hbD
  rw [Finset.mem_sdiff] at hbD
  have hp := hBp hb
  rw [mem_pieces] at hp
  have cb : Covers b b.1 b.2.1 := by simp only [Covers]; omega
  obtain ⟨a, ha, ca⟩ := (hcov b.1 hp.1 b.2.1 hp.2.1).2 ⟨b, hb, cb⟩
  have e := cov_unique hD hp.1 hp.2.1 hbD.1 (hA ha) cb ca
  exact hbD.2 (by rw [e]; exact ha)

theorem bm_inv {n : ℕ} {D A B : Finset Pc} (hD : D ∈ X n) (hA : A ⊆ D) (hBp : B ⊆ pieces n)
    (hcov : ∀ i < n, ∀ j < n, (∃ a ∈ A, Covers a i j) ↔ (∃ b ∈ B, Covers b i j)) :
    ((D \ A) ∪ B) \ B ∪ A = D := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨h1, _⟩ | h1, h2⟩ | h1)
    · exact h1
    · exact absurd h1 h2
    · exact hA h1
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · left
      exact ⟨Or.inl ⟨hx, hxA⟩,
        fun hxB => bm_disj hD hA hBp hcov x hxB (Finset.mem_sdiff.2 ⟨hx, hxA⟩)⟩

noncomputable def sizeAt (D : Finset Pc) (i : ℕ) : ℕ :=
  (D.filter (fun q => Covers q i i)).sup (fun q => q.2.2)

theorem sizeAt_eq {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {q : Pc} (hq : q ∈ D) {i : ℕ}
    (hi : i < n) (c : Covers q i i) : sizeAt D i = q.2.2 := by
  have e : D.filter (fun q => Covers q i i) = {q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, cx⟩; exact cov_unique hD hi hi hx hq cx c
    · rintro rfl; exact ⟨hq, c⟩
  unfold sizeAt; rw [e, Finset.sup_singleton]

theorem fold_cell {n i : ℕ} (hi : i < n) : 2 * fold n i 1 + 1 ≤ n := by
  have := fold_spec n i 1 (by omega); omega

theorem move {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {PA PB : ℕ → ℕ → ℕ → Prop}
    (sA : ∀ u v t, PA u v t → PA v u t) (sB : ∀ u v t, PB u v t → PB v u t)
    (pA : ∀ u v t, PA u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t)
    (pB : ∀ u v t, PB u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t)
    (uB : ∀ u v t u' v' t' a b, PB u v t → PB u' v' t' → 2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
      Covers (u, v, t) a b → Covers (u', v', t') a b → u = u' ∧ v = v' ∧ t = t')
    (cAB : ∀ a b, 2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
      ((∃ u v t, PA u v t ∧ Covers (u, v, t) a b) ↔ (∃ u v t, PB u v t ∧ Covers (u, v, t) a b)))
    (mA : ∀ u v t, PA u v t → (u, v, t) ∈ D) :
    (D \ fset n PA) ∪ fset n PB ∈ X n ∧
      ((D \ fset n PA) ∪ fset n PB) \ fset n PB ∪ fset n PA = D := by
  have hA := fset_sub hD mA
  have hBp : fset n PB ⊆ pieces n := fun q hq => (mem_fset.1 hq).1
  have hcov : ∀ i < n, ∀ j < n,
      (∃ a ∈ fset n PA, Covers a i j) ↔ (∃ b ∈ fset n PB, Covers b i j) := by
    intro i hi j hj
    rw [fset_cov_iff pA hi hj, fset_cov_iff pB hi hj]
    exact cAB _ _ (fold_cell hi) (fold_cell hj)
  refine ⟨bm hD hA hBp (fun q hq => fset_sym sB hq) (fun q hq => fset_back sA hq) hcov ?_,
    bm_inv hD hA hBp hcov⟩
  intro i hi j hj b hb b' hb' c c'
  exact fset_uniq pB uB hi hj hb hb' c c'

def Cen (n : ℕ) (D : Finset Pc) : Prop :=
  ∃ q ∈ D, Covers q ((n - 1) / 2) ((n - 1) / 2) ∧ Covers q (n / 2) (n / 2) ∧ 2 ≤ q.2.2

theorem noncross {n : ℕ} {q : Pc} (hq : q ∈ pieces n) (h : 2 * (fold n q.1 q.2.2 + q.2.2) ≤ n)
    (c1 : Covers q ((n - 1) / 2) ((n - 1) / 2)) (c2 : Covers q (n / 2) (n / 2)) : False := by
  rw [mem_pieces] at hq
  have := fold_spec n q.1 q.2.2 (by omega)
  simp only [Covers] at c1 c2
  omega

theorem fset_noncross {n : ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ u v t, P u v t → 2 * (u + t) ≤ n ∨ t = 1) {q : Pc} (hq : q ∈ fset n P)
    (c1 : Covers q ((n - 1) / 2) ((n - 1) / 2)) (c2 : Covers q (n / 2) (n / 2))
    (h2 : 2 ≤ q.2.2) : False := by
  rw [mem_fset] at hq
  rcases hP _ _ _ hq.2 with h | h
  · exact noncross hq.1 h c1 c2
  · omega

theorem cen_move {n : ℕ} {D : Finset Pc} {PA PB : ℕ → ℕ → ℕ → Prop} (hA : fset n PA ⊆ D)
    (ncA : ∀ u v t, PA u v t → 2 * (u + t) ≤ n ∨ t = 1)
    (ncB : ∀ u v t, PB u v t → 2 * (u + t) ≤ n ∨ t = 1) :
    Cen n ((D \ fset n PA) ∪ fset n PB) ↔ Cen n D := by
  constructor
  · rintro ⟨q, hq, c1, c2, h2⟩
    rw [Finset.mem_union, Finset.mem_sdiff] at hq
    rcases hq with ⟨hq, _⟩ | hq
    · exact ⟨q, hq, c1, c2, h2⟩
    · exact (fset_noncross ncB hq c1 c2 h2).elim
  · rintro ⟨q, hq, c1, c2, h2⟩
    exact ⟨q, Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2
      ⟨hq, fun h => fset_noncross ncA h c1 c2 h2⟩)), c1, c2, h2⟩

def PCa (k u v t : ℕ) : Prop := t = k + 1 ∧ u = 0 ∧ v = 0

def PCb (k u v t : ℕ) : Prop :=
  (u = 0 ∧ v = 0 ∧ t = 1) ∨ (u = 1 ∧ v = 1 ∧ t = k) ∨ (t = 1 ∧ v = 0 ∧ 1 ≤ u ∧ u ≤ k) ∨
    (t = 1 ∧ u = 0 ∧ 1 ≤ v ∧ v ≤ k)

theorem PCa_s (k : ℕ) : ∀ u v t, PCa k u v t → PCa k v u t := by
  unfold PCa; intros; omega

theorem PCb_s (k : ℕ) : ∀ u v t, PCb k u v t → PCb k v u t := by
  unfold PCb; intros; omega

theorem PCa_p {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    ∀ u v t, PCa k u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t := by
  unfold PCa Pr; intros; omega

theorem PCb_p {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    ∀ u v t, PCb k u v t → 1 ≤ t ∧ Pr n u t ∧ Pr n v t := by
  unfold PCb Pr; intros; omega

theorem PCa_nc {n k : ℕ} (hn : 2 * k + 2 ≤ n) :
    ∀ u v t, PCa k u v t → 2 * (u + t) ≤ n ∨ t = 1 := by
  unfold PCa; intros; omega

theorem PCb_nc {n k : ℕ} (hn : 2 * k + 2 ≤ n) :
    ∀ u v t, PCb k u v t → 2 * (u + t) ≤ n ∨ t = 1 := by
  unfold PCb; intros; omega

theorem PCa_u {n k : ℕ} : ∀ u v t u' v' t' a b, PCa k u v t → PCa k u' v' t' →
    2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    Covers (u, v, t) a b → Covers (u', v', t') a b → u = u' ∧ v = v' ∧ t = t' := by
  intro u v t u' v' t' a b h1 h2 _ _ c1 c2
  simp only [PCa, Covers] at *; omega

theorem PCb_u {n k : ℕ} : ∀ u v t u' v' t' a b, PCb k u v t → PCb k u' v' t' →
    2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    Covers (u, v, t) a b → Covers (u', v', t') a b → u = u' ∧ v = v' ∧ t = t' := by
  intro u v t u' v' t' a b h1 h2 _ _ c1 c2
  simp only [PCb, Covers] at *; omega

theorem PC_cov {n k : ℕ} (hk : 1 ≤ k) : ∀ a b, 2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    ((∃ u v t, PCa k u v t ∧ Covers (u, v, t) a b) ↔
      (∃ u v t, PCb k u v t ∧ Covers (u, v, t) a b)) := by
  intro a b _ _
  constructor
  · rintro ⟨u, v, t, h, c⟩
    simp only [PCa, Covers] at h c
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ⟨0, 0, 1, Or.inl ⟨rfl, rfl, rfl⟩, by simp only [Covers]; omega⟩
    · exact ⟨0, b, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩)),
        by simp only [Covers]; omega⟩
    · exact ⟨a, 0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)),
        by simp only [Covers]; omega⟩
    · exact ⟨1, 1, k, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by simp only [Covers]; omega⟩
  · rintro ⟨u, v, t, h, c⟩
    simp only [PCb, Covers] at h c
    exact ⟨0, 0, k + 1, ⟨rfl, rfl, rfl⟩, by simp only [Covers]; omega⟩

theorem forcedC {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) {k : ℕ} (h0 : ((0, 0, 1) : Pc) ∈ D)
    (h1 : ((1, 1, k) : Pc) ∈ D) {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) (hun : u + 1 < n) :
    ((u, 0, 1) : Pc) ∈ D := by
  obtain ⟨q, hq, c⟩ := cov_exists hD (i := u) (j := 0) (by omega) (by omega)
  obtain ⟨x, y, t⟩ := q
  have hp := sub_pieces hD hq
  rw [mem_pieces] at hp
  simp only [Covers] at c hp
  by_cases ht : t = 1
  · have e1 : x = u := by omega
    have e2 : y = 0 := by omega
    subst e1 e2 ht; exact hq
  · exfalso
    by_cases hx : x = 0
    · have e := cov_unique hD (i := 0) (j := 0) (by omega) (by omega) hq h0
        (by simp only [Covers]; omega) (by simp only [Covers]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := cov_unique hD (i := x) (j := 1) (by omega) (by omega) hq h1
        (by simp only [Covers]; omega) (by simp only [Covers]; omega)
      simp only [Prod.mk.injEq] at e; omega

theorem corner {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) (hn : 0 < n) :
    ((0, 0, sizeAt D 0) : Pc) ∈ D ∧ 1 ≤ sizeAt D 0 := by
  obtain ⟨q, hq, c⟩ := cov_exists hD (i := 0) (j := 0) hn hn
  have hs := sizeAt_eq hD hq hn c
  obtain ⟨x, y, t⟩ := q
  have hp := sub_pieces hD hq
  rw [mem_pieces] at hp
  simp only [Covers] at c hp hs
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  subst hx hy
  rw [hs]
  exact ⟨hq, hp.2.2.1⟩

theorem q1_spec {n : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (hc : ¬ Cen n D)
    (h0 : ((0, 0, 1) : Pc) ∉ D) :
    1 ≤ sizeAt D 0 - 1 ∧ 2 * (sizeAt D 0 - 1) + 2 ≤ n ∧
      ((0, 0, sizeAt D 0 - 1 + 1) : Pc) ∈ D := by
  obtain ⟨hm, hs⟩ := corner hD (by omega)
  generalize sizeAt D 0 = s at hm hs ⊢
  have hs2 : 2 ≤ s := by
    by_contra h
    have e : s = 1 := by omega
    rw [e] at hm; exact h0 hm
  have hsn : 2 * s ≤ n := by
    by_contra h
    have hp := sub_pieces hD hm
    rw [mem_pieces] at hp
    simp only at hp
    have hr := sym_rot hD (sym_rot hD hm)
    have e := cov_unique hD (i := n - s) (j := n - s) (by omega) (by omega) hm hr
      (by simp only [Covers]; omega) (by simp only [rot, Covers]; omega)
    simp only [rot, Prod.mk.injEq, and_true] at e
    apply hc
    exact ⟨(0, 0, s), hm, by simp only [Covers]; omega, by simp only [Covers]; omega,
      by simp only; omega⟩
  refine ⟨by omega, by omega, ?_⟩
  have e : s - 1 + 1 = s := by omega
  rw [e]; exact hm

theorem p1_spec {n : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (hc : ¬ Cen n D)
    (h0 : ((0, 0, 1) : Pc) ∈ D) :
    ((1, 1, sizeAt D 1) : Pc) ∈ D ∧ 1 ≤ sizeAt D 1 ∧ 2 * sizeAt D 1 + 2 ≤ n := by
  obtain ⟨q, hq, c⟩ := cov_exists hD (i := 1) (j := 1) (by omega) (by omega)
  have hs := sizeAt_eq hD hq (by omega) c
  have hdg := diag hD hq (by omega) c
  obtain ⟨x, y, t⟩ := q
  have hp := sub_pieces hD hq
  rw [mem_pieces] at hp
  simp only [Covers] at c hp hs hdg
  have hx : x = 1 := by
    by_contra hx
    have hx0 : x = 0 := by omega
    have e := cov_unique hD (i := 0) (j := 0) (by omega) (by omega) hq h0
      (by simp only [Covers]; omega) (by simp only [Covers]; omega)
    simp only [Prod.mk.injEq] at e
    omega
  have hy : y = 1 := by omega
  subst hx hy
  rw [hs]
  refine ⟨hq, by omega, ?_⟩
  by_contra hlt
  have hr := sym_rot hD (sym_rot hD hq)
  by_cases hz : n - 1 - t = 0
  · have e := cov_unique hD (i := 0) (j := 0) (by omega) (by omega) hr h0
      (by simp only [rot, Covers]; omega) (by simp only [Covers]; omega)
    simp only [rot, Prod.mk.injEq] at e; omega
  · have e := cov_unique hD (i := n - 1 - t) (j := n - 1 - t) (by omega) (by omega) hq hr
      (by simp only [Covers]; omega) (by simp only [rot, Covers]; omega)
    simp only [rot, Prod.mk.injEq] at e
    apply hc
    exact ⟨(1, 1, t), hq, by simp only [Covers]; omega, by simp only [Covers]; omega,
      by simp only; omega⟩

theorem fold0 (n t : ℕ) : fold n 0 t = 0 := by
  unfold fold; simp

theorem cmove {n k : ℕ} {D : Finset Pc} (hD : D ∈ X n) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n)
    (hc : ¬ Cen n D) (h : ((0, 0, k + 1) : Pc) ∈ D) :
    (D \ fset n (PCa k)) ∪ fset n (PCb k) ∈ X n ∧
    ¬ Cen n ((D \ fset n (PCa k)) ∪ fset n (PCb k)) ∧
    ((0, 0, 1) : Pc) ∈ (D \ fset n (PCa k)) ∪ fset n (PCb k) ∧
    sizeAt ((D \ fset n (PCa k)) ∪ fset n (PCb k)) 1 = k ∧
    ((D \ fset n (PCa k)) ∪ fset n (PCb k)) \ fset n (PCb k) ∪ fset n (PCa k) = D := by
  have mA : ∀ u v t, PCa k u v t → (u, v, t) ∈ D := by
    intro u v t h'
    obtain ⟨e1, e2, e3⟩ := h'
    subst e1 e2 e3; exact h
  obtain ⟨r1, r2⟩ := move hD (PCa_s k) (PCb_s k) (PCa_p hk hkn) (PCb_p hk hkn) PCb_u
    (PC_cov hk) mA
  have hA := fset_sub hD mA
  have m11 : ((1, 1, k) : Pc) ∈ (D \ fset n (PCa k)) ∪ fset n (PCb k) := by
    apply Finset.mem_union_right
    rw [mem_fset, mem_pieces]
    have e : fold n 1 k = 1 := by
      have := fold_spec n 1 k (by omega); omega
    simp only [e]
    refine ⟨by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  refine ⟨r1, fun hc' => hc ((cen_move hA (PCa_nc hkn) (PCb_nc hkn)).1 hc'), ?_, ?_, r2⟩
  · apply Finset.mem_union_right
    rw [mem_fset, mem_pieces]
    simp only [fold0]
    refine ⟨by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · rw [sizeAt_eq r1 m11 (by omega) (by simp only [Covers]; omega)]

theorem cmove' {n k : ℕ} {D : Finset Pc} (hD : D ∈ X n) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n)
    (hc : ¬ Cen n D) (h0 : ((0, 0, 1) : Pc) ∈ D) (h1 : ((1, 1, k) : Pc) ∈ D) :
    (D \ fset n (PCb k)) ∪ fset n (PCa k) ∈ X n ∧
    ¬ Cen n ((D \ fset n (PCb k)) ∪ fset n (PCa k)) ∧
    ((0, 0, 1) : Pc) ∉ (D \ fset n (PCb k)) ∪ fset n (PCa k) ∧
    sizeAt ((D \ fset n (PCb k)) ∪ fset n (PCa k)) 0 = k + 1 ∧
    ((D \ fset n (PCb k)) ∪ fset n (PCa k)) \ fset n (PCa k) ∪ fset n (PCb k) = D := by
  have mB : ∀ u v t, PCb k u v t → (u, v, t) ∈ D := by
    intro u v t h'
    rcases h' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · subst e1 e2 e3; exact h0
    · subst e1 e2 e3; exact h1
    · subst e1 e2; exact forcedC hD h0 h1 e3 e4 (by omega)
    · subst e1 e2; exact sym_swp hD (forcedC hD h0 h1 e3 e4 (by omega))
  obtain ⟨r1, r2⟩ := move hD (PCb_s k) (PCa_s k) (PCb_p hk hkn) (PCa_p hk hkn) PCa_u
    (fun a b ha hb => (PC_cov hk a b ha hb).symm) mB
  have hB := fset_sub hD mB
  have m00 : ((0, 0, k + 1) : Pc) ∈ (D \ fset n (PCb k)) ∪ fset n (PCa k) := by
    apply Finset.mem_union_right
    rw [mem_fset, mem_pieces]
    simp only [fold0]
    refine ⟨by omega, ⟨rfl, rfl, rfl⟩⟩
  refine ⟨r1, fun hc' => hc ((cen_move hB (PCb_nc hkn) (PCa_nc hkn)).1 hc'), ?_, ?_, r2⟩
  · intro hm
    rw [Finset.mem_union, Finset.mem_sdiff] at hm
    rcases hm with ⟨_, hm⟩ | hm
    · apply hm
      rw [mem_fset, mem_pieces]
      simp only [fold0]
      refine ⟨by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [mem_fset] at hm
      obtain ⟨_, hm⟩ := hm
      simp only [PCa] at hm
      omega
  · rw [sizeAt_eq r1 m00 (by omega) (by simp only [Covers]; omega)]

open Classical in
noncomputable def X1 (n : ℕ) : Finset (Finset Pc) := (X n).filter (fun D => ¬ Cen n D)

open Classical in
noncomputable def X2 (n : ℕ) : Finset (Finset Pc) := (X n).filter (fun D => Cen n D)

open Classical in
noncomputable def P1 (n : ℕ) : Finset (Finset Pc) := (X1 n).filter (fun D => ((0, 0, 1) : Pc) ∈ D)

open Classical in
noncomputable def Q1 (n : ℕ) : Finset (Finset Pc) := (X1 n).filter (fun D => ((0, 0, 1) : Pc) ∉ D)

theorem memX1 {n : ℕ} {D : Finset Pc} : D ∈ X1 n ↔ D ∈ X n ∧ ¬ Cen n D := by
  unfold X1; simp only [Finset.mem_filter]

theorem memX2 {n : ℕ} {D : Finset Pc} : D ∈ X2 n ↔ D ∈ X n ∧ Cen n D := by
  unfold X2; simp only [Finset.mem_filter]

theorem memP1 {n : ℕ} {D : Finset Pc} :
    D ∈ P1 n ↔ D ∈ X n ∧ ¬ Cen n D ∧ ((0, 0, 1) : Pc) ∈ D := by
  unfold P1 X1; simp only [Finset.mem_filter]; tauto

theorem memQ1 {n : ℕ} {D : Finset Pc} :
    D ∈ Q1 n ↔ D ∈ X n ∧ ¬ Cen n D ∧ ((0, 0, 1) : Pc) ∉ D := by
  unfold Q1 X1; simp only [Finset.mem_filter]; tauto

noncomputable def cs (n : ℕ) (D : Finset Pc) : Finset Pc :=
  (D \ fset n (PCa (sizeAt D 0 - 1))) ∪ fset n (PCb (sizeAt D 0 - 1))

noncomputable def cm (n : ℕ) (D : Finset Pc) : Finset Pc :=
  (D \ fset n (PCb (sizeAt D 1))) ∪ fset n (PCa (sizeAt D 1))

theorem card_PQ {n : ℕ} (hn : 3 < n) : (Q1 n).card = (P1 n).card := by
  apply Finset.card_nbij' (cs n) (cm n)
  · intro D hD
    rw [Finset.mem_coe, memQ1] at hD
    obtain ⟨hX, hc, h0⟩ := hD
    obtain ⟨hk, hkn, hm⟩ := q1_spec hn hX hc h0
    obtain ⟨r1, r2, r3, _, _⟩ := cmove hX hk hkn hc hm
    rw [Finset.mem_coe, memP1]
    exact ⟨r1, r2, r3⟩
  · intro D hD
    rw [Finset.mem_coe, memP1] at hD
    obtain ⟨hX, hc, h0⟩ := hD
    obtain ⟨h1, hk, hkn⟩ := p1_spec hn hX hc h0
    obtain ⟨r1, r2, r3, _, _⟩ := cmove' hX hk hkn hc h0 h1
    rw [Finset.mem_coe, memQ1]
    exact ⟨r1, r2, r3⟩
  · intro D hD
    rw [Finset.mem_coe, memQ1] at hD
    obtain ⟨hX, hc, h0⟩ := hD
    obtain ⟨hk, hkn, hm⟩ := q1_spec hn hX hc h0
    obtain ⟨_, _, _, r4, r5⟩ := cmove hX hk hkn hc hm
    unfold cm cs
    rw [r4]
    exact r5
  · intro D hD
    rw [Finset.mem_coe, memP1] at hD
    obtain ⟨hX, hc, h0⟩ := hD
    obtain ⟨h1, hk, hkn⟩ := p1_spec hn hX hc h0
    obtain ⟨_, _, _, r4, r5⟩ := cmove' hX hk hkn hc h0 h1
    unfold cm cs
    rw [r4, Nat.add_sub_cancel]
    exact r5

def PZA (n t u v τ : ℕ) : Prop :=
  (τ = t ∧ u = n / 2 - t ∧ v = n / 2 - t) ∨
    (n % 2 = 1 ∧ τ = 1 ∧ ((u = n / 2 ∧ v = n / 2) ∨ (u = n / 2 ∧ n / 2 - t ≤ v ∧ v + 1 ≤ n / 2) ∨
      (v = n / 2 ∧ n / 2 - t ≤ u ∧ u + 1 ≤ n / 2)))

def PZB (n t u v τ : ℕ) : Prop := τ = n - 2 * (n / 2 - t) ∧ u = n / 2 - t ∧ v = n / 2 - t

theorem PZA_s (n t : ℕ) : ∀ u v τ, PZA n t u v τ → PZA n t v u τ := by
  unfold PZA; intros; omega

theorem PZB_s (n t : ℕ) : ∀ u v τ, PZB n t u v τ → PZB n t v u τ := by
  unfold PZB; intros; omega

theorem PZA_p {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n / 2) :
    ∀ u v τ, PZA n t u v τ → 1 ≤ τ ∧ Pr n u τ ∧ Pr n v τ := by
  unfold PZA Pr; intros; omega

theorem PZB_p {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n / 2) :
    ∀ u v τ, PZB n t u v τ → 1 ≤ τ ∧ Pr n u τ ∧ Pr n v τ := by
  unfold PZB Pr; intros; omega

theorem PZA_nc {n t : ℕ} (htn : t ≤ n / 2) :
    ∀ u v τ, PZA n t u v τ → 2 * (u + τ) ≤ n ∨ τ = 1 := by
  unfold PZA; intros; omega

theorem PZA_u {n t : ℕ} (htn : t ≤ n / 2) : ∀ u v τ u' v' τ' a b, PZA n t u v τ → PZA n t u' v' τ' →
    2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    Covers (u, v, τ) a b → Covers (u', v', τ') a b → u = u' ∧ v = v' ∧ τ = τ' := by
  intro u v τ u' v' τ' a b h1 h2 _ _ c1 c2
  simp only [PZA, Covers] at *; omega

theorem PZB_u {n t : ℕ} : ∀ u v τ u' v' τ' a b, PZB n t u v τ → PZB n t u' v' τ' →
    2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    Covers (u, v, τ) a b → Covers (u', v', τ') a b → u = u' ∧ v = v' ∧ τ = τ' := by
  intro u v τ u' v' τ' a b h1 h2 _ _ c1 c2
  simp only [PZB, Covers] at *; omega

theorem PZ_cov {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n / 2) : ∀ a b, 2 * a + 1 ≤ n → 2 * b + 1 ≤ n →
    ((∃ u v τ, PZA n t u v τ ∧ Covers (u, v, τ) a b) ↔
      (∃ u v τ, PZB n t u v τ ∧ Covers (u, v, τ) a b)) := by
  intro a b ha hb
  constructor
  · rintro ⟨u, v, τ, h, c⟩
    simp only [PZA, Covers] at h c
    exact ⟨n / 2 - t, n / 2 - t, n - 2 * (n / 2 - t), ⟨rfl, rfl, rfl⟩,
      by simp only [Covers]; omega⟩
  · rintro ⟨u, v, τ, h, c⟩
    simp only [PZB, Covers] at h c
    by_cases ha' : a + 1 ≤ n / 2 <;> by_cases hb' : b + 1 ≤ n / 2
    · exact ⟨n / 2 - t, n / 2 - t, t, Or.inl ⟨rfl, rfl, rfl⟩, by simp only [Covers]; omega⟩
    · exact ⟨a, n / 2, 1, Or.inr ⟨by omega, rfl, Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)⟩,
        by simp only [Covers]; omega⟩
    · exact ⟨n / 2, b, 1, Or.inr ⟨by omega, rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩,
        by simp only [Covers]; omega⟩
    · exact ⟨n / 2, n / 2, 1, Or.inr ⟨by omega, rfl, Or.inl ⟨by omega, by omega⟩⟩,
        by simp only [Covers]; omega⟩

theorem forcedZ {n : ℕ} {D : Finset Pc} (hD : D ∈ X n) (hodd : n % 2 = 1) {t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n / 2) (hc : ((n / 2, n / 2, 1) : Pc) ∈ D)
    (hk : ((n / 2 - t, n / 2 - t, t) : Pc) ∈ D) {v : ℕ} (hv1 : n / 2 - t ≤ v)
    (hv2 : v + 1 ≤ n / 2) : ((n / 2, v, 1) : Pc) ∈ D := by
  obtain ⟨q, hq, c⟩ := cov_exists hD (i := n / 2) (j := v) (by omega) (by omega)
  obtain ⟨x, y, s⟩ := q
  have hp := sub_pieces hD hq
  rw [mem_pieces] at hp
  simp only [Covers] at c hp
  by_cases hs : s = 1
  · have e1 : x = n / 2 := by omega
    have e2 : y = v := by omega
    subst e1 e2 hs; exact hq
  · exfalso
    by_cases hx : x + 1 ≤ n / 2
    · have e := cov_unique hD (i := n / 2 - 1) (j := v) (by omega) (by omega) hq hk
        (by simp only [Covers]; omega) (by simp only [Covers]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have hr := sym_rot hD (sym_rot hD (sym_rot hD hk))
      have e := cov_unique hD (i := n / 2 + 1) (j := v) (by omega) (by omega) hq hr
        (by simp only [Covers]; omega) (by simp only [rot, Covers]; omega)
      simp only [rot, Prod.mk.injEq] at e; omega

theorem zx1_spec {n : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (hc : ¬ Cen n D) :
    ((n / 2 - sizeAt D (n / 2 - 1), n / 2 - sizeAt D (n / 2 - 1), sizeAt D (n / 2 - 1)) : Pc) ∈ D ∧
    1 ≤ sizeAt D (n / 2 - 1) ∧ sizeAt D (n / 2 - 1) ≤ n / 2 ∧
    (n % 2 = 1 → ((n / 2, n / 2, 1) : Pc) ∈ D) := by
  obtain ⟨q, hq, c⟩ := cov_exists hD (i := n / 2 - 1) (j := n / 2 - 1) (by omega) (by omega)
  have hs := sizeAt_eq hD hq (by omega) c
  have hdg := diag hD hq (by omega) c
  obtain ⟨x, y, t⟩ := q
  have hp := sub_pieces hD hq
  rw [mem_pieces] at hp
  simp only [Covers] at c hp hs hdg
  have hxt : x + t = n / 2 := by
    by_contra hne
    apply hc
    exact ⟨(x, y, t), hq, by simp only [Covers]; omega, by simp only [Covers]; omega,
      by simp only; omega⟩
  rw [hs]
  have e1 : x = n / 2 - t := by omega
  have e2 : y = n / 2 - t := by omega
  subst e1 e2
  refine ⟨hq, by omega, by omega, ?_⟩
  intro hodd
  obtain ⟨q', hq', c'⟩ := cov_exists hD (i := n / 2) (j := n / 2) (by omega) (by omega)
  have hdg' := diag hD hq' (by omega) c'
  have hp' := sub_pieces hD hq'
  have hr := sym_rot hD (sym_rot hD hq')
  have cr := cov_rot (rot_pieces hp') (by omega) (cov_rot hp' (by omega) c')
  have e := cov_unique hD (i := n / 2) (j := n / 2) (by omega) (by omega) hq' hr c'
    (by have : n - 1 - n / 2 = n / 2 := by omega
        rw [this] at cr
        exact cr)
  obtain ⟨x', y', t'⟩ := q'
  rw [mem_pieces] at hp'
  simp only [Covers] at c' hp' hdg'
  simp only [rot, Prod.mk.injEq, and_true] at e
  have ht' : t' = 1 := by
    by_contra hne
    apply hc
    exact ⟨(x', y', t'), hq', by simp only [Covers]; omega, by simp only [Covers]; omega,
      by simp only; omega⟩
  have e3 : x' = n / 2 := by omega
  have e4 : y' = n / 2 := by omega
  subst e3 e4 ht'
  exact hq'

theorem zx2_spec {n : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (hc : Cen n D) :
    ((n / 2 - sizeAt D ((n - 1) / 2) / 2, n / 2 - sizeAt D ((n - 1) / 2) / 2,
        n - 2 * (n / 2 - sizeAt D ((n - 1) / 2) / 2)) : Pc) ∈ D ∧
    1 ≤ sizeAt D ((n - 1) / 2) / 2 ∧ sizeAt D ((n - 1) / 2) / 2 ≤ n / 2 := by
  obtain ⟨q, hq, c1, c2, h2⟩ := hc
  have hs := sizeAt_eq hD hq (by omega) c1
  have hdg := diag hD hq (by omega) c1
  have hp := sub_pieces hD hq
  have hr := sym_rot hD (sym_rot hD hq)
  have cr := cov_rot (rot_pieces hp) (by omega) (cov_rot hp (by omega) c2)
  have e := cov_unique hD (i := (n - 1) / 2) (j := (n - 1) / 2) (by omega) (by omega) hq hr c1
    (by have : n - 1 - n / 2 = (n - 1) / 2 := by omega
        rw [this] at cr
        exact cr)
  obtain ⟨x, y, t⟩ := q
  rw [mem_pieces] at hp
  simp only [Covers] at c1 c2 hp hdg hs h2
  simp only [rot, Prod.mk.injEq, and_true] at e
  rw [hs]
  have e1 : n / 2 - t / 2 = x := by omega
  have e2 : n - 2 * (n / 2 - t / 2) = t := by omega
  rw [e2, e1]
  have e3 : y = x := by omega
  subst e3
  exact ⟨hq, by omega, by omega⟩

theorem big_mem {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n / 2) :
    ((n / 2 - t, n / 2 - t, n - 2 * (n / 2 - t)) : Pc) ∈ fset n (PZB n t) := by
  rw [mem_fset, mem_pieces]
  have e : fold n (n / 2 - t) (n - 2 * (n / 2 - t)) = n / 2 - t := by
    have := fold_spec n (n / 2 - t) (n - 2 * (n / 2 - t)) (by omega); omega
  simp only [e]
  exact ⟨by omega, ⟨rfl, rfl, rfl⟩⟩

theorem small_mem {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n / 2) :
    ((n / 2 - t, n / 2 - t, t) : Pc) ∈ fset n (PZA n t) := by
  rw [mem_fset, mem_pieces]
  have e : fold n (n / 2 - t) t = n / 2 - t := by
    have := fold_spec n (n / 2 - t) t (by omega); omega
  simp only [e]
  exact ⟨by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩

theorem zmove {n t : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (ht : 1 ≤ t) (htn : t ≤ n / 2)
    (mA : ∀ u v τ, PZA n t u v τ → (u, v, τ) ∈ D) :
    (D \ fset n (PZA n t)) ∪ fset n (PZB n t) ∈ X n ∧
    Cen n ((D \ fset n (PZA n t)) ∪ fset n (PZB n t)) ∧
    sizeAt ((D \ fset n (PZA n t)) ∪ fset n (PZB n t)) ((n - 1) / 2) / 2 = t ∧
    ((D \ fset n (PZA n t)) ∪ fset n (PZB n t)) \ fset n (PZB n t) ∪ fset n (PZA n t) = D := by
  obtain ⟨r1, r2⟩ := move hD (PZA_s n t) (PZB_s n t) (PZA_p ht htn) (PZB_p ht htn) PZB_u
    (PZ_cov ht htn) mA
  have hm := Finset.mem_union_right (D \ fset n (PZA n t)) (big_mem ht htn)
  have c1 : Covers ((n / 2 - t, n / 2 - t, n - 2 * (n / 2 - t)) : Pc) ((n - 1) / 2) ((n - 1) / 2) := by
    simp only [Covers]; omega
  refine ⟨r1, ⟨_, hm, c1, by simp only [Covers]; omega, by simp only; omega⟩, ?_, r2⟩
  rw [sizeAt_eq r1 hm (by omega) c1]
  show (n - 2 * (n / 2 - t)) / 2 = t
  omega

theorem zmove' {n t : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (ht : 1 ≤ t) (htn : t ≤ n / 2)
    (hb : ((n / 2 - t, n / 2 - t, n - 2 * (n / 2 - t)) : Pc) ∈ D) :
    (D \ fset n (PZB n t)) ∪ fset n (PZA n t) ∈ X n ∧
    ¬ Cen n ((D \ fset n (PZB n t)) ∪ fset n (PZA n t)) ∧
    sizeAt ((D \ fset n (PZB n t)) ∪ fset n (PZA n t)) (n / 2 - 1) = t ∧
    ((D \ fset n (PZB n t)) ∪ fset n (PZA n t)) \ fset n (PZA n t) ∪ fset n (PZB n t) = D := by
  have mB : ∀ u v τ, PZB n t u v τ → (u, v, τ) ∈ D := by
    intro u v τ h'
    obtain ⟨e1, e2, e3⟩ := h'
    subst e1 e2 e3; exact hb
  obtain ⟨r1, r2⟩ := move hD (PZB_s n t) (PZA_s n t) (PZB_p ht htn) (PZA_p ht htn) (PZA_u htn)
    (fun a b ha hb => (PZ_cov ht htn a b ha hb).symm) mB
  have hm := Finset.mem_union_right (D \ fset n (PZB n t)) (small_mem ht htn)
  refine ⟨r1, ?_, ?_, r2⟩
  · rintro ⟨q, hq, c1, c2, h2⟩
    rw [Finset.mem_union, Finset.mem_sdiff] at hq
    rcases hq with ⟨hq, hq2⟩ | hq
    · have cb : Covers ((n / 2 - t, n / 2 - t, n - 2 * (n / 2 - t)) : Pc) ((n - 1) / 2)
          ((n - 1) / 2) := by simp only [Covers]; omega
      have e := cov_unique hD (by omega) (by omega) hq hb c1 cb
      rw [e] at hq2
      exact hq2 (big_mem ht htn)
    · exact fset_noncross (PZA_nc htn) hq c1 c2 h2
  · rw [sizeAt_eq r1 hm (by omega) (by simp only [Covers]; omega)]

noncomputable def zm (n : ℕ) (D : Finset Pc) : Finset Pc :=
  (D \ fset n (PZA n (sizeAt D (n / 2 - 1)))) ∪ fset n (PZB n (sizeAt D (n / 2 - 1)))

noncomputable def zs (n : ℕ) (D : Finset Pc) : Finset Pc :=
  (D \ fset n (PZB n (sizeAt D ((n - 1) / 2) / 2))) ∪ fset n (PZA n (sizeAt D ((n - 1) / 2) / 2))

theorem mA_of {n : ℕ} (hn : 3 < n) {D : Finset Pc} (hD : D ∈ X n) (hc : ¬ Cen n D) :
    ∀ u v τ, PZA n (sizeAt D (n / 2 - 1)) u v τ → (u, v, τ) ∈ D := by
  obtain ⟨h1, h2, h3, h4⟩ := zx1_spec hn hD hc
  generalize sizeAt D (n / 2 - 1) = t at h1 h2 h3 ⊢
  intro u v τ h
  rcases h with ⟨e1, e2, e3⟩ | ⟨hodd, e1, h⟩
  · subst e1 e2 e3; exact h1
  · subst e1
    rcases h with ⟨e2, e3⟩ | ⟨e2, e3, e4⟩ | ⟨e2, e3, e4⟩
    · subst e2 e3; exact h4 hodd
    · subst e2; exact forcedZ hD hodd h2 h3 (h4 hodd) h1 e3 e4
    · subst e2; exact sym_swp hD (forcedZ hD hodd h2 h3 (h4 hodd) h1 e3 e4)

theorem card_Z {n : ℕ} (hn : 3 < n) : (X1 n).card = (X2 n).card := by
  apply Finset.card_nbij' (zm n) (zs n)
  · intro D hD
    rw [Finset.mem_coe, memX1] at hD
    obtain ⟨hX, hc⟩ := hD
    obtain ⟨_, h2, h3, _⟩ := zx1_spec hn hX hc
    obtain ⟨r1, r2, _, _⟩ := zmove hn hX h2 h3 (mA_of hn hX hc)
    rw [Finset.mem_coe, memX2]
    exact ⟨r1, r2⟩
  · intro D hD
    rw [Finset.mem_coe, memX2] at hD
    obtain ⟨hX, hc⟩ := hD
    obtain ⟨h1, h2, h3⟩ := zx2_spec hn hX hc
    obtain ⟨r1, r2, _, _⟩ := zmove' hn hX h2 h3 h1
    rw [Finset.mem_coe, memX1]
    exact ⟨r1, r2⟩
  · intro D hD
    rw [Finset.mem_coe, memX1] at hD
    obtain ⟨hX, hc⟩ := hD
    obtain ⟨_, h2, h3, _⟩ := zx1_spec hn hX hc
    obtain ⟨_, _, r3, r4⟩ := zmove hn hX h2 h3 (mA_of hn hX hc)
    unfold zs zm
    rw [r3]
    exact r4
  · intro D hD
    rw [Finset.mem_coe, memX2] at hD
    obtain ⟨hX, hc⟩ := hD
    obtain ⟨h1, h2, h3⟩ := zx2_spec hn hX hc
    obtain ⟨_, _, r3, r4⟩ := zmove' hn hX h2 h3 h1
    unfold zs zm
    rw [r3]
    exact r4

open Classical in
theorem card_X (n : ℕ) : (X n).card = (X1 n).card + (X2 n).card := by
  unfold X1 X2
  rw [add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

open Classical in
theorem card_X1 (n : ℕ) : (X1 n).card = (P1 n).card + (Q1 n).card := by
  unfold P1 Q1
  exact (Finset.card_filter_add_card_filter_not _).symm

theorem four_dvd {n : ℕ} (hn : 3 < n) : 4 ∣ a n := by
  rw [a_eq, card_X, card_X1, ← card_Z hn, card_X1, card_PQ hn]
  exact ⟨(P1 n).card, by ring⟩

end OMA.A226978P

theorem OMA.solution : type_of% @OMA.S_oeis_a226978.main := by
  intro n hn
  exact OMA.A226978P.four_dvd hn
