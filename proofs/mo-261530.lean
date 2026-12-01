import OMAStatements.S_mo_261530
import Mathlib

/-
The faces of a Farey diagram are triangles or quadrangles (MathOverflow 261530).

1. Let `L` be the set of the integer pairs `c = (u, v) ≠ 0` with `|u| ≤ m`, `|v| ≤ n`, together with
   `(1, 0), (-1, 0), (0, 1), (0, -1)`, and let `c q = u x + v y` for `q = (x, y)`. If `q` is a point of the
   open square that is on no Farey line, then no `c q` with `c` in `L` is an integer: a line through
   a point of the open square meets the border in two points, since every ray leaves the square.
2. So the face of `p` is the set of the points `q` with `c q > ⌊c p⌋` for all `c` in `L`: this set is convex,
   it meets no Farey line (use `c` and `-c`), and by the intermediate value theorem the component of `p`
   is contained in it. Its closure is the polygon `P` of the points with `c q ≥ ⌊c p⌋` for all `c` in `L`.
3. Two different elements `c, c'` of `L` in the same half-open quadrant have a difference in `L`. Suppose
   that a minimal set `I` of constraints of `P` contains both, and that `c p - ⌊c p⌋ > c' p - ⌊c' p⌋` (the
   two numbers are different by step 1). Then `(c - c') q ≥ ⌊(c - c') p⌋ ≥ ⌊c p⌋ - ⌊c' p⌋` on `P`, so
   `c q - ⌊c p⌋ ≥ c' q - ⌊c' p⌋` on `P`. Since `c` cannot be omitted, there is a point `q` of `P` with
   `c q = ⌊c p⌋` at which all other constraints of `I` are strict, a contradiction. So `I` contains at
   most one element of every quadrant, and it has at most four elements.
4. At an extreme point of `P` at least two constraints of `I` are equalities (otherwise the point can be
   moved in two opposite directions), and for every constraint of `I` at most two extreme points satisfy the
   equality (of three points on a line one lies between the others). Double counting gives at most four
   extreme points.
5. There are at least three extreme points: `P` is compact and convex, so it is the closed convex hull of
   its extreme points, and it contains a neighbourhood of `p`, so it is not contained in a line.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M1.Farey

open Set OMA.S_mo_261530

/-! Part 1: linear forms with integer coefficients. -/

/-- A linear form with integer coefficients. -/
def lf (c : ℤ × ℤ) (q : ℝ × ℝ) : ℝ := (c.1 : ℝ) * q.1 + (c.2 : ℝ) * q.2

lemma lf_add (c : ℤ × ℤ) (p q : ℝ × ℝ) : lf c (p + q) = lf c p + lf c q := by
  unfold lf
  rw [Prod.fst_add, Prod.snd_add]
  ring

lemma lf_smul (c : ℤ × ℤ) (t : ℝ) (q : ℝ × ℝ) : lf c (t • q) = t * lf c q := by
  unfold lf
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
  ring

lemma lf_sub (c : ℤ × ℤ) (p q : ℝ × ℝ) : lf c (p - q) = lf c p - lf c q := by
  unfold lf
  rw [Prod.fst_sub, Prod.snd_sub]
  ring

lemma lf_sub_left (c c' : ℤ × ℤ) (q : ℝ × ℝ) : lf (c - c') q = lf c q - lf c' q := by
  unfold lf
  rw [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma lf_neg_left (c : ℤ × ℤ) (q : ℝ × ℝ) : lf (-c) q = -lf c q := by
  unfold lf
  rw [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

lemma lf_cont (c : ℤ × ℤ) : Continuous (lf c) := by
  unfold lf
  fun_prop

lemma lf_combo (c : ℤ × ℤ) (a b : ℝ) (p q : ℝ × ℝ) :
    lf c (a • p + b • q) = a * lf c p + b * lf c q := by
  rw [lf_add, lf_smul, lf_smul]

/-- The coefficient pairs of the lines and of the sides of the square. -/
noncomputable def LL (m n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(n : ℤ)) n).erase 0) ∪
    {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma mem_LL {m n : ℕ} {c : ℤ × ℤ} : c ∈ LL m n ↔ (c ≠ 0 ∧ |c.1| ≤ (m : ℤ) ∧ |c.2| ≤ (n : ℤ)) ∨
    c = (1, 0) ∨ c = (-1, 0) ∨ c = (0, 1) ∨ c = (0, -1) := by
  unfold LL
  rw [Finset.mem_union, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    abs_le, abs_le]
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma LL_ne {m n : ℕ} {c : ℤ × ℤ} (h : c ∈ LL m n) : c ≠ 0 := by
  rcases mem_LL.1 h with h | rfl | rfl | rfl | rfl
  · exact h.1
  · decide
  · decide
  · decide
  · decide

lemma LL_neg {m n : ℕ} {c : ℤ × ℤ} (h : c ∈ LL m n) : -c ∈ LL m n := by
  rcases mem_LL.1 h with h | rfl | rfl | rfl | rfl
  · refine mem_LL.2 (Or.inl ⟨neg_ne_zero.2 h.1, ?_, ?_⟩)
    · rw [Prod.fst_neg, abs_neg]; exact h.2.1
    · rw [Prod.snd_neg, abs_neg]; exact h.2.2
  · exact mem_LL.2 (Or.inr (Or.inr (Or.inl rfl)))
  · exact mem_LL.2 (Or.inr (Or.inl rfl))
  · exact mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- The four half-open quadrants. -/
def qd (c : ℤ × ℤ) : Fin 4 :=
  if 0 < c.1 ∧ 0 ≤ c.2 then 0 else if c.1 ≤ 0 ∧ 0 < c.2 then 1 else
    if c.1 < 0 ∧ c.2 ≤ 0 then 2 else 3

lemma qd_cases {c c' : ℤ × ℤ} (h0 : ¬ (c.1 = 0 ∧ c.2 = 0)) (h0' : ¬ (c'.1 = 0 ∧ c'.2 = 0))
    (h : qd c = qd c') :
    (0 < c.1 ∧ 0 ≤ c.2 ∧ 0 < c'.1 ∧ 0 ≤ c'.2) ∨ (c.1 ≤ 0 ∧ 0 < c.2 ∧ c'.1 ≤ 0 ∧ 0 < c'.2) ∨
    (c.1 < 0 ∧ c.2 ≤ 0 ∧ c'.1 < 0 ∧ c'.2 ≤ 0) ∨ (0 ≤ c.1 ∧ c.2 < 0 ∧ 0 ≤ c'.1 ∧ c'.2 < 0) := by
  unfold qd at h
  split_ifs at h <;> omega

/-- The difference of two pairs in one quadrant. -/
lemma qd_sub {m n : ℕ} {c c' : ℤ × ℤ} (h : c ∈ LL m n) (h' : c' ∈ LL m n) (hne : c ≠ c')
    (hq : qd c = qd c') : c - c' ∈ LL m n := by
  have h1 := mem_LL.1 h
  have h2 := mem_LL.1 h'
  have n1 := LL_ne h
  have n2 := LL_ne h'
  have h3 := qd_cases (fun e => n1 (Prod.ext e.1 e.2)) (fun e => n2 (Prod.ext e.1 e.2)) hq
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  simp only [abs_le, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero] at h1 h2 h3 hne
  refine mem_LL.2 (Or.inl ⟨?_, ?_, ?_⟩)
  · rw [Prod.mk_sub_mk]
    intro h4
    rw [Prod.mk_eq_zero] at h4
    omega
  · rw [Prod.mk_sub_mk, abs_le]
    constructor <;> dsimp only <;> omega
  · rw [Prod.mk_sub_mk, abs_le]
    constructor <;> dsimp only <;> omega

/-! Part 2: the lines. -/

lemma exit_point {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {D : ℝ × ℝ} (hD : D ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • D ∈ border := by
  have hint : interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [interior_prod_eq, interior_Icc]
  by_contra hcon
  push Not at hcon
  have hR : IsPreconnected ((fun t : ℝ => q + t • D) '' Ici 0) := by
    refine isPreconnected_Ici.image _ (Continuous.continuousOn ?_)
    fun_prop
  have hq0 : q ∈ (fun t : ℝ => q + t • D) '' Ici 0 := ⟨0, mem_Ici.2 le_rfl, by simp⟩
  have hsub : (fun t : ℝ => q + t • D) '' Ici 0 ⊆ interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∪
      (closure (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    have hfr : q + t • D ∈ border := ⟨h.2, h.1⟩
    rcases (mem_Ici.1 ht).lt_or_eq with h0 | h0
    · exact hcon t h0 hfr
    · rw [← h0, zero_smul, add_zero] at hfr
      apply hfr.2
      rw [hint]
      exact hq
  have hdis : Disjoint (interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (closure (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))ᶜ :=
    disjoint_left.2 fun z hz hz' => hz' (interior_subset_closure hz)
  have hall := hR.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdis hsub
    ⟨q, hq0, by rw [hint]; exact hq⟩
  rw [hint] at hall
  have hcoord : D.1 ≠ 0 ∨ D.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (Prod.ext h.1 h.2)
  rcases hcoord with h1 | h1
  · have h2 := (hall ⟨2 / |D.1|, mem_Ici.2 (by positivity), rfl⟩).1
    have h3 : (q + (2 / |D.1|) • D).1 = q.1 + 2 / |D.1| * D.1 := rfl
    have h4 : 0 < |D.1| := abs_pos.2 h1
    rw [h3] at h2
    have hq1 := hq.1
    rcases abs_choice D.1 with h5 | h5
    · rw [h5, div_mul_cancel₀ _ h1] at h2
      linarith [h2.2, hq1.1]
    · have h6 : 2 / |D.1| * D.1 = -2 := by
        rw [h5]; field_simp
      rw [h6] at h2
      linarith [h2.1, hq1.2]
  · have h2 := (hall ⟨2 / |D.2|, mem_Ici.2 (by positivity), rfl⟩).2
    have h3 : (q + (2 / |D.2|) • D).2 = q.2 + 2 / |D.2| * D.2 := rfl
    rw [h3] at h2
    have hq1 := hq.2
    rcases abs_choice D.2 with h5 | h5
    · rw [h5, div_mul_cancel₀ _ h1] at h2
      linarith [h2.2, hq1.1]
    · have h6 : 2 / |D.2| * D.2 = -2 := by
        rw [h5]; field_simp
      rw [h6] at h2
      linarith [h2.1, hq1.2]

lemma two_border {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {c : ℤ × ℤ} (hc : c ≠ 0) :
    2 ≤ ({p : ℝ × ℝ | lf c p = lf c q} ∩ border).encard := by
  have hD : ((-(c.2 : ℝ), (c.1 : ℝ)) : ℝ × ℝ) ≠ 0 := by
    intro h
    rw [Prod.mk_eq_zero, neg_eq_zero, Int.cast_eq_zero, Int.cast_eq_zero] at h
    exact hc (Prod.ext h.2 h.1)
  have hlf : lf c (-(c.2 : ℝ), (c.1 : ℝ)) = 0 := by
    unfold lf; dsimp only; ring
  obtain ⟨t, ht, ht'⟩ := exit_point hq hD
  obtain ⟨s, hs, hs'⟩ := exit_point hq (neg_ne_zero.2 hD)
  have hne : q + t • ((-(c.2 : ℝ), (c.1 : ℝ)) : ℝ × ℝ) ≠ q + s • -((-(c.2 : ℝ), (c.1 : ℝ)) : ℝ × ℝ) := by
    intro h
    have h1 := add_left_cancel h
    rw [smul_neg, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact hD h1
  rw [← encard_pair hne]
  refine encard_le_encard ?_
  intro z hz
  rcases hz with rfl | rfl
  · refine ⟨?_, ht'⟩
    show lf c _ = lf c q
    rw [lf_add, lf_smul, hlf, mul_zero, add_zero]
  · refine ⟨?_, hs'⟩
    show lf c _ = lf c q
    rw [smul_neg, ← sub_eq_add_neg, lf_sub, lf_smul, hlf, mul_zero, sub_zero]

lemma not_int {m n : ℕ} {q : ℝ × ℝ} (hq : q ∈ faceRegion m n) {c : ℤ × ℤ} (hc : c ∈ LL m n)
    (j : ℤ) : lf c q ≠ j := by
  intro h
  have hsq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hq.1
  have h1 := hsq.1.1
  have h2 := hsq.1.2
  have h3 := hsq.2.1
  have h4 := hsq.2.2
  have hno : ∀ x : ℝ, 0 < x → x < 1 → ∀ j : ℤ, x ≠ j := by
    intro x h0 h1 j hj
    rw [hj] at h0 h1
    have h0' : (0 : ℤ) < j := by exact_mod_cast h0
    have h1' : j < (1 : ℤ) := by exact_mod_cast h1
    omega
  rcases mem_LL.1 hc with ⟨h5, h6, h7⟩ | rfl | rfl | rfl | rfl
  · apply hq.2
    refine mem_iUnion₂.2 ⟨{p : ℝ × ℝ | (c.1 : ℝ) * p.1 + (c.2 : ℝ) * p.2 + ((-j : ℤ) : ℝ) = 0},
      ⟨c.1, c.2, -j, ?_, h6, h7, rfl, ?_⟩, ?_⟩
    · by_contra h8
      push Not at h8
      exact h5 (Prod.ext h8.1 h8.2)
    · have h9 : {p : ℝ × ℝ | (c.1 : ℝ) * p.1 + (c.2 : ℝ) * p.2 + ((-j : ℤ) : ℝ) = 0} =
          {p : ℝ × ℝ | lf c p = lf c q} := by
        ext p
        show (c.1 : ℝ) * p.1 + (c.2 : ℝ) * p.2 + ((-j : ℤ) : ℝ) = 0 ↔ lf c p = lf c q
        rw [h]
        unfold lf
        push_cast
        constructor <;> intro h10 <;> linarith
      rw [h9]
      exact two_border hsq h5
    · show (c.1 : ℝ) * q.1 + (c.2 : ℝ) * q.2 + ((-j : ℤ) : ℝ) = 0
      unfold lf at h
      push_cast
      linarith
  · apply hno q.1 h1 h2 j
    rw [← h]; simp [lf]
  · apply hno q.1 h1 h2 (-j)
    push_cast
    rw [← h]; simp [lf]
  · apply hno q.2 h3 h4 j
    rw [← h]; simp [lf]
  · apply hno q.2 h3 h4 (-j)
    push_cast
    rw [← h]; simp [lf]

/-- The face of a point. -/
def CC (m n : ℕ) (p : ℝ × ℝ) : Set (ℝ × ℝ) := {q | ∀ c ∈ LL m n, (⌊lf c p⌋ : ℝ) < lf c q}

lemma mem_CC_self {m n : ℕ} {p : ℝ × ℝ} (hp : p ∈ faceRegion m n) : p ∈ CC m n p := by
  intro c hc
  exact lt_of_le_of_ne (Int.floor_le _) (not_int hp hc _).symm

lemma comp_eq {m n : ℕ} {p : ℝ × ℝ} (hp : p ∈ faceRegion m n) :
    connectedComponentIn (faceRegion m n) p = CC m n p := by
  apply Subset.antisymm
  · intro q hq c hc
    by_contra hcon
    push Not at hcon
    have hpre : IsPreconnected (connectedComponentIn (faceRegion m n) p) :=
      isPreconnected_connectedComponentIn
    have hmem : p ∈ connectedComponentIn (faceRegion m n) p := mem_connectedComponentIn hp
    have hiv := hpre.intermediate_value hq hmem (lf_cont c).continuousOn
    obtain ⟨r, hr, hr'⟩ := hiv ⟨hcon, Int.floor_le _⟩
    exact not_int (connectedComponentIn_subset _ _ hr) hc _ hr'
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_CC_self hp) ?_
    · refine Convex.isPreconnected ?_
      intro x hx y hy a b ha hb hab c hc
      have h1 := hx c hc
      have h2 := hy c hc
      rw [lf_combo]
      rcases ha.lt_or_eq with h3 | h3
      · have h4 := mul_lt_mul_of_pos_left h1 h3
        have h5 := mul_le_mul_of_nonneg_left h2.le hb
        have h6 : (⌊lf c p⌋ : ℝ) = a * ⌊lf c p⌋ + b * ⌊lf c p⌋ := by rw [← add_mul, hab, one_mul]
        rw [h6]
        exact add_lt_add_of_lt_of_le h4 h5
      · rw [← h3, zero_add] at hab
        rw [← h3, hab]
        linarith
    · intro q hq
      have e1 := hq (1, 0) (mem_LL.2 (Or.inr (Or.inl rfl)))
      have e2 := hq (-1, 0) (mem_LL.2 (Or.inr (Or.inr (Or.inl rfl))))
      have e3 := hq (0, 1) (mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have e4 := hq (0, -1) (mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have hsq : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hp.1
      have f1 : ⌊lf (1, 0) p⌋ = 0 := by
        rw [Int.floor_eq_iff]; simp only [lf]; push_cast
        constructor <;> linarith [hsq.1.1, hsq.1.2]
      have f2 : ⌊lf (-1, 0) p⌋ = -1 := by
        rw [Int.floor_eq_iff]; simp only [lf]; push_cast
        constructor <;> linarith [hsq.1.1, hsq.1.2]
      have f3 : ⌊lf (0, 1) p⌋ = 0 := by
        rw [Int.floor_eq_iff]; simp only [lf]; push_cast
        constructor <;> linarith [hsq.2.1, hsq.2.2]
      have f4 : ⌊lf (0, -1) p⌋ = -1 := by
        rw [Int.floor_eq_iff]; simp only [lf]; push_cast
        constructor <;> linarith [hsq.2.1, hsq.2.2]
      rw [f1] at e1
      rw [f2] at e2
      rw [f3] at e3
      rw [f4] at e4
      simp only [lf] at e1 e2 e3 e4
      push_cast at e1 e2 e3 e4
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      intro hU
      obtain ⟨L, ⟨u, v, w, huv, hu, hv, rfl, -⟩, hqL⟩ := mem_iUnion₂.1 hU
      have hc : ((u, v) : ℤ × ℤ) ∈ LL m n := by
        refine mem_LL.2 (Or.inl ⟨?_, hu, hv⟩)
        intro h
        rw [Prod.mk_eq_zero] at h
        rcases huv with h1 | h1
        · exact h1 h.1
        · exact h1 h.2
      have g1 := hq _ hc
      have g2 := hq _ (LL_neg hc)
      have g3 : lf (u, v) q = ((-w : ℤ) : ℝ) := by
        have : (u : ℝ) * q.1 + (v : ℝ) * q.2 + (w : ℝ) = 0 := hqL
        unfold lf
        push_cast
        linarith
      rw [lf_neg_left, lf_neg_left, Int.floor_neg, g3] at g2
      rw [g3] at g1
      have g4 : ⌊lf (u, v) p⌋ < -w := by exact_mod_cast g1
      have g5 : -⌈lf (u, v) p⌉ < w := by
        have : ((-⌈lf (u, v) p⌉ : ℤ) : ℝ) < ((- -w : ℤ) : ℝ) := by
          push_cast at g2 ⊢
          exact g2
        have h6 : -⌈lf (u, v) p⌉ < - -w := by exact_mod_cast this
        rwa [neg_neg] at h6
      have g6 := Int.ceil_le_floor_add_one (lf (u, v) p)
      omega

end M1.Farey

namespace M1.Farey

open Set OMA.S_mo_261530 Filter

/-! Part 3: polygons. -/

/-- A closed polygon. -/
def PP (I : Finset (ℤ × ℤ)) (k : ℤ × ℤ → ℤ) : Set (ℝ × ℝ) := {q | ∀ c ∈ I, (k c : ℝ) ≤ lf c q}

lemma PP_closed (I : Finset (ℤ × ℤ)) (k : ℤ × ℤ → ℤ) : IsClosed (PP I k) := by
  have h : PP I k = ⋂ c ∈ I, {q | (k c : ℝ) ≤ lf c q} := by
    ext q
    simp only [PP, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_biInter fun c _ => isClosed_le continuous_const (lf_cont c)

lemma PP_convex (I : Finset (ℤ × ℤ)) (k : ℤ × ℤ → ℤ) : Convex ℝ (PP I k) := by
  intro x hx y hy a b ha hb hab c hc
  rw [lf_combo]
  have h1 := mul_le_mul_of_nonneg_left (hx c hc) ha
  have h2 := mul_le_mul_of_nonneg_left (hy c hc) hb
  have h3 : (k c : ℝ) = a * k c + b * k c := by rw [← add_mul, hab, one_mul]
  rw [h3]
  exact add_le_add h1 h2

lemma closure_CC {m n : ℕ} {p : ℝ × ℝ} (hp : p ∈ CC m n p) :
    closure (CC m n p) = PP (LL m n) (fun c => ⌊lf c p⌋) := by
  apply Subset.antisymm
  · exact closure_minimal (fun q hq c hc => (hq c hc).le) (PP_closed _ _)
  · intro q hq
    have h1 : openSegment ℝ p q ⊆ CC m n p := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩ c hc
      rw [lf_combo]
      have h2 := mul_lt_mul_of_pos_left (hp c hc) ha
      have h3 := mul_le_mul_of_nonneg_left (hq c hc) hb.le
      have h4 : (⌊lf c p⌋ : ℝ) = a * ⌊lf c p⌋ + b * ⌊lf c p⌋ := by rw [← add_mul, hab, one_mul]
      rw [h4]
      exact add_lt_add_of_lt_of_le h2 h3
    apply closure_mono h1
    rw [closure_openSegment]
    exact right_mem_segment ℝ p q

lemma exists_min (L : Finset (ℤ × ℤ)) (k : ℤ × ℤ → ℤ) : ∃ I ⊆ L, PP I k = PP L k ∧
    ∀ J ⊆ L, PP J k = PP L k → I.card ≤ J.card := by
  classical
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image
    (L.powerset.filter fun I => PP I k = PP L k) Finset.card
    ⟨L, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl L), rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hI
  exact ⟨I, hI.1, hI.2, fun J hJ hJ' =>
    hmin J (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJ, hJ'⟩)⟩

/-- A minimal set of constraints contains at most one pair of every quadrant. -/
lemma card_le_four {m n : ℕ} {p : ℝ × ℝ} (hp : p ∈ faceRegion m n) {I : Finset (ℤ × ℤ)}
    (hI : I ⊆ LL m n) (hPP : PP I (fun c => ⌊lf c p⌋) = PP (LL m n) (fun c => ⌊lf c p⌋))
    (hmin : ∀ J ⊆ LL m n, PP J (fun c => ⌊lf c p⌋) = PP (LL m n) (fun c => ⌊lf c p⌋) →
      I.card ≤ J.card) : I.card ≤ 4 := by
  classical
  have hpos : ∀ c ∈ LL m n, (⌊lf c p⌋ : ℝ) < lf c p := mem_CC_self hp
  have key : ∀ c ∈ I, ∀ c' ∈ I, c ≠ c' → qd c = qd c' →
      lf c' p - ⌊lf c' p⌋ < lf c p - ⌊lf c p⌋ → False := by
    intro c hc c' hc' hne hq hgap
    have hd : c - c' ∈ LL m n := qd_sub (hI hc) (hI hc') hne hq
    have hfl : ⌊lf c p⌋ - ⌊lf c' p⌋ ≤ ⌊lf (c - c') p⌋ := by
      rw [Int.le_floor, lf_sub_left]
      push_cast
      linarith
    have hdiff : ∀ q ∈ PP (LL m n) (fun c => ⌊lf c p⌋),
        (⌊lf c p⌋ : ℝ) - ⌊lf c' p⌋ ≤ lf c q - lf c' q := by
      intro q hq'
      have h1 := hq' _ hd
      rw [lf_sub_left] at h1
      have h2 : ((⌊lf c p⌋ - ⌊lf c' p⌋ : ℤ) : ℝ) ≤ (⌊lf (c - c') p⌋ : ℝ) := by exact_mod_cast hfl
      push_cast at h2
      linarith
    have hJ : PP (I.erase c) (fun c => ⌊lf c p⌋) ≠ PP (LL m n) (fun c => ⌊lf c p⌋) := by
      intro h
      have h1 := hmin (I.erase c) ((Finset.erase_subset c I).trans hI) h
      have h2 := Finset.card_erase_lt_of_mem hc
      omega
    have hx : ∃ x ∈ PP (I.erase c) (fun c => ⌊lf c p⌋), x ∉ PP I (fun c => ⌊lf c p⌋) := by
      by_contra hcon
      push Not at hcon
      apply hJ
      rw [← hPP]
      apply Subset.antisymm hcon
      intro q hq' i hi
      exact hq' i (Finset.mem_of_mem_erase hi)
    obtain ⟨x, hx, hx'⟩ := hx
    have hxc : lf c x < ⌊lf c p⌋ := by
      by_contra hcon
      push Not at hcon
      apply hx'
      intro i hi
      by_cases hic : i = c
      · subst hic; exact hcon
      · exact hx i (Finset.mem_erase.2 ⟨hic, hi⟩)
    set A : ℝ := lf c p - ⌊lf c p⌋ with hA
    set B : ℝ := ⌊lf c p⌋ - lf c x with hB
    have hA0 : 0 < A := sub_pos.2 (hpos c (hI hc))
    have hB0 : 0 < B := sub_pos.2 hxc
    have hAB : 0 < A + B := add_pos hA0 hB0
    have hs1 : 0 < B / (A + B) := div_pos hB0 hAB
    have hs2 : 0 < A / (A + B) := div_pos hA0 hAB
    have hs : B / (A + B) + A / (A + B) = 1 := by
      rw [← add_div, add_comm B A, div_self hAB.ne']
    have hyc : lf c ((B / (A + B)) • p + (A / (A + B)) • x) = ⌊lf c p⌋ := by
      rw [lf_combo]
      have e1 : lf c p = ⌊lf c p⌋ + A := by rw [hA]; ring
      have e2 : lf c x = ⌊lf c p⌋ - B := by rw [hB]; ring
      have e3 : B / (A + B) * lf c p + A / (A + B) * lf c x =
          (B / (A + B) + A / (A + B)) * ⌊lf c p⌋ + (B / (A + B) * A - A / (A + B) * B) := by
        rw [e2]
        nth_rewrite 1 [e1]
        ring
      rw [e3, hs, one_mul]
      have e4 : B / (A + B) * A - A / (A + B) * B = 0 := by ring
      rw [e4, add_zero]
    have hyi : ∀ i ∈ I.erase c, (⌊lf i p⌋ : ℝ) < lf i ((B / (A + B)) • p + (A / (A + B)) • x) := by
      intro i hi
      rw [lf_combo]
      have e1 := mul_lt_mul_of_pos_left (hpos i (hI (Finset.mem_of_mem_erase hi))) hs1
      have e2 := mul_le_mul_of_nonneg_left (hx i hi) hs2.le
      have e3 : (⌊lf i p⌋ : ℝ) = B / (A + B) * ⌊lf i p⌋ + A / (A + B) * ⌊lf i p⌋ := by
        rw [← add_mul, hs, one_mul]
      rw [e3]
      exact add_lt_add_of_lt_of_le e1 e2
    have hy : (B / (A + B)) • p + (A / (A + B)) • x ∈ PP (LL m n) (fun c => ⌊lf c p⌋) := by
      rw [← hPP]
      intro i hi
      by_cases hic : i = c
      · subst hic; exact hyc.ge
      · exact (hyi i (Finset.mem_erase.2 ⟨hic, hi⟩)).le
    have h1 := hdiff _ hy
    have h2 := hyi c' (Finset.mem_erase.2 ⟨hne.symm, hc'⟩)
    rw [hyc] at h1
    linarith
  have hinj : Set.InjOn qd (I : Set (ℤ × ℤ)) := by
    intro c hc c' hc' hq
    by_contra hne
    have hd : c - c' ∈ LL m n := qd_sub (hI hc) (hI hc') hne hq
    rcases lt_trichotomy (lf c' p - ⌊lf c' p⌋) (lf c p - ⌊lf c p⌋) with h | h | h
    · exact key c hc c' hc' hne hq h
    · apply not_int hp hd (⌊lf c p⌋ - ⌊lf c' p⌋)
      rw [lf_sub_left]
      push_cast
      linarith
    · exact key c' hc' c hc (Ne.symm hne) hq.symm h
  have h1 := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 4))) qd
    (fun c _ => Finset.mem_univ _) hinj
  simpa using h1

/-! Part 4: the extreme points. -/

lemma eventually_PP {I : Finset (ℤ × ℤ)} {k : ℤ × ℤ → ℤ} {x d : ℝ × ℝ}
    (h : ∀ c ∈ I, (k c : ℝ) < lf c x ∨ ((k c : ℝ) = lf c x ∧ lf c d = 0)) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • d ∈ PP I k ∧ x + (-ε) • d ∈ PP I k := by
  have h1 : ∀ᶠ ε : ℝ in nhds 0, ∀ c ∈ I, (k c : ℝ) ≤ lf c x + ε * lf c d := by
    rw [Filter.eventually_all_finset]
    intro c hc
    rcases h c hc with h2 | ⟨h2, h3⟩
    · have hcont : Continuous fun ε : ℝ => lf c x + ε * lf c d := by fun_prop
      have hev := hcont.continuousAt (x := 0)
      have h4 : (k c : ℝ) < lf c x + 0 * lf c d := by rw [zero_mul, add_zero]; exact h2
      exact (hev.eventually (lt_mem_nhds h4)).mono fun ε hε => hε.le
    · refine Eventually.of_forall fun ε => ?_
      rw [h3, mul_zero, add_zero, h2]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · intro c hc
    rw [lf_add, lf_smul]
    refine hball ?_ c hc
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  · intro c hc
    rw [lf_add, lf_smul]
    refine hball ?_ c hc
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith

lemma tight_two {I : Finset (ℤ × ℤ)} {k : ℤ × ℤ → ℤ} (hne : ∀ c ∈ I, c ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ extremePoints ℝ (PP I k)) : 2 ≤ (I.filter fun c => lf c x = (k c : ℝ)).card := by
  classical
  by_contra hcon
  have hle : (I.filter fun c => lf c x = (k c : ℝ)).card ≤ 1 := by omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_le_one_iff_subset_singleton.1 hle
  have hd : ∃ d : ℝ × ℝ, d ≠ 0 ∧ ∀ c ∈ I, lf c x = (k c : ℝ) → lf c d = 0 := by
    by_cases h0 : c₀ = 0
    · refine ⟨(1, 0), by simp, fun c hc hcx => ?_⟩
      have h1 := Finset.mem_singleton.1 (hc₀ (Finset.mem_filter.2 ⟨hc, hcx⟩))
      exact absurd (h1.trans h0) (hne c hc)
    · refine ⟨(-(c₀.2 : ℝ), (c₀.1 : ℝ)), ?_, fun c hc hcx => ?_⟩
      · intro h
        rw [Prod.mk_eq_zero, neg_eq_zero, Int.cast_eq_zero, Int.cast_eq_zero] at h
        exact h0 (Prod.ext h.2 h.1)
      · have h1 := Finset.mem_singleton.1 (hc₀ (Finset.mem_filter.2 ⟨hc, hcx⟩))
        rw [h1]
        unfold lf; dsimp only; ring
  obtain ⟨d, hd0, hd⟩ := hd
  obtain ⟨ε, hε, h1, h2⟩ := eventually_PP (I := I) (k := k) (x := x) (d := d) (by
    intro c hc
    rcases (hx.1 c hc).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hd c hc h.symm⟩)
  have h3 : x ∈ openSegment ℝ (x + ε • d) (x + (-ε) • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_add, neg_smul, smul_neg, add_add_add_comm, add_neg_cancel, add_zero,
      ← add_smul]
    norm_num
  have h4 := hx.2 h1 h2 h3
  rw [add_eq_left, smul_eq_zero] at h4
  rcases h4 with h4 | h4
  · exact hε.ne' h4
  · exact hd0 h4

lemma lf_inj {c : ℤ × ℤ} (hc : c ≠ 0) {u v : ℝ × ℝ} (h1 : lf c u = lf c v)
    (h2 : lf (-c.2, c.1) u = lf (-c.2, c.1) v) : u = v := by
  unfold lf at h1 h2
  push_cast at h1 h2
  have hpos : (0 : ℝ) < (c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 := by
    by_contra hcon
    have h3 : (c.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
    have h4 : (c.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
    have h5 : c.1 = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      exact_mod_cast this
    have h6 : c.2 = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h4
      exact_mod_cast this
    exact hc (Prod.ext h5 h6)
  have e1 : ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2) * (u.1 - v.1) = 0 := by
    linear_combination (c.1 : ℝ) * h1 - (c.2 : ℝ) * h2
  have e2 : ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2) * (u.2 - v.2) = 0 := by
    linear_combination (c.2 : ℝ) * h1 + (c.1 : ℝ) * h2
  have e3 := (mul_eq_zero.1 e1).resolve_left hpos.ne'
  have e4 := (mul_eq_zero.1 e2).resolve_left hpos.ne'
  exact Prod.ext (sub_eq_zero.1 e3) (sub_eq_zero.1 e4)

lemma not_between {P : Set (ℝ × ℝ)} {c : ℤ × ℤ} (hc : c ≠ 0) {w : ℝ} {x y z : ℝ × ℝ}
    (hx : x ∈ P) (hy : y ∈ extremePoints ℝ P) (hz : z ∈ P) (h1 : lf c x = w) (h2 : lf c y = w)
    (h3 : lf c z = w) (hxy : lf (-c.2, c.1) x < lf (-c.2, c.1) y)
    (hyz : lf (-c.2, c.1) y < lf (-c.2, c.1) z) : False := by
  set a := lf (-c.2, c.1) x with ha
  set b := lf (-c.2, c.1) y with hb
  set e := lf (-c.2, c.1) z with he
  have hae : 0 < e - a := by linarith
  have hmem : y ∈ openSegment ℝ x z := by
    refine ⟨(e - b) / (e - a), (b - a) / (e - a), div_pos (by linarith) hae,
      div_pos (by linarith) hae, ?_, ?_⟩
    · rw [← add_div]
      rw [div_eq_one_iff_eq hae.ne']
      ring
    · refine lf_inj hc ?_ ?_
      · rw [lf_combo, h1, h2, h3, ← add_mul, ← add_div]
        have : (e - b + (b - a)) / (e - a) = 1 := by
          rw [div_eq_one_iff_eq hae.ne']; ring
        rw [this, one_mul]
      · rw [lf_combo, ← ha, ← hb, ← he]
        field_simp
        ring
  have h4 := hy.2 hx hz hmem
  rw [ha, hb, h4] at hxy
  exact lt_irrefl _ hxy

lemma ext_card {I : Finset (ℤ × ℤ)} {k : ℤ × ℤ → ℤ} (hne : ∀ c ∈ I, c ≠ 0) (hI : I.card ≤ 4)
    (S : Finset (ℝ × ℝ)) (hS : (S : Set (ℝ × ℝ)) ⊆ extremePoints ℝ (PP I k)) : S.card ≤ 4 := by
  classical
  have h := Finset.card_mul_le_card_mul (s := S) (t := I) (m := 2) (n := 2)
    (fun (x : ℝ × ℝ) (c : ℤ × ℤ) => lf c x = (k c : ℝ)) (fun x hx => tight_two hne (hS hx)) (by
      intro c hc
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hcon
      rw [Finset.mem_bipartiteBelow] at hx hy hz
      have ex := hS hx.1
      have ey := hS hy.1
      have ez := hS hz.1
      have inj : ∀ u v : ℝ × ℝ, lf c u = (k c : ℝ) → lf c v = (k c : ℝ) → u ≠ v →
          lf (-c.2, c.1) u ≠ lf (-c.2, c.1) v := fun u v hu hv huv h =>
        huv (lf_inj (hne c hc) (hu.trans hv.symm) h)
      have nxy := inj x y hx.2 hy.2 hxy
      have nxz := inj x z hx.2 hz.2 hxz
      have nyz := inj y z hy.2 hz.2 hyz
      rcases lt_or_gt_of_ne nxy with h1 | h1 <;> rcases lt_or_gt_of_ne nyz with h2 | h2 <;>
        rcases lt_or_gt_of_ne nxz with h3 | h3
      · exact not_between (hne c hc) ex.1 ey ez.1 hx.2 hy.2 hz.2 h1 h2
      · linarith
      · exact not_between (hne c hc) ex.1 ez ey.1 hx.2 hz.2 hy.2 h3 h2
      · exact not_between (hne c hc) ez.1 ex ey.1 hz.2 hx.2 hy.2 h3 h1
      · exact not_between (hne c hc) ey.1 ex ez.1 hy.2 hx.2 hz.2 h1 h3
      · exact not_between (hne c hc) ey.1 ez ex.1 hy.2 hz.2 hx.2 h2 h3
      · linarith
      · exact not_between (hne c hc) ez.1 ey ex.1 hz.2 hy.2 hx.2 h2 h1)
  omega

/-- A compact convex set with an interior point is not the hull of two points. -/
lemma not_two {P : Set (ℝ × ℝ)} (hcomp : IsCompact P) (hconv : Convex ℝ P) {p : ℝ × ℝ}
    (hp : ∀ d : ℝ × ℝ, ∃ ε : ℝ, 0 < ε ∧ p + ε • d ∈ P) (hpP : p ∈ P) (a b : ℝ × ℝ) :
    ¬ extremePoints ℝ P ⊆ {a, b} := by
  intro hsub
  have hw : ∃ w : ℝ × ℝ, w ≠ 0 ∧ w.1 * a.1 + w.2 * a.2 = w.1 * b.1 + w.2 * b.2 := by
    by_cases hab : a = b
    · subst hab
      exact ⟨(1, 0), by simp, rfl⟩
    · refine ⟨(-(b.2 - a.2), b.1 - a.1), ?_, by dsimp only; ring⟩
      intro h
      rw [Prod.mk_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero] at h
      exact hab (Prod.ext h.2.symm h.1.symm)
  obtain ⟨w, hw0, hw⟩ := hw
  have hH : P ⊆ {q : ℝ × ℝ | w.1 * q.1 + w.2 * q.2 = w.1 * a.1 + w.2 * a.2} := by
    have h1 := closure_convexHull_extremePoints hcomp hconv
    nth_rewrite 1 [← h1]
    refine closure_minimal (convexHull_min ?_ ?_) ?_
    · intro q hq
      rcases hsub hq with rfl | rfl
      · rfl
      · exact hw.symm
    · intro x hx y hy s t _ _ hst
      have hx' : w.1 * x.1 + w.2 * x.2 = w.1 * a.1 + w.2 * a.2 := hx
      have hy' : w.1 * y.1 + w.2 * y.2 = w.1 * a.1 + w.2 * a.2 := hy
      show w.1 * (s • x + t • y).1 + w.2 * (s • x + t • y).2 = w.1 * a.1 + w.2 * a.2
      rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      linear_combination s * hx' + t * hy' + (w.1 * a.1 + w.2 * a.2) * hst
    · refine isClosed_eq ?_ continuous_const
      fun_prop
  obtain ⟨ε, hε, hεP⟩ := hp w
  have h1 : w.1 * p.1 + w.2 * p.2 = w.1 * a.1 + w.2 * a.2 := hH hpP
  have h2 : w.1 * (p + ε • w).1 + w.2 * (p + ε • w).2 = w.1 * a.1 + w.2 * a.2 := hH hεP
  rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul] at h2
  have h3 : ε * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination h2 - h1
  have h4 := (mul_eq_zero.1 h3).resolve_left hε.ne'
  have h5 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  have h6 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  exact hw0 (Prod.ext h5 h6)

theorem faces (m n : ℕ) (p : ℝ × ℝ) (hp : p ∈ faceRegion m n) :
    (extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 3 ∨
    (extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 4 := by
  classical
  rw [comp_eq hp, closure_CC (mem_CC_self hp)]
  obtain ⟨I, hI, hPP, hmin⟩ := exists_min (LL m n) (fun c => ⌊lf c p⌋)
  have hcard := card_le_four hp hI hPP hmin
  have hS : ∀ S : Finset (ℝ × ℝ), (S : Set (ℝ × ℝ)) ⊆
      extremePoints ℝ (PP (LL m n) (fun c => ⌊lf c p⌋)) → S.card ≤ 4 := by
    intro S hS
    rw [← hPP] at hS
    exact ext_card (fun c hc => LL_ne (hI hc)) hcard S hS
  have hfin : (extremePoints ℝ (PP (LL m n) (fun c => ⌊lf c p⌋))).Finite := by
    by_contra hinf
    obtain ⟨S, hS1, hS2⟩ := Set.Infinite.exists_subset_card_eq hinf 5
    have := hS S hS1
    omega
  have hle : (extremePoints ℝ (PP (LL m n) (fun c => ⌊lf c p⌋))).ncard ≤ 4 := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hS _ (by rw [Set.Finite.coe_toFinset])
  have hcomp : IsCompact (PP (LL m n) (fun c => ⌊lf c p⌋)) := by
    have hsq : IsCompact (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
    refine hsq.of_isClosed_subset (PP_closed _ _) ?_
    intro q hq
    have hpsq : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hp.1
    have hfl : ∀ c, lf c p - 1 < (⌊lf c p⌋ : ℝ) := fun c => Int.sub_one_lt_floor _
    have e1 := hq (1, 0) (mem_LL.2 (Or.inr (Or.inl rfl)))
    have e2 := hq (-1, 0) (mem_LL.2 (Or.inr (Or.inr (Or.inl rfl))))
    have e3 := hq (0, 1) (mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have e4 := hq (0, -1) (mem_LL.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have g1 := hfl (1, 0)
    have g2 := hfl (-1, 0)
    have g3 := hfl (0, 1)
    have g4 := hfl (0, -1)
    dsimp only at e1 e2 e3 e4
    unfold lf at e1 e2 e3 e4 g1 g2 g3 g4
    push_cast at e1 e2 e3 e4 g1 g2 g3 g4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hpsq.1.1]
    · linarith [hpsq.1.2]
    · linarith [hpsq.2.1]
    · linarith [hpsq.2.2]
  have hge : 3 ≤ (extremePoints ℝ (PP (LL m n) (fun c => ⌊lf c p⌋))).ncard := by
    by_contra hcon
    push Not at hcon
    have hpP : p ∈ PP (LL m n) (fun c => ⌊lf c p⌋) := fun c hc => (mem_CC_self hp c hc).le
    have hnot := not_two hcomp (PP_convex _ _) (p := p) (fun d => by
      obtain ⟨ε, hε, h1, -⟩ := eventually_PP (I := LL m n) (k := fun c => ⌊lf c p⌋) (x := p)
        (d := d) (fun c hc => Or.inl (mem_CC_self hp c hc))
      exact ⟨ε, hε, h1⟩) hpP
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcon
    have hsub : ∀ S : Finset (ℝ × ℝ), S.card < 3 → ∃ a b, S ⊆ {a, b} := by
      intro S hS
      have h1 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases h1 with h1 | h1 | h1
      · rw [Finset.card_eq_zero] at h1
        exact ⟨0, 0, by rw [h1]; exact Finset.empty_subset _⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        exact ⟨a, a, by simp⟩
      · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h1
        exact ⟨a, b, Finset.Subset.refl _⟩
    obtain ⟨a, b, hab⟩ := hsub _ hcon
    apply hnot a b
    intro x hx
    have h2 := hab (hfin.mem_toFinset.2 hx)
    simpa using h2
  omega

end M1.Farey

theorem OMA.solution : type_of% @OMA.S_mo_261530.main :=
  fun m n p hp => M1.Farey.faces m n p hp
