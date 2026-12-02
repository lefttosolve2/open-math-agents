import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1

/-!
# Erdős 101 — five-point determinant form of `NonCollinearFor 5` (node R2.H1.R5…H2.R1)

Step `H1` of the reduction `Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R1`: a finite point set has
no five collinear points if and only if no 5-subset of it has every triple with vanishing
orientation determinant.

The proof goes through the zero-orientation (`det2`) characterisation of collinearity and the
induction "if every triple formed with two fixed distinct points is degenerate then the whole set
lies on one line", i.e. it does not solve coordinates for individual points.

Credit: @MBimrose
-/

open scoped EuclideanGeometry
open EuclideanGeometry Set

namespace G7Port101

/- ### 1. The line through two points, and collinearity -/

section LineAPI

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The whole line through two points is a collinear set. -/
theorem collinear_line (a b : P) : Collinear ℝ (line[ℝ, a, b] : Set P) := by
  rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
    direction_affineSpan, vectorSpan_pair ℝ]
  simpa using rank_span_le (R := ℝ) ({a -ᵥ b} : Set V)

/-- A point on the line `ab` is collinear with `a` and `b`. -/
theorem collinear_triple_of_mem_line {a b c : P} (hc : c ∈ line[ℝ, a, b]) :
    Collinear ℝ ({a, b, c} : Set P) := by
  have h := collinear_insert_of_mem_affineSpan_pair (k := ℝ) hc
  convert h using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Two points on the line `ab` are collinear with `a` and `b`. -/
theorem collinear_four_of_mem_line {a b c d : P}
    (hc : c ∈ line[ℝ, a, b]) (hd : d ∈ line[ℝ, a, b]) :
    Collinear ℝ ({a, b, c, d} : Set P) := by
  have h := collinear_insert_insert_of_mem_affineSpan_pair (k := ℝ) hd hc
  convert h using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Three points on the line `ab` are collinear with `a` and `b`. -/
theorem collinear_five_of_mem_line {a b c d e : P}
    (hc : c ∈ line[ℝ, a, b]) (hd : d ∈ line[ℝ, a, b]) (he : e ∈ line[ℝ, a, b]) :
    Collinear ℝ ({a, b, c, d, e} : Set P) := by
  have h := collinear_insert_insert_insert_of_mem_affineSpan_pair (k := ℝ) he hd hc
  convert h using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Conversely, if `a ≠ b` and `{a, b, c}` is collinear, then `c` lies on `line[ℝ, a, b]`. -/
theorem mem_line_of_collinear {a b c : P} (h : Collinear ℝ ({a, b, c} : Set P))
    (hab : a ≠ b) : c ∈ line[ℝ, a, b] :=
  Collinear.mem_affineSpan_of_mem_of_ne h (by simp) (by simp) (by simp) hab

/-- For `a ≠ b`, a point lies on `line[ℝ, a, b]` iff the triple is collinear. -/
theorem collinear_iff_mem_line {a b c : P} (hab : a ≠ b) :
    Collinear ℝ ({a, b, c} : Set P) ↔ c ∈ line[ℝ, a, b] :=
  ⟨fun h => mem_line_of_collinear h hab, collinear_triple_of_mem_line⟩

/-- The line through two distinct points is unique: any two distinct points `p`, `q`
on `line[ℝ, a, b]` determine the same line. -/
theorem eq_line_of_mem_line {a b p q : P} (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

/-- Replacing the first point of a line by a different point on that line gives the same line. -/
theorem eq_line_of_left_mem {a b c : P} (hc : c ∈ line[ℝ, a, b]) (hcb : c ≠ b) :
    line[ℝ, c, b] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_left_mem_of_ne hc hcb

end LineAPI

/- ### 2. Coordinates and the zero-orientation (determinant) relation in `ℝ²` -/

section Determinant

/-- The signed area determinant `det(b - a, c - a)` of the triangle `a b c`.
It vanishes exactly when `a`, `b`, `c` are collinear (for `a ≠ b`). -/
def det2 (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- `det2` is twice the signed area of `formal-conjectures`' `triangle_area`. -/
theorem det2_eq_two_mul_triangle_area (a b c : ℝ²) :
    det2 a b c = 2 * triangle_area a b c := by
  rw [triangle_area_eq_det, Matrix.det_fin_three]
  unfold det2
  simp
  ring

/-- Collinear triples have zero signed area. -/
theorem det2_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : det2 a b c = 0 := by
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({a, b, c} : Set ℝ²)).mp h
  obtain ⟨x, rfl⟩ := hv a (by simp)
  obtain ⟨y, rfl⟩ := hv b (by simp)
  obtain ⟨z, rfl⟩ := hv c (by simp)
  unfold det2
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Zero signed area forces the point onto the line through the two distinct points. -/
theorem mem_line_of_det2_eq_zero {a b c : ℝ²} (hab : a ≠ b) (h : det2 a b c = 0) :
    c ∈ line[ℝ, a, b] := by
  rw [← vsub_vadd c a, vadd_left_mem_affineSpan_pair]
  by_cases h0 : b 0 = a 0
  · have h0' : b 0 - a 0 = 0 := sub_eq_zero.mpr h0
    have h1 : b 1 - a 1 ≠ 0 := by
      intro h1
      have hba : b - a = 0 := by
        apply PiLp.ext
        intro i
        fin_cases i
        · exact h0'
        · exact h1
      exact hab (sub_eq_zero.mp hba).symm
    have hc0 : c 0 - a 0 = 0 := by
      have hh : (b 1 - a 1) * (c 0 - a 0) = 0 := by
        unfold det2 at h
        rw [h0'] at h
        linarith
      exact (mul_eq_zero.mp hh).resolve_left h1
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [vsub_eq_sub, h0, hc0]
    · simp [vsub_eq_sub]
      field_simp
  · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr h0
    refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [vsub_eq_sub]
      field_simp
    · simp [vsub_eq_sub]
      field_simp
      unfold det2 at h
      linarith

/-- For `a ≠ b`, the zero-orientation relation is exactly collinearity. -/
theorem det2_eq_zero_iff_collinear {a b c : ℝ²} (hab : a ≠ b) :
    det2 a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  ⟨fun h => collinear_triple_of_mem_line (mem_line_of_det2_eq_zero hab h),
    det2_eq_zero_of_collinear⟩

/-- If `a ≠ b` and both `c` and `d` have zero orientation with respect to `a`, `b`,
then `a`, `b`, `c`, `d` are collinear. -/
theorem collinear_four_of_det2_eq_zero {a b c d : ℝ²} (hab : a ≠ b)
    (hc : det2 a b c = 0) (hd : det2 a b d = 0) :
    Collinear ℝ ({a, b, c, d} : Set ℝ²) :=
  collinear_four_of_mem_line (mem_line_of_det2_eq_zero hab hc)
    (mem_line_of_det2_eq_zero hab hd)

/-- If `a ≠ b` and `c`, `d`, `e` all have zero orientation with respect to `a`, `b`,
then the five points are collinear. -/
theorem collinear_five_of_det2_eq_zero {a b c d e : ℝ²} (hab : a ≠ b)
    (hc : det2 a b c = 0) (hd : det2 a b d = 0) (he : det2 a b e = 0) :
    Collinear ℝ ({a, b, c, d, e} : Set ℝ²) :=
  collinear_five_of_mem_line (mem_line_of_det2_eq_zero hab hc)
    (mem_line_of_det2_eq_zero hab hd) (mem_line_of_det2_eq_zero hab he)

/-- The zero-orientation relation is antisymmetric in its first two arguments. -/
theorem det2_swap (a b c : ℝ²) : det2 a b c = - det2 b a c := by
  unfold det2
  ring

end Determinant

/- ### 3. `NonCollinearFor`: unfolding and Finset elimination -/

section NonCollinearForAPI

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Unfolding lemma for `NonCollinearFor` (definitional). -/
theorem nonCollinearFor_iff (n : ℕ) (S : Set P) :
    NonCollinearFor n S ↔
      ∀ A ⊆ S, A.Finite → A.ncard = n → ¬ Collinear ℝ A :=
  Iff.rfl

/-- The defining elimination rule, as an application lemma. -/
theorem NonCollinearFor.not_collinear {n : ℕ} {S : Set P} (h : NonCollinearFor n S)
    {A : Set P} (hA : A ⊆ S) (hfin : A.Finite) (hcard : A.ncard = n) :
    ¬ Collinear ℝ A :=
  h A hA hfin hcard

/-- `NonCollinearFor n S` eliminates an `n`-element `Finset` inside `S`. -/
theorem NonCollinearFor.not_collinear_finset {n : ℕ} {S : Set ℝ²}
    (h : NonCollinearFor n S) {T : Finset ℝ²} (hT : (T : Set ℝ²) ⊆ S)
    (hcard : T.card = n) : ¬ Collinear ℝ (T : Set ℝ²) :=
  h T hT T.finite_toSet (by simpa using hcard)

/-- `NonCollinearFor` can equivalently be tested on `Finset`s only. -/
theorem nonCollinearFor_iff_finset (n : ℕ) (S : Set ℝ²) :
    NonCollinearFor n S ↔
      ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ S → T.card = n →
        ¬ Collinear ℝ (T : Set ℝ²) := by
  constructor
  · intro h T hT hcard
    exact h T hT T.finite_toSet (by simpa using hcard)
  · intro h A hA hfin hcard
    have hT := h hfin.toFinset (by rw [hfin.coe_toFinset]; exact hA)
      (by rw [← Set.ncard_eq_toFinset_card A hfin]; exact hcard)
    rwa [hfin.coe_toFinset] at hT

/-- Five points of a `NonCollinearFor 5` set cannot all lie on one line: this is the
elimination pattern for a five-collinear contradiction. -/
theorem NonCollinearFor.five_not_all_mem_line {S : Set ℝ²} (h : NonCollinearFor 5 S)
    {a b : ℝ²} {T : Finset ℝ²} (hT : (T : Set ℝ²) ⊆ S) (hcard : T.card = 5)
    (hline : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : False := by
  have hcol : Collinear ℝ (T : Set ℝ²) :=
    Collinear.subset (fun p hp => hline p (by simpa using hp)) (collinear_line a b)
  exact NonCollinearFor.not_collinear_finset h hT hcard hcol

end NonCollinearForAPI

/- ### 4. `linesWithPointsFor`: membership, uniqueness and cardinality -/

section LinesWithPointsForAPI

/-- Membership in `linesWithPointsFor k S`, unfolded: a line counted by it is the
line through two distinct points of `S` and contains exactly `k` points of `S`. -/
theorem mem_linesWithPointsFor_iff {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ linesWithPointsFor k S ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q] ∧
        ((L : Set ℝ²) ∩ S).ncard = k := by
  simp only [linesWithPointsFor, Set.mem_ofPred_eq, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
    exact ⟨p, hp, q, hq, hpq, rfl, hk⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl, hk⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩

/-- The point set of a counted line meets `S` in exactly `k` points. -/
theorem linesWithPointsFor_inter_ncard {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S) :
    ((L : Set ℝ²) ∩ S).ncard = k := by
  obtain ⟨p, -, q, -, -, -, hk⟩ := mem_linesWithPointsFor_iff.mp hL
  exact hk

/-- Any line through two distinct points is a genuine (one-dimensional) line. -/
theorem isLine_line {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair ℝ]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Every line counted by `linesWithPointsFor` is a genuine (one-dimensional) line. -/
theorem isLine_of_mem_linesWithPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S) : IsLine L := by
  obtain ⟨p, -, q, -, hpq, rfl, -⟩ := mem_linesWithPointsFor_iff.mp hL
  exact isLine_line hpq

/-- A counted line is the unique line through any two of its distinct points: this is
Mathlib's `affineSpan_pair_eq_of_mem_of_mem_of_ne` applied to a `linesWithPointsFor`
member (the pattern of `R_Erdos101_erdos_101_R1.line_through`). -/
theorem eq_line_of_mem_linesWithPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨x, -, y, -, hxy, rfl, -⟩ := mem_linesWithPointsFor_iff.mp hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (k := ℝ) hp hq hpq

/-- `linesWithPointsFor k S` is finite when `S` is a finite set; the proof is the
image2 argument of `R_Erdos101_erdos_101_R1.four_lines_finite`. -/
theorem linesWithPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  intro L hL
  obtain ⟨p, hp, q, hq, -, he, -⟩ := mem_linesWithPointsFor_iff.mp hL
  exact ⟨p, by simpa using hp, q, by simpa using hq, he.symm⟩

/-- The `Finset` filter form of `linesWithPointsFor_inter_ncard`: a counted line has
exactly `k` points of the finite set `S` (the pattern of
`R_Erdos101_erdos_101_R1.four_points`). -/
theorem card_filter_of_mem_linesWithPointsFor {k : ℕ} {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} [DecidablePred (fun p => p ∈ L)]
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact linesWithPointsFor_inter_ncard hL

end LinesWithPointsForAPI

/- ### 5. The "all triples degenerate" induction -/

section Triples

/-- If `a ≠ b` are in `S` and every third point of `S` makes a collinear triple with
`a` and `b`, then all of `S` lies on the line through `a` and `b`. -/
theorem subset_line_of_all_triples {S : Set ℝ²} {a b : ℝ²}
    (ha : a ∈ S) (hab : a ≠ b)
    (h : ∀ c ∈ S, c ≠ a → c ≠ b → Collinear ℝ ({a, b, c} : Set ℝ²)) :
    S ⊆ (line[ℝ, a, b] : Set ℝ²) := by
  intro c hc
  by_cases hca : c = a
  · rw [hca]
    exact left_mem_affineSpan_pair (k := ℝ) a b
  · by_cases hcb : c = b
    · rw [hcb]
      exact right_mem_affineSpan_pair (k := ℝ) a b
    · exact mem_line_of_collinear (h c hc hca hcb) hab

/-- **Induction form.** If every triple of points of `S` (formed with the fixed
distinct points `a, b ∈ S`) is degenerate, then `S` is collinear. -/
theorem collinear_of_all_triples {S : Set ℝ²} {a b : ℝ²}
    (ha : a ∈ S) (hab : a ≠ b)
    (h : ∀ c ∈ S, c ≠ a → c ≠ b → Collinear ℝ ({a, b, c} : Set ℝ²)) :
    Collinear ℝ S :=
  Collinear.subset (subset_line_of_all_triples ha hab h) (collinear_line a b)

/-- **Finset induction form.** If every triple formed with the fixed distinct points
`a, b ∈ S` is degenerate, then the whole finite set `S` is collinear.  In particular
for `S.card = 5` this is the five-point collinearity step. -/
theorem finset_collinear_of_all_triples (S : Finset ℝ²) {a b : ℝ²}
    (ha : a ∈ S) (hab : a ≠ b)
    (h : ∀ c ∈ S, c ≠ a → c ≠ b → Collinear ℝ ({a, b, c} : Set ℝ²)) :
    Collinear ℝ (S : Set ℝ²) := by
  have hsub : (S : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) :=
    subset_line_of_all_triples (Finset.mem_coe.mpr ha) hab
      (fun c hc => h c (Finset.mem_coe.mp hc))
  exact Collinear.subset hsub (collinear_line a b)

/-- **Finset form, triples as subsets.** If every three-element subset of the finite
set `S` is collinear, and `S` contains two distinct points `a, b`, then `S` is
collinear. -/
theorem finset_collinear_of_all_triple_subsets (S : Finset ℝ²) {a b : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : ∀ T : Finset ℝ², T ⊆ S → T.card = 3 → Collinear ℝ (T : Set ℝ²)) :
    Collinear ℝ (S : Set ℝ²) := by
  apply finset_collinear_of_all_triples S ha hab
  intro c hc hca hcb
  have hT : ({a, b, c} : Finset ℝ²) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simpa [eq_comm] using hcb),
      Finset.card_singleton]
  simpa using h ({a, b, c} : Finset ℝ²) hT hcard

end Triples

/- ### 6. `Set.Infinite` / `Set.Finite` / `Set.ncard` bridging

The Mathlib facts themselves (receipts; nothing to add):

* `Set.ncard_coe_finset (s : Finset α) : (s : Set α).ncard = s.card`
* `Set.ncard_eq_toFinset_card (s : Set α) (hs : s.Finite) : s.ncard = hs.toFinset.card`
* `Set.Finite.coe_toFinset (hs : s.Finite) : (hs.toFinset : Set α) = s`
* `Set.Finite.mem_toFinset (hs : s.Finite) : a ∈ hs.toFinset ↔ a ∈ s`
* `Set.Infinite.exists_subset_card_eq (hs : s.Infinite) (n : ℕ) :
    ∃ t : Finset α, ↑t ⊆ s ∧ t.card = n`
* `Set.ncard_lt_ncard (h : s ⊂ t) (ht : t.Finite) : s.ncard < t.ncard`
-/

/-- An infinite set contains a finite subset of every prescribed cardinality; this is
the form needed to instantiate `NonCollinearFor` on a five-point subset. -/
theorem Infinite.exists_finset_subset_card {S : Set ℝ²} (h : S.Infinite) (n : ℕ) :
    ∃ T : Finset ℝ², (T : Set ℝ²) ⊆ S ∧ T.card = n :=
  h.exists_subset_card_eq n

end G7Port101

open G7Port101 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1.H1 := by
  intro S
  constructor
  · intro hnc G hG hG5 hdet
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hG5]; norm_num)
    have hcoll : Collinear ℝ (G : Set ℝ²) := by
      refine finset_collinear_of_all_triples G ha hab ?_
      intro c hc _ _
      exact (det2_eq_zero_iff_collinear hab).mp (hdet a ha b hb c hc)
    refine hnc (G : Set ℝ²) (fun x hx => hG hx) G.finite_toSet ?_ hcoll
    simpa using hG5
  · intro hback A hA hAfin hAn hcoll
    refine hback hAfin.toFinset ?_ ?_ ?_
    · intro x hx
      exact hA ((hAfin.mem_toFinset).mp hx)
    · rw [← Set.ncard_eq_toFinset_card A hAfin]; exact hAn
    · intro a ha b hb c hc
      refine det2_eq_zero_of_collinear (Collinear.subset ?_ hcoll)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hAfin.mem_toFinset).mp ha
      · exact (hAfin.mem_toFinset).mp hb
      · exact (hAfin.mem_toFinset).mp hc
