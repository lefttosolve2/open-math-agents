import OMAStatements.S_oeis_a343755
import Mathlib


/-!
Geometry of OEIS A343755. Regions are connected components in the real plane.
The boundary marks index three kinds of lines. After a common shear, the sign
patterns of the unbounded components are precisely the cuts in the two orders
at the far left and the far right. These orders share exactly the top and
bottom cuts, giving two unbounded regions per line.
-/

namespace A343755

open Set

variable {ι E : Type*}

def complement (L : ι → E → ℝ) : Set E :=
  {p | ∀ i, L i p ≠ 0}

def signCell (L : ι → E → ℝ) (s : Set ι) : Set E :=
  {p | (∀ i ∈ s, 0 < L i p) ∧ ∀ i ∉ s, L i p < 0}

def positiveIndices (L : ι → E → ℝ) (p : E) : Set ι :=
  {i | 0 < L i p}

theorem signCell_subset_complement (L : ι → E → ℝ) (s : Set ι) :
    signCell L s ⊆ complement L := by
  intro p hp i
  by_cases h : i ∈ s
  · exact (hp.1 i h).ne'
  · exact (hp.2 i h).ne

theorem mem_own_signCell (L : ι → E → ℝ) {p : E} (hp : p ∈ complement L) :
    p ∈ signCell L (positiveIndices L p) := by
  refine ⟨fun _ hi => hi, fun i hi => ?_⟩
  exact lt_of_le_of_ne (not_lt.mp hi) (hp i)

theorem positiveIndices_eq_of_mem {L : ι → E → ℝ} {s : Set ι} {p : E}
    (hp : p ∈ signCell L s) : positiveIndices L p = s := by
  ext i
  constructor
  · intro h
    by_contra hn
    exact (hp.2 i hn).not_gt h
  · exact hp.1 i

theorem signCell_injOn (L : ι → E → ℝ) :
    Set.InjOn (signCell L) {s | (signCell L s).Nonempty} := by
  rintro s ⟨p, hp⟩ t _ h
  exact (positiveIndices_eq_of_mem hp).symm.trans (positiveIndices_eq_of_mem (h ▸ hp))

theorem convex_signCell [AddCommMonoid E] [Module ℝ E] (L : ι → E → ℝ)
    (hpos : ∀ i, Convex ℝ {p | 0 < L i p})
    (hneg : ∀ i, Convex ℝ {p | L i p < 0}) (s : Set ι) :
    Convex ℝ (signCell L s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨fun i hi => hpos i (hx.1 i hi) (hy.1 i hi) ha hb hab,
    fun i hi => hneg i (hx.2 i hi) (hy.2 i hi) ha hb hab⟩

section Topology

variable [TopologicalSpace E] (L : ι → E → ℝ)

def regionSet : Set (Set E) :=
  {C | ∃ p ∈ complement L, C = connectedComponentIn (complement L) p}

private theorem positive_on_component (hc : ∀ i, Continuous (L i))
    {p q : E} (hp : p ∈ complement L)
    (hq : q ∈ connectedComponentIn (complement L) p) (i : ι) :
    0 < L i p ↔ 0 < L i q := by
  let C := connectedComponentIn (complement L) p
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hsub : C ⊆ complement L := connectedComponentIn_subset _ _
  have hpm : p ∈ C := mem_connectedComponentIn hp
  have hn (x y : E) (hx : x ∈ C) (hy : y ∈ C) (hxy : L i x ≤ 0) (hyx : 0 ≤ L i y) :
      False := by
    obtain ⟨w, hw, heq⟩ := hC.intermediate_value hx hy (hc i).continuousOn ⟨hxy, hyx⟩
    exact hsub hw i heq
  exact ⟨fun h => lt_of_not_ge (fun h' => hn q p hq hpm h' h.le),
    fun h => lt_of_not_ge (fun h' => hn p q hpm hq h' h.le)⟩

theorem component_eq_signCell (hc : ∀ i, Continuous (L i))
    (hcell : ∀ s, IsPreconnected (signCell L s)) {p : E} (hp : p ∈ complement L) :
    connectedComponentIn (complement L) p = signCell L (positiveIndices L p) := by
  apply Set.Subset.antisymm
  · intro q hq
    have heq : positiveIndices L q = positiveIndices L p :=
      Set.ext fun i => (positive_on_component L hc hp hq i).symm
    rw [← heq]
    exact mem_own_signCell L (connectedComponentIn_subset _ _ hq)
  · exact (hcell _).subset_connectedComponentIn (mem_own_signCell L hp)
      (signCell_subset_complement L _)

theorem regionSet_eq_image (hc : ∀ i, Continuous (L i))
    (hcell : ∀ s, IsPreconnected (signCell L s)) :
    regionSet L = signCell L '' {s | (signCell L s).Nonempty} := by
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨positiveIndices L p, ⟨p, mem_own_signCell L hp⟩, (component_eq_signCell L hc hcell hp).symm⟩
  · rintro ⟨s, ⟨p, hp⟩, rfl⟩
    have hpc := signCell_subset_complement L s hp
    exact ⟨p, hpc, by rw [component_eq_signCell L hc hcell hpc, positiveIndices_eq_of_mem hp]⟩

theorem finite_regionSet [Finite ι] (hc : ∀ i, Continuous (L i))
    (hcell : ∀ s, IsPreconnected (signCell L s)) : (regionSet L).Finite := by
  rw [regionSet_eq_image L hc hcell]
  exact (Set.toFinite _).image _

end Topology

section Counting

variable [PseudoMetricSpace E] (L : ι → E → ℝ)

theorem region_ncard_split [Finite ι] (hc : ∀ i, Continuous (L i))
    (hcell : ∀ s, IsPreconnected (signCell L s)) :
    (regionSet L).ncard =
      {C | C ∈ regionSet L ∧ Bornology.IsBounded C}.ncard +
      {s | ¬ Bornology.IsBounded (signCell L s)}.ncard := by
  classical
  let B := {C | C ∈ regionSet L ∧ Bornology.IsBounded C}
  let U := {C | C ∈ regionSet L ∧ ¬ Bornology.IsBounded C}
  let S := {s | ¬ Bornology.IsBounded (signCell L s)}
  have hsub : S ⊆ {s | (signCell L s).Nonempty} := by
    intro s hs
    change (signCell L s).Nonempty
    by_contra h
    have he : signCell L s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    exact hs (he ▸ Bornology.isBounded_empty)
  have hU : U = signCell L '' S := by
    ext C
    change (C ∈ regionSet L ∧ ¬ Bornology.IsBounded C) ↔ _
    rw [regionSet_eq_image L hc hcell]
    constructor
    · rintro ⟨⟨s, _, rfl⟩, hu⟩
      exact ⟨s, hu, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hsub hs, rfl⟩, hs⟩
  have hcover : B ∪ U = regionSet L := by
    ext C
    change (_ ∧ _) ∨ (_ ∧ _) ↔ _
    tauto
  have hd : Disjoint B U := Set.disjoint_left.mpr fun _ hb hu => hu.2 hb.2
  have hf := finite_regionSet L hc hcell
  calc
    _ = (B ∪ U).ncard := congrArg Set.ncard hcover.symm
    _ = B.ncard + U.ncard :=
      Set.ncard_union_eq hd (hf.subset fun _ h => h.1) (hf.subset fun _ h => h.1)
    _ = _ := by rw [hU, ((signCell_injOn L).mono hsub).ncard_image]

end Counting

end A343755

namespace A343755

/-- With `m + 1` divisions, an edge has `m` internal marked points. -/
abbrev LineIndex (m : ℕ) := Fin 3 × (Unit ⊕ (Fin m ⊕ (Fin m × Fin m)))

theorem lineIndex_card (m : ℕ) :
    Fintype.card (LineIndex m) = 3 * (m ^ 2 + m + 1) := by
  simp [LineIndex, Fintype.card_prod, Fintype.card_sum]
  ring

/-- Barycentric coefficients are values at the three corners, up to a common factor. -/
abbrev Coeff := ℝ × ℝ × ℝ

def rotateCoeff (s : Fin 3) (a b c : ℝ) : Coeff :=
  match s.val with
  | 0 => (a,b,c)
  | 1 => (c,a,b)
  | _ => (b,c,a)

noncomputable def ratio {m : ℕ} (i : Fin m) : ℝ :=
  ((i.val : ℝ) + 1) / ((m : ℝ) - i.val)

theorem ratio_pos {m : ℕ} (i : Fin m) : 0 < ratio i := by
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  exact div_pos (by positivity) (sub_pos.mpr hi)

theorem ratio_injective {m : ℕ} : Function.Injective (@ratio m) := by
  intro i j h
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  have he := (div_eq_div_iff (sub_ne_zero.mpr hi.ne') (sub_ne_zero.mpr hj.ne')).mp h
  have hf : ((m : ℝ) + 1) * ((i.val : ℝ) - j.val) = 0 := by linear_combination he
  have hz := (mul_eq_zero.mp hf).resolve_left (by positivity)
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp hz)

/-- A side, a chord through a corner, or a chord cutting off a corner, respectively. -/
noncomputable def lineCoeff {m : ℕ} (l : LineIndex m) : Coeff :=
  match l.2 with
  | .inl _ => rotateCoeff l.1 1 0 0
  | .inr (.inl i) => rotateCoeff l.1 0 1 (-ratio i)
  | .inr (.inr (i,j)) => rotateCoeff l.1 1 (-ratio i) (-ratio j)

def evalCoeff (N : ℝ) (c : Coeff) (p : ℝ × ℝ) : ℝ :=
  c.1 * (N - p.1 - p.2) + c.2.1 * p.1 + c.2.2 * p.2

noncomputable def lineForm {m : ℕ} (l : LineIndex m) : (ℝ × ℝ) → ℝ :=
  evalCoeff (m + 1) (lineCoeff l)

noncomputable def support {m : ℕ} (l : LineIndex m) : Set (ℝ × ℝ) :=
  {p | lineForm l p = 0}

theorem lineForm_continuous {m : ℕ} (l : LineIndex m) :
    Continuous (lineForm l) := by
  unfold lineForm evalCoeff
  fun_prop

theorem lineForm_affine {m : ℕ} (l : LineIndex m) (x y : ℝ × ℝ)
    {a b : ℝ} (h : a + b = 1) :
    lineForm l (a • x + b • y) = a * lineForm l x + b * lineForm l y := by
  unfold lineForm evalCoeff
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -((m : ℝ) + 1) * (lineCoeff l).1 * h

private theorem affine_root {M A B A' B' : ℝ} (hM : M ≠ 0) (hB : B ≠ 0)
    (h : ∀ t : ℝ, M * A + B * t = 0 → M * A' + B' * t = 0) :
    A' = (B' / B) * A := by
  have he := h (-(M*A)/B) (by field_simp; ring)
  field_simp at he ⊢
  apply mul_left_cancel₀ hM
  linear_combination he

/-- Affine forms on the plane with the same zero set have proportional
values at the three corners, provided the first form is nonconstant. -/
theorem coeff_proportional {N : ℝ} (hN : N ≠ 0) (c d : Coeff)
    (hc : c.2.1 ≠ c.1 ∨ c.2.2 ≠ c.1)
    (h : ∀ p, evalCoeff N c p = 0 → evalCoeff N d p = 0) :
    ∃ k : ℝ, d.1 = k * c.1 ∧ d.2.1 = k * c.2.1 ∧ d.2.2 = k * c.2.2 := by
  rcases hc with hx | hy
  · let k := (d.2.1 - d.1) / (c.2.1 - c.1)
    have hB := sub_ne_zero.mpr hx
    have hk : k * (c.2.1 - c.1) = d.2.1 - d.1 := div_mul_cancel₀ _ hB
    have h0 : d.1 = k * c.1 := by
      apply affine_root hN hB
      intro t ht
      have hh := h (t,0) (by unfold evalCoeff; dsimp; linear_combination ht)
      unfold evalCoeff at hh
      dsimp at hh
      linear_combination hh
    have h2 : d.2.2 = k * c.2.2 := by
      apply affine_root hN hB
      intro t ht
      have hh := h (t,N) (by unfold evalCoeff; dsimp; linear_combination ht)
      unfold evalCoeff at hh
      dsimp at hh
      linear_combination hh
    exact ⟨k, h0, by linear_combination h0 - hk, h2⟩
  · let k := (d.2.2 - d.1) / (c.2.2 - c.1)
    have hB := sub_ne_zero.mpr hy
    have hk : k * (c.2.2 - c.1) = d.2.2 - d.1 := div_mul_cancel₀ _ hB
    have h0 : d.1 = k * c.1 := by
      apply affine_root hN hB
      intro t ht
      have hh := h (0,t) (by unfold evalCoeff; dsimp; linear_combination ht)
      unfold evalCoeff at hh
      dsimp at hh
      linear_combination hh
    have h1 : d.2.1 = k * c.2.1 := by
      apply affine_root hN hB
      intro t ht
      have hh := h (N,t) (by unfold evalCoeff; dsimp; linear_combination ht)
      unfold evalCoeff at hh
      dsimp at hh
      linear_combination hh
    exact ⟨k, h0, h1, by linear_combination h0 - hk⟩

theorem coeff_nonconstant {m : ℕ} (l : LineIndex m) :
    (lineCoeff l).2.1 ≠ (lineCoeff l).1 ∨ (lineCoeff l).2.2 ≠ (lineCoeff l).1 := by
  rcases l with ⟨s, u | i | ⟨i,j⟩⟩
  all_goals fin_cases s
  all_goals simp [lineCoeff, rotateCoeff]
  all_goals first | exact Or.inl (by linarith [ratio_pos i]) |
    exact Or.inr (by linarith [ratio_pos i]) |
    exact Or.inl (by linarith [ratio_pos j])

@[simp] private theorem ratio_eq {m : ℕ} (i j : Fin m) :
    ratio i = ratio j ↔ i = j := ratio_injective.eq_iff

@[simp] private theorem ratio_ne_zero {m : ℕ} (i : Fin m) : ratio i ≠ 0 :=
  (ratio_pos i).ne'

set_option maxHeartbeats 3000000 in
private theorem index_of_proportional {m : ℕ} (x y : LineIndex m) (k : ℝ)
    (ha : (lineCoeff y).1 = k * (lineCoeff x).1)
    (hb : (lineCoeff y).2.1 = k * (lineCoeff x).2.1)
    (hc : (lineCoeff y).2.2 = k * (lineCoeff x).2.2) : x = y := by
  rcases x with ⟨s, u | i | ⟨i,j⟩⟩ <;> rcases y with ⟨t, v | a | ⟨a,b⟩⟩
  all_goals fin_cases s <;> fin_cases t
  all_goals try have hi := ratio_pos i
  all_goals try have hj := ratio_pos j
  all_goals try have ha' := ratio_pos a
  all_goals try have hb' := ratio_pos b
  all_goals simp [lineCoeff, rotateCoeff] at ha hb hc ⊢
  all_goals try subst k
  all_goals try simp_all
  all_goals first | linarith |
    linarith [mul_pos (ratio_pos b) (ratio_pos j)] |
    linarith [mul_pos (ratio_pos a) (ratio_pos i)]

theorem support_injective {m : ℕ} : Function.Injective (@support m) := by
  intro i j hij
  obtain ⟨k, ha, hb, hc⟩ := coeff_proportional (N := (m : ℝ) + 1)
    (by positivity) (lineCoeff i) (lineCoeff j) (coeff_nonconstant i)
    (fun p hp => (Set.ext_iff.mp hij p).mp hp)
  exact index_of_proportional i j k ha hb hc

/-- The supporting line of the side `x = 0`. -/
def sideX (m : ℕ) : LineIndex m := (1, .inl ())

/-- The supporting line of the side `y = 0`. -/
def sideY (m : ℕ) : LineIndex m := (2, .inl ())

@[simp] theorem lineForm_sideX (m : ℕ) (p : ℝ × ℝ) :
    lineForm (sideX m) p = p.1 := by
  simp [lineForm, evalCoeff, lineCoeff, sideX, rotateCoeff]

@[simp] theorem lineForm_sideY (m : ℕ) (p : ℝ × ℝ) :
    lineForm (sideY m) p = p.2 := by
  simp [lineForm, evalCoeff, lineCoeff, sideY, rotateCoeff]

noncomputable def coeffX {m : ℕ} (l : LineIndex m) : ℝ :=
  (lineCoeff l).2.1 - (lineCoeff l).1

noncomputable def coeffY {m : ℕ} (l : LineIndex m) : ℝ :=
  (lineCoeff l).2.2 - (lineCoeff l).1

noncomputable def coeffConst {m : ℕ} (l : LineIndex m) : ℝ :=
  (lineCoeff l).1 * (m + 1)

theorem lineForm_eq {m : ℕ} (l : LineIndex m) (p : ℝ × ℝ) :
    lineForm l p = coeffX l * p.1 + coeffY l * p.2 + coeffConst l := by
  unfold lineForm evalCoeff coeffX coeffY coeffConst
  ring

theorem normal_nonzero {m : ℕ} (l : LineIndex m) : coeffX l ≠ 0 ∨ coeffY l ≠ 0 := by
  simpa [coeffX, coeffY, sub_ne_zero] using coeff_nonconstant l

theorem exists_nonparallel (m : ℕ) :
    ∃ i j : LineIndex m, coeffX i * coeffY j ≠ coeffX j * coeffY i := by
  refine ⟨sideX m, sideY m, ?_⟩
  norm_num [sideX, sideY, coeffX, coeffY, lineCoeff, rotateCoeff]

end A343755

namespace A343755

open OMA.S_oeis_a343755

private inductive Mark (m : ℕ)
  | A | B | C
  | P (i : Fin m) | Q (i : Fin m) | R (i : Fin m)

private def offset {m : ℕ} (i : Fin m) : ℝ := i.val + 1
private def gap {m : ℕ} (i : Fin m) : ℝ := m - i.val

private def markPoint {m : ℕ} : Mark m → Point
  | .A => (0,0)
  | .B => (m+1,0)
  | .C => (0,m+1)
  | .P i => (offset i,0)
  | .Q i => (0,offset i)
  | .R i => (offset i,gap i)

private theorem offset_pos {m : ℕ} (i : Fin m) : 0 < offset i := by
  unfold offset
  positivity

private theorem gap_pos {m : ℕ} (i : Fin m) : 0 < gap i := by
  unfold gap
  exact sub_pos.mpr (by exact_mod_cast i.isLt)

@[simp] private theorem sub_offset {m : ℕ} (i : Fin m) :
    (m : ℝ) + 1 - offset i = gap i := by unfold offset gap; ring

@[simp] private theorem ratio_gap {m : ℕ} (i : Fin m) :
    ratio i * gap i = offset i := div_mul_cancel₀ _ (gap_pos i).ne'

@[simp] private theorem offset_rev {m : ℕ} (i : Fin m) :
    offset i.rev = gap i := by
  unfold offset gap
  have h : i.rev.val + 1 + i.val = m := by simp [Fin.rev]; omega
  exact_mod_cast (show ((i.rev.val + 1 : ℕ) : ℝ) = (m : ℝ) - i.val by
    have hr : (i.rev.val : ℝ) + 1 + (i.val : ℝ) = m := by exact_mod_cast h
    push_cast; linarith)

@[simp] private theorem gap_rev {m : ℕ} (i : Fin m) :
    gap i.rev = offset i := by simpa using (offset_rev i.rev).symm

@[simp] private theorem ratio_rev_offset {m : ℕ} (i : Fin m) :
    ratio i.rev * offset i = gap i := by simpa using ratio_gap i.rev

private theorem mark_boundary {m : ℕ} (k : Mark m) : markPoint k ∈ boundaryPoints (m+1) := by
  let w (i : Fin m) : Fin ((m+1)+1) := ⟨i.val + 1, by omega⟩
  cases k with
  | A => exact ⟨0, Or.inl (by simp [markPoint])⟩
  | B => exact ⟨Fin.last (m+1), Or.inl (by simp [markPoint])⟩
  | C => exact ⟨Fin.last (m+1), Or.inr (Or.inl (by simp [markPoint]))⟩
  | P i => exact ⟨w i, Or.inl (by simp [markPoint, offset, w])⟩
  | Q i => exact ⟨w i, Or.inr (Or.inl (by simp [markPoint, offset, w]))⟩
  | R i => exact ⟨w i, Or.inr (Or.inr (by simp [markPoint, offset, gap, w]))⟩

private theorem boundary_mark {m : ℕ} {p : Point} (hp : p ∈ boundaryPoints (m+1)) :
    ∃ k : Mark m, markPoint k = p := by
  obtain ⟨i, hi⟩ := hp
  by_cases iz : i.val = 0
  · rcases hi with rfl | rfl | rfl
    · exact ⟨.A, by simp [markPoint, iz]⟩
    · exact ⟨.A, by simp [markPoint, iz]⟩
    · exact ⟨.C, by simp [markPoint, iz]⟩
  by_cases il : i.val = m+1
  · rcases hi with rfl | rfl | rfl
    · exact ⟨.B, by simp [markPoint, il]⟩
    · exact ⟨.C, by simp [markPoint, il]⟩
    · exact ⟨.B, by simp [markPoint, il]⟩
  let j : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
  have hj : j.val+1 = i.val := by dsimp [j]; omega
  have hw : offset j = (i.val : ℝ) := by unfold offset; exact_mod_cast hj
  rcases hi with rfl | rfl | rfl
  · exact ⟨.P j, by simp [markPoint, hw]⟩
  · exact ⟨.Q j, by simp [markPoint, hw]⟩
  · exact ⟨.R j, by simp [markPoint, ← sub_offset, hw]⟩

private def side {m : ℕ} (s : Fin 3) : LineIndex m := ⟨s,.inl ()⟩
private def vertexLine {m : ℕ} (s : Fin 3) (i : Fin m) : LineIndex m := ⟨s,.inr (.inl i)⟩
private def cutLine {m : ℕ} (s : Fin 3) (i j : Fin m) : LineIndex m := ⟨s,.inr (.inr (i,j))⟩

/-- A common supporting line for any two marked points. -/
private def throughMarks {m : ℕ} : Mark m → Mark m → LineIndex m
  | .A,.A | .A,.B | .B,.A | .B,.B | .A,.P _ | .P _,.A | .B,.P _ | .P _,.B | .P _,.P _ => side 2
  | .A,.C | .C,.A | .C,.C | .A,.Q _ | .Q _,.A | .C,.Q _ | .Q _,.C | .Q _,.Q _ => side 1
  | .B,.C | .C,.B | .B,.R _ | .R _,.B | .C,.R _ | .R _,.C | .R _,.R _ => side 0
  | .A,.R i | .R i,.A => vertexLine 0 i
  | .B,.Q i | .Q i,.B => vertexLine 1 i
  | .C,.P i | .P i,.C => vertexLine 2 i.rev
  | .P i,.Q j | .Q j,.P i => cutLine 0 i.rev j.rev
  | .R i,.P j | .P j,.R i => cutLine 1 i j
  | .Q i,.R j | .R j,.Q i => cutLine 2 i j.rev

private theorem vanish_through {m : ℕ} (p q : Mark m) :
    lineForm (throughMarks p q) (markPoint p) = 0 ∧ lineForm (throughMarks p q) (markPoint q) = 0 := by
  cases p <;> cases q <;>
    simp [throughMarks, side, vertexLine, cutLine, lineForm, lineCoeff, rotateCoeff, markPoint, evalCoeff]

private def endpoints {m : ℕ} (l : LineIndex m) : Mark m × Mark m :=
  match l.2 with
  | .inl _ =>
    match l.1.val with
    | 0 => (.B,.C) | 1 => (.A,.C) | _ => (.A,.B)
  | .inr (.inl i) =>
    match l.1.val with
    | 0 => (.A,.R i) | 1 => (.B,.Q i) | _ => (.C,.P i.rev)
  | .inr (.inr (i,j)) =>
    match l.1.val with
    | 0 => (.P i.rev,.Q j.rev) | 1 => (.R i,.P j) | _ => (.Q i,.R j.rev)

private theorem line_through_endpoints {m : ℕ} (l : LineIndex m) :
    throughMarks (endpoints l).1 (endpoints l).2 = l := by
  rcases l with ⟨s, ⟨⟩ | i | ⟨i,j⟩⟩ <;> fin_cases s <;>
    simp [endpoints, throughMarks, side, vertexLine, cutLine]

private theorem endpoints_ne {m : ℕ} (l : LineIndex m) :
    markPoint (endpoints l).1 ≠ markPoint (endpoints l).2 := by
  rcases l with ⟨s, ⟨⟩ | i | ⟨i,j⟩⟩ <;> fin_cases s <;>
    simp [endpoints, markPoint, Prod.ext_iff, (by positivity : (m : ℝ) + 1 ≠ 0)]
  all_goals try have hi := offset_pos i
  all_goals try have hi' := gap_pos i
  all_goals try have hj := offset_pos j
  all_goals try have hj' := gap_pos j
  all_goals first | exact (offset_pos _).ne | exact (offset_pos _).ne' |
    exact (gap_pos _).ne | exact (gap_pos _).ne' | (intro _; linarith)

private theorem fullLine_iff_affine_zero {m : ℕ} (l : LineIndex m) {p q : Point}
    (hpq : p ≠ q) (hp : lineForm l p = 0) (hq : lineForm l q = 0) (x : Point) :
    x ∈ fullLine p q ↔ lineForm l x = 0 := by
  let c := lineCoeff l
  let a := c.2.1 - c.1
  let b := c.2.2 - c.1
  have hv : a ≠ 0 ∨ b ≠ 0 := (coeff_nonconstant l).imp sub_ne_zero.mpr sub_ne_zero.mpr
  have ha (y : Point) : lineForm l y - lineForm l p = a * (y.1-p.1) + b * (y.2-p.2) := by
    dsimp [lineForm, evalCoeff, a, b, c]; ring
  have hq0 : a * (q.1-p.1) + b * (q.2-p.2) = 0 := by rw [← ha, hp, hq, sub_self]
  have hx0 : lineForm l x = 0 ↔ a * (x.1-p.1) + b * (x.2-p.2) = 0 := by rw [← ha, hp, sub_zero]
  rw [hx0]
  change (q.1-p.1) * (x.2-p.2) = (q.2-p.2) * (x.1-p.1) ↔ _
  generalize hp1 : q.1-p.1 = u at *
  generalize hp2 : q.2-p.2 = v at *
  generalize hx1 : x.1-p.1 = w
  generalize hx2 : x.2-p.2 = z
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! he
    apply hpq
    exact Prod.ext (sub_eq_zero.mp (hp1.trans he.1)).symm (sub_eq_zero.mp (hp2.trans he.2)).symm
  constructor
  · intro h
    rcases huv with hu | hv'
    · apply mul_left_cancel₀ hu
      linear_combination w*hq0 + b*h
    · apply mul_left_cancel₀ hv'
      linear_combination z*hq0 - a*h
  · intro h
    rcases hv with ha' | hb'
    · apply mul_left_cancel₀ ha'
      linear_combination z*hq0 - v*h
    · apply mul_left_cancel₀ hb'
      linear_combination u*h - w*hq0

theorem complement_eq_lineForm (m : ℕ) :
    complementOfLines (m+1) = complement (@lineForm m) := by
  ext p
  constructor
  · intro hp l hl
    let a := (endpoints l).1
    let b := (endpoints l).2
    obtain ⟨ha,hb⟩ := vanish_through a b
    have he : throughMarks a b = l := line_through_endpoints l
    rw [he] at ha hb
    exact hp ⟨markPoint a, mark_boundary _, markPoint b, mark_boundary _, endpoints_ne l,
      (fullLine_iff_affine_zero l (endpoints_ne l) ha hb p).mpr hl⟩
  · rintro hp ⟨a,ha,b,hb,hab,hp'⟩
    obtain ⟨a',rfl⟩ := boundary_mark ha
    obtain ⟨b',rfl⟩ := boundary_mark hb
    obtain ⟨ha',hb'⟩ := vanish_through a' b'
    exact hp (throughMarks a' b') ((fullLine_iff_affine_zero _ hab ha' hb' p).mp hp')

end A343755

namespace A343755
namespace Sweep

variable {ι : Type*} {n : ℕ}

/-- The first `k` line indices, in their order along a vertical slice. -/
def cut (e : ι ≃ Fin n) (k : Fin (n + 1)) : Set ι :=
  {i | (e i).val < k.val}

theorem cut_injective (e : ι ≃ Fin n) : Function.Injective (cut e) := by
  intro k l h
  apply Fin.ext
  by_contra hne
  have aux (a b : Fin (n + 1)) (hab : a.val < b.val) :
      cut e a ≠ cut e b := by
    let j : Fin n := ⟨a.val, by omega⟩
    let t := e.symm j
    have hj : (e t).val = a.val := by simp [t, j]
    intro heq
    have ht : t ∈ cut e b := by change (e t).val < b.val; omega
    rw [← heq] at ht
    change (e t).val < a.val at ht
    omega
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact aux k l hkl h
  · exact aux l k hlk h.symm

noncomputable def cuts (e : ι ≃ Fin n) : Finset (Set ι) := by
  classical exact Finset.univ.image (cut e)

theorem mem_cuts {e : ι ≃ Fin n} {s : Set ι} :
    s ∈ cuts e ↔ ∃ k, cut e k = s := by
  classical simp [cuts]

theorem card_cuts (e : ι ≃ Fin n) : (cuts e).card = n + 1 := by
  classical
  simp [cuts, Finset.card_image_of_injective _ (cut_injective e)]

theorem empty_mem_cuts (e : ι ≃ Fin n) : ∅ ∈ cuts e := by
  apply mem_cuts.mpr
  exact ⟨0, by ext i; simp [cut]⟩

theorem univ_mem_cuts (e : ι ≃ Fin n) : Set.univ ∈ cuts e := by
  apply mem_cuts.mpr
  exact ⟨Fin.last n, by ext i; simp [cut]⟩

private theorem cut_lt {e : ι ≃ Fin n} {s : Set ι} (h : s ∈ cuts e)
    {i j : ι} (hi : i ∈ s) (hj : j ∉ s) : e i < e j := by
  obtain ⟨k, rfl⟩ := mem_cuts.mp h
  change (e i).val < k.val at hi
  change ¬ (e j).val < k.val at hj
  change (e i).val < (e j).val
  omega

/-- If the slope orders reverse, the two stacks have only the top and bottom
    cells in common. Equal slopes may occur within either stack. -/
theorem cuts_inter (right left : ι ≃ Fin n) (m : ι → ℝ)
    (hr : ∀ i j, right i < right j → m i ≤ m j)
    (hl : ∀ i j, left i < left j → m j ≤ m i)
    (hm : ∃ i j, m i ≠ m j) :
    cuts right ∩ cuts left = {∅, Set.univ} := by
  classical
  ext s
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsr, hsl⟩
    by_cases he : s = ∅
    · exact Or.inl he
    by_cases hu : s = Set.univ
    · exact Or.inr hu
    exfalso
    obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨j, hj⟩ := Set.nonempty_compl.mpr hu
    have eq_of_mem {a b} (ha : a ∈ s) (hb : b ∉ s) : m a = m b :=
      le_antisymm (hr _ _ (cut_lt hsr ha hb)) (hl _ _ (cut_lt hsl ha hb))
    have hall (k : ι) : m k = m i := by
      by_cases hk : k ∈ s
      · exact (eq_of_mem hk hj).trans (eq_of_mem hi hj).symm
      · exact (eq_of_mem hi hk).symm
    obtain ⟨a, b, hab⟩ := hm
    exact hab ((hall a).trans (hall b).symm)
  · rintro (rfl | rfl)
    · exact ⟨empty_mem_cuts _, empty_mem_cuts _⟩
    · exact ⟨univ_mem_cuts _, univ_mem_cuts _⟩

theorem card_cuts_union (right left : ι ≃ Fin n) (m : ι → ℝ)
    (hr : ∀ i j, right i < right j → m i ≤ m j)
    (hl : ∀ i j, left i < left j → m j ≤ m i)
    (hm : ∃ i j, m i ≠ m j) :
    (cuts right ∪ cuts left).card = 2 * n := by
  classical
  obtain ⟨i, j, hne⟩ := hm
  have hs : (∅ : Set ι) ≠ Set.univ := by
    intro h
    have hi : i ∈ (Set.univ : Set ι) := Set.mem_univ i
    rw [← h] at hi
    exact hi
  have h := Finset.card_union_add_card_inter (cuts right) (cuts left)
  rw [cuts_inter right left m hr hl ⟨i,j,hne⟩, card_cuts, card_cuts] at h
  simp [hs] at h
  omega

variable [Fintype ι]

/-- The strict sign pattern can be cut out by a horizontal height. -/
def sectionOK (f : ι → ℝ) (s : Set ι) : Prop :=
  ∃ y : ℝ, (∀ i ∈ s, f i < y) ∧ ∀ j ∉ s, y < f j

theorem sectionOK_iff (f : ι → ℝ) (s : Set ι) :
    sectionOK f s ↔ ∀ i ∈ s, ∀ j ∉ s, f i < f j := by
  classical
  constructor
  · rintro ⟨y, hy, hy'⟩ i hi j hj
    exact lt_trans (hy i hi) (hy' j hj)
  · intro h
    by_cases hbot : s.Nonempty
    · by_cases htop : sᶜ.Nonempty
      · obtain ⟨a, ha, hmax⟩ := s.toFinset.exists_max_image f
          (by simpa using hbot)
        obtain ⟨b, hb, hmin⟩ := (sᶜ).toFinset.exists_min_image f
          (by obtain ⟨j,hj⟩ := htop; exact ⟨j, Set.mem_toFinset.mpr hj⟩)
        have hab := h a (by simpa using ha) b (by simpa using hb)
        refine ⟨(f a + f b)/2, ?_, ?_⟩
        · intro i hi
          have := hmax i (by simpa using hi)
          linarith
        · intro j hj
          have := hmin j (by simpa using hj)
          linarith
      · obtain ⟨u, hu⟩ := (Set.finite_range f).bddAbove
        refine ⟨u+1, fun i _ => lt_of_le_of_lt (hu ⟨i,rfl⟩) (by linarith), ?_⟩
        exact fun j hj => (htop ⟨j,hj⟩).elim
    · obtain ⟨u, hu⟩ := (Set.finite_range f).bddBelow
      exact ⟨u-1, fun i hi => (hbot ⟨i,hi⟩).elim,
        fun j _ => lt_of_lt_of_le (by linarith) (hu ⟨j,rfl⟩)⟩

/-- Cell in coordinates where all lines are graphs. -/
def graphCell (m b : ι → ℝ) (s : Set ι) : Set (ℝ × ℝ) :=
  {p | (∀ i ∈ s, m i*p.1 + b i < p.2) ∧ ∀ j ∉ s, p.2 < m j*p.1 + b j}

theorem unbounded_iff_slices (m b : ι → ℝ) (s : Set ι) (R : ℝ) (hR : 0 ≤ R)
    (hr : ∀ x ≥ R, sectionOK (fun i => m i*x+b i) s ↔
      sectionOK (fun i => m i*R+b i) s)
    (hl : ∀ x ≤ -R, sectionOK (fun i => m i*x+b i) s ↔
      sectionOK (fun i => m i*(-R)+b i) s) :
    ¬ Bornology.IsBounded (graphCell m b s) ↔
      sectionOK (fun i => m i*R+b i) s ∨ sectionOK (fun i => m i*(-R)+b i) s := by
  constructor
  · intro hu
    by_contra hc
    have hnr := fun h => hc (Or.inl h)
    have hnl := fun h => hc (Or.inr h)
    have hs : s.Nonempty := by
      by_contra h
      exact hnr ((sectionOK_iff _ _).2 fun i hi => (h ⟨i,hi⟩).elim)
    have ht : sᶜ.Nonempty := by
      by_contra h
      exact hnr ((sectionOK_iff _ _).2 fun _ _ j hj => (h ⟨j,hj⟩).elim)
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    let B := max (|m i| * R + |b i|) (|m j| * R + |b j|)
    apply hu
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max R B, ?_⟩
    rintro ⟨x,y⟩ hxy
    have hw : sectionOK (fun k => m k*x+b k) s := ⟨y,hxy⟩
    have hxR : x < R := lt_of_not_ge (fun hx => hnr ((hr x hx).mp hw))
    have hxL : -R < x := lt_of_not_ge (fun hx => hnl ((hl x hx).mp hw))
    have hx : |x| ≤ R := abs_le.mpr ⟨hxL.le,hxR.le⟩
    have hb (k : ι) : |m k*x+b k| ≤ |m k| * R+|b k| := by
      calc
        _ ≤ |m k*x|+|b k| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul]; gcongr
    have hylo := hxy.1 i hi
    have hyhi := hxy.2 j hj
    change m i * x + b i < y at hylo
    change y < m j*x + b j at hyhi
    have hy : |y| ≤ B := abs_le.mpr ⟨by
      have h1 := (abs_le.mp (hb i)).1
      have h2 : |m i| * R+|b i| ≤ B := le_max_left _ _
      linarith, by
      have h1 := (abs_le.mp (hb j)).2
      exact hyhi.le.trans (h1.trans (le_max_right _ _))⟩
    simpa [Prod.norm_def, Real.norm_eq_abs] using max_le_max hx hy
  · rintro h hbound
    obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hbound
    let T := max R D + 1
    have hTR : R ≤ T := by dsimp [T]; linarith [le_max_left R D]
    have hTD : D < T := by dsimp [T]; linarith [le_max_right R D]
    have hT0 : 0 ≤ T := hR.trans hTR
    rcases h with h | h
    · obtain ⟨y,hy⟩ := (hr T hTR).mpr h
      have hnorm := hD (T,y) hy
      rw [Prod.norm_def] at hnorm
      have hl := (le_max_left ‖T‖ ‖y‖).trans hnorm
      simp [Real.norm_eq_abs, abs_of_nonneg hT0, not_le.mpr hTD] at hl
    · obtain ⟨y,hy⟩ := (hl (-T) (neg_le_neg hTR)).mpr h
      have hnorm := hD (-T,y) hy
      rw [Prod.norm_def] at hnorm
      have hl' := (le_max_left ‖-T‖ ‖y‖).trans hnorm
      simp [Real.norm_eq_abs, abs_of_nonneg hT0, not_le.mpr hTD] at hl'

/-- Beyond the last crossing, both vertical orders are lexicographic;
    their slope order is reversed and their order within a parallel family is the same. -/
theorem exists_far_orders (m b : ι → ℝ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ≥ R, ∀ i j, m i*x+b i < m j*x+b j ↔
        m i < m j ∨ (m i = m j ∧ b i < b j)) ∧
      (∀ x ≤ -R, ∀ i j, m i*x+b i < m j*x+b j ↔
        m j < m i ∨ (m i = m j ∧ b i < b j)) := by
  let crossing (q : ι × ι) := |(b q.1-b q.2)/(m q.2-m q.1)|
  obtain ⟨C,hC⟩ := (Set.finite_range crossing).bddAbove
  let R := max C 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right C 0]
  have hbnd (i j : ι) : |(b i-b j)/(m j-m i)| < R := by
    have h : crossing (i,j) ≤ C := hC ⟨(i,j), rfl⟩
    exact h.trans_lt (by dsimp [R]; linarith [le_max_left C 0])
  have hr (x : ℝ) (hx : R ≤ x) (i j : ι) (hm : m i < m j) :
      m i*x+b i < m j*x+b j := by
    have ht := (le_abs_self ((b i-b j)/(m j-m i))).trans_lt ((hbnd i j).trans_le hx)
    have h := (div_lt_iff₀ (sub_pos.mpr hm)).mp ht
    linarith
  have hl (x : ℝ) (hx : x ≤ -R) (i j : ι) (hm : m i < m j) :
      m j*x+b j < m i*x+b i := by
    have ht := hx.trans_lt ((neg_lt_neg (hbnd i j)).trans_le
      (neg_abs_le ((b i-b j)/(m j-m i))))
    have h := (lt_div_iff₀ (sub_pos.mpr hm)).mp ht
    linarith
  refine ⟨R,hR, ?_, ?_⟩
  · intro x hx i j
    rcases lt_trichotomy (m i) (m j) with hij | hij | hji
    · simp [hij, hr x hx i j hij]
    · simp [hij]
    · simp [not_lt_of_gt hji, ne_of_gt hji, not_lt_of_gt (hr x hx j i hji)]
  · intro x hx i j
    rcases lt_trichotomy (m i) (m j) with hij | hij | hji
    · simp [not_lt_of_gt hij, ne_of_lt hij, not_lt_of_gt (hl x hx i j hij)]
    · simp [hij]
    · simp [hji, hl x hx j i hji]

theorem unbounded_iff_lex (m b : ι → ℝ) (s : Set ι) :
    ¬ Bornology.IsBounded (graphCell m b s) ↔
      (∀ i ∈ s, ∀ j ∉ s, m i < m j ∨ (m i = m j ∧ b i < b j)) ∨
      (∀ i ∈ s, ∀ j ∉ s, m j < m i ∨ (m i = m j ∧ b i < b j)) := by
  obtain ⟨R,hR,hr,hl⟩ := exists_far_orders m b
  have hr' (x : ℝ) (hx : R ≤ x) :
      sectionOK (fun i => m i*x+b i) s ↔
      ∀ i ∈ s, ∀ j ∉ s, m i < m j ∨ (m i = m j ∧ b i < b j) := by
    simp only [sectionOK_iff, hr x hx]
  have hl' (x : ℝ) (hx : x ≤ -R) :
      sectionOK (fun i => m i*x+b i) s ↔
      ∀ i ∈ s, ∀ j ∉ s, m j < m i ∨ (m i = m j ∧ b i < b j) := by
    simp only [sectionOK_iff, hl x hx]
  rw [unbounded_iff_slices m b s R hR.le
    (fun x hx => (hr' x hx).trans (hr' R le_rfl).symm)
    (fun x hx => (hl' x hx).trans (hl' (-R) le_rfl).symm), hr' R le_rfl, hl' (-R) le_rfl]

end Sweep
end A343755

namespace A343755.Sweep

variable {ι : Type*} [Fintype ι]

/-- Rank the lines by their heights on a transverse vertical slice. -/
theorem exists_heightOrder (h : ι → ℝ) (hinj : Function.Injective h) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j, e i < e j ↔ h i < h j := by
  let _ := LinearOrder.lift' h hinj
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  exact ⟨e.toEquiv, fun i j => e.lt_iff_lt⟩

omit [Fintype ι] in
/-- Every downward-closed subset of a finite total order is a prefix. -/
theorem prefix_iff {n : ℕ} (e : ι ≃ Fin n) (s : Set ι) :
    (∃ k : Fin (n+1), {i | (e i).val < k.val} = s) ↔
      ∀ i ∈ s, ∀ j ∉ s, e i < e j := by
  classical
  constructor
  · rintro ⟨k, rfl⟩ i hi j hj
    change (e i).val < k.val at hi
    change ¬ (e j).val < k.val at hj
    change (e i).val < (e j).val
    omega
  · intro hs
    let U := Finset.univ.filter (fun j : Fin n => e.symm j ∉ s)
    by_cases hu : U.Nonempty
    · let t := U.min' hu
      have ht : e.symm t ∉ s := (Finset.mem_filter.mp (U.min'_mem hu)).2
      refine ⟨⟨t.val, by omega⟩, Set.ext fun i => ?_⟩
      change (e i).val < t.val ↔ i ∈ s
      constructor
      · intro h
        by_contra hn
        have hm : e i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hn⟩
        exact (not_lt_of_ge (U.min'_le _ hm)) h
      · intro hi
        simpa using hs i hi _ ht
    · refine ⟨Fin.last n, Set.ext fun i => ?_⟩
      have hi : i ∈ s := by
        by_contra hn
        exact hu ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hn⟩⟩
      simp [hi]

end A343755.Sweep

namespace A343755.Sweep

variable {ι : Type*} [Fintype ι]

theorem graph_ncard (m b : ι → ℝ)
    (hinj : Function.Injective (fun i => (m i, b i))) (hm : ∃ i j, m i ≠ m j) :
    {s : Set ι | ¬ Bornology.IsBounded (graphCell m b s)}.ncard = 2 * Fintype.card ι := by
  classical
  obtain ⟨R, _, hr, hl⟩ := exists_far_orders m b
  let r (i : ι) := m i * R + b i
  let l (i : ι) := m i * (-R) + b i
  have hR (i j : ι) : r i < r j ↔ m i < m j ∨ (m i = m j ∧ b i < b j) :=
    hr R le_rfl i j
  have hL (i j : ι) : l i < l j ↔ m j < m i ∨ (m i = m j ∧ b i < b j) :=
    hl (-R) le_rfl i j
  have ir : Function.Injective r := by
    intro i j hij
    have h₁ := mt (hR i j).mpr (not_lt_of_ge hij.ge)
    have h₂ := mt (hR j i).mpr (not_lt_of_ge hij.le)
    apply hinj
    apply Prod.ext
    · exact le_antisymm (le_of_not_gt (fun h => h₂ (.inl h))) (le_of_not_gt (fun h => h₁ (.inl h)))
    · have eq : m i = m j := le_antisymm (le_of_not_gt (fun h => h₂ (.inl h))) (le_of_not_gt (fun h => h₁ (.inl h)))
      exact le_antisymm (le_of_not_gt (fun h => h₂ (.inr ⟨eq.symm,h⟩))) (le_of_not_gt (fun h => h₁ (.inr ⟨eq,h⟩)))
  have il : Function.Injective l := by
    intro i j hij
    have h₁ := mt (hL i j).mpr (not_lt_of_ge hij.ge)
    have h₂ := mt (hL j i).mpr (not_lt_of_ge hij.le)
    have eq : m i = m j := le_antisymm (le_of_not_gt (fun h => h₁ (.inl h))) (le_of_not_gt (fun h => h₂ (.inl h)))
    apply hinj
    apply Prod.ext eq
    exact le_antisymm (le_of_not_gt (fun h => h₂ (.inr ⟨eq.symm,h⟩))) (le_of_not_gt (fun h => h₁ (.inr ⟨eq,h⟩)))
  obtain ⟨er, her⟩ := exists_heightOrder r ir
  obtain ⟨el, hel⟩ := exists_heightOrder l il
  have hcr (s : Set ι) : s ∈ cuts er ↔
      ∀ i ∈ s, ∀ j ∉ s, m i < m j ∨ m i = m j ∧ b i < b j := by
    rw [mem_cuts]
    change (∃ k : Fin (_+1), {i | (er i).val < k.val} = s) ↔ _
    simp only [prefix_iff, her, hR]
  have hcl (s : Set ι) : s ∈ cuts el ↔
      ∀ i ∈ s, ∀ j ∉ s, m j < m i ∨ m i = m j ∧ b i < b j := by
    rw [mem_cuts]
    change (∃ k : Fin (_+1), {i | (el i).val < k.val} = s) ↔ _
    simp only [prefix_iff, hel, hL]
  have he : {s : Set ι | ¬ Bornology.IsBounded (graphCell m b s)} =
      ((cuts er ∪ cuts el : Finset (Set ι)) : Set (Set ι)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
      unbounded_iff_lex, hcr, hcl]
  rw [he, Set.ncard_coe_finset]
  apply card_cuts_union er el m _ _ hm
  · intro i j h
    rcases (hR i j).mp ((her i j).mp h) with h | h
    · exact h.le
    · exact h.1.le
  · intro i j h
    rcases (hL i j).mp ((hel i j).mp h) with h | h
    · exact h.le
    · exact h.1.ge

end A343755.Sweep

namespace A343755

variable {ι : Type*}

/-- A single change of horizontal coordinate makes every line a graph. -/
theorem exists_shear_parameter [Finite ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : ℝ, ∀ i, b i - t * a i ≠ 0 := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => b i / a i)).exists_notMem
  refine ⟨t, fun i he => ?_⟩
  by_cases ha : a i = 0
  · exact ((hab i).resolve_left (not_not_intro ha)) (by simpa [ha] using he)
  · exact ht ⟨i, (div_eq_iff ha).mpr (sub_eq_zero.mp he)⟩

def shearPoint (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t*p.2, p.2)

@[simp] theorem shearPoint_inverse (t : ℝ) (p : ℝ × ℝ) :
    shearPoint (-t) (shearPoint t p) = p := by
  ext <;> simp [shearPoint]

private theorem bounded_shear_image (t : ℝ) {s : Set (ℝ × ℝ)}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (shearPoint t '' s) := by
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hs
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (D + |t| * D) D, ?_⟩
  rintro _ ⟨⟨x,y⟩, hp, rfl⟩
  have hxy := hD (x,y) hp
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hxy
  change max ‖x+t*y‖ ‖y‖ ≤ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le_max _ hxy.2
  calc
    |x+t*y| ≤ |x| + |t*y| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add hxy.1 (mul_le_mul_of_nonneg_left hxy.2 (abs_nonneg _))

theorem shear_bounded_iff (t : ℝ) (s : Set (ℝ × ℝ)) :
    Bornology.IsBounded (shearPoint t ⁻¹' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    apply (bounded_shear_image t h).subset
    intro p hp
    have he : shearPoint t (shearPoint (-t) p) = p := by simpa using shearPoint_inverse (-t) p
    refine ⟨shearPoint (-t) p, ?_, he⟩
    change shearPoint t (shearPoint (-t) p) ∈ s
    rw [he]
    exact hp
  · intro h
    apply (bounded_shear_image (-t) h).subset
    intro p hp
    exact ⟨shearPoint t p, hp, shearPoint_inverse t p⟩

noncomputable def graphSlope (a b t : ℝ) : ℝ := -a / (b - t*a)
noncomputable def graphIntercept (a b c t : ℝ) : ℝ := -c / (b - t*a)

theorem shear_eq_graph (a b c t : ℝ) (hd : b-t*a ≠ 0) (p : ℝ × ℝ) :
    a*p.1 + b*p.2 + c = 0 ↔
      p.2 - (graphSlope a b t * (shearPoint t p).1 + graphIntercept a b c t) = 0 := by
  have he : (b-t*a) * (p.2 - (graphSlope a b t * (shearPoint t p).1 + graphIntercept a b c t))
      = a*p.1 + b*p.2 + c := by
    unfold graphSlope graphIntercept shearPoint
    field_simp [hd]
    ring
  rw [← he, mul_eq_zero]
  simp [hd]

theorem graph_params_injective (a b c : ι → ℝ) (t : ℝ)
    (hd : ∀ i, b i-t*a i ≠ 0)
    (hL : Function.Injective (fun i => {p : ℝ × ℝ | a i*p.1 + b i*p.2+c i = 0})) :
    Function.Injective (fun i => (graphSlope (a i) (b i) t, graphIntercept (a i) (b i) (c i) t)) := by
  intro i j h
  apply hL
  ext p
  change (_ = 0) ↔ (_ = 0)
  rw [shear_eq_graph _ _ _ t (hd i), shear_eq_graph _ _ _ t (hd j)]
  rw [show graphSlope (a i) (b i) t = graphSlope (a j) (b j) t from congrArg Prod.fst h,
      show graphIntercept (a i) (b i) (c i) t = graphIntercept (a j) (b j) (c j) t from congrArg Prod.snd h]

end A343755

namespace A343755

variable {ι : Type*} [Fintype ι]

private theorem weighted_pos {α β x y : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < α*x+β*y := by
  rcases eq_or_lt_of_le ha with h | h
  · have hv : β = 1 := by linarith
    simpa [← h, hv] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

/-- A finite family of distinct lines containing a nonparallel pair has exactly
    two unbounded regions per line. -/
theorem affine_region_count (a b c : ι → ℝ)
    (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hinj : Function.Injective (fun i => {p : ℝ × ℝ | a i*p.1 + b i*p.2+c i = 0}))
    (hnp : ∃ i j, a i*b j ≠ a j*b i) :
    (regionSet (fun i (p : ℝ × ℝ) => a i*p.1 + b i*p.2+c i)).ncard =
      {C | C ∈ regionSet (fun i (p : ℝ × ℝ) => a i*p.1 + b i*p.2+c i) ∧
        Bornology.IsBounded C}.ncard + 2 * Fintype.card ι := by
  obtain ⟨t, ht⟩ := exists_shear_parameter a b hn
  let m (i : ι) := graphSlope (a i) (b i) t
  let d (i : ι) := graphIntercept (a i) (b i) (c i) t
  let L (i : ι) (p : ℝ × ℝ) := a i*p.1 + b i*p.2+c i
  let G (i : ι) (p : ℝ × ℝ) := p.2 - (m i * (shearPoint t p).1 + d i)
  have hrg : regionSet L = regionSet G := by
    have he : complement L = complement G := by
      ext p
      change (∀ i, L i p ≠ 0) ↔ (∀ i, G i p ≠ 0)
      exact forall_congr' fun i =>
        not_congr (shear_eq_graph (a i) (b i) (c i) t (ht i) p)
    simp only [regionSet, he]
  have hcont (i : ι) : Continuous (G i) := by
    dsimp [G, shearPoint]
    fun_prop
  have haff (i : ι) (p q : ℝ × ℝ) (u v : ℝ) (huv : u+v=1) :
      G i (u • p + v • q) = u * G i p + v * G i q := by
    simp [G, shearPoint, smul_eq_mul]
    linear_combination (d i) * huv
  have hpc (s : Set ι) : IsPreconnected (signCell G s) := by
    apply Convex.isPreconnected
    apply convex_signCell G
    · intro i x hx y hy u v hu hv huv
      change 0 < G i _
      rw [haff i x y u v huv]
      exact weighted_pos hu hv huv hx hy
    · intro i x hx y hy u v hu hv huv
      change G i _ < 0
      rw [haff i x y u v huv]
      have h := weighted_pos hu hv huv (neg_pos.mpr hx) (neg_pos.mpr hy)
      linarith
  have hsc (s : Set ι) : signCell G s = shearPoint t ⁻¹' Sweep.graphCell m d s := by
    ext p
    simp [G, signCell, Sweep.graphCell, shearPoint, sub_pos, sub_neg]
  have hset : {s : Set ι | ¬ Bornology.IsBounded (signCell G s)} =
      {s | ¬ Bornology.IsBounded (Sweep.graphCell m d s)} := by
    ext s
    change (¬ Bornology.IsBounded (signCell G s)) ↔ _
    rw [hsc, shear_bounded_iff]
    rfl
  have hm : ∃ i j, m i ≠ m j := by
    obtain ⟨i,j,hij⟩ := hnp
    refine ⟨i,j,fun h => hij ?_⟩
    dsimp [m, graphSlope] at h
    have h' := (div_eq_div_iff (ht i) (ht j)).mp h
    linarith
  change (regionSet L).ncard =
    {C | C ∈ regionSet L ∧ Bornology.IsBounded C}.ncard + 2 * Fintype.card ι
  rw [hrg, region_ncard_split G hcont hpc, hset,
    Sweep.graph_ncard m d (graph_params_injective a b c t ht hinj) hm]

end A343755

namespace A343755

open OMA.S_oeis_a343755

theorem triangle_region_count (m : ℕ) :
    totalRegions (m+1) = boundedRegions (m+1) + 6*(m^2+m+1) := by
  have hform : (fun (i : LineIndex m) (p : Point) =>
      coeffX i*p.1 + coeffY i*p.2 + coeffConst i) = @lineForm m :=
    funext fun i => funext fun p => (lineForm_eq i p).symm
  have hinj : Function.Injective (fun i : LineIndex m =>
      {p : Point | coeffX i*p.1 + coeffY i*p.2 + coeffConst i = 0}) := by
    intro i j he
    apply support_injective
    ext p
    change lineForm i p = 0 ↔ lineForm j p = 0
    simp only [lineForm_eq]
    exact Set.ext_iff.mp he p
  have h := affine_region_count (@coeffX m) (@coeffY m) (@coeffConst m)
    normal_nonzero hinj (exists_nonparallel m)
  have hr : regions (m+1) = regionSet (@lineForm m) := by
    unfold regions regionSet
    rw [complement_eq_lineForm]
  rw [hform, lineIndex_card] at h
  unfold totalRegions boundedRegions
  rw [hr, h]
  ring

end A343755

/-- Both identities for the actual connected regions of the complement. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a343755.main := by
  constructor
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have h : (m+1)^2 + 1 = (m^2+m+1)+(m+1) := by ring
      simpa only [Nat.succ_eq_add_one, h, Nat.add_sub_cancel] using
        A343755.triangle_region_count m
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, OMA.S_oeis_a343755.baseValue666]
        using A343755.triangle_region_count m
