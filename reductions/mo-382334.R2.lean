import OMAStatements.S_mo_382334

/-!
# Every proposed edge count is attained

An explicit nine-vertex integer drawing has twenty-five edges. Four neighbors
of one vertex share compatible angular sectors in the two slope classes. Any
finite number of additional vertices placed along a short ray from that vertex
can join the same four neighbors. Signed determinants check the fixed data
and control the whole interval of placements. Restrictions of the original
nine-vertex drawing give all the proposed counts for smaller orders. The
complete graph bound settles orders up to four. At order five, a complete
graph drawing would inject its five vertices into the four pairs of monotone
predecessor flags.
-/

namespace SlopeDrawingLowerBound

private abbrev Index := Fin 9
private abbrev Point := ℝ × ℝ

private def locations : Index → ℤ × ℤ :=
  ![(144, 338), (476, 244), (154, 321), (92, 316), (25, 317), (364, 500),
    (89, 334), (41, 110), (2, 439)]

private def edgeList : List (Index × Index) :=
  [(0,1), (0,2), (0,3), (0,5), (0,6), (1,4), (1,5), (1,6), (1,7), (1,8),
    (2,3), (2,5), (2,6), (2,8), (3,4), (3,6), (3,7), (3,8), (4,5), (4,6),
    (4,7), (5,7), (5,8), (6,7), (7,8)]

private def joined (i j : Index) : Bool :=
  edgeList.contains (i,j) || edgeList.contains (j,i)

private def attachment : Fin 4 → Index := ![0, 3, 5, 8]

private theorem attachment_injective : Function.Injective attachment := by decide

private def copied (i : Index) : Bool :=
  i == 0 || i == 3 || i == 5 || i == 8

private theorem copied_iff (i : Index) : copied i = true ↔ ∃ k : Fin 4, attachment k = i := by
  revert i
  decide

private theorem copied_joined : ∀ i : Index, copied i = true → joined 2 i = true := by decide

private def baseGraph : SimpleGraph Index where
  Adj i j := joined i j = true
  symm := ⟨by intro i j; simp [joined, Bool.or_comm]⟩
  loopless := ⟨show ∀ i : Index, ¬ joined i i = true by decide⟩

private instance : DecidableRel baseGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (joined i j = true))

private def velocity (i : Index) : ℤ × ℤ := if i = 2 then (-1, 1) else (0, 0)
private def shifted (i : Index) : ℤ × ℤ :=
  ((locations i).1 + (velocity i).1, (locations i).2 + (velocity i).2)

private def place (i : Index) (t : ℝ) : Point :=
  ((locations i).1 + t * (velocity i).1, (locations i).2 + t * (velocity i).2)

private def det {R : Type} [Ring R] (p q r : R × R) : R :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def slope {R : Type} [Ring R] (p q : R × R) : R :=
  (q.1 - p.1) * (q.2 - p.2)

private def baseDet (i j k : Index) : ℤ :=
  det (locations i) (locations j) (locations k)

private def baseSlope (i j : Index) : ℤ :=
  slope (locations i) (locations j)

private theorem base_slope_symm (i j : Index) : baseSlope i j = baseSlope j i := by
  unfold baseSlope slope
  ring

private theorem det_certificate : ∀ i j k : Index, i ≠ j → i ≠ k → j ≠ k →
    0 < baseDet i j k * det (shifted i) (shifted j) (shifted k) := by decide

private theorem coord_certificate : ∀ i j : Index, i ≠ j →
    0 < ((locations j).1 - (locations i).1) * ((shifted j).1 - (shifted i).1) ∧
    0 < ((locations j).2 - (locations i).2) * ((shifted j).2 - (shifted i).2) := by decide

private theorem scale_in_interval {a b t : ℝ} (hab : 0 < a * b) (ht : t ∈ Set.Icc 0 1) :
    0 < a * ((1 - t) * a + t * b) := by
  have ha : 0 < a * a := mul_self_pos.mpr (fun he => by simp [he] at hab)
  calc
    0 < (1 - t) * (a * a) + t * (a * b) := by
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg ht.1 hab.le)
      · simpa using hab
    _ = a * ((1 - t) * a + t * b) := by ring

private theorem interp_pair (i j : Index) (s t : ℝ) (h : i ≠ j) :
    let u := if i = 2 then s else t
    (place j t).1 - (place i s).1 =
      (1-u) * (((locations j).1 - (locations i).1 : ℤ) : ℝ) +
        u * (((shifted j).1 - (shifted i).1 : ℤ) : ℝ) ∧
    (place j t).2 - (place i s).2 =
      (1-u) * (((locations j).2 - (locations i).2 : ℤ) : ℝ) +
        u * (((shifted j).2 - (shifted i).2 : ℤ) : ℝ) := by
  by_cases hi : i = 2 <;> by_cases hj : j = 2
  · exact (h (hi.trans hj.symm)).elim
  all_goals
    simp [place, shifted, velocity, hi, hj]
    constructor <;> ring

private theorem slope_sign {i j : Index} {s t : ℝ} (h : i ≠ j)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    0 < (baseSlope i j : ℝ) * slope (place i s) (place j t) := by
  let u := if i = 2 then s else t
  have hu : u ∈ Set.Icc 0 1 := by by_cases hi : i = 2 <;> simp [u, hi, hs, ht]
  obtain ⟨hx, hy⟩ := interp_pair i j s t h
  have hcx : 0 < (((locations j).1 - (locations i).1 : ℤ) : ℝ) *
      (((shifted j).1 - (shifted i).1 : ℤ) : ℝ) := by exact_mod_cast (coord_certificate i j h).1
  have hcy : 0 < (((locations j).2 - (locations i).2 : ℤ) : ℝ) *
      (((shifted j).2 - (shifted i).2 : ℤ) : ℝ) := by exact_mod_cast (coord_certificate i j h).2
  have he := mul_pos (scale_in_interval hcx hu) (scale_in_interval hcy hu)
  rw [← hx, ← hy] at he
  push_cast at he
  unfold baseSlope slope
  push_cast
  calc
    0 < _ := he
    _ = _ := by ring

private theorem interp_det (i j k : Index) (s t w : ℝ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let u := if i = 2 then s else if j = 2 then t else w
    det (place i s) (place j t) (place k w) =
      (1-u) * (baseDet i j k : ℝ) + u * (det (shifted i) (shifted j) (shifted k) : ℤ) := by
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> by_cases hk : k = 2
  all_goals first
    | exact (hij (hi.trans hj.symm)).elim
    | exact (hik (hi.trans hk.symm)).elim
    | exact (hjk (hj.trans hk.symm)).elim
    | simp [place, baseDet, det, shifted, velocity, hi, hj, hk]; ring

private theorem det_sign {i j k : Index} {s t w : ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) :
    0 < (baseDet i j k : ℝ) * det (place i s) (place j t) (place k w) := by
  let u := if i = 2 then s else if j = 2 then t else w
  have hu : u ∈ Set.Icc 0 1 := by
    by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [u, hi, hj, hs, ht, hw]
  have hcert : 0 < (baseDet i j k : ℝ) * (det (shifted i) (shifted j) (shifted k) : ℤ) := by
    exact_mod_cast det_certificate i j k hij hik hjk
  rw [interp_det i j k s t w hij hik hjk]
  exact scale_in_interval hcert hu

private def separates {R : Type} [LinearOrder R] [Ring R] (p q r s : R × R) : Prop :=
  0 ≤ det p q r * det p q s ∧ (det p q r ≠ 0 ∨ det p q s ≠ 0)

private theorem base_separation : ∀ i j k l : Index,
    joined i j = true → joined k l = true → (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
    0 < baseSlope i j * baseSlope k l →
    separates (locations i) (locations j) (locations k) (locations l) ∨
      separates (locations k) (locations l) (locations i) (locations j) := by
  unfold separates
  decide

private theorem no_base_triangle : ∀ i j k : Index,
    joined i j = true → joined j k = true → joined k i = true →
    ¬ (0 < baseSlope i j * baseSlope j k ∧ 0 < baseSlope i j * baseSlope k i) := by decide

private def rayDet (i : Index) : ℤ := det (locations 2) (locations i) (shifted 2)

private theorem ray_nonzero : ∀ i : Index, i ≠ 2 → rayDet i ≠ 0 := by decide

private theorem wedge_certificate : ∀ a b : Index, joined 2 a = true → copied b = true →
    a ≠ b → 0 < baseSlope 2 a * baseSlope 2 b →
    0 < rayDet a * baseDet 2 a b ∨ 0 < rayDet b * baseDet 2 a b := by decide

private theorem ray_formula (a : Index) (ha : a ≠ 2) (s t u : ℝ) :
    det (place 2 s) (place a u) (place 2 t) = (t-s) * (rayDet a : ℝ) := by
  simp [det, place, rayDet, shifted, velocity, ha]
  ring

private theorem det_swap (p q r : Point) : det q p r = -det p q r := by
  unfold det
  ring

private theorem det_swap23 (p q r : Point) : det p r q = -det p q r := by
  unfold det
  ring

private theorem det_eq_zero_right (p q : Point) : det p q q = 0 := by
  unfold det
  ring

private theorem det_eq_zero_left (p q : Point) : det p q p = 0 := by
  simp [det]

private theorem interval_orientation {p q r s : Point} {a b : ℝ} (hab : a + b = 1) :
    det p q (a • r + b • s) = a * det p q r + b * det p q s := by
  change (q.1 - p.1) * (a*r.2 + b*s.2 - p.2) - (q.2 - p.2) * (a*r.1 + b*s.1 - p.1) = _
  unfold det
  rw [show b = 1-a by linarith]
  ring

private theorem det_of_openSegment {p q r : Point} (h : r ∈ openSegment ℝ p q) : det p q r = 0 := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := h
  rw [interval_orientation hab, det_eq_zero_left, det_eq_zero_right, mul_zero, mul_zero, add_zero]

private theorem separates_disjoint {p q r s : Point} (h : separates p q r s) :
    Disjoint (openSegment ℝ p q) (openSegment ℝ r s) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hv₂
  have he := det_of_openSegment hv₁
  rw [interval_orientation hab] at he
  obtain ⟨hsides, hne⟩ := h
  generalize det p q r = u at he hsides hne
  generalize det p q s = w at he hsides hne
  have hk : b * w = -(a * u) := by linarith
  have hp : 0 ≤ u * (b * w) := by
    rw [show u * (b*w) = b * (u*w) by ring]
    exact mul_nonneg hb.le hsides
  rw [hk] at hp
  have hu : u = 0 := by
    by_contra hnu
    have := mul_pos ha (sq_pos_of_ne_zero hnu)
    nlinarith only [hp, this]
  have hw : w = 0 := by simpa [hu, hb.ne'] using hk
  exact hne.elim (fun h => h hu) (fun h => h hw)

private theorem product_sign {a b x y : ℝ} (hx : 0 < a*x) (hy : 0 < b*y) :
    0 < (a*b) * (x*y) := by
  calc
    0 < (a*x)*(b*y) := mul_pos hx hy
    _ = _ := by ring

private theorem same_sign {a b : ℝ} (h : 0 < a*b) : (0 < a ↔ 0 < b) := by
  rcases mul_pos_iff.mp h with h | h <;> constructor <;> intro hh <;> linarith [h.1,h.2]

private theorem preserve_sep {a b x y : ℝ} (h : 0 ≤ a*b ∧ (a ≠ 0 ∨ b ≠ 0))
    (hx : (a = 0 ∧ x = 0) ∨ 0 < a*x) (hy : (b = 0 ∧ y = 0) ∨ 0 < b*y) :
    0 ≤ x*y ∧ (x ≠ 0 ∨ y ≠ 0) := by
  rcases hx with ⟨rfl,rfl⟩ | hx <;> rcases hy with ⟨rfl,rfl⟩ | hy
  · simp at h
  · exact ⟨by simp, Or.inr (fun ey => by simp [ey] at hy)⟩
  · exact ⟨by simp, Or.inl (fun ex => by simp [ex] at hx)⟩
  · have hh := product_sign hx hy
    exact ⟨(pos_of_mul_pos_right hh h.1).le, Or.inl (fun ex => by simp [ex] at hx)⟩

private theorem slope_agrees {i j k l : Index} {a b c d : ℝ}
    (hij : i ≠ j) (hkl : k ≠ l) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) :
    0 < slope (place i a) (place j b) * slope (place k c) (place l d) ↔
    0 < baseSlope i j * baseSlope k l := by
  have h := same_sign (product_sign (slope_sign hij ha hb) (slope_sign hkl hc hd))
  exact_mod_cast h.symm

private abbrev Vertex (m : ℕ) := Index ⊕ Fin m

private def template {m : ℕ} : Vertex m → Index := Sum.elim id fun _ => 2

private noncomputable def parameter {m : ℕ} : Vertex m → ℝ :=
  Sum.elim (fun _ => 0) fun i => ((i.val : ℝ) + 1) / ((m : ℝ) + 1)

private noncomputable def location {m : ℕ} (u : Vertex m) : Point := place (template u) (parameter u)

private def adjacency {m : ℕ} : Vertex m → Vertex m → Bool
  | .inl a, .inl b => joined a b
  | .inl a, .inr _ => copied a
  | .inr _, .inl b => copied b
  | .inr _, .inr _ => false

private def drawingGraph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj u v := adjacency u v = true
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [adjacency, joined, Bool.or_comm]⟩
  loopless := ⟨by
    intro u
    cases u with
    | inl a => exact baseGraph.irrefl
    | inr _ => simp [adjacency]⟩

private instance (m : ℕ) : DecidableRel (drawingGraph m).Adj :=
  fun u v => inferInstanceAs (Decidable (adjacency u v = true))

private theorem new_parameter_pos {m : ℕ} (i : Fin m) : 0 < parameter (.inr i) := by
  unfold parameter
  exact div_pos (by positivity) (by positivity)

private theorem parameter_range {m : ℕ} (u : Vertex m) : parameter u ∈ Set.Icc 0 1 := by
  cases u with
  | inl a => simp [parameter]
  | inr i =>
    refine ⟨(new_parameter_pos i).le, ?_⟩
    change ((i.val : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
    have H : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
    linarith

private theorem same_fixed {m : ℕ} {u v : Vertex m} (h : template u = template v)
    (hn : template u ≠ 2) : u = v := by
  cases u <;> cases v <;> simp_all [template]

private theorem same_parameters {m : ℕ} {u v : Vertex m} (ht : template u = template v)
    (hs : parameter u = parameter v) : u = v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => simpa [template] using ht
    | inr j => exact ((new_parameter_pos j).ne' hs.symm).elim
  | inr i =>
    cases v with
    | inl j => exact ((new_parameter_pos i).ne' hs).elim
    | inr j =>
      change ((i.val : ℝ) + 1) / ((m : ℝ) + 1) = ((j.val : ℝ) + 1) / ((m : ℝ) + 1) at hs
      have h := congrArg (fun x : ℝ => x * ((m : ℝ) + 1)) hs
      have hh : (m : ℝ) + 1 ≠ 0 := by positivity
      simp [div_mul_cancel₀ _ hh] at h
      exact congrArg Sum.inr (Fin.ext h)

private theorem parameter_of_top {m : ℕ} {u v : Vertex m} (ht : template u = template v)
    (h : u ≠ v) : parameter u ≠ parameter v := fun hs => h (same_parameters ht hs)

private theorem template_edge {m : ℕ} {u v : Vertex m} (h : (drawingGraph m).Adj u v) :
    joined (template u) (template v) = true := by
  change adjacency u v = true at h
  cases u <;> cases v
  · exact h
  · simpa [template, joined, Bool.or_comm] using copied_joined _ h
  · exact copied_joined _ h
  · simp [adjacency] at h

private theorem adjacent_templates_ne {m : ℕ} {u v : Vertex m} (h : (drawingGraph m).Adj u v) :
    template u ≠ template v := fun e => baseGraph.irrefl (e ▸ template_edge h)

private theorem edge_to_clone {m : ℕ} {u v : Vertex m} (h : (drawingGraph m).Adj u v)
    (hp : 0 < parameter u) : copied (template v) = true := by
  change adjacency u v = true at h
  cases u <;> cases v
  · simp [parameter] at hp
  · simp [parameter] at hp
  · exact h
  · simp [adjacency] at h

private theorem location_injective (m : ℕ) : Function.Injective (location (m := m)) := by
  intro u v h
  by_cases ht : template u = template v
  · by_cases htwo : template u = 2
    · have hvt : template v = 2 := ht.symm.trans htwo
      have hx := congrArg Prod.fst h
      simp [location, place, htwo, hvt, velocity] at hx
      exact same_parameters ht (by linarith [hx])
    · exact same_fixed ht htwo
  · have hs := slope_sign ht (parameter_range u) (parameter_range v)
    change 0 < (baseSlope (template u) (template v) : ℝ) * slope (location u) (location v) at hs
    rw [h] at hs
    simp [slope] at hs

private theorem slope_nonzero {m : ℕ} {u v : Vertex m} (h : (drawingGraph m).Adj u v) :
    slope (location u) (location v) ≠ 0 := by
  have hs := slope_sign (adjacent_templates_ne h) (parameter_range u) (parameter_range v)
  intro hz
  change slope (place (template u) (parameter u)) (place (template v) (parameter v)) = 0 at hz
  simp [hz] at hs

private theorem point_off_edge {m : ℕ} {u v w : Vertex m} (h : (drawingGraph m).Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : location w ∉ openSegment ℝ (location u) (location v) := by
  intro hs
  have he := det_of_openSegment hs
  have huv := adjacent_templates_ne h
  by_cases huw : template u = template w
  · have ht : template u = 2 := by
      by_contra ht
      exact hwu (same_fixed huw ht).symm
    have hwt : template w = 2 := huw.symm.trans ht
    have hvn : template v ≠ 2 := fun hv => huv (ht.trans hv.symm)
    have hp := parameter_of_top huw hwu.symm
    simp only [location, ht, hwt, ray_formula _ hvn] at he
    exact (mul_ne_zero (sub_ne_zero.mpr hp.symm) (by exact_mod_cast ray_nonzero _ hvn)) he
  · by_cases hvw : template v = template w
    · have ht : template v = 2 := by
        by_contra ht
        exact hwv (same_fixed hvw ht).symm
      have hwt : template w = 2 := hvw.symm.trans ht
      have hun : template u ≠ 2 := fun hu => huv (hu.trans ht.symm)
      have hp := parameter_of_top hvw hwv.symm
      have hz : det (location v) (location u) (location w) = 0 := by
        rw [det_swap (location u) (location v), he, neg_zero]
      simp only [location, ht, hwt, ray_formula _ hun] at hz
      exact (mul_ne_zero (sub_ne_zero.mpr hp.symm) (by exact_mod_cast ray_nonzero _ hun)) hz
    · have hd := det_sign huv huw hvw (parameter_range u) (parameter_range v) (parameter_range w)
      change det (place (template u) (parameter u)) (place (template v) (parameter v))
        (place (template w) (parameter w)) = 0 at he
      simp [he] at hd

private theorem det_agrees {m : ℕ} {u v w : Vertex m} (huv : template u ≠ template v)
    (hu : template u = template w → u = w) (hv : template v = template w → v = w) :
    ((baseDet (template u) (template v) (template w) = 0) ∧
        det (location u) (location v) (location w) = 0) ∨
      0 < (baseDet (template u) (template v) (template w) : ℝ) *
        det (location u) (location v) (location w) := by
  by_cases huw : template u = template w
  · have e := hu huw
    subst w
    exact Or.inl ⟨by simp [baseDet, det], det_eq_zero_left _ _⟩
  · by_cases hvw : template v = template w
    · have e := hv hvw
      subst w
      exact Or.inl ⟨by unfold baseDet det; ring, det_eq_zero_right _ _⟩
    · exact Or.inr (det_sign huv huw hvw (parameter_range u) (parameter_range v) (parameter_range w))

private theorem translate_separates {m : ℕ} {u v w z : Vertex m}
    (huv : template u ≠ template v)
    (hw : ∀ i, (i = u ∨ i = v) → template i = template w → i = w)
    (hz : ∀ i, (i = u ∨ i = v) → template i = template z → i = z)
    (h : separates (locations (template u)) (locations (template v))
      (locations (template w)) (locations (template z))) :
    separates (location u) (location v) (location w) (location z) := by
  have hbase : 0 ≤ (baseDet (template u) (template v) (template w) : ℝ) *
      (baseDet (template u) (template v) (template z) : ℝ) ∧
      ((baseDet (template u) (template v) (template w) : ℝ) ≠ 0 ∨
        (baseDet (template u) (template v) (template z) : ℝ) ≠ 0) := by
    change 0 ≤ baseDet (template u) (template v) (template w) *
      baseDet (template u) (template v) (template z) ∧
      (baseDet (template u) (template v) (template w) ≠ 0 ∨
        baseDet (template u) (template v) (template z) ≠ 0) at h
    exact_mod_cast h
  have hw' := det_agrees huv (hw u (Or.inl rfl)) (hw v (Or.inr rfl))
  have hz' := det_agrees huv (hz u (Or.inl rfl)) (hz v (Or.inr rfl))
  exact preserve_sep hbase (hw'.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) id)
    (hz'.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) id)

private theorem trans_same_sign {a b c : ℝ} (hab : 0 < a*b) (hbc : 0 < b*c) : 0 < a*c := by
  have h : 0 < (b*b)*(a*c) := by
    calc
      0 < (a*b)*(b*c) := mul_pos hab hbc
      _ = _ := by ring
  exact pos_of_mul_pos_right h (mul_self_nonneg b)

private theorem positive_separates {p q r s : Point} (h : 0 < det p q r * det p q s) :
    separates p q r s := ⟨h.le, Or.inl (fun he => by simp [he] at h)⟩

private theorem moving_disjoint_of_lt {m : ℕ} {u a v b : Vertex m}
    (hua : (drawingGraph m).Adj u a) (hvb : (drawingGraph m).Adj v b)
    (hu : template u = 2) (hv : template v = 2) (hlt : parameter u < parameter v)
    (hs : 0 < slope (location u) (location a) * slope (location v) (location b)) :
    Disjoint (openSegment ℝ (location u) (location a)) (openSegment ℝ (location v) (location b)) := by
  have ha := (adjacent_templates_ne hua).symm
  have hb := (adjacent_templates_ne hvb).symm
  rw [hu] at ha
  rw [hv] at hb
  have hr₁ : det (location u) (location a) (location v) =
      (parameter v - parameter u) * (rayDet (template a) : ℝ) := by
    simpa [location, hu, hv] using ray_formula (template a) ha (parameter u) (parameter v) (parameter a)
  have hr₂ : det (location v) (location b) (location u) =
      (parameter u - parameter v) * (rayDet (template b) : ℝ) := by
    simpa [location, hv, hu] using ray_formula (template b) hb (parameter v) (parameter u) (parameter b)
  by_cases hab : template a = template b
  · have he := same_fixed hab ha
    subst b
    apply separates_disjoint
    refine ⟨by simp [det_eq_zero_right], Or.inl ?_⟩
    rw [hr₁]
    exact mul_ne_zero (sub_ne_zero.mpr hlt.ne') (by exact_mod_cast ray_nonzero _ ha)
  · have hsa := (slope_agrees (adjacent_templates_ne hua) (adjacent_templates_ne hvb)
        (parameter_range u) (parameter_range a) (parameter_range v) (parameter_range b)).mp hs
    rw [hu,hv] at hsa
    have hAdj := template_edge hua
    rw [hu] at hAdj
    have hbcopy := edge_to_clone hvb ((parameter_range u).1.trans_lt hlt)
    rcases wedge_certificate _ _ hAdj hbcopy hab hsa with hw | hw
    · have h1 : 0 < (rayDet (template a) : ℝ) * (baseDet 2 (template a) (template b) : ℝ) := by
        exact_mod_cast hw
      have h2 := det_sign ha.symm hb.symm hab (parameter_range u) (parameter_range a) (parameter_range b)
      have h2' : 0 < (baseDet 2 (template a) (template b) : ℝ) *
          det (location u) (location a) (location b) := by simpa [location, hu] using h2
      have h3 := mul_pos (sub_pos.mpr hlt) (trans_same_sign h1 h2')
      apply separates_disjoint
      apply positive_separates
      rw [hr₁]
      calc
        0 < _ := h3
        _ = _ := by ring
    · have hbase : baseDet 2 (template b) (template a) = -baseDet 2 (template a) (template b) := by
        unfold baseDet det
        ring
      have h1 : 0 < -(rayDet (template b) : ℝ) * (baseDet 2 (template b) (template a) : ℝ) := by
        rw [hbase, Int.cast_neg, neg_mul_neg]
        exact_mod_cast hw
      have h2 := det_sign hb.symm ha.symm (fun e => hab e.symm)
        (parameter_range v) (parameter_range b) (parameter_range a)
      have h2' : 0 < (baseDet 2 (template b) (template a) : ℝ) *
          det (location v) (location b) (location a) := by simpa [location, hv] using h2
      have h3 := mul_pos (sub_pos.mpr hlt) (trans_same_sign h1 h2')
      apply Disjoint.symm
      apply separates_disjoint
      apply positive_separates
      rw [hr₂]
      calc
        0 < _ := h3
        _ = _ := by ring

private theorem slopes_symm (p q : Point) : slope q p = slope p q := by
  unfold slope
  ring

private def clash {m : ℕ} (u v : Vertex m) : Prop := template u = template v ∧ u ≠ v

private theorem moving_disjoint {m : ℕ} {u a v b : Vertex m}
    (hua : (drawingGraph m).Adj u a) (hvb : (drawingGraph m).Adj v b)
    (hclash : clash u v)
    (hs : 0 < slope (location u) (location a) * slope (location v) (location b)) :
    Disjoint (openSegment ℝ (location u) (location a)) (openSegment ℝ (location v) (location b)) := by
  obtain ⟨ht, hn⟩ := hclash
  have hu : template u = 2 := by by_contra hnu; exact hn (same_fixed ht hnu)
  have hv := ht.symm.trans hu
  rcases lt_or_gt_of_ne (parameter_of_top ht hn) with htime | htime
  · exact moving_disjoint_of_lt hua hvb hu hv htime hs
  · exact (moving_disjoint_of_lt hvb hua hv hu htime (by rwa [mul_comm])).symm

private theorem draw_edges_disjoint {m : ℕ} {u a v b : Vertex m}
    (hua : (drawingGraph m).Adj u a) (hvb : (drawingGraph m).Adj v b)
    (hne₁ : u ≠ v ∨ a ≠ b) (hne₂ : u ≠ b ∨ a ≠ v)
    (hs : 0 < slope (location u) (location a) * slope (location v) (location b)) :
    Disjoint (openSegment ℝ (location u) (location a)) (openSegment ℝ (location v) (location b)) := by
  by_cases huv : clash u v
  · exact moving_disjoint hua hvb huv hs
  by_cases hub : clash u b
  · rw [openSegment_symm ℝ (location v) (location b)]
    exact moving_disjoint hua hvb.symm hub (by rwa [slopes_symm (location v) (location b)])
  by_cases hav : clash a v
  · rw [openSegment_symm ℝ (location u) (location a)]
    exact moving_disjoint hua.symm hvb hav (by rwa [slopes_symm (location u) (location a)])
  by_cases hab : clash a b
  · rw [openSegment_symm ℝ (location u) (location a), openSegment_symm ℝ (location v) (location b)]
    exact moving_disjoint hua.symm hvb.symm hab
      (by rwa [slopes_symm (location u) (location a), slopes_symm (location v) (location b)])
  have no_clash : ∀ i j : Vertex m, ¬ clash i j → template i = template j → i = j := by
    intro i j hn h
    by_contra he
    exact hn ⟨h,he⟩
  have huvt := no_clash u v huv
  have hubt := no_clash u b hub
  have havt := no_clash a v hav
  have habt := no_clash a b hab
  have hproj₁ : template u ≠ template v ∨ template a ≠ template b :=
    hne₁.imp (fun h => mt huvt h) (fun h => mt habt h)
  have hproj₂ : template u ≠ template b ∨ template a ≠ template v :=
    hne₂.imp (fun h => mt hubt h) (fun h => mt havt h)
  have hsame := (slope_agrees (adjacent_templates_ne hua) (adjacent_templates_ne hvb)
    (parameter_range u) (parameter_range a) (parameter_range v) (parameter_range b)).mp hs
  rcases base_separation _ _ _ _ (template_edge hua) (template_edge hvb) hproj₁ hproj₂ hsame with h | h
  · apply separates_disjoint
    exact translate_separates (adjacent_templates_ne hua)
      (fun i hi => by rcases hi with rfl | rfl; exact huvt; exact havt)
      (fun i hi => by rcases hi with rfl | rfl; exact hubt; exact habt) h
  · apply Disjoint.symm
    apply separates_disjoint
    exact translate_separates (adjacent_templates_ne hvb)
      (fun i hi eq => by rcases hi with rfl | rfl; exact (huvt eq.symm).symm; exact (hubt eq.symm).symm)
      (fun i hi eq => by rcases hi with rfl | rfl; exact (havt eq.symm).symm; exact (habt eq.symm).symm) h

private theorem draw_no_triangle {m : ℕ} {u v w : Vertex m}
    (huv : (drawingGraph m).Adj u v) (hvw : (drawingGraph m).Adj v w)
    (hwu : (drawingGraph m).Adj w u) :
    ¬ (0 < slope (location u) (location v) * slope (location v) (location w) ∧
      0 < slope (location u) (location v) * slope (location w) (location u)) := by
  rintro ⟨h₁,h₂⟩
  apply no_base_triangle _ _ _ (template_edge huv) (template_edge hvw) (template_edge hwu)
  exact ⟨(slope_agrees (adjacent_templates_ne huv) (adjacent_templates_ne hvw)
    (parameter_range u) (parameter_range v) (parameter_range v) (parameter_range w)).mp h₁,
    (slope_agrees (adjacent_templates_ne huv) (adjacent_templates_ne hwu)
    (parameter_range u) (parameter_range v) (parameter_range w) (parameter_range u)).mp h₂⟩

private theorem base_count : baseGraph.edgeFinset.card = 25 := by decide

private theorem lift_old_mem (m : ℕ) {e : Sym2 Index} (h : e ∈ baseGraph.edgeSet) :
    Sym2.map (Sum.inl : Index → Vertex m) e ∈ (drawingGraph m).edgeSet := by
  induction e using Sym2.ind with
  | h i j => simpa [SimpleGraph.mem_edgeSet, baseGraph, drawingGraph, adjacency] using h

private theorem lift_old_ne_new {m : ℕ} (e : Sym2 Index) (i : Fin m) (j : Index) :
    Sym2.map (Sum.inl : Index → Vertex m) e ≠ s(Sum.inr i, Sum.inl j) := by
  induction e using Sym2.ind with
  | h a b => simp

private def edgeIndex (m : ℕ) : baseGraph.edgeSet ⊕ (Fin m × Fin 4) → (drawingGraph m).edgeSet
  | .inl e => ⟨Sym2.map Sum.inl e.val, lift_old_mem m e.property⟩
  | .inr p => ⟨s(Sum.inr p.1, Sum.inl (attachment p.2)),
    ((drawingGraph m).mem_edgeSet).mpr ((copied_iff _).2 ⟨p.2,rfl⟩)⟩

private theorem edgeIndex_bijective (m : ℕ) : Function.Bijective (edgeIndex m) := by
  constructor
  · intro ea eb h
    cases ea with
    | inl a =>
      cases eb with
      | inl b =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact Sym2.map.injective Sum.inl_injective (congrArg Subtype.val h)
      | inr b => exact (lift_old_ne_new a.val b.1 (attachment b.2) (congrArg Subtype.val h)).elim
    | inr a =>
      cases eb with
      | inl b => exact (lift_old_ne_new b.val a.1 (attachment a.2) (congrArg Subtype.val h).symm).elim
      | inr b =>
        have he : s(Sum.inr a.1, Sum.inl (attachment a.2)) =
            s((Sum.inr b.1 : Vertex m), Sum.inl (attachment b.2)) := congrArg Subtype.val h
        have hh : a.1 = b.1 ∧ attachment a.2 = attachment b.2 := by
          simpa [Sym2.eq_iff] using he
        exact congrArg Sum.inr (Prod.ext hh.1 (attachment_injective hh.2))
  · rintro ⟨edge, he⟩
    induction edge using Sym2.ind with
    | h u v =>
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hbase : s(i,j) ∈ baseGraph.edgeSet := baseGraph.mem_edgeSet.mpr ((drawingGraph m).mem_edgeSet.mp he)
          exact ⟨Sum.inl ⟨s(i,j), hbase⟩, rfl⟩
        | inr j =>
          obtain ⟨k, rfl⟩ := (copied_iff i).1 ((drawingGraph m).mem_edgeSet.mp he)
          refine ⟨Sum.inr (j,k), Subtype.ext ?_⟩
          exact Sym2.eq_swap
      | inr i =>
        cases v with
        | inl j =>
          obtain ⟨k,rfl⟩ := (copied_iff j).1 ((drawingGraph m).mem_edgeSet.mp he)
          exact ⟨Sum.inr (i,k), rfl⟩
        | inr j =>
          have h : false = true := (drawingGraph m).mem_edgeSet.mp he
          simp at h

private theorem drawing_count (m : ℕ) : (drawingGraph m).edgeSet.ncard = 25 + 4*m := by
  rw [← Set.fintypeCard_eq_ncard]
  rw [Fintype.card_congr (Equiv.ofBijective (edgeIndex m) (edgeIndex_bijective m)).symm]
  rw [Fintype.card_sum, Fintype.card_prod, ← SimpleGraph.edgeFinset_card, base_count]
  simp [Nat.mul_comm]


private theorem comap_admissible {n m : ℕ} (e : Fin n ↪ Vertex m) :
    OMA.S_mo_382334.admissible ((drawingGraph m).comap e) (location ∘ e) := by
  refine ⟨(location_injective m).comp e.injective, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact slope_nonzero h
  · intro i j k h hki hkj
    exact point_off_edge h (fun h => hki (e.injective h)) (fun h => hkj (e.injective h))
  · intro i j k l hij hkl h₁ h₂ hs
    exact draw_edges_disjoint hij hkl
      (h₁.imp (fun h he => h (e.injective he)) (fun h he => h (e.injective he)))
      (h₂.imp (fun h he => h (e.injective he)) (fun h he => h (e.injective he))) hs
  · intro i j k hij hjk hki
    exact draw_no_triangle hij hjk hki

private theorem large_attained (n : ℕ) (hn : 9 ≤ n) :
    OMA.S_mo_382334.proposedMaximum n ∈ OMA.S_mo_382334.edgeCounts n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin (9+m) ≃ Vertex m := Fintype.equivOfCardEq (by simp [Vertex, Index])
  refine ⟨(drawingGraph m).comap e, location ∘ e, comap_admissible e.toEmbedding, ?_⟩
  have hg := Nat.card_congr (SimpleGraph.Iso.comap e (drawingGraph m)).mapEdgeSet
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, drawing_count] at hg
  rw [hg, Nat.add_comm 9 m]
  change 25 + 4*m = 4*(m+9)-11
  omega

private def smallOrder : ℕ → List Index
  | 0 => []
  | 1 => [0]
  | 2 => [0,1]
  | 3 => [0,1,5]
  | 4 => [0,2,3,6]
  | 5 => [1,3,4,6,7]
  | 6 => [0,1,3,4,6,7]
  | 7 => [0,1,3,4,5,6,7]
  | _ => [0,1,2,3,4,5,6,7]

private def smallMap (n : ℕ) (i : Fin n) : Vertex 0 := .inl ((smallOrder n)[i.val]!)

private theorem small_injective (n : ℕ) (hn : n ≤ 8) : Function.Injective (smallMap n) := by
  interval_cases n <;> decide

private def smallGraph (n : ℕ) : SimpleGraph (Fin n) := (drawingGraph 0).comap (smallMap n)

private instance (n : ℕ) : DecidableRel (smallGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable ((drawingGraph 0).Adj (smallMap n i) (smallMap n j)))

private theorem small_count (n : ℕ) (hn : n ≤ 8) :
    (smallGraph n).edgeFinset.card = OMA.S_mo_382334.proposedMaximum n := by
  interval_cases n <;> decide

private theorem small_attained (n : ℕ) (hn : n ≤ 8) :
    OMA.S_mo_382334.proposedMaximum n ∈ OMA.S_mo_382334.edgeCounts n := by
  refine ⟨smallGraph n, location ∘ smallMap n, comap_admissible ⟨smallMap n, small_injective n hn⟩, ?_⟩
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, small_count n hn]

theorem attained (n : ℕ) : OMA.S_mo_382334.proposedMaximum n ∈ OMA.S_mo_382334.edgeCounts n := by
  by_cases hn : n ≤ 8
  · exact small_attained n hn
  · exact large_attained n (by omega)

theorem upper_small (n : ℕ) (hn : n ≤ 4) (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ OMA.S_mo_382334.proposedMaximum n := by
  classical
  have he : n.choose 2 = OMA.S_mo_382334.proposedMaximum n := by interval_cases n <;> decide
  have hb : G.edgeFinset.card ≤ n.choose 2 := by
    simpa using G.card_edgeFinset_le_card_choose_two
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, ← he]
  exact hb

end SlopeDrawingLowerBound

namespace SlopeDrawingFive

open OMA.S_mo_382334

theorem upper (G : SimpleGraph (Fin 5)) (p : Fin 5 → Point)
    (hp : admissible G p) : G.edgeSet.ncard ≤ 9 := by
  classical
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
  by_contra! hbad
  have htop : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact he.ne
  have heq : G.edgeFinset = (⊤ : SimpleGraph (Fin 5)).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have complete : ∀ u v : Fin 5, u ≠ v → G.Adj u v := by
    intro u v hne
    have h : s(u,v) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hne
    rw [← heq] at h
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using h
  have no_ties (u v : Fin 5) (hne : u ≠ v) : (p u).1 ≠ (p v).1 ∧ (p u).2 ≠ (p v).2 := by
    have h := hp.2.1 u v (complete u v hne)
    exact ⟨fun hx => h (by simp [slopeProduct, hx]), fun hy => h (by simp [slopeProduct, hy])⟩
  let ordered (b : Bool) (x y : Fin 5) : Prop :=
    (p x).1 < (p y).1 ∧ if b then (p x).2 < (p y).2 else (p y).2 < (p x).2
  let code (v : Fin 5) (b : Bool) : Bool := decide (∃ u, ordered b u v)
  have ordered_trans {b : Bool} {u v w : Fin 5} (h₁ : ordered b u v) (h₂ : ordered b v w) :
      ordered b u w := by
    cases b <;> simp [ordered] at h₁ h₂ ⊢
    · exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
    · exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  have sign_at {b : Bool} {u v : Fin 5} (h : ordered b u v) :
      if b then 0 < slopeProduct (p u) (p v) else slopeProduct (p u) (p v) < 0 := by
    cases b <;> simp [ordered] at h ⊢
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2)
    · exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have different (u v : Fin 5) (hxu : (p u).1 < (p v).1) (hne : u ≠ v) : code u ≠ code v := by
    intro hcode
    obtain ⟨b, hb⟩ : ∃ b : Bool, ordered b u v := by
      rcases lt_or_gt_of_ne (no_ties u v hne).2 with hy | hy
      · exact ⟨true, hxu, hy⟩
      · exact ⟨false, hxu, hy⟩
    have hv : code v b = true := decide_eq_true ⟨u, hb⟩
    have hu : code u b = true := (congrFun hcode b).trans hv
    obtain ⟨w, hw⟩ : ∃ w, ordered b w u := of_decide_eq_true hu
    have hwv := ordered_trans hw hb
    have hwu : w ≠ u := fun h => (ne_of_lt hw.1) (congrArg (fun a => (p a).1) h)
    have hvw : v ≠ w := fun h => (ne_of_gt hwv.1) (congrArg (fun a => (p a).1) h)
    apply hp.2.2.2.2 w u v (complete w u hwu) (complete u v hne) (complete v w hvw)
    have hswap : slopeProduct (p v) (p w) = slopeProduct (p w) (p v) := by
      unfold slopeProduct
      ring
    unfold sameSlopeSign
    rw [hswap]
    have h1 := sign_at hw
    have h2 := sign_at hb
    have h3 := sign_at hwv
    cases b <;> simp at h1 h2 h3
    · exact ⟨mul_pos_of_neg_of_neg h1 h2, mul_pos_of_neg_of_neg h1 h3⟩
    · exact ⟨mul_pos h1 h2, mul_pos h1 h3⟩
  have hinj : Function.Injective code := by
    intro u v h
    by_contra hne
    rcases lt_or_gt_of_ne (no_ties u v hne).1 with hx | hx
    · exact different u v hx hne h
    · exact different v u hx (fun e => hne e.symm) h.symm
  have hc := Fintype.card_le_of_injective code hinj
  have h4 : Fintype.card (Bool → Bool) = 4 := by decide
  simp [h4] at hc

end SlopeDrawingFive

namespace SixSlopeFinite

private abbrev I := Fin 6
private abbrev Edge := I × I
private abbrev Triple := I × I × I
private abbrev Quad := I × I × I × I
private abbrev Fact := Triple × Bool
private abbrev Link := Triple × Triple × Bool

private def edges : List Edge :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def triples : List Triple :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

private def quads : List Quad :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),
   (0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]

private theorem all_edges : ∀ e : Edge, e ∈ edges ↔ e.1 < e.2 := by decide +kernel
private theorem sorted_triples : ∀ q : Triple, q ∈ triples → q.1 < q.2.1 ∧ q.2.1 < q.2.2 := by decide +kernel
private theorem sorted_quads : ∀ q : Quad, q ∈ quads → q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by decide +kernel

private def Present (e f g : Edge) : Prop := g ≠ e ∧ g ≠ f

private instance (e f g : Edge) : Decidable (Present e f g) :=
  inferInstanceAs (Decidable (g ≠ e ∧ g ≠ f))

private def value (r : List I) (i : I) : I := r.getD i.val 0

private def rankMono (r : List I) (a b c : I) : Prop :=
  (value r a < value r b ∧ value r b < value r c) ∨
  (value r c < value r b ∧ value r b < value r a)

private instance (r : List I) (a b c : I) : Decidable (rankMono r a b c) := by
  unfold rankMono; infer_instance

private def rankSame (r : List I) (g h : Edge) : Prop :=
  (value r g.1 < value r g.2) ↔ (value r h.1 < value r h.2)

private instance (r : List I) (g h : Edge) : Decidable (rankSame r g h) := by
  unfold rankSame; infer_instance

private def badTriple (r : List I) (e f : Edge) (q : Triple) : Bool :=
  let (a,b,c) := q
  decide (Present e f (a,b) ∧ Present e f (b,c) ∧ Present e f (a,c) ∧ rankMono r a b c)

private def initial (r : List I) : List Fact := triples.filterMap fun q =>
  let (a,b,c) := q
  if value r a < value r b ∧ value r c < value r b then some (q,true)
  else if value r b < value r a ∧ value r b < value r c then some (q,false)
  else none

private def links (r : List I) (e f : Edge) : List Link := quads.flatMap fun q =>
  let (a,b,c,d) := q
  (if Present e f (a,c) ∧ Present e f (b,d) ∧ rankSame r (a,c) (b,d)
    then [((a,b,c),(b,c,d),true)] else []) ++
  (if Present e f (a,d) ∧ Present e f (b,c) ∧ rankSame r (a,d) (b,c)
    then [((a,b,d),(a,c,d),false)] else [])

private def flip (f b : Bool) : Bool := if f then !b else b

private theorem flip_twice (f b : Bool) : flip f (flip f b) = b := by cases f <;> cases b <;> rfl

private def extend (rs : List Link) (fs : List Fact) : List Fact := fs.flatMap fun f =>
  f :: rs.filterMap (fun r =>
    if f.1 = r.1 then some (r.2.1, flip r.2.2 f.2)
    else if f.1 = r.2.1 then some (r.1, flip r.2.2 f.2)
    else none)

private def contradictionFound (fs : List Fact) : Bool :=
  fs.any fun f => fs.contains (f.1, !f.2)

private def checked (r : List I) (e f : Edge) : Bool :=
  e == f || triples.any (badTriple r e f) ||
    let rs := links r e f
    contradictionFound (extend rs (extend rs (initial r)))

private def rankChecked (r : List I) : Bool := edges.all fun e => edges.all (checked r e)

private def rankSuffixes (i j : I) : List (List I) :=
  (((List.finRange 6).erase i).erase j).permutations'

private def chunkChecked (i j : I) : Bool :=
  if i = j then true else (rankSuffixes i j).all (fun suffix => rankChecked (i :: j :: suffix))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_0 : chunkChecked 0 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_1 : chunkChecked 0 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_2 : chunkChecked 0 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_3 : chunkChecked 0 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_4 : chunkChecked 0 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0_5 : chunkChecked 0 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_0 : chunkChecked 1 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_1 : chunkChecked 1 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_2 : chunkChecked 1 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_3 : chunkChecked 1 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_4 : chunkChecked 1 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1_5 : chunkChecked 1 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_0 : chunkChecked 2 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_1 : chunkChecked 2 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_2 : chunkChecked 2 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_3 : chunkChecked 2 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_4 : chunkChecked 2 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2_5 : chunkChecked 2 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_0 : chunkChecked 3 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_1 : chunkChecked 3 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_2 : chunkChecked 3 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_3 : chunkChecked 3 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_4 : chunkChecked 3 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3_5 : chunkChecked 3 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_0 : chunkChecked 4 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_1 : chunkChecked 4 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_2 : chunkChecked 4 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_3 : chunkChecked 4 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_4 : chunkChecked 4 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4_5 : chunkChecked 4 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_0 : chunkChecked 5 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_1 : chunkChecked 5 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_2 : chunkChecked 5 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_3 : chunkChecked 5 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_4 : chunkChecked 5 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5_5 : chunkChecked 5 5 = true := by decide +kernel

private theorem chunks (i j : I) : chunkChecked i j = true := by
  fin_cases i <;> fin_cases j
  · exact chunk0_0
  · exact chunk0_1
  · exact chunk0_2
  · exact chunk0_3
  · exact chunk0_4
  · exact chunk0_5
  · exact chunk1_0
  · exact chunk1_1
  · exact chunk1_2
  · exact chunk1_3
  · exact chunk1_4
  · exact chunk1_5
  · exact chunk2_0
  · exact chunk2_1
  · exact chunk2_2
  · exact chunk2_3
  · exact chunk2_4
  · exact chunk2_5
  · exact chunk3_0
  · exact chunk3_1
  · exact chunk3_2
  · exact chunk3_3
  · exact chunk3_4
  · exact chunk3_5
  · exact chunk4_0
  · exact chunk4_1
  · exact chunk4_2
  · exact chunk4_3
  · exact chunk4_4
  · exact chunk4_5
  · exact chunk5_0
  · exact chunk5_1
  · exact chunk5_2
  · exact chunk5_3
  · exact chunk5_4
  · exact chunk5_5

private theorem rank_value (r : Equiv.Perm I) (i : I) : value (List.ofFn r) i = r i := by
  unfold value
  have hi : i.val < (List.ofFn r).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD, getElem?_pos (List.ofFn r) i.val hi, Option.getD_some]
  simp only [List.getElem_ofFn]

private theorem exhaustive (r : Equiv.Perm I) (e f : Edge) (he : e.1 < e.2) (hf : f.1 < f.2) :
    checked (List.ofFn r) e f = true := by
  have hr : List.Perm (List.ofFn r) (List.finRange 6) := by
    rw [List.ofFn_eq_map]
    exact r.map_finRange_perm
  let suffix := [r 2, r 3, r 4, r 5]
  have heq : List.ofFn r = r 0 :: r 1 :: suffix := by simp [suffix]
  rw [heq] at hr ⊢
  have hr' := (List.cons_perm_iff_perm_erase.mp hr).2
  have hmem : suffix ∈ rankSuffixes (r 0) (r 1) :=
    List.mem_permutations'.mpr (List.cons_perm_iff_perm_erase.mp hr').2
  have hneq : r 0 ≠ r 1 := fun h => (by decide : (0 : I) ≠ 1) (r.injective h)
  have hall := chunks (r 0) (r 1)
  simp only [chunkChecked, if_neg hneq] at hall
  have hc := List.all_eq_true.mp hall suffix hmem
  exact List.all_eq_true.mp (List.all_eq_true.mp hc e ((all_edges e).2 he)) f ((all_edges f).2 hf)

private theorem extend_sound (assign : Triple → Bool) (rs : List Link) (fs : List Fact)
    (hlinks : ∀ r ∈ rs, assign r.1 = flip r.2.2 (assign r.2.1))
    (hfacts : ∀ f ∈ fs, assign f.1 = f.2) : ∀ f ∈ extend rs fs, assign f.1 = f.2 := by
  intro f hf
  obtain ⟨g,hg,hf⟩ := List.mem_flatMap.mp hf
  rcases List.mem_cons.mp hf with hfg | hf
  · exact hfg ▸ hfacts g hg
  · obtain ⟨r,hr,hf⟩ := List.mem_filterMap.mp hf
    by_cases hfirst : g.1 = r.1
    · simp only [if_pos hfirst, Option.some.injEq] at hf
      subst f
      have h := congrArg (flip r.2.2) (hlinks r hr)
      rw [flip_twice, ← hfirst, hfacts g hg] at h
      exact h.symm
    · by_cases hsecond : g.1 = r.2.1
      · simp only [if_neg hfirst, if_pos hsecond, Option.some.injEq] at hf
        subst f
        exact (hlinks r hr).trans (congrArg (flip r.2.2) ((congrArg assign hsecond).symm.trans (hfacts g hg)))
      · simp only [if_neg hfirst, if_neg hsecond, reduceCtorEq] at hf

private theorem no_conflict (assign : Triple → Bool) (fs : List Fact)
    (h : ∀ f ∈ fs, assign f.1 = f.2) : contradictionFound fs = false := by
  cases hf : contradictionFound fs
  · rfl
  · unfold contradictionFound at hf
    obtain ⟨⟨t, b⟩, hb, hn⟩ := List.any_eq_true.mp hf
    have he := (h (t, b) hb).symm.trans (h (t, !b) (List.contains_iff_mem.mp hn))
    cases b <;> contradiction

theorem impossible (r : Equiv.Perm I) (e f : Edge) (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f)
    (assign : Triple → Bool)
    (hmono : ∀ a b c : I, a < b → b < c →
      Present e f (a,b) → Present e f (b,c) → Present e f (a,c) →
      ¬ ((r a < r b ∧ r b < r c) ∨ (r c < r b ∧ r b < r a)))
    (habove : ∀ a b c : I, a < b → b < c → r a < r b → r c < r b → assign (a,b,c) = true)
    (hbelow : ∀ a b c : I, a < b → b < c → r b < r a → r b < r c → assign (a,b,c) = false)
    (hcross : ∀ a b c d : I, a < b → b < c → c < d →
      Present e f (a,c) → Present e f (b,d) → ((r a < r c) ↔ (r b < r d)) →
      assign (a,b,c) = !assign (b,c,d))
    (hnest : ∀ a b c d : I, a < b → b < c → c < d →
      Present e f (a,d) → Present e f (b,c) → ((r a < r d) ↔ (r b < r c)) →
      assign (a,b,d) = assign (a,c,d)) : False := by
  have hno : triples.any (badTriple (List.ofFn r) e f) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨a,b,c⟩ h
    obtain ⟨hab,hbc⟩ := sorted_triples _ h
    change ¬ decide (Present e f (a,b) ∧ Present e f (b,c) ∧ Present e f (a,c) ∧
      rankMono (List.ofFn r) a b c) = true
    simp only [decide_eq_true_eq, rankMono, rank_value]
    exact fun ⟨ha,hb,hc,hm⟩ => hmono a b c hab hbc ha hb hc hm
  have hini : ∀ g ∈ initial (List.ofFn r), assign g.1 = g.2 := by
    intro g hg
    obtain ⟨⟨a,b,c⟩,hp,hg⟩ := List.mem_filterMap.mp hg
    obtain ⟨hab,hbc⟩ := sorted_triples _ hp
    simp only [rank_value] at hg
    by_cases haut : r a < r b ∧ r c < r b
    · simp [haut] at hg
      subst g
      exact habove a b c hab hbc haut.1 haut.2
    · by_cases hd : r b < r a ∧ r b < r c
      · simp [haut,hd] at hg
        subst g
        exact hbelow a b c hab hbc hd.1 hd.2
      · simp [haut,hd] at hg
  have hls : ∀ l ∈ links (List.ofFn r) e f, assign l.1 = flip l.2.2 (assign l.2.1) := by
    intro l hl
    obtain ⟨⟨a,b,c,d⟩,hq,hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨hab,hbc,hcd⟩ := sorted_quads _ hq
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · split_ifs at hl with hq'
      · simp at hl
        subst l
        exact hcross a b c d hab hbc hcd hq'.1 hq'.2.1 (by simpa only [rankSame, rank_value] using hq'.2.2)
      · simp at hl
    · split_ifs at hl with hq'
      · simp at hl
        subst l
        exact hnest a b c d hab hbc hcd hq'.1 hq'.2.1 (by simpa only [rankSame, rank_value] using hq'.2.2)
      · simp at hl
  have hh := no_conflict assign _ (extend_sound assign _ _ hls (extend_sound assign _ _ hls hini))
  have hc := exhaustive r e f he hf
  have hbe : (e == f) = false := by simp [hne]
  change ((e == f) || triples.any (badTriple (List.ofFn r) e f) ||
    contradictionFound (extend (links (List.ofFn r) e f)
      (extend (links (List.ofFn r) e f) (initial (List.ofFn r))))) = true at hc
  rw [hbe, hno, hh] at hc
  contradiction

end SixSlopeFinite

namespace SixSlopeGeometry

open OMA.S_mo_382334

private noncomputable def displacement (a b : ℝ) : ℝ :=
  if a = 0 then 1 else min 1 (|a| / (|b| + 1))

private theorem displacement_pos (a b : ℝ) : 0 < displacement a b := by
  unfold displacement
  split_ifs with h
  · norm_num
  · exact lt_min (by norm_num) (div_pos (abs_pos.mpr h) (by positivity))

private theorem displacement_le_one (a b : ℝ) : displacement a b ≤ 1 := by
  unfold displacement
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem bounded_sign {a b e : ℝ} (ha : a ≠ 0) (he₁ : 0 < e)
    (he₂ : e < displacement a b) : 0 < a * (a + e*b) := by
  rw [displacement, if_neg ha] at he₂
  have h := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp (he₂.trans_le (min_le_right _ _))
  have ht : |e*b| < |a| := by
    rw [abs_mul, abs_of_pos he₁]
    rw [mul_add,mul_one] at h
    linarith
  rcases lt_or_gt_of_ne ha with hn | hp
  · have hh : a + e*b < 0 := by
      rw [abs_of_neg hn] at ht
      linarith [le_abs_self (e*b)]
    exact mul_pos_of_neg_of_neg hn hh
  · have hh : 0 < a + e*b := by
      rw [abs_of_pos hp] at ht
      linarith [neg_abs_le (e*b)]
    exact mul_pos hp hh

private def shear (e : ℝ) : Point →ₗ[ℝ] Point where
  toFun p := (p.1+e*p.2,p.2+e*p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private theorem shear_injective {e : ℝ} (h₁ : 0 < e) (h₂ : e < 1) :
    Function.Injective (shear e) := by
  intro p q hpq
  have hx : p.1 + e*p.2 = q.1 + e*q.2 := congrArg Prod.fst hpq
  have hy : p.2 + e*p.1 = q.2 + e*q.1 := congrArg Prod.snd hpq
  have hcoef : 1 - e*e ≠ 0 := by
    have := mul_pos h₁ (sub_pos.mpr h₂)
    nlinarith
  have hpx : (1-e*e)*(p.1-q.1) = 0 := by
    linear_combination hx - e*hy
  have hpy : (1-e*e)*(p.2-q.2) = 0 := by
    linear_combination hy - e*hx
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hpx).resolve_left hcoef))
    (sub_eq_zero.mp ((mul_eq_zero.mp hpy).resolve_left hcoef))

private theorem sign_compare {a b : ℝ} (h : 0 < a*b) : (0 < a ↔ 0 < b) := by
  rcases mul_pos_iff.mp h with h | h <;> constructor <;> intro hh <;> linarith [h.1,h.2]

private theorem multiply_signs {a b x y : ℝ} (hx : 0 < a*x) (hy : 0 < b*y) :
    0 < (a*b) * (x*y) := by
  calc
    0 < (a*x)*(b*y) := mul_pos hx hy
    _ = _ := by ring

private theorem affine_admissible {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Point}
    (hp : admissible G p) (L : Point →ₗ[ℝ] Point) (hL : Function.Injective L)
    (hsgn : ∀ i j, G.Adj i j →
      0 < slopeProduct (p i) (p j) * slopeProduct (L (p i)) (L (p j))) :
    admissible G (L ∘ p) := by
  obtain ⟨hi,hnozero,hoff,hd,ht⟩ := hp
  have sign_iff {i j k l : Fin n} (hij : G.Adj i j) (hkl : G.Adj k l) :
      sameSlopeSign ((L ∘ p) i) ((L ∘ p) j) ((L ∘ p) k) ((L ∘ p) l) ↔
        sameSlopeSign (p i) (p j) (p k) (p l) :=
    (sign_compare (multiply_signs (hsgn i j hij) (hsgn k l hkl))).symm
  have image_seg (a b : Point) : L '' openSegment ℝ a b = openSegment ℝ (L a) (L b) :=
    image_openSegment ℝ L.toAffineMap a b
  refine ⟨hL.comp hi, ?_, ?_, ?_, ?_⟩
  · intro i j h e
    have H := hsgn i j h
    change slopeProduct (L (p i)) (L (p j)) = 0 at e
    simp [e] at H
  · intro i j k hij hki hkj hk
    change L (p k) ∈ openSegment ℝ (L (p i)) (L (p j)) at hk
    rw [← image_seg] at hk
    obtain ⟨r,hr,he⟩ := hk
    exact hoff i j k hij hki hkj (hL he ▸ hr)
  · intro i j k l hij hkl h₁ h₂ hs
    have he := hd i j k l hij hkl h₁ h₂ ((sign_iff hij hkl).mp hs)
    change Disjoint (openSegment ℝ (L (p i)) (L (p j))) (openSegment ℝ (L (p k)) (L (p l)))
    rw [← image_seg, ← image_seg]
    exact Set.disjoint_image_of_injective hL he
  · intro i j k hij hjk hki hs
    exact ht i j k hij hjk hki
      ⟨(sign_iff hij hjk).mp hs.1, (sign_iff hij hki).mp hs.2⟩

private theorem generic_coordinates (G : SimpleGraph (Fin 6)) (p : Fin 6 → Point)
    (hp : admissible G p) :
    ∃ q : Fin 6 → Point, admissible G q ∧ Function.Injective (fun i => (q i).1) ∧
      Function.Injective (fun i => (q i).2) := by
  let dx (i j : Fin 6) := (p j).1-(p i).1
  let dy (i j : Fin 6) := (p j).2-(p i).2
  let threshold (ij : Fin 6 × Fin 6) :=
    min (displacement (dx ij.1 ij.2) (dy ij.1 ij.2)) (displacement (dy ij.1 ij.2) (dx ij.1 ij.2))
  obtain ⟨ij,_,hmin⟩ := Finset.exists_min_image Finset.univ threshold Finset.univ_nonempty
  let e := threshold ij / 2
  have hpos : 0 < threshold ij := lt_min (displacement_pos _ _) (displacement_pos _ _)
  have he₁ : 0 < e := by dsimp [e]; positivity
  have he₀ : e < threshold ij := by dsimp [e]; linarith
  have he₂ : e < 1 := he₀.trans_le ((min_le_left _ _).trans (displacement_le_one _ _))
  have hxbound (i j : Fin 6) : e < displacement (dx i j) (dy i j) :=
    he₀.trans_le ((hmin (i,j) (Finset.mem_univ _)).trans (min_le_left _ _))
  have hybound (i j : Fin 6) : e < displacement (dy i j) (dx i j) :=
    he₀.trans_le ((hmin (i,j) (Finset.mem_univ _)).trans (min_le_right _ _))
  let q := shear e ∘ p
  have hxshape (i j : Fin 6) : (q j).1 - (q i).1 = dx i j + e * dy i j := by
    change (p j).1 + e*(p j).2 - ((p i).1 + e*(p i).2) = _
    dsimp [dx,dy]; ring
  have hyshape (i j : Fin 6) : (q j).2 - (q i).2 = dy i j + e * dx i j := by
    change (p j).2 + e*(p j).1 - ((p i).2 + e*(p i).1) = _
    dsimp [dx,dy]; ring
  have hnotboth (i j : Fin 6) (hne : i ≠ j) : ¬ (dx i j = 0 ∧ dy i j = 0) := by
    rintro ⟨hx,hy⟩
    exact hne (hp.1 (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm))
  refine ⟨q, affine_admissible hp (shear e) (shear_injective he₁ he₂) ?_, ?_, ?_⟩
  · intro i j h
    have hne := hp.2.1 i j h
    change dx i j * dy i j ≠ 0 at hne
    change 0 < (dx i j * dy i j) * (((q j).1 - (q i).1) * ((q j).2 - (q i).2))
    rw [hxshape,hyshape]
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
    exact multiply_signs (bounded_sign hx he₁ (hxbound i j)) (bounded_sign hy he₁ (hybound i j))
  · intro i j h
    by_contra hn
    have hz : (q j).1 - (q i).1 = 0 := sub_eq_zero.mpr h.symm
    rw [hxshape] at hz
    by_cases hx : dx i j = 0
    · have hy : dy i j ≠ 0 := fun hy => hnotboth i j hn ⟨hx,hy⟩
      exact (mul_ne_zero he₁.ne' hy) (by simpa [hx] using hz)
    · have hh := bounded_sign hx he₁ (hxbound i j)
      simp [hz] at hh
  · intro i j h
    by_contra hn
    have hz : (q j).2 - (q i).2 = 0 := sub_eq_zero.mpr h.symm
    rw [hyshape] at hz
    by_cases hy : dy i j = 0
    · have hx : dx i j ≠ 0 := fun hx => hnotboth i j hn ⟨hx,hy⟩
      exact (mul_ne_zero he₁.ne' hx) (by simpa [hy] using hz)
    · have hh := bounded_sign hy he₁ (hybound i j)
      simp [hz] at hh

private theorem rank_coordinates {n : ℕ} (u : Fin n → ℝ) (hu : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, i < j ↔ u (e i) < u (e j) := by
  classical
  let ord := LinearOrder.lift' u hu
  let e := @Fintype.orderIsoFinOfCardEq (Fin n) ord _ n (by simp)
  refine ⟨e.toEquiv, fun i j => ?_⟩
  change i < j ↔ @LT.lt (Fin n) ord.toLT (e i) (e j)
  exact (@OrderIso.lt_iff_lt (Fin n) (Fin n) inferInstance ord.toPreorder e i j).symm

private noncomputable def height (a b : Point) (x : ℝ) : ℝ :=
  a.2 + ((x - a.1) / (b.1 - a.1)) * (b.2 - a.2)

private theorem height_left (a b : Point) : height a b a.1 = a.2 := by simp [height]

private theorem height_right {a b : Point} (hab : a.1 < b.1) : height a b b.1 = b.2 := by
  rw [height, div_self (sub_ne_zero.mpr hab.ne'), one_mul, add_sub_cancel]

private theorem height_affine (a b : Point) (x y t : ℝ) :
    height a b ((1-t)*x+t*y) = (1-t)*height a b x+t*height a b y := by
  unfold height
  simp only [div_eq_mul_inv]
  ring

private theorem height_in_segment {a b : Point} {x : ℝ} (ha : a.1 < x) (hb : x < b.1) :
    (x,height a b x) ∈ openSegment ℝ a b := by
  let t := (x-a.1)/(b.1-a.1)
  have hn := sub_pos.mpr (ha.trans hb)
  have ht₀ : 0 < t := div_pos (sub_pos.mpr ha) hn
  have ht₁ : t < 1 := (div_lt_one hn).2 (by linarith)
  refine ⟨1-t,t,by linarith,ht₀,by ring,?_⟩
  apply Prod.ext
  · change (1-t)*a.1 + t*b.1 = x
    have hcancel : t*(b.1-a.1) = x-a.1 := div_mul_cancel₀ _ hn.ne'
    linarith only [hcancel]
  · change (1-t)*a.2 + t*b.2 = height a b x
    change (1-t)*a.2 + t*b.2 = a.2 + t*(b.2-a.2)
    ring

private theorem nonzero_height_difference {a b w : Point}
    (ha : a.1 < w.1) (hb : w.1 < b.1) (h : w ∉ openSegment ℝ a b) :
    height a b w.1 - w.2 ≠ 0 := by
  intro he
  have hz : w = (w.1,height a b w.1) := Prod.ext rfl (sub_eq_zero.mp he).symm
  exact h (hz ▸ height_in_segment ha hb)

private theorem overlap_same_side {a b c d : Point} {l r : ℝ}
    (hal : a.1 ≤ l) (hbr : r ≤ b.1) (hcl : c.1 ≤ l) (hdr : r ≤ d.1) (hlr : l < r)
    (hL : height a b l - height c d l ≠ 0) (hR : height a b r - height c d r ≠ 0)
    (hdisj : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    0 < (height a b l - height c d l) * (height a b r - height c d r) := by
  let A := height a b l - height c d l
  let B := height a b r - height c d r
  change 0 < A*B
  by_contra hneg
  have hh : A*B < 0 := lt_of_le_of_ne (le_of_not_gt hneg) (mul_ne_zero hL hR)
  let t := |A|/(|A|+|B|)
  have hden : 0 < |A|+|B| := add_pos (abs_pos.mpr hL) (abs_pos.mpr hR)
  have ht₀ : 0 < t := div_pos (abs_pos.mpr hL) hden
  have ht₁ : t < 1 := (div_lt_one hden).2 (by linarith [abs_pos.mpr hR])
  have ht : t*(|A|+|B|) = |A| := div_mul_cancel₀ _ hden.ne'
  have hbalance : |B| * A + |A| * B = 0 := by
    rcases mul_neg_iff.mp hh with hh | hh
    · rw [abs_of_pos hh.1, abs_of_neg hh.2]; ring
    · rw [abs_of_neg hh.1, abs_of_pos hh.2]; ring
  have hzero : (1-t)*A+t*B = 0 := by
    have heq : ((1-t)*A+t*B)*(|A|+|B|) = 0 := by
      calc
        _ = A*(|A|+|B|) - (t*(|A|+|B|))*A + (t*(|A|+|B|))*B := by ring
        _ = 0 := by rw [ht]; nlinarith only [hbalance]
    exact (mul_eq_zero.mp heq).resolve_right hden.ne'
  let x := (1-t)*l + t*r
  have hxl : l < x := by dsimp [x]; nlinarith only [mul_pos ht₀ (sub_pos.mpr hlr)]
  have hxr : x < r := by
    dsimp [x]
    nlinarith only [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hlr)]
  have hev : height a b x = height c d x := by
    change height a b ((1-t)*l+t*r) = height c d ((1-t)*l+t*r)
    rw [height_affine,height_affine]
    dsimp [A,B] at hzero
    linarith only [hzero]
  have ha := height_in_segment (hal.trans_lt hxl) (hxr.trans_le hbr)
  have hc := height_in_segment (hcl.trans_lt hxl) (hxr.trans_le hdr)
  rw [← hev] at hc
  exact Set.disjoint_left.mp hdisj ha hc

private theorem above_height {a b w : Point} (ha : a.1 < w.1) (hb : w.1 < b.1)
    (ha' : a.2 < w.2) (hb' : b.2 < w.2) : height a b w.1 < w.2 := by
  let t := (w.1-a.1)/(b.1-a.1)
  have ht₀ : 0 < t := div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hb))
  have ht₁ : t < 1 := (div_lt_one (sub_pos.mpr (ha.trans hb))).2 (by linarith)
  have : 0 < (1-t)*(w.2-a.2)+t*(w.2-b.2) :=
    add_pos (mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr ha')) (mul_pos ht₀ (sub_pos.mpr hb'))
  change a.2+t*(b.2-a.2) < w.2
  linarith only [this]

private theorem below_height {a b w : Point} (ha : a.1 < w.1) (hb : w.1 < b.1)
    (ha' : w.2 < a.2) (hb' : w.2 < b.2) : w.2 < height a b w.1 := by
  let t := (w.1-a.1)/(b.1-a.1)
  have ht₀ : 0 < t := div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hb))
  have ht₁ : t < 1 := (div_lt_one (sub_pos.mpr (ha.trans hb))).2 (by linarith)
  have : 0 < (1-t)*(a.2-w.2)+t*(b.2-w.2) :=
    add_pos (mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr ha')) (mul_pos ht₀ (sub_pos.mpr hb'))
  change w.2 < a.2+t*(b.2-a.2)
  linarith only [this]

private noncomputable def high (a b c : Point) : Bool :=
  decide (height a c b.1 < b.2)

private theorem cross_pair {a b c d : Point}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (hb : b ∉ openSegment ℝ a c) (hc : c ∉ openSegment ℝ b d)
    (hd : Disjoint (openSegment ℝ a c) (openSegment ℝ b d)) :
    high a b c = !high b c d := by
  have hL : height a c b.1 - height b d b.1 ≠ 0 := by
    rw [height_left]
    exact nonzero_height_difference hab hbc hb
  have hR : height a c c.1 - height b d c.1 ≠ 0 := by
    rw [height_right (hab.trans hbc)]
    exact neg_ne_zero.mpr (nonzero_height_difference hbc hcd hc) ∘
      fun h => by simpa only [neg_sub] using h
  have h := overlap_same_side hab.le le_rfl le_rfl hcd.le hbc hL hR hd
  rw [height_left, height_right (hab.trans hbc)] at h
  rcases mul_pos_iff.mp h with h | h
  · simp [high,not_lt_of_ge (sub_pos.mp h.1).le,sub_pos.mp h.2]
  · simp [high,sub_neg.mp h.1,not_lt_of_ge (sub_neg.mp h.2).le]

private theorem nested_pair {a b c d : Point}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (hb : b ∉ openSegment ℝ a d) (hc : c ∉ openSegment ℝ a d)
    (hd : Disjoint (openSegment ℝ a d) (openSegment ℝ b c)) :
    high a b d = high a c d := by
  have hL : height a d b.1 - height b c b.1 ≠ 0 := by
    rw [height_left]
    exact nonzero_height_difference hab (hbc.trans hcd) hb
  have hR : height a d c.1 - height b c c.1 ≠ 0 := by
    rw [height_right hbc]
    exact nonzero_height_difference (hab.trans hbc) hcd hc
  have h := overlap_same_side hab.le hcd.le le_rfl le_rfl hbc hL hR hd
  rw [height_left, height_right hbc] at h
  rcases mul_pos_iff.mp h with h | h
  · simp [high,not_lt_of_ge (sub_pos.mp h.1).le,not_lt_of_ge (sub_pos.mp h.2).le]
  · simp [high,sub_neg.mp h.1,sub_neg.mp h.2]

private theorem same_sign_of_comparison {p q r s : Point}
    (hpq : p.1 < q.1) (hrs : r.1 < s.1) (hq : p.2 ≠ q.2) (hs : r.2 ≠ s.2)
    (h : p.2 < q.2 ↔ r.2 < s.2) : sameSlopeSign p q r s := by
  unfold sameSlopeSign slopeProduct
  rcases lt_or_gt_of_ne hq with hpos | hneg
  · exact mul_pos (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hpos))
      (mul_pos (sub_pos.mpr hrs) (sub_pos.mpr (h.mp hpos)))
  · have hneg' : s.2 < r.2 := lt_of_le_of_ne (le_of_not_gt (fun H => hneg.not_gt (h.mpr H))) hs.symm
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hpq) (sub_neg.mpr hneg))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hrs) (sub_neg.mpr hneg'))

private theorem slopeProduct_comm (a b : Point) : slopeProduct a b = slopeProduct b a := by
  unfold slopeProduct
  ring

private theorem restrict_admissible {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Point}
    (hp : admissible G p) (e : Fin m ↪ Fin n) : admissible (G.comap e) (p ∘ e) := by
  obtain ⟨hi,hs,hoff,hd,ht⟩ := hp
  refine ⟨hi.comp e.injective, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact hs (e i) (e j) h
  · intro i j k h hki hkj
    exact hoff (e i) (e j) (e k) h (fun he => hki (e.injective he)) (fun he => hkj (e.injective he))
  · intro i j k l hij hkl h₁ h₂ h
    exact hd (e i) (e j) (e k) (e l) hij hkl
      (h₁.imp (fun hn he => hn (e.injective he)) (fun hn he => hn (e.injective he)))
      (h₂.imp (fun hn he => hn (e.injective he)) (fun hn he => hn (e.injective he))) h
  · intro i j k hij hjk hki
    exact ht (e i) (e j) (e k) hij hjk hki

private theorem comap_count {V W : Type} (G : SimpleGraph V) (e : W ≃ V) :
    (G.comap e).edgeSet.ncard = G.edgeSet.ncard := by
  have h := Nat.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet
  simpa only [Nat.card_coe_set_eq] using h

private theorem omit_two (G : SimpleGraph (Fin 6)) (h : 13 ≤ G.edgeSet.ncard) :
    ∃ (e f : Fin 6 × Fin 6), e.1 < e.2 ∧ f.1 < f.2 ∧ e ≠ f ∧
      ∀ a b, a < b → SixSlopeFinite.Present e f (a,b) → G.Adj a b := by
  classical
  let all : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun e => e.1 < e.2)
  let wins := all.filter (fun e => G.Adj e.1 e.2)
  let loses := all.filter (fun e => ¬ G.Adj e.1 e.2)
  have hc : all.card = 15 := by decide
  have hs : G.edgeFinset ⊆ wins.image (fun e => s(e.1,e.2)) := by
    intro edge hg
    induction edge using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hg
      rcases lt_or_gt_of_ne hg.ne with hab | hba
      · exact Finset.mem_image.mpr ⟨(a,b), by simp [wins,all,hab,hg], rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a), by simp [wins,all,hba,hg.symm], Sym2.eq_swap⟩
  have hw : 13 ≤ wins.card := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset] at h
    exact h.trans ((Finset.card_le_card hs).trans Finset.card_image_le)
  have hsum : wins.card + loses.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) (fun e => G.Adj e.1 e.2)
  obtain ⟨omitted,hl,ha,ho⟩ := Finset.exists_subsuperset_card_eq
    (n := 2) (Finset.filter_subset _ _) (by omega : loses.card ≤ 2) (by omega : 2 ≤ all.card)
  obtain ⟨e,f,hef,heq⟩ := Finset.card_eq_two.mp ho
  subst omitted
  have he : e ∈ all := ha (by simp)
  have hf : f ∈ all := ha (by simp)
  refine ⟨e,f,(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp hf).2,hef,?_⟩
  intro a b hab hp
  by_contra hn
  have hm : (a,b) ∈ loses := by simp [loses,all,hab,hn]
  change (a,b) ≠ e ∧ (a,b) ≠ f at hp
  simpa [hp.1,hp.2] using hl hm

private theorem upper (G : SimpleGraph (Fin 6)) (p : Fin 6 → Point)
    (hp : admissible G p) : G.edgeSet.ncard ≤ 12 := by
  classical
  by_contra! hbad
  obtain ⟨q,hq,hqx,hqy⟩ := generic_coordinates G p hp
  obtain ⟨e,he⟩ := rank_coordinates (fun i => (q i).1) hqx
  let A := G.comap e
  let z := q ∘ e
  have hz : admissible A z := restrict_admissible hq e.toEmbedding
  have hx : StrictMono (fun i => (z i).1) := fun i j h => (he i j).mp h
  have hy : Function.Injective (fun i => (z i).2) := hqy.comp e.injective
  obtain ⟨t,ht⟩ := rank_coordinates (fun i => (z i).2) hy
  let r := t.symm
  have hr (i j : Fin 6) : r i < r j ↔ (z i).2 < (z j).2 := by
    simpa [r] using ht (r i) (r j)
  obtain ⟨g,f,hg₀,hf₀,hgf,hpresent⟩ := omit_two A (by rw [comap_count]; omega)
  have sign_eq {a b c d : Fin 6} (hab : a < b) (hcd : c < d)
      (h : (r a < r b) ↔ (r c < r d)) : sameSlopeSign (z a) (z b) (z c) (z d) :=
    same_sign_of_comparison (hx hab) (hx hcd)
      (fun he => hab.ne (hy he)) (fun he => hcd.ne (hy he))
      ((hr a b).symm.trans (h.trans (hr c d)))
  exact SixSlopeFinite.impossible r g f hg₀ hf₀ hgf
    (fun q => high (z q.1) (z q.2.1) (z q.2.2)) (by
      intro a b c hab hbc h₁ h₂ h₃ hm
      have hac := hab.trans hbc
      have hrcompare : ((r a < r b) ↔ (r b < r c)) ∧ ((r a < r b) ↔ (r a < r c)) := by
        rcases hm with hm | hm
        · simp [hm.1,hm.2,hm.1.trans hm.2]
        · simp [hm.1.not_gt,hm.2.not_gt,(hm.1.trans hm.2).not_gt]
      have hr₁ := sign_eq hab hbc hrcompare.1
      have hr₂ := sign_eq hab hac hrcompare.2
      unfold sameSlopeSign at hr₂
      rw [slopeProduct_comm (z a) (z c)] at hr₂
      exact hz.2.2.2.2 a b c (hpresent a b hab h₁) (hpresent b c hbc h₂)
        (hpresent a c hac h₃).symm ⟨hr₁, hr₂⟩) (by
      intro a b c hab hbc ha hc
      exact decide_eq_true (above_height (hx hab) (hx hbc) ((hr a b).mp ha) ((hr c b).mp hc))) (by
      intro a b c hab hbc ha hc
      exact decide_eq_false (not_lt_of_ge
        (below_height (hx hab) (hx hbc) ((hr b a).mp ha) ((hr b c).mp hc)).le)) (by
      intro a b c d hab hbc hcd h₁ h₂ h
      have hac := hab.trans hbc
      have hbd := hbc.trans hcd
      have h₁' := hpresent a c hac h₁
      have h₂' := hpresent b d hbd h₂
      exact cross_pair (hx hab) (hx hbc) (hx hcd)
        (hz.2.2.1 a c b h₁' hab.ne' hbc.ne) (hz.2.2.1 b d c h₂' hbc.ne' hcd.ne)
        (hz.2.2.2.1 a c b d h₁' h₂' (.inl hab.ne) (.inl (hac.trans hcd).ne)
          (sign_eq hac hbd h))) (by
      intro a b c d hab hbc hcd h₁ h₂ h
      have had := hab.trans (hbc.trans hcd)
      have h₁' := hpresent a d had h₁
      have h₂' := hpresent b c hbc h₂
      exact nested_pair (hx hab) (hx hbc) (hx hcd)
        (hz.2.2.1 a d b h₁' hab.ne' (hbc.trans hcd).ne)
        (hz.2.2.1 a d c h₁' (hab.trans hbc).ne' hcd.ne)
        (hz.2.2.2.1 a d b c h₁' h₂' (.inl hab.ne) (.inl (hab.trans hbc).ne)
          (sign_eq had hbc h)))

private theorem upper_seven (G : SimpleGraph (Fin 7)) (p : Fin 7 → Point)
    (hp : admissible G p) : G.edgeSet.ncard ≤ 16 := by
  classical
  have hdelete (i : Fin 7) : G.edgeFinset.card - G.degree i ≤ 12 := by
    let s := ({i} : Set (Fin 7))ᶜ
    have hs : Fintype.card s = 6 := by
      change Fintype.card (({i} : Set (Fin 7))ᶜ : Set (Fin 7)) = 6
      rw [Fintype.card_compl_set, @Fintype.card_unique ({i} : Set (Fin 7))]
      decide
    let e : Fin 6 ≃ s := Fintype.equivOfCardEq (by simpa using hs.symm)
    let f : Fin 6 ↪ Fin 7 := e.toEmbedding.trans (Function.Embedding.subtype _)
    have H := upper (G.comap f) (p ∘ f) (restrict_admissible hp f)
    change ((G.induce s).comap e).edgeSet.ncard ≤ 12 at H
    rwa [comap_count, Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
      G.card_edgeFinset_induce_compl_singleton i, G.card_edgeFinset_deleteIncidenceSet] at H
  have H (i : Fin 7) : G.edgeFinset.card - 12 ≤ G.degree i := by
    have := hdelete i
    omega
  have hsum : (∑ _i : Fin 7, (G.edgeFinset.card - 12)) ≤ ∑ i : Fin 7, G.degree i :=
    Finset.sum_le_sum (fun i _ => H i)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
  omega

end SixSlopeGeometry

namespace OMA.R_mo_382334_R2

open OMA.S_mo_382334

/-- The upper bound for eight vertices. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 8)) (p : Fin 8 → Point),
  admissible G p → G.edgeSet.ncard ≤ 20

/-- The uniform upper bound for all orders at least nine. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Point),
  admissible G p → G.edgeSet.ncard ≤ 4*n-11

theorem main : H1 → H2 → type_of% @OMA.S_mo_382334.main := by
  intro small large n
  refine ⟨SlopeDrawingLowerBound.attained n, ?_⟩
  rintro z ⟨G,p,hp,rfl⟩
  by_cases h₄ : n ≤ 4
  · exact SlopeDrawingLowerBound.upper_small n h₄ G
  by_cases h₅ : n = 5
  · subst n
    exact SlopeDrawingFive.upper G p hp
  by_cases h₆ : n = 6
  · subst n
    exact SixSlopeGeometry.upper G p hp
  by_cases h₇ : n = 7
  · subst n
    exact SixSlopeGeometry.upper_seven G p hp
  by_cases h₈ : n = 8
  · subst n
    exact small G p hp
  · have hh : 9 ≤ n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hh
    have hgoal : proposedMaximum (9+m) = 4*(9+m)-11 := by
      rw [Nat.add_comm 9 m]
      rfl
    exact (large (9+m) (by omega) G p hp).trans_eq hgoal.symm

end OMA.R_mo_382334_R2
