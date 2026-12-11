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

namespace OMA.R_mo_382334_R2

open OMA.S_mo_382334

/-- The upper bound for orders six through eight. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 8 → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Point),
  admissible G p → G.edgeSet.ncard ≤ proposedMaximum n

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
  by_cases hn : n ≤ 8
  · exact small n (by omega) hn G p hp
  · have hh : 9 ≤ n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hh
    have hgoal : proposedMaximum (9+m) = 4*(9+m)-11 := by
      rw [Nat.add_comm 9 m]
      rfl
    exact (large (9+m) (by omega) G p hp).trans_eq hgoal.symm

end OMA.R_mo_382334_R2
