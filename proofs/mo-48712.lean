import OMAStatements.S_mo_48712

-- Counterexample from the projective plane over ZMod 11 and a regular simplex.

namespace MO48712

abbrev K := ZMod 11

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- The two copies of these coordinates are points and lines. In each copy the
-- Option records a slope or a vertical direction (and the line at infinity).
abbrev Plane := (K × K) ⊕ Option K
abbrev Vertex := Plane ⊕ Plane

def incident : Plane → Plane → Prop
  | .inl (x, y), .inl (a, b) => y + b = x * a
  | .inl (x, _), .inr (some t) => x = t
  | .inr (some t), .inl (a, _) => a = t
  | .inl _, .inr none | .inr none, .inl _ => False
  | .inr o, .inr p => o = none ∨ p = none

lemma incident_symm (p l : Plane) : incident p l ↔ incident l p := by
  rcases p with ⟨x, y⟩ | (_ | p) <;> rcases l with ⟨a, b⟩ | (_ | l) <;>
    simp [incident, add_comm, mul_comm]

def graph : SimpleGraph Vertex where
  Adj
    | .inl p, .inr l => incident p l
    | .inr l, .inl p => incident p l
    | _, _ => False
  symm := ⟨by intro v w; cases v <;> cases w <;> exact id⟩
  loopless := ⟨by intro v; cases v <;> exact id⟩

lemma exists_incident (p : Plane) : ∃ l, incident p l := by
  rcases p with ⟨x, y⟩ | o
  · exact ⟨.inr (some x), rfl⟩
  · exact ⟨.inr none, by cases o <;> simp [incident]⟩

lemma unique_join {p q l m : Plane} (hpq : p ≠ q) (hpl : incident p l)
    (hql : incident q l) (hpm : incident p m) (hqm : incident q m) : l = m := by
  rcases p with ⟨x, y⟩ | (_ | p) <;> rcases q with ⟨z, w⟩ | (_ | q) <;>
    rcases l with ⟨a, b⟩ | (_ | l) <;> rcases m with ⟨c, d⟩ | (_ | m) <;>
    simp [incident] at hpq hpl hql hpm hqm ⊢
  all_goals try solve | simp_all
  · have h : (x - z) * (a - c) = 0 := by
      linear_combination -hpl + hql + hpm - hqm
    have hxz : x ≠ z := by
      intro he
      exact hpq he (by rw [he] at hpl; linear_combination hpl - hql)
    have hac : a = c := sub_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxz))
    refine ⟨hac, ?_⟩
    rw [hac] at hpl
    linear_combination hpl - hpm
  · have he : x = z := hpm.trans hqm.symm
    exact hpq he (by rw [he] at hpl; linear_combination hpl - hql)
  · have he : x = z := hpl.trans hql.symm
    exact hpq he (by rw [he] at hpm; linear_combination hpm - hqm)
  · rw [hql] at hpl
    rw [hqm] at hpm
    exact ⟨hql.trans hqm.symm, by linear_combination hpl - hpm⟩
  · rw [hpl] at hql
    rw [hpm] at hqm
    exact ⟨hpl.trans hpm.symm, by linear_combination hql - hqm⟩

lemma exists_join (p q : Plane) : ∃ l, incident p l ∧ incident q l := by
  rcases p with ⟨x, y⟩ | (_ | p) <;> rcases q with ⟨z, w⟩ | (_ | q)
  · by_cases h : x = z
    · exact ⟨.inr (some x), rfl, h.symm⟩
    · let a := (y - w) / (x - z)
      have ha : a * (x - z) = y - w := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
      refine ⟨.inl (a, x * a - y), ?_, ?_⟩
      · change y + (x * a - y) = x * a
        ring
      · change w + (x * a - y) = z * a
        linear_combination ha
  · exact ⟨.inr (some x), rfl, by simp [incident]⟩
  · refine ⟨.inl (q, x * q - y), ?_, rfl⟩
    change y + (x * q - y) = x * q
    ring
  · exact ⟨.inr (some z), by simp [incident], rfl⟩
  · exact ⟨.inr none, by simp [incident], by simp [incident]⟩
  · exact ⟨.inr none, by simp [incident], by simp [incident]⟩
  · refine ⟨.inl (p, z * p - w), rfl, ?_⟩
    change w + (z * p - w) = z * p
    ring
  · exact ⟨.inr none, by simp [incident], by simp [incident]⟩
  · exact ⟨.inr none, by simp [incident], by simp [incident]⟩

open SimpleGraph

def side : Vertex → ℕ
  | .inl _ => 0
  | .inr _ => 1

lemma side_le_one (v : Vertex) : side v ≤ 1 := by
  cases v <;> simp [side]

lemma adjacent_sides {v w : Vertex} (h : graph.Adj v w) : side v + side w = 1 := by
  cases v <;> cases w <;> simp_all [graph, side]

lemma walk_parity {v w : Vertex} (p : graph.Walk v w) :
    p.length % 2 = (side v + side w) % 2 := by
  induction p with
  | nil => simp; omega
  | @cons a b c h p ih =>
    have hab := adjacent_sides h
    simp only [Walk.length_cons]
    omega

lemma graph_colorable : graph.Colorable 2 := by
  refine ⟨Coloring.mk (fun v => ⟨side v, Nat.lt_succ_of_le (side_le_one v)⟩) ?_⟩
  intro v w hvw h
  have he := congrArg Fin.val h
  have hs := adjacent_sides hvw
  change side v = side w at he
  omega

lemma pointLine {p l : Plane} (h : incident p l) : graph.Adj (.inl p) (.inr l) := h

lemma short_walk (v w : Vertex) : ∃ p : graph.Walk v w, p.length ≤ 3 := by
  rcases v with p | l <;> rcases w with q | m
  · obtain ⟨l, hpl, hql⟩ := exists_join p q
    refine ⟨.cons (pointLine hpl) (.cons (pointLine hql).symm .nil), ?_⟩
    change 2 ≤ (3 : ℕ)
    decide
  · obtain ⟨q, hmq⟩ := exists_incident m
    obtain ⟨l, hpl, hql⟩ := exists_join p q
    have hqm := (incident_symm m q).mp hmq
    refine ⟨.cons (pointLine hpl)
      (.cons (pointLine hql).symm (.cons (pointLine hqm) .nil)), ?_⟩
    change 3 ≤ (3 : ℕ)
    decide
  · obtain ⟨p, hlp⟩ := exists_incident l
    obtain ⟨m, hpm, hqm⟩ := exists_join p q
    have hpl := (incident_symm l p).mp hlp
    refine ⟨.cons (pointLine hpl).symm
      (.cons (pointLine hpm) (.cons (pointLine hqm).symm .nil)), ?_⟩
    change 3 ≤ (3 : ℕ)
    decide
  · obtain ⟨p, hlp, hmp⟩ := exists_join l m
    have hpl := (incident_symm l p).mp hlp
    have hpm := (incident_symm m p).mp hmp
    refine ⟨.cons (pointLine hpl).symm (.cons (pointLine hpm) .nil), ?_⟩
    change 2 ≤ (3 : ℕ)
    decide

def point (x y : K) : Vertex := .inl (.inl (x, y))
def line (a b : K) : Vertex := .inr (.inl (a, b))

lemma graph_connected : graph.Connected := by
  refine (connected_iff _).mpr ⟨?_, ⟨point 0 0⟩⟩
  intro v w
  obtain ⟨p, _⟩ := short_walk v w
  exact p.reachable

lemma graph_diam : graph.ediam = 3 := by
  refine le_antisymm (ediam_le_iff.mpr ?_) ?_
  · intro v w
    obtain ⟨p, hp⟩ := short_walk v w
    exact (edist_le p).trans (ENat.natCast_le_natCast.mpr (show p.length ≤ (3 : ℕ) from hp))
  · let v := point 1 1
    let w := line 2 0
    refine le_trans ?_ (edist_le_ediam (G := graph) (u := v) (v := w))
    obtain ⟨p, hp⟩ := graph_connected.exists_walk_length_eq_edist v w
    rw [← hp]
    change (↑(3 : ℕ) : ℕ∞) ≤ _
    apply ENat.natCast_le_natCast.mpr
    by_contra! h
    have hpar := walk_parity p
    change p.length % 2 = 1 at hpar
    have hlen : p.length = 1 := by omega
    have hadj : graph.Adj v w := edist_eq_one_iff_adj.mp (by simpa [hlen] using hp.symm)
    change (1 : K) + 0 = 1 * 2 at hadj
    exact (by decide : ¬ ((1 : K) + 0 = 1 * 2)) hadj

lemma no_square {a b c d : Vertex} (hab : graph.Adj a b) (hbc : graph.Adj b c)
    (hcd : graph.Adj c d) (hda : graph.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp [graph] at hab hbc hcd hda hac hbd
  · exact hbd (unique_join hac hab hbc hda hcd)
  · exact hac (unique_join hbd hab hda hbc hcd)

lemma cycle_length_lower {v : Vertex} {p : graph.Walk v v} (hp : p.IsCycle) : 6 ≤ p.length := by
  have hpar := walk_parity p
  have heven : p.length % 2 = 0 := by omega
  by_contra! hlen
  have hle : p.length ≤ 4 := by omega
  clear hpar hlen
  cases p with
  | nil => exact hp.not_nil (by simp)
  | cons hab p =>
    cases p with
    | nil => simp at heven
    | cons hbc p =>
      cases p with
      | nil =>
        have hn := (Walk.cons_isCycle_iff _ _).mp hp |>.2
        apply hn
        simp [Sym2.eq_swap]
      | cons hcd p =>
        cases p with
        | nil => simp at heven
        | cons hde p =>
          cases p with
          | nil =>
            have hn := hp.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
              List.nodup_nil, and_true] at hn
            exact no_square hab hbc hcd hde (Ne.symm hn.2.1.2) hn.1.2.1
          | cons hef p =>
            simp only [Walk.length_cons] at hle
            omega

lemma affineEdge {x y a b : K} (h : y + b = x * a) :
    graph.Adj (point x y) (line a b) := h

def six : graph.Walk (point 0 0) (point 0 0) :=
  .cons (affineEdge (show (0 : K) + 0 = 0 * 1 by decide))
    (.cons (affineEdge (show (1 : K) + 0 = 1 * 1 by decide)).symm
    (.cons (affineEdge (show (1 : K) + 2 = 1 * 3 by decide))
    (.cons (affineEdge (show (4 : K) + 2 = 2 * 3 by decide)).symm
    (.cons (affineEdge (show (4 : K) + 0 = 2 * 2 by decide))
    (.cons (affineEdge (show (0 : K) + 0 = 0 * 2 by decide)).symm .nil)))))

lemma six_is_cycle : six.IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp only [six, Walk.edges_cons, Walk.edges_nil]
    decide
  · simp [six]
  · simp only [six, Walk.support_cons, Walk.support_nil, List.tail_cons]
    decide

lemma graph_girth : graph.egirth = (6 : ℕ) := by
  apply le_antisymm
  · simpa [six] using egirth_le_length six_is_cycle
  · apply le_egirth.mpr
    intro v p hp
    exact ENat.natCast_le_natCast.mpr (cycle_length_lower hp)

open scoped BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 9)
abbrev Label := Option (Fin 9)

noncomputable def ones : Space := WithLp.toLp 2 (fun _ => 1)
noncomputable def alpha : ℝ := Real.sqrt 10 / 3
noncomputable def beta : ℝ := (1 / 3 - alpha) / 9

noncomputable def corner : Label → Space
  | none => (-(1 / 3 : ℝ)) • ones
  | some i => alpha • EuclideanSpace.single i 1 + beta • ones

lemma inner_ones (u : Space) : inner ℝ u ones = ∑ i, u.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [ones, dotProduct]

lemma inner_one_single (i : Fin 9) : inner ℝ ones (EuclideanSpace.single i 1) = 1 := by
  simp [EuclideanSpace.inner_single_right, ones]

lemma ones_self : inner ℝ ones ones = 9 := by
  rw [inner_ones]
  simp [ones]

lemma single_self_or (i j : Fin 9) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left]

lemma alpha_sq : alpha ^ 2 = 10 / 9 := by
  unfold alpha
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

lemma corner_gram (i j : Label) :
    inner ℝ (corner i) (corner j) = if i = j then 1 else -(1 / 9 : ℝ) := by
  have hsq := alpha_sq
  have hones (i : Fin 9) : inner ℝ (EuclideanSpace.single i 1) ones = 1 := by
    rw [real_inner_comm]
    exact inner_one_single i
  cases i with
  | none =>
    cases j with
    | none =>
      rw [if_pos rfl]
      simp only [corner, real_inner_smul_left, real_inner_smul_right, ones_self]
      norm_num
    | some j =>
      simp only [corner, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_one_single, ones_self, reduceCtorEq, if_false]
      unfold beta
      ring
  | some i =>
    cases j with
    | none =>
      simp only [corner, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        hones, ones_self, reduceCtorEq, if_false]
      unfold beta
      ring
    | some j =>
      simp only [corner, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hones, inner_one_single, ones_self, single_self_or,
        Option.some.injEq]
      split <;> unfold beta <;> nlinarith only [hsq]

lemma corner_norm (i : Label) : ‖corner i‖ = 1 := by
  have h := corner_gram i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (corner i)]

lemma no_hemisphere (u : Space) (h : ∀ i, 0 ≤ inner ℝ u (corner i)) : u = 0 := by
  have hu : inner ℝ u ones ≤ 0 := by
    have h0 := h none
    rw [corner, real_inner_smul_right] at h0
    linarith
  have hi (i : Fin 9) : 0 ≤ alpha * u.ofLp i + beta * inner ℝ u ones := by
    simpa [corner, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
      using h (some i)
  have hs := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 9))) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_ones, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have hz : inner ℝ u ones = 0 := by
    have hcoeff : alpha + 9 * beta = 1 / 3 := by unfold beta; ring
    have hsum : 0 ≤ (alpha + 9 * beta) * inner ℝ u ones := by
      nlinarith only [hs]
    rw [hcoeff] at hsum
    linarith
  have ha : 0 < alpha := by unfold alpha; positivity
  have hpos (i : Fin 9) : 0 ≤ u.ofLp i := by
    simpa [hz, mul_nonneg_iff_of_pos_left ha] using hi i
  rw [inner_ones] at hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hz
  apply (EuclideanSpace.equiv (Fin 9) ℝ).injective
  funext i
  exact hzero i (Finset.mem_univ i)

noncomputable def scale : ℝ := Real.sqrt (3 / 7)

noncomputable def center (s : Finset Label) : Space := scale • ∑ i ∈ s, corner i

lemma corner_inner_sum (s : Finset Label) (hs : s.card = 3) {i : Label} (hi : i ∈ s) :
    inner ℝ (corner i) (∑ j ∈ s, corner j) = 7 / 9 := by
  rw [inner_sum]
  simp_rw [corner_gram, eq_comm (a := i)]
  have hterm (j : Label) :
      (if j = i then (1 : ℝ) else -(1 / 9)) = (-1 / 9) + (if j = i then 10 / 9 else 0) := by
    split <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi]
  simp [hs]
  norm_num

lemma center_norm {s : Finset Label} (hs : s.card = 3) : ‖center s‖ = 1 := by
  have hsum : inner ℝ (∑ i ∈ s, corner i) (∑ i ∈ s, corner i) = 7 / 3 := by
    rw [sum_inner, Finset.sum_congr rfl (fun _ hi => corner_inner_sum s hs hi)]
    simp [hs]
    norm_num
  have hscale : scale ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have h : inner ℝ (center s) (center s) = 1 := by
    rw [center, real_inner_smul_left, real_inner_smul_right, hsum]
    nlinarith only [hscale]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (center s)]

noncomputable def edgeAngle : ℝ := Real.arccos (scale * (7 / 9))

lemma angle_center {s : Finset Label} (hs : s.card = 3) {i : Label} (hi : i ∈ s) :
    InnerProductGeometry.angle (corner i) (center s) = edgeAngle := by
  unfold InnerProductGeometry.angle edgeAngle
  rw [corner_norm, center_norm hs, one_mul, div_one, center, real_inner_smul_right,
    corner_inner_sum s hs hi]

lemma edgeAngle_lt : edgeAngle < Real.pi / 3 := by
  have hsq : scale ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ scale := Real.sqrt_nonneg _
  have hd : (1 / 2 : ℝ) < scale * (7 / 9) := by
    by_contra! h
    nlinarith [mul_nonneg hpos (show 0 ≤ 1 / 2 - scale * (7 / 9) by linarith),
      mul_nonneg (show 0 ≤ (1 / 2 : ℝ) - scale * (7 / 9) by linarith)
        (show 0 ≤ (1 / 2 : ℝ) + scale * (7 / 9) by positivity)]
  rw [← Real.cos_pi_div_three] at hd
  have hpi : 0 ≤ Real.pi / 3 := by positivity
  have hpi' : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hle : scale * (7 / 9) ≤ 1 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ scale * (7 / 9) - 1 by linarith)
      (show 0 ≤ scale * (7 / 9) + 1 by positivity)]
  have hge : -1 ≤ scale * (7 / 9) := by linarith
  by_contra! h
  have hc := Real.strictAntiOn_cos.antitoneOn ⟨hpi, hpi'⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h
  rw [Real.cos_arccos hge hle] at hc
  linarith

def parameter (i : Fin 9) : K := (i.val : K)

lemma parameter_val (i : Fin 9) : (parameter i).val = i.val := by
  rw [parameter, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact i.isLt.trans (by decide)

lemma parameter_injective : Function.Injective parameter := by
  intro i j h
  apply Fin.ext
  simpa only [parameter_val] using congrArg ZMod.val h

-- The nine distinguished affine points contribute at most two labels per line.
def parabola (i : Fin 9) : Plane := .inl (parameter i, parameter i ^ 2)

lemma parabola_injective : Function.Injective parabola := by
  intro i j h
  exact parameter_injective (congrArg Prod.fst (Sum.inl.inj h))

lemma no_three_on_line (l : Plane) (i j k : Fin 9) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : incident (parabola i) l) (hj : incident (parabola j) l)
    (hk : incident (parabola k) l) : False := by
  rcases l with ⟨a,b⟩ | (_ | t)
  · have pair (x y : K) (hne : x ≠ y) (hx : x ^ 2 + b = x * a) (hy : y ^ 2 + b = y * a) :
        x + y = a := by
      have h : (x - y) * (x + y - a) = 0 := by linear_combination hx - hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
    have h₁ := pair (parameter i) (parameter j) (parameter_injective.ne hij) hi hj
    have h₂ := pair (parameter i) (parameter k) (parameter_injective.ne hik) hi hk
    exact hjk (parameter_injective (by linear_combination h₁ - h₂))
  · exact hi
  · change parameter i = t at hi
    change parameter j = t at hj
    exact hij (parameter_injective (hi.trans hj.symm))

noncomputable def label (p : Plane) : Label := by
  classical
  exact if h : ∃ i, parabola i = p then some h.choose else none

lemma label_parabola (i : Fin 9) : label (parabola i) = some i := by
  have h : ∃ j, parabola j = parabola i := ⟨i, rfl⟩
  rw [label, dif_pos h, Option.some.injEq]
  exact parabola_injective h.choose_spec

lemma label_none : label (.inr none) = none := by
  rw [label, dif_neg]
  rintro ⟨i, hi⟩
  cases hi

lemma eq_parabola_of_label {p : Plane} {i : Fin 9} (hi : label p = some i) :
    parabola i = p := by
  by_cases h : ∃ j, parabola j = p
  · rw [label, dif_pos h, Option.some.injEq] at hi
    rw [← hi]
    exact h.choose_spec
  · rw [label, dif_neg h] at hi
    cases hi

noncomputable def selected (l : Plane) : Finset (Fin 9) := by
  classical
  exact Finset.univ.filter (fun i => incident (parabola i) l)

lemma mem_selected {l : Plane} {i : Fin 9} : i ∈ selected l ↔ incident (parabola i) l := by
  classical
  simp [selected]

lemma selected_card (l : Plane) : (selected l).card ≤ 2 := by
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp h
  exact no_three_on_line l i j k hij hik hjk
    (mem_selected.mp hi) (mem_selected.mp hj) (mem_selected.mp hk)

noncomputable def lineLabels (l : Plane) : Finset Label :=
  insert none ((selected l).image some)

lemma lineLabels_card (l : Plane) : (lineLabels l).card ≤ 3 := by
  unfold lineLabels
  have h := Finset.card_insert_le (none : Label) ((selected l).image some)
  have h' := ((Finset.card_image_le (s := selected l) (f := some)).trans (selected_card l))
  omega

lemma label_mem_lineLabels {p l : Plane} (h : incident p l) : label p ∈ lineLabels l := by
  cases e : label p with
  | none => simp [lineLabels]
  | some i =>
    have hi := eq_parabola_of_label e
    have hm : i ∈ selected l := mem_selected.mpr (hi ▸ h)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hm, rfl⟩)

lemma padded_exists (l : Plane) : ∃ s : Finset Label, lineLabels l ⊆ s ∧ s.card = 3 :=
  Finset.exists_superset_card_eq (lineLabels_card l) (by simp [Label, Fintype.card_option])

-- Use exactly three labels on every line to make all edge angles equal.
noncomputable def padded (l : Plane) : Finset Label := (padded_exists l).choose

lemma padded_card (l : Plane) : (padded l).card = 3 := (padded_exists l).choose_spec.2

noncomputable def configuration : Vertex → Space
  | .inl p => corner (label p)
  | .inr l => center (padded l)

lemma configuration_norm (v : Vertex) : ‖configuration v‖ = 1 := by
  rcases v with p | l
  · exact corner_norm _
  · exact center_norm (padded_card l)

lemma incident_angle {p l : Plane} (h : incident p l) :
    InnerProductGeometry.angle (configuration (.inl p)) (configuration (.inr l)) = edgeAngle :=
  angle_center (padded_card l) ((padded_exists l).choose_spec.1 (label_mem_lineLabels h))

lemma configuration_angle (v w : Vertex) (h : graph.Adj v w) :
    InnerProductGeometry.angle (configuration v) (configuration w) = edgeAngle := by
  rcases v with p | l <;> rcases w with q | m
  · exact h.elim
  · exact incident_angle h
  · rw [InnerProductGeometry.angle_comm]
    exact incident_angle h
  · exact h.elim

lemma configuration_no_hemisphere (u : Space) (h : ∀ v, 0 ≤ inner ℝ u (configuration v)) :
    u = 0 := by
  apply no_hemisphere u
  intro i
  cases i with
  | none =>
    have hv := h (.inl (.inr none))
    simpa only [configuration, label_none] using hv
  | some i =>
    have hv := h (.inl (parabola i))
    simpa only [configuration, label_parabola] using hv

end MO48712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48712.main) := by
  intro claim
  obtain ⟨u, hne, hu⟩ := claim MO48712.Vertex MO48712.graph MO48712.graph_connected
    MO48712.graph_colorable 3 MO48712.graph_girth MO48712.graph_diam 8
    MO48712.configuration MO48712.configuration_norm MO48712.edgeAngle
    MO48712.configuration_angle (by simpa using MO48712.edgeAngle_lt)
  exact hne (MO48712.configuration_no_hemisphere u hu)
