import OMAStatements.S_arxiv_2512_21154

namespace OMA.S_arxiv_2512_21154

open Set Filter Topology MeasureTheory
open scoped ENNReal Polynomial

private def triangle : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private def vertices : Fin 3 → Plane := ![0, (1, 0), (0, 1)]

private def inTriangle (p : Plane) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1

private theorem triangle_isCompact : IsCompact triangle := by
  have hc : IsClosed triangle := by
    exact (isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_const continuous_snd).inter <|
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
  apply (isCompact_Icc (α := ℝ) (a := 0) (b := 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hc
  intro p hp
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  exact ⟨⟨hp₁, by linarith⟩, ⟨hp₂, by linarith⟩⟩

private theorem triangle_convex : Convex ℝ triangle := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃⟩ := hq
  change 0 ≤ a * p.1 + b * q.1 ∧ 0 ≤ a * p.2 + b * q.2 ∧
    a * p.1 + b * q.1 + (a * p.2 + b * q.2) ≤ 1
  exact ⟨by positivity, by positivity, by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hp₃), mul_nonneg hb (sub_nonneg.mpr hq₃)]⟩

private theorem mem_interior_iff (p : Plane) : p ∈ interior triangle ↔ inTriangle p := by
  constructor
  · intro hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hp)
    have neigh (a b : ℝ) (ha : |a| < r) (hb : |b| < r) :
        (p.1 + a, p.2 + b) ∈ triangle := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [add_sub_cancel_left, ha, hb]
    have h1 := (neigh (-r / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith)
      (by simpa using hr)).1
    have h2 := (neigh 0 (-r / 2) (by simpa using hr)
      (by rw [abs_of_neg (by linarith)]; linarith)).2.1
    have h3 := (neigh (r / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith)
      (by simpa using hr)).2.2
    exact ⟨by dsimp at h1; linarith, by dsimp at h2; linarith, by dsimp at h3; linarith⟩
  · intro hp
    obtain ⟨hp₁, hp₂, hp₃⟩ := hp
    have ho : IsOpen {q : Plane | inTriangle q} :=
      (isOpen_lt continuous_const continuous_fst).inter <|
        (isOpen_lt continuous_const continuous_snd).inter <|
          isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    refine interior_maximal (fun q hq => ?_) ho ⟨hp₁, hp₂, hp₃⟩
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq
    exact ⟨hq₁.le, hq₂.le, hq₃.le⟩

private theorem interior_triangle_nonempty : (interior triangle).Nonempty :=
  ⟨(1/3, 1/3), (mem_interior_iff _).mpr (by norm_num [inTriangle])⟩

private def support (v p : Plane) : ℝ := max (dot v p)
    (max (dot v p - v.1) (dot v p - v.2))

private theorem support_ge (v p q : Plane) (hq : q ∈ triangle) :
    dot v (p - q) ≤ support v p := by
  obtain ⟨hq₁, hq₂, hq₃⟩ := hq
  have h₀ : dot v p ≤ support v p := le_max_left ..
  have h₁ : dot v p - v.1 ≤ support v p := le_trans (le_max_left ..) (le_max_right ..)
  have h₂ : dot v p - v.2 ≤ support v p := le_trans (le_max_right ..) (le_max_right ..)
  have h₃ : 0 ≤ 1 - q.1 - q.2 := by linarith
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  unfold dot at h₀ h₁ h₂
  nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₀),
    mul_nonneg hq₁ (sub_nonneg.mpr h₁), mul_nonneg hq₂ (sub_nonneg.mpr h₂)]

private theorem support_eq (v p : Plane) :
    sSup ((fun q => dot v (p - q)) '' triangle) = support v p := by
  have h₀ : (0 : Plane) ∈ triangle := by norm_num [triangle]
  have h₁ : ((1, 0) : Plane) ∈ triangle := by norm_num [triangle]
  have h₂ : ((0, 1) : Plane) ∈ triangle := by norm_num [triangle]
  have bd : BddAbove ((fun q => dot v (p - q)) '' triangle) := ⟨support v p, by
    rintro _ ⟨q, hq, rfl⟩; exact support_ge v p q hq⟩
  refine le_antisymm (csSup_le ?_ ?_) ?_
  · exact ⟨_, ⟨0, h₀, rfl⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact support_ge v p q hq
  · rw [support, max_le_iff, max_le_iff]
    have hq (q : Plane) (hq : q ∈ triangle) :
        dot v (p - q) ≤ sSup ((fun q => dot v (p - q)) '' triangle) :=
      le_csSup bd ⟨q, hq, rfl⟩
    refine ⟨by simpa using hq 0 h₀, ?_, ?_⟩
    · calc
        _ = dot v (p - (1, 0)) := by simp [dot]; ring
        _ ≤ _ := hq (1, 0) h₁
    · calc
        _ = dot v (p - (0, 1)) := by simp [dot]; ring
        _ ≤ _ := hq (0, 1) h₂

private theorem support_nonneg {v p : Plane} (hp : p ∈ triangle) : 0 ≤ support v p := by
  simpa [dot] using support_ge v p p hp

private theorem support_shift (v p : Plane) (s : ℝ) :
    support v (p.1 + s, p.2) = support v p + s * v.1 := by
  have he : dot v (p.1 + s, p.2) = dot v p + s * v.1 := by
    unfold dot
    ring
  unfold support
  rw [he, ← max_add_add_right, ← max_add_add_right]
  rw [show dot v p + s * v.1 - v.1 = dot v p - v.1 + s * v.1 by ring,
      show dot v p + s * v.1 - v.2 = dot v p - v.2 + s * v.1 by ring]

private theorem support_coercive {p : Plane} {r : ℝ} (hr : 0 < r)
    (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1) (v : Plane) :
    r * max |v.1| |v.2| ≤ support v p := by
  have h1 := support_ge v p (p.1 - r, p.2) (by
    show 0 ≤ p.1 - r ∧ 0 ≤ p.2 ∧ p.1 - r + p.2 ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩)
  have h2 := support_ge v p (p.1 + r, p.2) (by
    show 0 ≤ p.1 + r ∧ 0 ≤ p.2 ∧ p.1 + r + p.2 ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩)
  have h3 := support_ge v p (p.1, p.2 - r) (by
    show 0 ≤ p.1 ∧ 0 ≤ p.2 - r ∧ p.1 + (p.2 - r) ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩)
  have h4 := support_ge v p (p.1, p.2 + r) (by
    show 0 ≤ p.1 ∧ 0 ≤ p.2 + r ∧ p.1 + (p.2 + r) ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩)
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  rw [mul_max_of_nonneg _ _ hr.le, max_le_iff]
  constructor
  · rcases le_total 0 v.1 with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  · rcases le_total 0 v.2 with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith

private noncomputable def rotation (t : ℝ) : Plane :=
  ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

private theorem rotation_sq (t : ℝ) :
    (rotation t).1 ^ 2 + (rotation t).2 ^ 2 = 1 := by
  simp only [rotation]
  field_simp
  ring

private theorem rotation_bound (t : ℝ) : |(rotation t).1| ≤ 1 ∧ |(rotation t).2| ≤ 1 := by
  have h := rotation_sq t
  constructor
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (rotation t).2, sq_nonneg ((rotation t).1-1),
      sq_nonneg ((rotation t).1+1)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (rotation t).1, sq_nonneg ((rotation t).2-1),
      sq_nonneg ((rotation t).2+1)]

private theorem slope_coords (z : Coordinates) (j : Index) :
    let y := Real.sqrt z.1
    let g := rotation z.2.2
    let v := slope z j
    g.1 * v.1 + g.2 * v.2 = ((j.1.1 : ℝ) + (j.1.2 : ℝ) * z.2.1) / y ∧
      -g.2 * v.1 + g.1 * v.2 = (j.1.2 : ℝ) * y := by
  have h := rotation_sq z.2.2
  let y := Real.sqrt z.1
  let g := rotation z.2.2
  let a := ((j.1.1 : ℝ) + (j.1.2 : ℝ) * z.2.1) / y
  let b := (j.1.2 : ℝ) * y
  change g.1 * (a * g.1 - b * g.2) + g.2 * (a * g.2 + b * g.1) = a ∧
    -g.2 * (a * g.1 - b * g.2) + g.1 * (a * g.2 + b * g.1) = b
  constructor <;> nlinarith [congrArg (a * ·) h, congrArg (b * ·) h]

private theorem slope_finite (z : Coordinates) (hz : 0 < z.1) (K : ℝ) :
    {j : Index | max |(slope z j).1| |(slope z j).2| ≤ K}.Finite := by
  let y := Real.sqrt z.1
  have hy : 0 < y := Real.sqrt_pos.2 hz
  let B : ℝ := 2 * K / y + (2 * K * y + 2 * K / y * |z.2.1|)
  let N : ℤ := ⌈B⌉
  have hfin : (Subtype.val ⁻¹' (Icc (-N) N ×ˢ Icc (-N) N) : Set Index).Finite :=
    ((finite_Icc _ _).prod (finite_Icc _ _)).preimage Subtype.val_injective.injOn
  apply hfin.subset
  intro j hj
  have hK : 0 ≤ K := (abs_nonneg (slope z j).1).trans ((le_max_left ..).trans hj)
  change max |(slope z j).1| |(slope z j).2| ≤ K at hj
  rw [max_le_iff] at hj
  let g := rotation z.2.2
  let v := slope z j
  obtain ⟨hga, hgb⟩ := rotation_bound z.2.2
  obtain ⟨ha, hb⟩ := slope_coords z j
  have e1 : |g.1 * v.1 + g.2 * v.2| ≤ 2*K := by
    calc
      _ ≤ |g.1 * v.1| + |g.2 * v.2| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        linarith [mul_le_mul hga hj.1 (abs_nonneg _) zero_le_one,
          mul_le_mul hgb hj.2 (abs_nonneg _) zero_le_one]
  have e2 : |-g.2 * v.1 + g.1 * v.2| ≤ 2*K := by
    calc
      _ ≤ |-g.2 * v.1| + |g.1 * v.2| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_neg]
        linarith [mul_le_mul hgb hj.1 (abs_nonneg _) zero_le_one,
          mul_le_mul hga hj.2 (abs_nonneg _) zero_le_one]
  rw [ha, abs_div, abs_of_pos hy, div_le_iff₀ hy] at e1
  rw [hb, abs_mul, abs_of_pos hy, ← le_div_iff₀ hy] at e2
  have em : |(j.1.1 : ℝ)| ≤ 2*K*y + 2*K/y*|z.2.1| := by
    have ee := abs_sub_le ((j.1.1 : ℝ) + (j.1.2 : ℝ) * z.2.1) 0
      ((j.1.2 : ℝ) * z.2.1)
    simp only [sub_zero, add_sub_cancel_right, zero_sub, abs_neg, abs_mul] at ee
    linarith [mul_le_mul_of_nonneg_right e2 (abs_nonneg z.2.1)]
  have hn : B ≤ (N : ℝ) := Int.le_ceil B
  have hm' : |(j.1.1 : ℝ)| ≤ (N : ℝ) := by
    have := div_nonneg (show 0 ≤ 2*K by positivity) hy.le
    dsimp [B] at hn
    linarith
  have hn' : |(j.1.2 : ℝ)| ≤ (N : ℝ) := by
    have : 0 ≤ 2*K*y + 2*K/y*|z.2.1| := by positivity
    dsimp [B] at hn
    linarith
  have hm'' := abs_le.mp hm'
  have hn'' := abs_le.mp hn'
  exact ⟨⟨by exact_mod_cast hm''.1, by exact_mod_cast hm''.2⟩,
    ⟨by exact_mod_cast hn''.1, by exact_mod_cast hn''.2⟩⟩

private def baseIndex : Index := ⟨(1,0), by norm_num⟩

local instance : Nonempty Index := ⟨baseIndex⟩

private theorem tropical_eq {z : Coordinates} {p : Plane} (hp : inTriangle p) :
    tropical triangle z p = ⨅ j : Index, support (slope z j) p := by
  simp only [tropical, if_pos ((mem_interior_iff _).mpr hp), support_eq]

private theorem tropical_nonneg (z : Coordinates) (p : Plane) : 0 ≤ tropical triangle z p := by
  by_cases hp : p ∈ interior triangle
  · rw [tropical_eq ((mem_interior_iff _).mp hp)]
    exact le_ciInf fun _ => support_nonneg (interior_subset hp)
  · simp [tropical, hp]

private theorem tropical_measurable (p : Plane) :
    Measurable (fun z => tropical triangle z p) := by
  by_cases hp : p ∈ interior triangle
  · have he : (fun z => tropical triangle z p) =
        fun z => ⨅ j : Index, support (slope z j) p := funext fun _ =>
      tropical_eq ((mem_interior_iff _).mp hp)
    rw [he]
    apply Measurable.iInf
    intro j
    unfold support dot slope
    dsimp only
    fun_prop
  · simp [tropical, hp]

private def walk (p : Plane) (t : ℝ) : Plane := (p.1 + t, p.2)

private theorem radius_exists {p : Plane} (hp : inTriangle p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ p.1 ∧ r ≤ p.2 ∧ p.1 + p.2 + r ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  refine ⟨min p.1 (min p.2 (1-p.1-p.2)), ?_, min_le_left ..,
    (min_le_right ..).trans (min_le_left ..), ?_⟩
  · exact lt_min h₁ (lt_min h₂ (by linarith))
  · have h := (min_le_right p.1 (min p.2 (1-p.1-p.2))).trans (min_le_right ..)
    linarith

private theorem walk_inTriangle {p : Plane} {r s : ℝ}
    (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1)
    (hr : 0 < r) (hs : |s| < r) : inTriangle (walk p s) := by
  rw [abs_lt] at hs
  exact ⟨by dsimp [walk]; linarith, by dsimp [walk]; linarith, by dsimp [walk]; linarith⟩

private theorem shifted_bound {z : Coordinates} {p : Plane} {r s : ℝ}
    (hr : 0 < r) (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1)
    (j : Index) :
    |support (slope z j) (walk p s) - support (slope z j) p| ≤
      |s| / r * support (slope z j) p := by
  unfold walk
  rw [support_shift, add_sub_cancel_left, abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (le_div_iff₀ hr).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le).trans
    (support_coercive hr hp₁ hp₂ hp₃ _)

/-- Coercivity puts every minimizing slope near an interior point in one finite set. -/
private theorem finite_winners {z : Coordinates} (hz : 0 < z.1) {p : Plane} {r : ℝ}
    (hr : 0 < r) (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1) :
    ∃ S : Finset Index, ∀ s : ℝ, |s| < r/2 →
      ∃ j ∈ S, ∀ k : Index, support (slope z j) (walk p s) ≤
        support (slope z k) (walk p s) := by
  classical
  let bound := 3 * support (slope z baseIndex) p
  let S : Set Index := {j | support (slope z j) p ≤ bound}
  have hS : S.Finite := (slope_finite z hz (bound / r)).subset fun j hj =>
    (le_div_iff₀ hr).2 (by rw [mul_comm]; exact (support_coercive hr hp₁ hp₂ hp₃ _).trans hj)
  have hbase : baseIndex ∈ S := by
    have h0 : 0 ≤ support (slope z baseIndex) p :=
      support_nonneg (by exact ⟨by linarith, by linarith, by linarith⟩)
    change support (slope z baseIndex) p ≤ bound
    dsimp [bound]
    linarith
  refine ⟨hS.toFinset, fun s hs => ?_⟩
  obtain ⟨j, hj, hjmin⟩ := hS.toFinset.exists_min_image
    (fun k => support (slope z k) (walk p s)) ⟨baseIndex, hS.mem_toFinset.2 hbase⟩
  refine ⟨j, hj, fun k => ?_⟩
  by_cases hk : k ∈ S
  · exact hjmin k (hS.mem_toFinset.2 hk)
  have hcoef : |s| / r ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith)
  have estimates (k : Index) : support (slope z k) p / 2 ≤
      support (slope z k) (walk p s) ∧
      support (slope z k) (walk p s) ≤ 3 * support (slope z k) p / 2 := by
    have h0 : 0 ≤ support (slope z k) p :=
      support_nonneg (by exact ⟨by linarith, by linarith, by linarith⟩)
    have h := abs_le.mp ((shifted_bound (z := z) (s := s) hr hp₁ hp₂ hp₃ k).trans
      (mul_le_mul_of_nonneg_right hcoef h0))
    constructor <;> linarith
  have hk' : bound < support (slope z k) p := lt_of_not_ge hk
  have hb := (estimates baseIndex).2
  have he := (estimates k).1
  exact (hjmin _ (hS.mem_toFinset.2 hbase)).trans (by dsimp [bound] at hk'; linarith)

private theorem tropical_of_winner {z : Coordinates} {p : Plane} (hp : inTriangle p)
    {j : Index} (hj : ∀ k : Index, support (slope z j) p ≤ support (slope z k) p) :
    tropical triangle z p = support (slope z j) p := by
  rw [tropical_eq hp]
  exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.2 hj⟩ j) (le_ciInf hj)

private theorem tropical_shift_bound {z : Coordinates} (hz : 0 < z.1)
    {p : Plane} {r s : ℝ} (hr : 0 < r)
    (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1)
    (hs : |s| < r/2) :
    |tropical triangle z (walk p s) - tropical triangle z p| ≤
      |s| / r * tropical triangle z p := by
  obtain ⟨S, hS⟩ := finite_winners hz hr hp₁ hp₂ hp₃
  obtain ⟨j, hj, hjmin⟩ := hS 0 (by simp; positivity)
  obtain ⟨k, hk, hkmin⟩ := hS s hs
  have hp := walk_inTriangle hp₁ hp₂ hp₃ hr (s := 0) (by simpa using hr)
  have hq := walk_inTriangle hp₁ hp₂ hp₃ hr (s := s) (by linarith)
  have hw : walk p 0 = p := by cases p; simp [walk]
  rw [hw] at hp hjmin
  rw [tropical_of_winner hp hjmin, tropical_of_winner hq hkmin, abs_le]
  have hjs := abs_le.mp (shifted_bound (z := z) (s := s) hr hp₁ hp₂ hp₃ j)
  have hks := abs_le.mp (shifted_bound (z := z) (s := s) hr hp₁ hp₂ hp₃ k)
  have hc : 0 ≤ 1 - |s| / r := by rw [sub_nonneg, div_le_iff₀ hr]; linarith
  have hmul := mul_le_mul_of_nonneg_left (hjmin k) hc
  constructor
  · linarith
  · linarith [hkmin j]

private theorem eventually_abs_lt {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), |s| < r := by
  change {s : ℝ | |s| < r} ∈ 𝓝 0
  simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr

private theorem local_affine {z : Coordinates} (hz : 0 < z.1) {p : Plane}
    (hp : inTriangle p)
    (hsep : ∀ j k : Index, j ≠ k → support (slope z j) p ≠ support (slope z k) p) :
    ∃ a : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ),
      tropical triangle z (walk p s) = tropical triangle z p + s * a := by
  classical
  obtain ⟨r, hr, hp₁, hp₂, hp₃⟩ := radius_exists hp
  obtain ⟨S, hS⟩ := finite_winners hz hr hp₁ hp₂ hp₃
  obtain ⟨j, hj, hjmin⟩ := hS 0 (by simp; positivity)
  have hw : walk p 0 = p := by cases p; simp [walk]
  rw [hw] at hjmin
  refine ⟨(slope z j).1, ?_⟩
  have near (k : Index) : ∀ᶠ s in 𝓝 (0 : ℝ),
      support (slope z j) (walk p s) ≤ support (slope z k) (walk p s) := by
    by_cases he : j = k
    · simp [he]
    simp only [walk, support_shift]
    have hc : IsOpen {s : ℝ | support (slope z j) p + s * (slope z j).1 <
        support (slope z k) p + s * (slope z k).1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ),
        support (slope z j) p + s * (slope z j).1 <
          support (slope z k) p + s * (slope z k).1 :=
      hc.mem_nhds (show (0 : ℝ) ∈ _ by
        simpa using (hjmin k).lt_of_ne (hsep j k he))
    exact hn.mono fun _ h => h.le
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ S,
      support (slope z j) (walk p s) ≤ support (slope z k) (walk p s) :=
    (Filter.eventually_all_finset S).2 fun k _ => near k
  have hrad := eventually_abs_lt (show 0 < r/2 by positivity)
  filter_upwards [hnear, hrad] with s hs hrad
  obtain ⟨k, hk, hkmin⟩ := hS s hrad
  have hwinner := fun l => (hs k hk).trans (hkmin l)
  rw [tropical_of_winner hp hjmin, tropical_of_winner
    (walk_inTriangle hp₁ hp₂ hp₃ hr (by linarith)) hwinner]
  exact support_shift ..

private theorem unique_offset {p : Plane} (hp : inTriangle p) (i k : Fin 3) (a b : ℝ)
    (h₁ : a * (p - vertices i).1 = b * (p - vertices k).1)
    (h₂ : a * (p - vertices i).2 = b * (p - vertices k).2) :
    a = b ∧ (i = k ∨ a = 0) := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  by_cases e : i = k
  · subst k
    have h : (p - vertices i).1 ≠ 0 := by
      fin_cases i <;> simp [vertices] <;> intro he <;> linarith
    exact ⟨mul_right_cancel₀ h h₁, Or.inl rfl⟩
  let u := p - vertices i
  let v := p - vertices k
  let D := u.1*v.2-u.2*v.1
  have hD : D ≠ 0 := by
    fin_cases i <;> fin_cases k <;> first | (exfalso; exact e rfl) |
      (dsimp [D, u, v, vertices]; intro he; nlinarith)
  have hA : a * D = 0 := by
    change a * u.1 = b * v.1 at h₁
    change a * u.2 = b * v.2 at h₂
    dsimp only [D]
    linear_combination v.2*h₁ - v.1*h₂
  have hB : b * D = 0 := by
    change a * u.1 = b * v.1 at h₁
    change a * u.2 = b * v.2 at h₂
    dsimp only [D]
    linear_combination u.2*h₁ - u.1*h₂
  have ha := (mul_eq_zero.mp hA).resolve_right hD
  have hb := (mul_eq_zero.mp hB).resolve_right hD
  exact ⟨ha.trans hb.symm, Or.inr ha⟩

private theorem support_at_vertex (v p : Plane) :
    ∃ i : Fin 3, support v p = dot v (p - vertices i) := by
  have h₀ : dot v (p - vertices 0) = dot v p := by simp [vertices]
  have h₁ : dot v (p - vertices 1) = dot v p - v.1 := by simp [vertices, dot]; ring
  have h₂ : dot v (p - vertices 2) = dot v p - v.2 := by simp [vertices, dot]; ring
  rcases max_cases (dot v p) (max (dot v p - v.1) (dot v p - v.2)) with h | h
  · exact ⟨0, h.1.trans h₀.symm⟩
  rcases max_cases (dot v p - v.1) (dot v p - v.2) with h' | h'
  · exact ⟨1, h.1.trans (h'.1.trans h₁.symm)⟩
  · exact ⟨2, h.1.trans (h'.1.trans h₂.symm)⟩

private theorem ae_polynomial {P : ℝ[X]} (h : P ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), P.eval x ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff, Polynomial.IsRoot] using
    (Polynomial.finite_setOfPred_isRoot h).measure_zero volume

private theorem ae_affine_pair {a b c d : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), a*x+b ≠ 0 ∨ c*x+d ≠ 0 := by
  have sub (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      ∀ᵐ x ∂(volume : Measure ℝ), a*x+b ≠ 0 := by
    apply (ae_polynomial (P := Polynomial.C a * Polynomial.X + Polynomial.C b) ?_).mono
    · intro x hx
      simpa using hx
    · intro he
      have h₀ := congrArg (Polynomial.eval 0) he
      have h₁ := congrArg (Polynomial.eval 1) he
      simp at h₀ h₁
      exact hab.elim (fun ha => ha (by linarith)) (fun hb => hb h₀)
  rcases h with ha | hb | hc | hd
  · exact (sub a b (Or.inl ha)).mono fun _ => Or.inl
  · exact (sub a b (Or.inr hb)).mono fun _ => Or.inl
  · exact (sub c d (Or.inl hc)).mono fun _ => Or.inr
  · exact (sub c d (Or.inr hd)).mono fun _ => Or.inr

private theorem ae_angle {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), a * (1-t^2) + b*(2*t) ≠ 0 := by
  let P : ℝ[X] := Polynomial.C a * (1 - Polynomial.X^2) +
    Polynomial.C (2*b) * Polynomial.X
  have hP : P ≠ 0 := by
    intro he
    have h₀ := congrArg (Polynomial.eval 0) he
    have h₁ := congrArg (Polynomial.eval 1) he
    dsimp [P] at h₀ h₁
    simp at h₀ h₁
    exact h.elim (fun ha => ha h₀) (fun hb => hb (by linarith))
  filter_upwards [ae_polynomial hP] with t ht
  convert ht using 1
  simp [P]
  ring

private theorem slope_dot_scaled (y x t : ℝ) (hy : 0 < y) (j : Index) (u : Plane) :
    (Real.sqrt y * (1+t^2)) * dot (slope (y,x,t) j) u =
      ((((j.1.1 : ℝ) + (j.1.2 : ℝ)*x)*u.1 + (j.1.2 : ℝ)*y*u.2)*(1-t^2) +
      (((j.1.1 : ℝ) + (j.1.2 : ℝ)*x)*u.2 - (j.1.2 : ℝ)*y*u.1)*(2*t)) := by
  obtain ⟨u₁, u₂⟩ := u
  simp only [dot, slope]
  let r := Real.sqrt y
  have hr : 0 < r := Real.sqrt_pos.2 hy
  have hr₂ : r^2 = y := Real.sq_sqrt hy.le
  have ht : 1+t^2 ≠ 0 := by positivity
  generalize (j.1.1 : ℝ) = m
  generalize (j.1.2 : ℝ) = n
  change (r*(1+t^2))*(((m+n*x)/r*((1-t^2)/(1+t^2))-n*r*(2*t/(1+t^2)))*u₁+
    (((m+n*x)/r*(2*t/(1+t^2))+n*r*((1-t^2)/(1+t^2)))*u₂)) = _
  field_simp [hr.ne', ht]
  linear_combination hr₂ * n * ((1-t^2)*u₂ - 2*t*u₁)

/-- A tie between two slopes requires equality of their values at some vertex
for each slope. In the lattice chart this is a polynomial condition in the shear
and the half-angle. The offsets to two different vertices of a triangle are
linearly independent at every interior point. -/
private theorem different_vertex_values_ae {p : Plane} (hp : inTriangle p)
    {j k : Index} (hjk : j ≠ k) (i l : Fin 3) :
    ∀ᵐ z ∂(volume : Measure Coordinates), 0 < z.1 →
      dot (slope z j) (p - vertices i) ≠ dot (slope z k) (p - vertices l) := by
  let u := p - vertices i
  let v := p - vertices l
  let D₁ := (j.1.2 : ℝ)*u.1 - (k.1.2 : ℝ)*v.1
  let D₂ := (j.1.2 : ℝ)*u.2 - (k.1.2 : ℝ)*v.2
  let C₁ := (j.1.1 : ℝ)*u.1 - (k.1.1 : ℝ)*v.1
  let C₂ := (j.1.1 : ℝ)*u.2 - (k.1.1 : ℝ)*v.2
  have hcoeff : ∀ y : ℝ, D₁ ≠ 0 ∨ C₁ + y * D₂ ≠ 0 ∨ D₂ ≠ 0 ∨ C₂ - y * D₁ ≠ 0 := by
    intro y
    by_contra! H
    obtain ⟨hD₁, hC₁, hD₂, hC₂⟩ := H
    have hM := unique_offset hp i l (j.1.1 : ℝ) (k.1.1 : ℝ)
      (sub_eq_zero.mp (by simpa [hD₂] using hC₁ : C₁ = 0))
      (sub_eq_zero.mp (by simpa [hD₁] using hC₂ : C₂ = 0))
    have hN := unique_offset hp i l (j.1.2 : ℝ) (k.1.2 : ℝ)
      (sub_eq_zero.mp hD₁) (sub_eq_zero.mp hD₂)
    exact hjk (Subtype.ext (Prod.ext (by exact_mod_cast hM.1) (by exact_mod_cast hN.1)))
  have hm (j : Index) : Measurable (fun z : Coordinates => dot (slope z j) u) := by
    unfold dot slope
    dsimp only
    fun_prop
  have hm' : Measurable (fun z : Coordinates => dot (slope z k) v) := by
    unfold dot slope
    dsimp only
    fun_prop
  have hmeas : MeasurableSet {z : Coordinates | 0 < z.1 →
      dot (slope z j) u ≠ dot (slope z k) v} := by
    have he : {z : Coordinates | 0 < z.1 → dot (slope z j) u ≠ dot (slope z k) v} =
        {z | 0 < z.1}ᶜ ∪ {z | dot (slope z j) u = dot (slope z k) v}ᶜ := by
      ext z
      simp [imp_iff_not_or]
    rw [he]
    exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst).compl.union
      (measurableSet_eq_fun (hm j) hm').compl
  have hpairs (y : ℝ) :
      ∀ᵐ z ∂(volume : Measure Plane), 0 < y →
        dot (slope (y, z.1, z.2) j) u ≠ dot (slope (y, z.1, z.2) k) v := by
    let Q : Plane → Prop := fun z => 0 < y →
      dot (slope (y, z.1, z.2) j) u ≠ dot (slope (y, z.1, z.2) k) v
    have hQ : MeasurableSet {z | Q z} :=
      hmeas.preimage (measurable_prodMk_left (x := y))
    change ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), Q z
    refine (Measure.ae_prod_iff_ae_ae hQ).2 ?_
    by_cases hy : 0 < y
    · filter_upwards [ae_affine_pair (hcoeff y)] with x hx
      filter_upwards [ae_angle hx] with t ht _
      change dot (slope (y,x,t) j) u ≠ dot (slope (y,x,t) k) v
      intro he
      apply ht
      dsimp only [D₁, D₂, C₁, C₂]
      have E := congrArg (fun s : ℝ => (Real.sqrt y * (1+t^2))*s) he
      change (Real.sqrt y * (1+t^2))*dot (slope (y,x,t) j) u =
        (Real.sqrt y * (1+t^2))*dot (slope (y,x,t) k) v at E
      rw [slope_dot_scaled _ _ _ hy, slope_dot_scaled _ _ _ hy] at E
      linear_combination E
    · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ h => (hy h).elim
  change ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure Plane)), 0 < z.1 →
    dot (slope z j) u ≠ dot (slope z k) v
  exact (Measure.ae_prod_iff_ae_ae hmeas).2 (ae_of_all _ hpairs)

private theorem lattice_y_pos : ∀ᵐ z ∂latticeMeasure, 0 < z.1 := by
  have hmeas : MeasurableSet domain := by
    unfold domain
    have hx : Measurable fun z : Coordinates => |z.2.1| := by fun_prop
    have hxy : Measurable fun z : Coordinates => z.2.1 ^ 2 + z.1 ^ 2 := by fun_prop
    have ht : Measurable fun z : Coordinates => z.2.2 := by fun_prop
    exact (measurableSet_le hx measurable_const).inter <|
      (measurableSet_lt measurable_const measurable_fst).inter <|
        (measurableSet_le measurable_const hxy).inter (measurableSet_le measurable_const ht)
  unfold latticeMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem hmeas).mono fun _ h => h.2.1)

private theorem tropical_unique_ae {p : Plane} (hp : inTriangle p) :
    ∀ᵐ z ∂latticeMeasure,
      ∀ j k : Index, j ≠ k → support (slope z j) p ≠ support (slope z k) p := by
  have ac : latticeMeasure ≪ (volume : Measure Coordinates) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro k
  by_cases hjk : j = k
  · exact Filter.Eventually.of_forall fun _ h => (h hjk).elim
  have hall : ∀ᵐ z ∂latticeMeasure, ∀ i l : Fin 3, 0 < z.1 →
      dot (slope z j) (p - vertices i) ≠ dot (slope z k) (p - vertices l) := by
    simp only [ae_all_iff]
    exact fun i l => ac.ae_le (different_vertex_values_ae hp hjk i l)
  filter_upwards [hall, lattice_y_pos] with z hz hy _ he
  obtain ⟨i, hi⟩ := support_at_vertex (slope z j) p
  obtain ⟨l, hl⟩ := support_at_vertex (slope z k) p
  exact hz i l hy (hi.symm.trans (he.trans hl))

private theorem mass_one (p : Plane) :
    mass triangle 1 p = ∫⁻ z, ENNReal.ofReal (tropical triangle z p) ∂latticeMeasure := by
  simp [mass]

private theorem average_one (p : Plane) :
    average triangle 1 p = ∫ z, tropical triangle z p ∂latticeMeasure := by
  simp only [average, one_div, inv_one, Real.rpow_one, mass_one]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => tropical_nonneg z p)
    (tropical_measurable p).aestronglyMeasurable).symm

private theorem tropical_integrable {p : Plane} (h : mass triangle 1 p ≠ ∞) :
    Integrable (fun z => tropical triangle z p) latticeMeasure := by
  refine ⟨(tropical_measurable p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => tropical_nonneg z p), ← mass_one]
  exact lt_top_iff_ne_top.mpr h

private noncomputable def defect (p : Plane) (s : ℝ) (z : Coordinates) : ℝ :=
  ((tropical triangle z p - tropical triangle z (walk p s)) +
    (tropical triangle z p - tropical triangle z (walk p (-s)))) / s

/-- Almost every tropical distance is affine near the point along this line.
The symmetric second difference divided by the displacement tends to zero
under the integral. Coercivity gives an integrable bound in terms of the
tropical distance at the point itself. -/
private theorem defect_integral_limit {p : Plane} (hp : inTriangle p)
    (hfinite : mass triangle 1 p ≠ ∞) :
    Tendsto (fun s => ∫ z, defect p s z ∂latticeMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hp₁, hp₂, hp₃⟩ := radius_exists hp
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), |s| < r/2 :=
    (eventually_abs_lt (show 0 < r/2 by positivity)).filter_mono nhdsWithin_le_nhds
  have hpint := tropical_integrable hfinite
  have hlim : Tendsto (fun s => ∫ z, defect p s z ∂latticeMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _z : Coordinates, (0 : ℝ) ∂latticeMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 / r * tropical triangle z p)
    · exact Filter.Eventually.of_forall fun s =>
        (((tropical_measurable p).sub (tropical_measurable (walk p s))).add
          ((tropical_measurable p).sub (tropical_measurable (walk p (-s)))) |>.div
            measurable_const).aestronglyMeasurable
    · filter_upwards [hnear, self_mem_nhdsWithin] with s hsr (hs : s ∈ Ioi 0)
      have hs0 : 0 < s := hs
      filter_upwards [lattice_y_pos] with z hz
      have h₁ := tropical_shift_bound hz hr hp₁ hp₂ hp₃ hsr
      have h₂ := tropical_shift_bound hz hr hp₁ hp₂ hp₃ (s := -s) (by simpa using hsr)
      rw [abs_of_pos hs0] at h₁
      rw [abs_neg, abs_of_pos hs0] at h₂
      rw [Real.norm_eq_abs, defect, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      refine (abs_add_le ..).trans ?_
      rw [abs_sub_comm (tropical triangle z p), abs_sub_comm (tropical triangle z p)]
      calc
        _ ≤ s/r * tropical triangle z p + s/r * tropical triangle z p := add_le_add h₁ h₂
        _ = _ := by ring
    · exact hpint.const_mul _
    · filter_upwards [lattice_y_pos, tropical_unique_ae hp] with z hz huniq
      obtain ⟨a, ha⟩ := local_affine hz hp huniq
      have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
        simpa [ContinuousAt] using (continuous_neg.continuousAt (x := (0 : ℝ)))
      have he : (fun s => defect p s z) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
        filter_upwards [ha, hn.eventually ha] with s h₁ h₂
        unfold defect
        simp only [h₁, h₂]
        rw [show tropical triangle z p - (tropical triangle z p + s * a) +
            (tropical triangle z p - (tropical triangle z p + -s * a)) = 0 by ring, zero_div]
      exact (tendsto_const_nhds.congr' he.symm).mono_left nhdsWithin_le_nhds
  simpa using hlim

private theorem walk_mem_triangle {p : Plane} {r s : ℝ}
    (hr : 0 < r) (hp₁ : r ≤ p.1) (hp₂ : r ≤ p.2) (hp₃ : p.1 + p.2 + r ≤ 1)
    (hs : |s| < r) : walk p s ∈ triangle :=
  interior_subset ((mem_interior_iff _).mpr (walk_inTriangle hp₁ hp₂ hp₃ hr hs))

private theorem average_deficit_limit {p : Plane} (hp : inTriangle p)
    (hfinite : mass triangle 1 p ≠ ∞)
    (hmax : ∀ q ∈ triangle, mass triangle 1 q ≤ mass triangle 1 p) :
    Tendsto (fun s => (average triangle 1 p - average triangle 1 (walk p s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hp₁, hp₂, hp₃⟩ := radius_exists hp
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), |s| < r :=
    (eventually_abs_lt hr).filter_mono nhdsWithin_le_nhds
  have hintegral := defect_integral_limit hp hfinite
  apply squeeze_zero' _ _ hintegral
  · filter_upwards [hnear, self_mem_nhdsWithin] with s hs (hs₀ : s ∈ Ioi 0)
    have hm := hmax _ (walk_mem_triangle hr hp₁ hp₂ hp₃ hs)
    rw [average, average]
    simp only [one_div, inv_one, Real.rpow_one]
    exact div_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hfinite hm)) hs₀.le
  · filter_upwards [hnear, self_mem_nhdsWithin] with s hs (hs₀ : s ∈ Ioi 0)
    have hm₁ := hmax _ (walk_mem_triangle hr hp₁ hp₂ hp₃ hs)
    have hm₂ := hmax _ (walk_mem_triangle hr hp₁ hp₂ hp₃ (s := -s) (by simpa using hs))
    have hf₁ := tropical_integrable (ne_top_of_le_ne_top hfinite hm₁)
    have hf₂ := tropical_integrable (ne_top_of_le_ne_top hfinite hm₂)
    have hfp := tropical_integrable hfinite
    have hh : average triangle 1 (walk p (-s)) ≤ average triangle 1 p := by
      simpa [average] using ENNReal.toReal_mono hfinite hm₂
    simp only [defect, div_eq_mul_inv, integral_mul_const]
    rw [show (∫ z, (tropical triangle z p - tropical triangle z (walk p s)) +
          (tropical triangle z p - tropical triangle z (walk p (-s))) ∂latticeMeasure) =
        (average triangle 1 p - average triangle 1 (walk p s)) +
          (average triangle 1 p - average triangle 1 (walk p (-s))) by
      simp only [average_one]
      calc
        _ = _ := integral_add (hfp.sub hf₁) (hfp.sub hf₂)
        _ = _ := congrArg₂ (· + ·) (integral_sub hfp hf₁) (integral_sub hfp hf₂)]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hs₀.le)
    linarith


private theorem ellipse_first_bounded {E : Set Plane} (hE : IsEllipse E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ E, y.1 ≤ B := by
  obtain ⟨c, a, b, _, rfl⟩ := hE
  refine ⟨|c.1| + |a.1| + |b.1|, by positivity, ?_⟩
  rintro _ ⟨v, (hv : v.1 ^ 2 + v.2 ^ 2 = 1), rfl⟩
  have h₁ : |v.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg v.2, sq_nonneg (v.1+1), sq_nonneg (v.1-1)]
  have h₂ : |v.2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg v.1, sq_nonneg (v.2+1), sq_nonneg (v.2-1)]
  change c.1 + v.1*a.1 + v.2*b.1 ≤ _
  have hA : v.1 * a.1 ≤ |a.1| := by
    calc
      _ ≤ |v.1 * a.1| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h₁
  have hB : v.2 * b.1 ≤ |b.1| := by
    calc
      _ ≤ |v.2 * b.1| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h₂
  linarith [le_abs_self c.1]

private theorem boundary_zero {p : Plane} (hp : p ∉ interior triangle) :
    average triangle 1 p = 0 := by
  simp [average, mass, tropical, hp]

/-- For the triangle at h = 1 the deficit is smaller than first order at a
unique maximizer. The horizontal points on the corresponding levels therefore
escape every bounded set after the stipulated rescaling. -/
private theorem disprove : ¬ (type_of% @OMA.S_arxiv_2512_21154.main) := by
  intro H
  obtain ⟨p, hp, hf, hm, hu, E, he, hlimit⟩ :=
    H triangle 1 triangle_isCompact triangle_convex interior_triangle_nonempty zero_lt_one
  have hpi : inTriangle p := by
    rw [← mem_interior_iff]
    by_contra h
    have h₀ : (0 : Plane) ∉ interior triangle := by rw [mem_interior_iff]; simp [inTriangle]
    have h₁ : ((1,0) : Plane) ∉ interior triangle := by rw [mem_interior_iff]; simp [inTriangle]
    have hp₀ : (0 : Plane) = p := hu 0 (by norm_num [triangle])
      ((boundary_zero h₀).trans (boundary_zero h).symm)
    have hp₁ : ((1,0) : Plane) = p := hu (1,0) (by norm_num [triangle])
      ((boundary_zero h₁).trans (boundary_zero h).symm)
    have H := congrArg Prod.fst (hp₀.trans hp₁.symm)
    norm_num at H
  obtain ⟨B, hB, hBd⟩ := ellipse_first_bounded he
  obtain ⟨r, hr, hp₁, hp₂, hp₃⟩ := radius_exists hpi
  let m := average triangle 1 p
  let t := fun s => average triangle 1 (walk p s)
  let a := fun s => (m - t s) / s
  let R := B + |p.1| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := average_deficit_limit hpi hf hm
  have hk : ∀ᶠ (s : ℝ) in 𝓝[>] 0, 0 < s ∧ walk p s ∈ triangle := by
    filter_upwards [(eventually_abs_lt hr).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs (hs₀ : s ∈ Ioi 0)
    exact ⟨hs₀, walk_mem_triangle hr hp₁ hp₂ hp₃ hs⟩
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), t s < m := by
    filter_upwards [hk] with s ⟨hs, hq⟩
    have hle : t s ≤ m := by
      simpa [m, t, average] using ENNReal.toReal_mono hf (hm _ hq)
    apply hle.lt_of_ne
    intro h
    have hw := congrArg Prod.fst (hu _ hq h)
    change p.1 + s = p.1 at hw
    linarith
  have hrep : t =ᶠ[𝓝[>] (0 : ℝ)] fun s => m - s * a s := by
    filter_upwards [hk] with s ⟨hs, _⟩
    simp only [a]
    field_simp
    ring
  have ht : Tendsto t (𝓝[>] (0 : ℝ)) (𝓝[<] m) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hlt⟩
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl := tendsto_const_nhds (x := m) |>.sub (hid.mul ha)
    simpa using hl.congr' hrep.symm
  have hhaus := hlimit.comp ht
  have hsmall := (tendsto_order.mp hhaus).2 (1 : ℝ≥0∞) one_pos
  have ha_small := (tendsto_order.mp ha).2 (1 / R) (one_div_pos.mpr hR)
  obtain ⟨s, ⟨hs, hsq⟩, htm, hdist, hratio⟩ :=
    (hk.and (hlt.and (hsmall.and ha_small))).exists
  let q : Plane := (m - t s)⁻¹ • (walk p s - p) + p
  have hq : q ∈ rescaledLevel triangle 1 p m (t s) :=
    ⟨walk p s, ⟨hsq, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyq⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hq hdist
  have hyq' : dist q y < 1 := by
    rw [edist_dist, ← ENNReal.ofReal_one] at hyq
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hyq
  have hcoord : |q.1 - y.1| < 1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hyq'
    exact hyq'.1
  have hqupper : q.1 < B + 1 := by
    linarith [(abs_lt.mp hcoord).2, hBd y hy]
  have hlarge : R < s / (m - t s) := by
    have hh : 0 < m - t s := sub_pos.mpr htm
    change (m-t s) / s < 1 / R at hratio
    have h := (div_lt_div_iff₀ hs hR).mp hratio
    exact (lt_div_iff₀ hh).2 (by simpa [mul_comm] using h)
  have hq₁ : q.1 = s / (m - t s) + p.1 := by
    simp [q, walk, div_eq_mul_inv, mul_comm]
  rw [hq₁] at hqupper
  dsimp [R] at hlarge
  linarith [neg_abs_le p.1]

end OMA.S_arxiv_2512_21154

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_21154.main) :=
  OMA.S_arxiv_2512_21154.disprove
