import OMAStatements.S_mo_511701

namespace OMA.P_mo_511701

open OMA.S_mo_511701

/-- A tripod formed by gluing three copies of `[0, 1]` at `0`. -/
structure Tripod where
  leg : Fin 3
  coord : ℝ
  nonneg : 0 ≤ coord
  le_one : coord ≤ 1
  zero_leg : coord = 0 → leg = 0

namespace Tripod

lemma ext {p q : Tripod} (hl : p.leg = q.leg) (hc : p.coord = q.coord) : p = q := by
  cases p; cases q; simp_all

def origin : Tripod :=
  ⟨0, 0, le_rfl, zero_le_one, fun _ => rfl⟩

noncomputable def pt (i : Fin 3) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Tripod :=
  if h : x = 0 then origin else ⟨i, x, hx0, hx1, fun hx => absurd hx h⟩

@[simp]
lemma pt_coord (i : Fin 3) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (pt i x hx0 hx1).coord = x := by
  by_cases h : x = 0
  · simp [pt, h, origin]
  · simp [pt, h]

lemma pt_leg {i : Fin 3} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hx : x ≠ 0) :
    (pt i x hx0 hx1).leg = i := by
  simp [pt, hx]

@[simp]
lemma pt_zero (i : Fin 3) (hx0 : 0 ≤ (0 : ℝ)) (hx1 : (0 : ℝ) ≤ 1) :
    pt i 0 hx0 hx1 = origin := by
  simp [pt]

lemma pt_self (p : Tripod) : pt p.leg p.coord p.nonneg p.le_one = p := by
  by_cases h : p.coord = 0
  · simp only [pt, h, ↓reduceDIte]
    exact Tripod.ext (p.zero_leg h).symm h.symm
  · simp only [pt, h, ↓reduceDIte]

noncomputable def distFn (p q : Tripod) : ℝ :=
  if p.leg = q.leg then |p.coord - q.coord| else p.coord + q.coord

lemma distFn_self (p : Tripod) : distFn p p = 0 := by
  simp [distFn]

lemma distFn_comm (p q : Tripod) : distFn p q = distFn q p := by
  simp only [distFn]
  by_cases h : p.leg = q.leg
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (Ne.symm h), add_comm]

lemma eq_of_distFn_eq_zero {p q : Tripod} (h : distFn p q = 0) : p = q := by
  simp only [distFn] at h
  by_cases hl : p.leg = q.leg
  · simp only [hl, ↓reduceIte, abs_eq_zero, sub_eq_zero] at h
    exact Tripod.ext hl h
  · simp only [hl, ↓reduceIte] at h
    have hp : p.coord = 0 := by linarith [p.nonneg, q.nonneg]
    have hq : q.coord = 0 := by linarith [p.nonneg, q.nonneg]
    exact absurd (p.zero_leg hp |>.trans (q.zero_leg hq).symm) hl

lemma distFn_triangle (p q r : Tripod) : distFn p r ≤ distFn p q + distFn q r := by
  simp only [distFn]
  by_cases hpq : p.leg = q.leg <;> by_cases hqr : q.leg = r.leg <;> by_cases hpr : p.leg = r.leg
  · simp [hpq, hqr, abs_sub_le]
  · exact absurd (hpq.trans hqr) hpr
  · exact absurd (hpq.symm.trans hpr) hqr
  · rw [if_pos hpq, if_neg hqr, if_neg hpr]
    linarith [le_abs_self (p.coord - q.coord), q.nonneg]
  · exact absurd (hpr.trans hqr.symm) hpq
  · rw [if_neg hpq, if_pos hqr, if_neg hpr]
    linarith [le_abs_self (r.coord - q.coord), abs_sub_comm q.coord r.coord, q.nonneg]
  · rw [if_neg hpq, if_neg hqr, if_pos hpr]
    have h := abs_sub_le p.coord 0 r.coord
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg p.nonneg, abs_of_nonneg r.nonneg] at h
    linarith [q.nonneg]
  · rw [if_neg hpq, if_neg hqr, if_neg hpr]
    linarith [q.nonneg]

noncomputable instance : MetricSpace Tripod where
  dist := distFn
  dist_self := distFn_self
  dist_comm := distFn_comm
  dist_triangle := distFn_triangle
  eq_of_dist_eq_zero := eq_of_distFn_eq_zero
  edist_dist _ _ := rfl

lemma dist_eq (p q : Tripod) :
    dist p q = if p.leg = q.leg then |p.coord - q.coord| else p.coord + q.coord := rfl

@[simp]
lemma dist_origin (p : Tripod) : dist origin p = p.coord := by
  rw [dist_eq]
  by_cases h : origin.leg = p.leg
  · rw [if_pos h, origin, zero_sub, abs_neg, abs_of_nonneg p.nonneg]
  · rw [if_neg h, origin, zero_add]

lemma dist_pt_same (i : Fin 3) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dist (pt i x hx0 hx1) (pt i y hy0 hy1) = |x - y| := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx hy; simp
  · subst hx; simp [dist_origin, abs_of_nonneg hy0]
  · subst hy; simp [dist_comm, dist_origin, abs_of_nonneg hx0]
  · rw [dist_eq]
    simp [pt_leg hx0 hx1 hx, pt_leg hy0 hy1 hy]

lemma dist_pt_diff {i j : Fin 3} (hij : i ≠ j) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dist (pt i x hx0 hx1) (pt j y hy0 hy1) = x + y := by
  by_cases hx : x = 0
  · subst hx; simp [dist_origin]
  · by_cases hy : y = 0
    · subst hy; simp [dist_comm, dist_origin]
    · rw [dist_eq]
      simp [pt_leg hx0 hx1 hx, pt_leg hy0 hy1 hy, hij]

instance : CompactSpace Tripod := by
  let f : Fin 3 × Set.Icc (0 : ℝ) 1 → Tripod := fun p => pt p.1 p.2.1 p.2.2.1 p.2.2.2
  have hf_cont : Continuous f := by
    rw [continuous_prod_of_discrete_left]
    intro i
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    show dist (pt i y.1 y.2.1 y.2.2) (pt i x.1 x.2.1 x.2.2) < ε
    rw [dist_pt_same]
    exact hy
  have hf_surj : Function.Surjective f := fun p =>
    ⟨⟨p.leg, ⟨p.coord, p.nonneg, p.le_one⟩⟩, p.pt_self⟩
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  exact isCompact_range hf_cont

noncomputable def geoFun (x y : Tripod) (t : unitInterval) : Tripod :=
  if h : x.leg = y.leg then
    pt x.leg ((1 - (t : ℝ)) * x.coord + (t : ℝ) * y.coord)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) x.nonneg) (mul_nonneg t.2.1 y.nonneg))
      (by
        have h1 : (1 - (t : ℝ)) * x.coord ≤ (1 - (t : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left x.le_one (sub_nonneg.mpr t.2.2)
        have h2 : (t : ℝ) * y.coord ≤ (t : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left y.le_one t.2.1
        linarith)
  else
    let s := (t : ℝ) * (x.coord + y.coord)
    if hs : s ≤ x.coord then
      pt x.leg (x.coord - s) (sub_nonneg.mpr hs)
        (by linarith [mul_nonneg t.2.1 (add_nonneg x.nonneg y.nonneg), x.le_one])
    else
      pt y.leg (s - x.coord) (sub_nonneg.mpr (le_of_not_ge hs))
        (by
          have hsle : s ≤ x.coord + y.coord := by
            calc s = (t : ℝ) * (x.coord + y.coord) := rfl
              _ ≤ 1 * (x.coord + y.coord) :=
                mul_le_mul_of_nonneg_right t.2.2 (add_nonneg x.nonneg y.nonneg)
              _ = x.coord + y.coord := one_mul _
          linarith [y.le_one])

lemma geoFun_dist (x y : Tripod) (s t : unitInterval) :
    dist (geoFun x y s) (geoFun x y t) = |(s : ℝ) - (t : ℝ)| * dist x y := by
  by_cases hl : x.leg = y.leg
  · simp only [geoFun, hl, ↓reduceDIte, dist_pt_same]
    rw [dist_eq, if_pos hl]
    have hEq : ((1 - (s : ℝ)) * x.coord + (s : ℝ) * y.coord) -
        ((1 - (t : ℝ)) * x.coord + (t : ℝ) * y.coord) =
        ((s : ℝ) - (t : ℝ)) * (y.coord - x.coord) := by ring
    rw [hEq, abs_mul, abs_sub_comm y.coord x.coord]
  · have hd : dist x y = x.coord + y.coord := by rw [dist_eq, if_neg hl]
    rw [hd]
    have hnn : 0 ≤ x.coord + y.coord := add_nonneg x.nonneg y.nonneg
    simp only [geoFun, hl, ↓reduceDIte]
    by_cases hs : (s : ℝ) * (x.coord + y.coord) ≤ x.coord <;>
      by_cases ht : (t : ℝ) * (x.coord + y.coord) ≤ x.coord
    · simp only [hs, ht, ↓reduceDIte, dist_pt_same]
      have hEq : (x.coord - (s : ℝ) * (x.coord + y.coord)) -
          (x.coord - (t : ℝ) * (x.coord + y.coord)) =
          -(((s : ℝ) - (t : ℝ)) * (x.coord + y.coord)) := by ring
      rw [hEq, abs_neg, abs_mul, abs_of_nonneg hnn]
    · simp only [hs, ht, ↓reduceDIte, dist_pt_diff hl]
      have hlt : (s : ℝ) * (x.coord + y.coord) < (t : ℝ) * (x.coord + y.coord) :=
        lt_of_le_of_lt hs (lt_of_not_ge ht)
      have hst : (s : ℝ) ≤ (t : ℝ) := by nlinarith [hnn]
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    · simp only [hs, ht, ↓reduceDIte, dist_pt_diff (Ne.symm hl)]
      have hlt : (t : ℝ) * (x.coord + y.coord) < (s : ℝ) * (x.coord + y.coord) :=
        lt_of_le_of_lt ht (lt_of_not_ge hs)
      have hts : (t : ℝ) ≤ (s : ℝ) := by nlinarith [hnn]
      rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      ring
    · simp only [hs, ht, ↓reduceDIte, dist_pt_same]
      have hEq : ((s : ℝ) * (x.coord + y.coord) - x.coord) -
          ((t : ℝ) * (x.coord + y.coord) - x.coord) =
          ((s : ℝ) - (t : ℝ)) * (x.coord + y.coord) := by ring
      rw [hEq, abs_mul, abs_of_nonneg hnn]

lemma sum_sub_telescope :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_telescope m (fun j => f j.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have h2 : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f ⟨m, by omega⟩ - f 0 := ih
    rw [h2]
    have hfc : (Fin.last m).castSucc = ⟨m, by omega⟩ := rfl
    have hfs : (Fin.last m).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [hfc, hfs]
    ring

lemma tripod_isLengthSpace : IsLengthSpace Tripod := by
  intro x y ε hε
  by_cases hxy : x = y
  · subst hxy
    refine ⟨Path.refl x, fun n t _ _ _ => ?_⟩
    simp [hε]
  · have hdpos : 0 < dist x y := dist_pos.mpr hxy
    have hcont : Continuous (geoFun x y) := by
      rw [Metric.continuous_iff]
      intro t η hη
      refine ⟨η / dist x y, div_pos hη hdpos, fun s hs => ?_⟩
      rw [geoFun_dist]
      calc |(s : ℝ) - (t : ℝ)| * dist x y < (η / dist x y) * dist x y :=
            mul_lt_mul_of_pos_right hs hdpos
        _ = η := div_mul_cancel₀ η hdpos.ne'
    have h0 : geoFun x y 0 = x := by
      by_cases hl : x.leg = y.leg
      · simp only [geoFun, hl, ↓reduceDIte, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul,
          add_zero]
        rw [← hl]
        exact x.pt_self
      · simp [geoFun, hl, x.nonneg, pt_self]
    have h1 : geoFun x y 1 = y := by
      by_cases hl : x.leg = y.leg
      · simp only [geoFun, hl, ↓reduceDIte, Set.Icc.coe_one, sub_self, zero_mul, zero_add,
          one_mul]
        exact y.pt_self
      · simp only [geoFun, hl, ↓reduceDIte, Set.Icc.coe_one, one_mul]
        by_cases hy : y.coord = 0
        · have hs : x.coord + y.coord ≤ x.coord := by linarith
          rw [dif_pos hs]
          have hsub : x.coord - (x.coord + y.coord) = 0 := by linarith
          simp only [hsub, pt_zero]
          exact Tripod.ext (y.zero_leg hy).symm hy.symm
        · have hs : ¬ (x.coord + y.coord ≤ x.coord) := by
            linarith [lt_of_le_of_ne y.nonneg (Ne.symm hy)]
          rw [dif_neg hs]
          have hEq : x.coord + y.coord - x.coord = y.coord := by ring
          simp only [hEq, pt_self]
    refine ⟨⟨⟨geoFun x y, hcont⟩, h0, h1⟩, fun n t ht0 ht1 hmono => ?_⟩
    simp only [Path.coe_mk_mk]
    have hterm : ∀ i : Fin n,
        dist (geoFun x y (t i.castSucc)) (geoFun x y (t i.succ)) =
          ((t i.succ : ℝ) - (t i.castSucc : ℝ)) * dist x y := by
      intro i
      rw [geoFun_dist, abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (hmono (Fin.castSucc_le_succ i))))]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [sum_sub_telescope n (fun i => (t i : ℝ)), ht1, ht0]
    simp [hε]

lemma geodesic_origin {γ : ℝ → Tripod} {L : ℝ} (hγ : IsUnitSpeedGeodesic γ L)
    (h0 : γ 0 = origin) :
    ∃ i : Fin 3, ∀ s ∈ Set.Ioo 0 L, (γ s).leg = i ∧ (γ s).coord = s := by
  refine ⟨(γ (L / 2)).leg, fun s hs => ?_⟩
  have hsIcc : s ∈ Set.Icc 0 L := ⟨hs.1.le, hs.2.le⟩
  have hmidIcc : L / 2 ∈ Set.Icc 0 L := ⟨by linarith [hγ.1], by linarith [hγ.1]⟩
  have h0Icc : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hγ.1.le⟩
  have hcs : (γ s).coord = s := by
    have hd := hγ.2 0 h0Icc s hsIcc
    rw [h0, dist_origin, zero_sub, abs_neg, abs_of_nonneg hs.1.le] at hd
    exact hd
  have hcm : (γ (L / 2)).coord = L / 2 := by
    have hd := hγ.2 0 h0Icc (L / 2) hmidIcc
    rw [h0, dist_origin, zero_sub, abs_neg, abs_of_nonneg (by linarith [hγ.1])] at hd
    exact hd
  refine ⟨?_, hcs⟩
  by_contra hne
  have hd := hγ.2 s hsIcc (L / 2) hmidIcc
  rw [dist_eq, if_neg hne, hcs, hcm] at hd
  have : |s - L / 2| < s + L / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hγ.1]
  linarith

lemma geodesic_nonzero {p : Tripod} (hp : p ≠ origin) {γ : ℝ → Tripod} {L : ℝ}
    (hγ : IsUnitSpeedGeodesic γ L) (h0 : γ 0 = p) :
    ∃ up : Bool, ∀ s ∈ Set.Ioo 0 (min p.coord L),
      (γ s).leg = p.leg ∧ (γ s).coord = if up then p.coord + s else p.coord - s := by
  have hppos : 0 < p.coord := by
    by_contra hle
    have hc : p.coord = 0 := le_antisymm (not_lt.mp hle) p.nonneg
    exact hp (Tripod.ext (p.zero_leg hc) hc)
  let ε₁ := min p.coord L
  have hε₁ : 0 < ε₁ := lt_min hppos hγ.1
  have hleg_coord : ∀ s ∈ Set.Ioo 0 ε₁,
      (γ s).leg = p.leg ∧ ((γ s).coord = p.coord + s ∨ (γ s).coord = p.coord - s) := by
    intro s hs
    have hsL : s ∈ Set.Icc 0 L := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    have h0L : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hγ.1.le⟩
    have hd := hγ.2 0 h0L s hsL
    rw [h0, zero_sub, abs_neg, abs_of_nonneg hs.1.le] at hd
    have hsp : s < p.coord := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hleg : (γ s).leg = p.leg := by
      by_contra hne
      rw [dist_eq, if_neg (Ne.symm hne)] at hd
      linarith [(γ s).nonneg]
    refine ⟨hleg, ?_⟩
    rw [dist_eq, if_pos hleg.symm] at hd
    rcases abs_eq (by linarith [hs.1] : 0 ≤ s) |>.mp hd with h | h
    · right; linarith
    · left; linarith
  set s₀ := ε₁ / 2
  have hs₀ : s₀ ∈ Set.Ioo 0 ε₁ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let up : Bool := decide ((γ s₀).coord = p.coord + s₀)
  refine ⟨up, fun s hs => ?_⟩
  have hsc := hleg_coord s hs
  have hs₀c := hleg_coord s₀ hs₀
  refine ⟨hsc.1, ?_⟩
  have hsL : s ∈ Set.Icc 0 L := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
  have hs₀L : s₀ ∈ Set.Icc 0 L := ⟨hs₀.1.le, hs₀.2.le.trans (min_le_right _ _)⟩
  have hdd := hγ.2 s hsL s₀ hs₀L
  rw [dist_eq, if_pos (hsc.1.trans hs₀c.1.symm)] at hdd
  by_cases hup : (γ s₀).coord = p.coord + s₀
  · simp only [up, hup, decide_true, ↓reduceIte]
    rcases hsc.2 with h | h
    · exact h
    · exfalso
      rw [h, hup] at hdd
      have heq : p.coord - s - (p.coord + s₀) = -(s + s₀) := by ring
      rw [heq, abs_neg, abs_of_pos (by linarith [hs.1, hs₀.1])] at hdd
      have hlt : |s - s₀| < s + s₀ := by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs₀.1]
      linarith
  · simp only [up, hup, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hs₀_sub : (γ s₀).coord = p.coord - s₀ := by
      rcases hs₀c.2 with h | h
      · exact absurd h hup
      · exact h
    rcases hsc.2 with h | h
    · exfalso
      rw [h, hs₀_sub] at hdd
      have heq : p.coord + s - (p.coord - s₀) = s + s₀ := by ring
      rw [heq, abs_of_pos (by linarith [hs.1, hs₀.1])] at hdd
      have hlt : |s - s₀| < s + s₀ := by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs₀.1]
      linarith
    · exact h

lemma comparisonAngle_zero_same {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    comparisonAngle 0 s t |s - t| = 0 := by
  simp only [comparisonAngle, ↓reduceIte, sq_abs]
  have h1 : (s ^ 2 + t ^ 2 - (s - t) ^ 2) / (2 * s * t) = 1 := by
    field_simp
    ring
  rw [h1, Real.arccos_one]

lemma comparisonAngle_zero_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    comparisonAngle 0 s t (s + t) = Real.pi := by
  simp only [comparisonAngle, ↓reduceIte]
  have h1 : (s ^ 2 + t ^ 2 - (s + t) ^ 2) / (2 * s * t) = -1 := by
    field_simp
    ring
  rw [h1, Real.arccos_neg_one]

lemma tripod_angle_and_pointwise (p : Tripod) (γ₁ γ₂ : ℝ → Tripod) (L₁ L₂ : ℝ)
    (hγ₁ : IsUnitSpeedGeodesic γ₁ L₁) (hγ₂ : IsUnitSpeedGeodesic γ₂ L₂)
    (h0₁ : γ₁ 0 = p) (h0₂ : γ₂ 0 = p) :
    ∃ θ, HasAlexandrovAngle p γ₁ γ₂ θ ∧
      ∃ ε₀ > 0, ∀ s ∈ Set.Ioo 0 (min ε₀ L₁), ∀ t ∈ Set.Ioo 0 (min ε₀ L₂),
        comparisonAngle 0 s t (dist (γ₁ s) (γ₂ t)) ≤ θ := by
  by_cases hp : p = origin
  · subst hp
    obtain ⟨i₁, hi₁⟩ := geodesic_origin hγ₁ h0₁
    obtain ⟨i₂, hi₂⟩ := geodesic_origin hγ₂ h0₂
    let ε₀ := min L₁ L₂
    have hε₀ : 0 < ε₀ := lt_min hγ₁.1 hγ₂.1
    by_cases hij : i₁ = i₂
    · refine ⟨0, ?_, ε₀, hε₀, fun s hs t ht => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₀) (Ioo_mem_nhdsGT hε₀)] with ⟨s, t⟩ hst
        have hs' : s ∈ Set.Ioo 0 L₁ := ⟨hst.1.1, hst.1.2.trans_le (min_le_left _ _)⟩
        have ht' : t ∈ Set.Ioo 0 L₂ := ⟨hst.2.1, hst.2.2.trans_le (min_le_right _ _)⟩
        rw [dist_eq, if_pos ((hi₁ s hs').1.trans (hij.trans (hi₂ t ht').1.symm)),
          (hi₁ s hs').2, (hi₂ t ht').2, comparisonAngle_zero_same hst.1.1 hst.2.1]
      · have hs' : s ∈ Set.Ioo 0 L₁ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
        have ht' : t ∈ Set.Ioo 0 L₂ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        rw [dist_eq, if_pos ((hi₁ s hs').1.trans (hij.trans (hi₂ t ht').1.symm)),
          (hi₁ s hs').2, (hi₂ t ht').2, comparisonAngle_zero_same hs.1 ht.1]
    · refine ⟨Real.pi, ?_, ε₀, hε₀, fun s hs t ht => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₀) (Ioo_mem_nhdsGT hε₀)] with ⟨s, t⟩ hst
        have hs' : s ∈ Set.Ioo 0 L₁ := ⟨hst.1.1, hst.1.2.trans_le (min_le_left _ _)⟩
        have ht' : t ∈ Set.Ioo 0 L₂ := ⟨hst.2.1, hst.2.2.trans_le (min_le_right _ _)⟩
        have hne : (γ₁ s).leg ≠ (γ₂ t).leg := by rw [(hi₁ s hs').1, (hi₂ t ht').1]; exact hij
        rw [dist_eq, if_neg hne, (hi₁ s hs').2, (hi₂ t ht').2,
          comparisonAngle_zero_add hst.1.1 hst.2.1]
      · have hs' : s ∈ Set.Ioo 0 L₁ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
        have ht' : t ∈ Set.Ioo 0 L₂ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        have hne : (γ₁ s).leg ≠ (γ₂ t).leg := by rw [(hi₁ s hs').1, (hi₂ t ht').1]; exact hij
        rw [dist_eq, if_neg hne, (hi₁ s hs').2, (hi₂ t ht').2,
          comparisonAngle_zero_add hs.1 ht.1]
  · obtain ⟨up₁, hup₁⟩ := geodesic_nonzero hp hγ₁ h0₁
    obtain ⟨up₂, hup₂⟩ := geodesic_nonzero hp hγ₂ h0₂
    have hppos : 0 < p.coord := by
      by_contra hle
      have hc : p.coord = 0 := le_antisymm (not_lt.mp hle) p.nonneg
      exact hp (Tripod.ext (p.zero_leg hc) hc)
    let ε₀ := min p.coord (min L₁ L₂)
    have hε₀ : 0 < ε₀ := lt_min hppos (lt_min hγ₁.1 hγ₂.1)
    have hdist_same : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
        up₁ = up₂ → dist (γ₁ s) (γ₂ t) = |s - t| := by
      intro s hs t ht heq
      have hs' : s ∈ Set.Ioo 0 (min p.coord L₁) :=
        ⟨hs.1, hs.2.trans_le (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have ht' : t ∈ Set.Ioo 0 (min p.coord L₂) :=
        ⟨ht.1, ht.2.trans_le (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))⟩
      rw [dist_eq, if_pos ((hup₁ s hs').1.trans (hup₂ t ht').1.symm),
        (hup₁ s hs').2, (hup₂ t ht').2, heq]
      cases up₂ <;> simp [abs_sub_comm]
    have hdist_diff : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
        up₁ ≠ up₂ → dist (γ₁ s) (γ₂ t) = s + t := by
      intro s hs t ht hne
      have hs' : s ∈ Set.Ioo 0 (min p.coord L₁) :=
        ⟨hs.1, hs.2.trans_le (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have ht' : t ∈ Set.Ioo 0 (min p.coord L₂) :=
        ⟨ht.1, ht.2.trans_le (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))⟩
      rw [dist_eq, if_pos ((hup₁ s hs').1.trans (hup₂ t ht').1.symm),
        (hup₁ s hs').2, (hup₂ t ht').2]
      cases up₁ <;> cases up₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact absurd rfl hne
      · have : p.coord - s - (p.coord + t) = -(s + t) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith [hs.1, ht.1] : 0 < s + t)]
      · have : p.coord + s - (p.coord - t) = s + t := by ring
        rw [this, abs_of_pos (by linarith [hs.1, ht.1] : 0 < s + t)]
      · exact absurd rfl hne
    by_cases heq : up₁ = up₂
    · refine ⟨0, ?_, ε₀, hε₀, fun s hs t ht => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₀) (Ioo_mem_nhdsGT hε₀)] with ⟨s, t⟩ hst
        rw [hdist_same s hst.1 t hst.2 heq, comparisonAngle_zero_same hst.1.1 hst.2.1]
      · have hs' : s ∈ Set.Ioo 0 ε₀ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
        have ht' : t ∈ Set.Ioo 0 ε₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        rw [hdist_same s hs' t ht' heq, comparisonAngle_zero_same hs.1 ht.1]
    · refine ⟨Real.pi, ?_, ε₀, hε₀, fun s hs t ht => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₀) (Ioo_mem_nhdsGT hε₀)] with ⟨s, t⟩ hst
        rw [hdist_diff s hst.1 t hst.2 heq, comparisonAngle_zero_add hst.1.1 hst.2.1]
      · have hs' : s ∈ Set.Ioo 0 ε₀ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
        have ht' : t ∈ Set.Ioo 0 ε₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        rw [hdist_diff s hs' t ht' heq, comparisonAngle_zero_add hs.1 ht.1]

noncomputable def branchGeo (i : Fin 3) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 8) (s : ℝ) : Tripod :=
  if _h1 : s ≤ δ then
    pt 0 (min 1 (max 0 (δ - s))) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
  else
    pt i (min 1 (max 0 (s - δ))) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

lemma branchGeo_geodesic {i : Fin 3} (hi : i ≠ 0) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    IsUnitSpeedGeodesic (branchGeo i δ hδ0 hδ1) (1 / 2) := by
  refine ⟨by norm_num, fun s hs t ht => ?_⟩
  have h1 : ∀ u ∈ Set.Icc 0 (1 / 2), ∀ v ∈ Set.Icc 0 (1 / 2), u ≤ δ → ¬ v ≤ δ →
      dist (branchGeo i δ hδ0 hδ1 u) (branchGeo i δ hδ0 hδ1 v) = |u - v| := by
    intro u hu v hv huδ hvδ
    simp only [branchGeo, huδ, hvδ, ↓reduceDIte]
    have hmu : min 1 (max 0 (δ - u)) = δ - u :=
      (min_eq_right (max_le (by norm_num) (by linarith [hu.1]))).trans (max_eq_right (by linarith))
    have hmv : min 1 (max 0 (v - δ)) = v - δ :=
      (min_eq_right (max_le (by norm_num) (by linarith [hv.2]))).trans (max_eq_right (by linarith))
    rw [dist_pt_diff hi.symm]
    simp only [hmu, hmv]
    rw [abs_of_nonpos (by linarith)]
    ring
  by_cases hsδ : s ≤ δ <;> by_cases htδ : t ≤ δ
  · simp only [branchGeo, hsδ, htδ, ↓reduceDIte]
    have hms : min 1 (max 0 (δ - s)) = δ - s :=
      (min_eq_right (max_le (by norm_num) (by linarith [hs.1]))).trans (max_eq_right (by linarith))
    have hmt : min 1 (max 0 (δ - t)) = δ - t :=
      (min_eq_right (max_le (by norm_num) (by linarith [ht.1]))).trans (max_eq_right (by linarith))
    rw [dist_pt_same]
    simp only [hms, hmt]
    rw [show (δ - s) - (δ - t) = -(s - t) by ring, abs_neg]
  · exact h1 s hs t ht hsδ htδ
  · rw [dist_comm, abs_sub_comm]
    exact h1 t ht s hs htδ hsδ
  · simp only [branchGeo, hsδ, htδ, ↓reduceDIte, dist_pt_same]
    have hms : min 1 (max 0 (s - δ)) = s - δ :=
      (min_eq_right (max_le (by norm_num) (by linarith [hs.2]))).trans (max_eq_right (by linarith))
    have hmt : min 1 (max 0 (t - δ)) = t - δ :=
      (min_eq_right (max_le (by norm_num) (by linarith [ht.2]))).trans (max_eq_right (by linarith))
    simp only [hms, hmt]
    rw [show (s - δ) - (t - δ) = s - t by ring]

lemma branchGeo_zero (i : Fin 3) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    branchGeo i δ hδ0 hδ1 0 = pt 0 δ hδ0.le (by linarith) := by
  simp only [branchGeo, hδ0.le, ↓reduceDIte, sub_zero]
  have hm : min 1 (max 0 δ) = δ := by
    rw [max_eq_right hδ0.le, min_eq_right (by linarith)]
  exact Tripod.ext (by simp [hm]) (by simp [hm])

lemma branchGeo_two_delta (i : Fin 3) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    branchGeo i δ hδ0 hδ1 (2 * δ) = pt i δ hδ0.le (by linarith) := by
  have hnot : ¬ (2 * δ ≤ δ) := by linarith
  simp only [branchGeo, hnot, ↓reduceDIte]
  have hm : min 1 (max 0 (2 * δ - δ)) = δ := by
    rw [show 2 * δ - δ = δ by ring, max_eq_right hδ0.le, min_eq_right (by linarith)]
  by_cases hi : i = 0
  · subst hi; exact Tripod.ext (by simp [hm]) (by simp [hm])
  · exact Tripod.ext (by simp [pt_leg, hm, hδ0.ne']) (by simp [hm])

lemma branchGeo_angle (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    HasAlexandrovAngle (pt 0 δ hδ0.le (by linarith))
      (branchGeo 1 δ hδ0 hδ1) (branchGeo 2 δ hδ0 hδ1) 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ0) (Ioo_mem_nhdsGT hδ0)] with ⟨s, t⟩ hst
  have hsδ : s ≤ δ := hst.1.2.le
  have htδ : t ≤ δ := hst.2.2.le
  simp only [branchGeo, hsδ, htδ, ↓reduceDIte]
  have hms : min 1 (max 0 (δ - s)) = δ - s :=
    (min_eq_right (max_le (by norm_num) (by linarith [hst.1.1]))).trans (max_eq_right (by linarith))
  have hmt : min 1 (max 0 (δ - t)) = δ - t :=
    (min_eq_right (max_le (by norm_num) (by linarith [hst.2.1]))).trans (max_eq_right (by linarith))
  rw [dist_pt_same]
  simp only [hms, hmt, show (δ - s) - (δ - t) = -(s - t) by ring, abs_neg,
    comparisonAngle_zero_same hst.1.1 hst.2.1]

end Tripod

end OMA.P_mo_511701

open OMA.S_mo_511701 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511701.main) := by
  intro hmain
  have hUnif := hmain 0 OMA.P_mo_511701.Tripod OMA.P_mo_511701.Tripod.tripod_isLengthSpace
    (fun p γ₁ γ₂ L₁ L₂ h₁ h₂ h0₁ h0₂ => by
      obtain ⟨θ, hθ, _⟩ :=
        OMA.P_mo_511701.Tripod.tripod_angle_and_pointwise p γ₁ γ₂ L₁ L₂ h₁ h₂ h0₁ h0₂
      exact ⟨θ, hθ⟩)
    (fun p γ₁ γ₂ L₁ L₂ θ h₁ h₂ h0₁ h0₂ hθ => by
      obtain ⟨θ₀, hθ₀, ε₀, hε₀, hcmp⟩ :=
        OMA.P_mo_511701.Tripod.tripod_angle_and_pointwise p γ₁ γ₂ L₁ L₂ h₁ h₂ h0₁ h0₂
      have heq : θ = θ₀ := tendsto_nhds_unique hθ hθ₀
      subst heq
      exact ⟨ε₀, hε₀, fun s hs t ht _ => hcmp s hs t ht⟩)
    OMA.P_mo_511701.Tripod.origin
  obtain ⟨r, hr, ε, hε, hball⟩ := hUnif
  let δ := min (r / 2) (min (ε / 4) (1 / 8))
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let p := OMA.P_mo_511701.Tripod.pt 0 δ hδ0.le (by linarith)
  have hp_ball : p ∈ Metric.ball OMA.P_mo_511701.Tripod.origin r := by
    rw [Metric.mem_ball, dist_comm, OMA.P_mo_511701.Tripod.dist_origin,
      OMA.P_mo_511701.Tripod.pt_coord]
    linarith
  have hcmp := hball p hp_ball
    (OMA.P_mo_511701.Tripod.branchGeo 1 δ hδ0 hδ1)
    (OMA.P_mo_511701.Tripod.branchGeo 2 δ hδ0 hδ1)
    (1 / 2) (1 / 2) 0
    (OMA.P_mo_511701.Tripod.branchGeo_geodesic (by decide) δ hδ0 hδ1)
    (OMA.P_mo_511701.Tripod.branchGeo_geodesic (by decide) δ hδ0 hδ1)
    (OMA.P_mo_511701.Tripod.branchGeo_zero 1 δ hδ0 hδ1)
    (OMA.P_mo_511701.Tripod.branchGeo_zero 2 δ hδ0 hδ1)
    (OMA.P_mo_511701.Tripod.branchGeo_angle δ hδ0 hδ1)
    (2 * δ) ⟨by linarith, lt_min (by linarith) (by linarith)⟩
    (2 * δ) ⟨by linarith, lt_min (by linarith) (by linarith)⟩
    (fun hk => absurd hk (by norm_num))
  rw [OMA.P_mo_511701.Tripod.branchGeo_two_delta,
    OMA.P_mo_511701.Tripod.branchGeo_two_delta,
    OMA.P_mo_511701.Tripod.dist_pt_diff (by decide)] at hcmp
  simp only [comparisonAngle, ↓reduceIte] at hcmp
  have harg : ((2 * δ) ^ 2 + (2 * δ) ^ 2 - (δ + δ) ^ 2) / (2 * (2 * δ) * (2 * δ)) = 1 / 2 := by
    field_simp
    ring
  rw [harg] at hcmp
  have harccos : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [harccos] at hcmp
  linarith [Real.pi_pos]
