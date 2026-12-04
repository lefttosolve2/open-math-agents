import OMAStatements.S_mo_500323

namespace OMA.X_mo_500323

open OMA.S_mo_500323 Real

lemma sinpos {θ : ℝ} (h : 0 < θ ∧ θ < π) : 0 < sin θ := sin_pos_of_pos_of_lt_pi h.1 h.2

noncomputable def fwd {Y : Type} : ConePt (SuspPt Y) → ℝ × ConePt Y
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid y α hα) r hr => (r * cos α, .pt y (r * sin α) (mul_pos hr (sinpos hα)))

lemma rho_pos {t s : ℝ} (hs : 0 < s) : 0 < √(t ^ 2 + s ^ 2) := sqrt_pos.2 (by positivity)

lemma ratio_lt {t s : ℝ} (hs : 0 < s) : t / √(t ^ 2 + s ^ 2) < 1 := by
  have hr := rho_pos (t := t) hs
  rw [div_lt_one hr]
  have : t ^ 2 < (√(t ^ 2 + s ^ 2)) ^ 2 := by rw [sq_sqrt (by positivity)]; nlinarith
  nlinarith [abs_lt_of_sq_lt_sq' this hr.le]

lemma ratio_gt {t s : ℝ} (hs : 0 < s) : -1 < t / √(t ^ 2 + s ^ 2) := by
  have hr := rho_pos (t := t) hs
  rw [lt_div_iff₀ hr]
  have : t ^ 2 < (√(t ^ 2 + s ^ 2)) ^ 2 := by rw [sq_sqrt (by positivity)]; nlinarith
  nlinarith [abs_lt_of_sq_lt_sq' this hr.le]

noncomputable def bwd {Y : Type} : ℝ × ConePt Y → ConePt (SuspPt Y)
  | (t, .apex) =>
      if h : 0 < t then .pt .north t h
      else if h' : t < 0 then .pt .south (-t) (by linarith) else .apex
  | (t, .pt y s hs) =>
      .pt (.mid y (arccos (t / √(t ^ 2 + s ^ 2)))
        ⟨arccos_pos.2 (ratio_lt hs), arccos_lt_pi.2 (ratio_gt hs)⟩) (√(t ^ 2 + s ^ 2)) (rho_pos hs)

lemma bwd_fwd {Y : Type} (p : ConePt (SuspPt Y)) : bwd (fwd p) = p := by
  rcases p with _ | ⟨_ | _ | ⟨y, α, hα⟩, r, hr⟩
  · simp [fwd, bwd]
  · simp [fwd, bwd, hr]
  · have : ¬ (0 < -r) := by linarith
    simp [fwd, bwd, this, hr]
  · have hs := sinpos hα
    have e1 : √((r * cos α) ^ 2 + (r * sin α) ^ 2) = r := by
      rw [show (r * cos α) ^ 2 + (r * sin α) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * (sin_sq_add_cos_sq α)]
      exact sqrt_sq hr.le
    simp only [fwd, bwd, ConePt.pt.injEq, SuspPt.mid.injEq, e1, true_and, and_true]
    rw [mul_div_cancel_left₀ _ hr.ne', arccos_cos hα.1.le hα.2.le]

lemma fwd_bwd {Y : Type} (q : ℝ × ConePt Y) : fwd (bwd q) = q := by
  rcases q with ⟨t, _ | ⟨y, s, hs⟩⟩
  · by_cases h : 0 < t
    · simp [fwd, bwd, h]
    · by_cases h' : t < 0
      · simp [fwd, bwd, h, h']
      · have : t = 0 := by linarith
        subst this
        simp [fwd, bwd]
  · have hr := rho_pos (t := t) hs
    have c1 := cos_arccos (ratio_gt (t := t) hs).le (ratio_lt (t := t) hs).le
    have s1 := sin_arccos (t / √(t ^ 2 + s ^ 2))
    have hsq : (√(t ^ 2 + s ^ 2)) ^ 2 = t ^ 2 + s ^ 2 := sq_sqrt (by positivity)
    simp only [fwd, bwd, Prod.mk.injEq, ConePt.pt.injEq, true_and]
    constructor
    · rw [c1]; field_simp
    · rw [s1]
      have : 1 - (t / √(t ^ 2 + s ^ 2)) ^ 2 = (s / √(t ^ 2 + s ^ 2)) ^ 2 := by
        field_simp; linarith
      rw [this, sqrt_sq (div_pos hs hr).le]; field_simp

lemma eq_sqrt {A B : ℝ} (hA : 0 ≤ A) (h : B = A ^ 2) : A = √B := by rw [h, sqrt_sq hA]

noncomputable def stepEquiv (Y : Type) : ConePt (SuspPt Y) ≃ ℝ × ConePt Y where
  toFun := fwd
  invFun := bwd
  left_inv := bwd_fwd
  right_inv := fwd_bwd

lemma coneDist_nonneg {Y : Type} (d : Y → Y → ℝ) (p q : ConePt Y) : 0 ≤ coneDist d p q := by
  rcases p with _ | ⟨x, r, hr⟩ <;> rcases q with _ | ⟨y, s, hs⟩ <;>
    simp only [coneDist] <;> first | exact le_rfl | exact hr.le | exact hs.le | exact sqrt_nonneg _

lemma coneDist_sq {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    coneDist d (.pt x r hr) (.pt y s hs) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (min (d x y) π) := by
  simp only [coneDist]
  apply sq_sqrt
  have := cos_le_one (min (d x y) π)
  nlinarith [mul_nonneg (mul_pos hr hs).le (sub_nonneg.2 this), sq_nonneg (r - s)]

lemma step_dist {Y : Type} (d : Y → Y → ℝ) (p q : ConePt (SuspPt Y)) :
    coneDist (suspDist d) p q =
      √(((fwd p).1 - (fwd q).1) ^ 2 + coneDist d (fwd p).2 (fwd q).2 ^ 2) := by
  have hpi := pi_pos
  rcases p with _ | ⟨_ | _ | ⟨x, α, hα⟩, r, hr⟩ <;> rcases q with _ | ⟨_ | _ | ⟨y, β, hβ⟩, s, hs⟩
  -- p = apex
  · simp [fwd, coneDist]
  · simp only [fwd, coneDist]; apply eq_sqrt hs.le; ring
  · simp only [fwd, coneDist]; apply eq_sqrt hs.le; ring
  · simp only [fwd, coneDist]; apply eq_sqrt hs.le
    linear_combination s ^ 2 * (sin_sq_add_cos_sq β)
  -- p = north
  · simp only [fwd, coneDist]; apply eq_sqrt hr.le; ring
  · simp only [fwd, coneDist, suspDist, min_eq_left hpi.le, cos_zero]; congr 1; ring
  · simp only [fwd, coneDist, suspDist, min_self, cos_pi]; congr 1; ring
  · simp only [fwd, coneDist, suspDist, min_eq_left hβ.2.le]; congr 1
    linear_combination (-(s ^ 2)) * (sin_sq_add_cos_sq β)
  -- p = south
  · simp only [fwd, coneDist]; apply eq_sqrt hr.le; ring
  · simp only [fwd, coneDist, suspDist, min_self, cos_pi]; congr 1; ring
  · simp only [fwd, coneDist, suspDist, min_eq_left hpi.le, cos_zero]; congr 1; ring
  · simp only [fwd, coneDist, suspDist, min_eq_left (by linarith [hβ.1] : π - β ≤ π), cos_pi_sub]
    congr 1
    linear_combination (-(s ^ 2)) * (sin_sq_add_cos_sq β)
  -- p = mid
  · simp only [fwd, coneDist]; apply eq_sqrt hr.le
    linear_combination r ^ 2 * (sin_sq_add_cos_sq α)
  · simp only [fwd, coneDist, suspDist, min_eq_left hα.2.le]; congr 1
    linear_combination (-(r ^ 2)) * (sin_sq_add_cos_sq α)
  · simp only [fwd, coneDist, suspDist, min_eq_left (by linarith [hα.1] : π - α ≤ π), cos_pi_sub]
    congr 1
    linear_combination (-(r ^ 2)) * (sin_sq_add_cos_sq α)
  · have hsa := sinpos hα
    have hsb := sinpos hβ
    simp only [fwd]
    rw [coneDist_sq d x y _ _ (mul_pos hr hsa) (mul_pos hs hsb)]
    simp only [coneDist, suspDist, min_eq_left (arccos_le_pi _)]
    have hc1 := cos_le_one (min (d x y) π)
    have hc2 := neg_one_le_cos (min (d x y) π)
    have hsub := cos_sub α β
    have hadd := cos_add α β
    have hle := cos_le_one (α - β)
    have hge := neg_one_le_cos (α + β)
    have hss : 0 ≤ sin α * sin β := (mul_pos hsa hsb).le
    rw [cos_arccos (by nlinarith) (by nlinarith)]
    congr 1
    linear_combination (-(r ^ 2)) * (sin_sq_add_cos_sq α) - s ^ 2 * (sin_sq_add_cos_sq β)

noncomputable def consEquiv (k : ℕ) : ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2) : Fin (k + 1) → ℝ)
  invFun v := (WithLp.ofLp v 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp v)))
  left_inv p := by rcases p with ⟨t, u⟩; simp
  right_inv v := by simp

lemma cons_dist (k : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin k)) :
    dist (consEquiv k p) (consEquiv k q) ^ 2 = (p.1 - q.1) ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, sq_sqrt (by positivity),
    sq_sqrt (by positivity), Fin.sum_univ_succ]
  simp [consEquiv, Real.dist_eq, sq_abs]

def zeroEquiv (X : Type) : ConePt X ≃ EuclideanSpace ℝ (Fin 0) × ConePt X where
  toFun c := (0, c)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

lemma zero_dist (X : Type) [MetricSpace X] (p q : ConePt X) :
    coneDist dist p q =
      √(dist (zeroEquiv X p).1 (zeroEquiv X q).1 ^ 2 + coneDist dist (zeroEquiv X p).2 (zeroEquiv X q).2 ^ 2) := by
  simp only [zeroEquiv, Equiv.coe_fn_mk, dist_self]
  rw [show (0 : ℝ) ^ 2 + coneDist dist p q ^ 2 = coneDist dist p q ^ 2 by ring,
    sqrt_sq (coneDist_nonneg _ _ _)]

lemma iter (X : Type) [MetricSpace X] : ∀ k : ℕ,
    ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
      ∀ p q : ConePt (IterSusp k X),
        coneDist (iterSuspDist k dist) p q =
          √(dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2) := by
  intro k
  induction k with
  | zero => exact ⟨zeroEquiv X, zero_dist X⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(stepEquiv (IterSusp k X)).trans ((Equiv.prodCongr (Equiv.refl ℝ) e).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (consEquiv k) (Equiv.refl _)))), ?_⟩
    intro p q
    have h1 : coneDist (iterSuspDist (k + 1) dist) p q =
        coneDist (suspDist (iterSuspDist k dist)) p q := rfl
    rw [h1]
    refine (step_dist (iterSuspDist k dist) p q).trans ?_
    show _ = √(dist (consEquiv k ((fwd p).1, (e (fwd p).2).1)) (consEquiv k ((fwd q).1, (e (fwd q).2).1)) ^ 2
      + coneDist dist (e (fwd p).2).2 (e (fwd q).2).2 ^ 2)
    rw [cons_dist]
    have := he (fwd p).2 (fwd q).2
    have hsq : coneDist (iterSuspDist k dist) (fwd p).2 (fwd q).2 ^ 2 =
        dist (e (fwd p).2).1 (e (fwd q).2).1 ^ 2 +
          coneDist dist (e (fwd p).2).2 (e (fwd q).2).2 ^ 2 := by
      rw [this, sq_sqrt (by positivity)]
    show √(((fwd p).1 - (fwd q).1) ^ 2 + coneDist (iterSuspDist k dist) (fwd p).2 (fwd q).2 ^ 2) = _
    rw [hsq]
    congr 1
    ring

end OMA.X_mo_500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  intro k X _
  exact OMA.X_mo_500323.iter X k
