import OMAStatements.S_mo_500323
import Mathlib

open OMA.S_mo_500323

namespace OMA.Aux500323

theorem pt_congr {X : Type} {x x' : X} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hx : x = x') (h : r = r') : ConePt.pt x r hr = ConePt.pt x' r' hr' := by
  subst hx; subst h; rfl

theorem mid_congr {X : Type} {x x' : X} {θ θ' : ℝ} (hθ : 0 < θ ∧ θ < Real.pi)
    (hθ' : 0 < θ' ∧ θ' < Real.pi) (hx : x = x') (h : θ = θ') :
    SuspPt.mid x θ hθ = SuspPt.mid x' θ' hθ' := by
  subst hx; subst h; rfl

theorem coneDist_nonneg {X : Type} (d : X → X → ℝ) (p q : ConePt X) :
    0 ≤ coneDist d p q := by
  rcases p with _ | ⟨x, r, hr⟩ <;> rcases q with _ | ⟨y, s, hs⟩
  · simp [coneDist]
  · simp only [coneDist]; exact hs.le
  · simp only [coneDist]; exact hr.le
  · simp only [coneDist]; exact Real.sqrt_nonneg _

/-- The forward map: polar coordinates. -/
noncomputable def fwd {Y : Type} : ConePt (SuspPt Y) → ℝ × ConePt Y
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid x θ hθ) r hr =>
      (r * Real.cos θ, .pt x (r * Real.sin θ)
        (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

theorem R_pos (a ρ : ℝ) (hρ : 0 < ρ) : 0 < Real.sqrt (a ^ 2 + ρ ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

theorem abs_lt_R (a ρ : ℝ) (hρ : 0 < ρ) : |a| < Real.sqrt (a ^ 2 + ρ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)

theorem ratio_bounds (a ρ : ℝ) (hρ : 0 < ρ) :
    -1 < a / Real.sqrt (a ^ 2 + ρ ^ 2) ∧ a / Real.sqrt (a ^ 2 + ρ ^ 2) < 1 := by
  have hR := R_pos a ρ hρ
  have h := abs_lt_R a ρ hρ
  constructor
  · rw [lt_div_iff₀ hR]
    have := neg_abs_le a
    linarith
  · rw [div_lt_one hR]
    exact lt_of_le_of_lt (le_abs_self a) h

theorem arccos_mem (a ρ : ℝ) (hρ : 0 < ρ) :
    0 < Real.arccos (a / Real.sqrt (a ^ 2 + ρ ^ 2)) ∧
      Real.arccos (a / Real.sqrt (a ^ 2 + ρ ^ 2)) < Real.pi :=
  ⟨Real.arccos_pos.mpr (ratio_bounds a ρ hρ).2, Real.arccos_lt_pi.mpr (ratio_bounds a ρ hρ).1⟩

/-- The inverse map. -/
noncomputable def bwd {Y : Type} : ℝ × ConePt Y → ConePt (SuspPt Y)
  | (a, .apex) =>
      if h : 0 < a then .pt .north a h
      else if h' : a < 0 then .pt .south (-a) (neg_pos.mpr h')
      else .apex
  | (a, .pt x ρ hρ) =>
      .pt (.mid x (Real.arccos (a / Real.sqrt (a ^ 2 + ρ ^ 2))) (arccos_mem a ρ hρ))
        (Real.sqrt (a ^ 2 + ρ ^ 2)) (R_pos a ρ hρ)

theorem bwd_fwd {Y : Type} (p : ConePt (SuspPt Y)) : bwd (fwd p) = p := by
  rcases p with _ | ⟨u, r, hr⟩
  · simp [fwd, bwd]
  · rcases u with _ | _ | ⟨x, θ, hθ⟩
    · simp [fwd, bwd, hr]
    · have h1 : ¬ (0 < -r) := by linarith
      have h2 : -r < 0 := by linarith
      simp [fwd, bwd, h1, h2]
    · simp only [fwd, bwd]
      have hR : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
          Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hr.le]
      apply pt_congr
      · apply mid_congr
        · rfl
        · rw [hR, mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hθ.1.le hθ.2.le]
      · exact hR

theorem polar_inv (a ρ : ℝ) (hρ : 0 < ρ) :
    Real.sqrt (a ^ 2 + ρ ^ 2) * Real.cos (Real.arccos (a / Real.sqrt (a ^ 2 + ρ ^ 2))) = a ∧
      Real.sqrt (a ^ 2 + ρ ^ 2) * Real.sin (Real.arccos (a / Real.sqrt (a ^ 2 + ρ ^ 2))) = ρ := by
  have hR := R_pos a ρ hρ
  have hm := arccos_mem a ρ hρ
  have hb := ratio_bounds a ρ hρ
  have hR2 : Real.sqrt (a ^ 2 + ρ ^ 2) ^ 2 = a ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (a ^ 2 + ρ ^ 2) = R at hR hm hb hR2 ⊢
  have hcos : R * Real.cos (Real.arccos (a / R)) = a := by
    rw [Real.cos_arccos hb.1.le hb.2.le]
    field_simp
  have hs : 0 < R * Real.sin (Real.arccos (a / R)) :=
    mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2)
  have hsq : (R * Real.sin (Real.arccos (a / R))) ^ 2 = ρ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.arccos (a / R))
    have h3 : (R * Real.cos (Real.arccos (a / R))) ^ 2 = a ^ 2 := by rw [hcos]
    linear_combination R ^ 2 * h1 + hR2 - h3
  have hsin : R * Real.sin (Real.arccos (a / R)) = ρ := by
    calc R * Real.sin (Real.arccos (a / R))
        = Real.sqrt ((R * Real.sin (Real.arccos (a / R))) ^ 2) := (Real.sqrt_sq hs.le).symm
      _ = Real.sqrt (ρ ^ 2) := by rw [hsq]
      _ = ρ := Real.sqrt_sq hρ.le
  exact ⟨hcos, hsin⟩

theorem fwd_bwd {Y : Type} (z : ℝ × ConePt Y) : fwd (bwd z) = z := by
  rcases z with ⟨a, _ | ⟨x, ρ, hρ⟩⟩
  · simp only [bwd]
    split_ifs with h h'
    · simp [fwd]
    · simp [fwd]
    · have h0 : a = 0 := by linarith
      simp [fwd, h0]
  · simp only [bwd, fwd]
    exact Prod.ext (polar_inv a ρ hρ).1 (pt_congr _ _ rfl (polar_inv a ρ hρ).2)

theorem sqrt_polar (r c s : ℝ) (hr : 0 < r) (h : s ^ 2 + c ^ 2 = 1) :
    Real.sqrt ((r * c) ^ 2 + (r * s) ^ 2) = r := by
  rw [show (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 * (s ^ 2 + c ^ 2) by ring, h, mul_one,
    Real.sqrt_sq hr.le]

theorem step_dist {Y : Type} (d : Y → Y → ℝ) (p q : ConePt (SuspPt Y)) :
    coneDist (suspDist d) p q =
      Real.sqrt (((fwd p).1 - (fwd q).1) ^ 2 + coneDist d (fwd p).2 (fwd q).2 ^ 2) := by
  rcases p with _ | ⟨u, r, hr⟩ <;> rcases q with _ | ⟨v, s, hs⟩
  · simp [coneDist, fwd]
  · rcases v with _ | _ | ⟨y, β, hβ⟩
    · simp only [coneDist, fwd]
      rw [show ((0 : ℝ) - s) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs.le]
    · simp only [coneDist, fwd]
      rw [show ((0 : ℝ) - -s) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs.le]
    · simp only [coneDist, fwd]
      rw [show ((0 : ℝ) - s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2
        = (s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2 by ring,
        sqrt_polar s _ _ hs (Real.sin_sq_add_cos_sq β)]
  · rcases u with _ | _ | ⟨x, α, hα⟩
    · simp only [coneDist, fwd]
      rw [show (r - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]
    · simp only [coneDist, fwd]
      rw [show (-r - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]
    · simp only [coneDist, fwd]
      rw [show (r * Real.cos α - (0 : ℝ)) ^ 2 + (r * Real.sin α) ^ 2
        = (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 by ring,
        sqrt_polar r _ _ hr (Real.sin_sq_add_cos_sq α)]
  · rcases u with _ | _ | ⟨x, α, hα⟩ <;> rcases v with _ | _ | ⟨y, β, hβ⟩
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left Real.pi_pos.le, Real.cos_zero]
      congr 1; ring
    · simp only [coneDist, fwd, suspDist]
      rw [min_self, Real.cos_pi]
      congr 1; ring
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left hβ.2.le]
      congr 1
      linear_combination (-s ^ 2) * Real.sin_sq_add_cos_sq β
    · simp only [coneDist, fwd, suspDist]
      rw [min_self, Real.cos_pi]
      congr 1; ring
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left Real.pi_pos.le, Real.cos_zero]
      congr 1; ring
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left (by linarith [hβ.1]), Real.cos_pi_sub]
      congr 1
      linear_combination (-s ^ 2) * Real.sin_sq_add_cos_sq β
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left hα.2.le]
      congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α
    · simp only [coneDist, fwd, suspDist]
      rw [min_eq_left (by linarith [hα.1]), Real.cos_pi_sub]
      congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α
    · simp only [coneDist, fwd, suspDist]
      have hsa := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
      have hsb := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
      have ht1 : Real.cos (min (d x y) Real.pi) ≤ 1 := Real.cos_le_one _
      have ht2 : -1 ≤ Real.cos (min (d x y) Real.pi) := Real.neg_one_le_cos _
      generalize Real.cos (min (d x y) Real.pi) = t at ht1 ht2 ⊢
      have hc1 : -1 ≤ Real.cos α * Real.cos β + Real.sin α * Real.sin β * t := by
        have h := Real.neg_one_le_cos (α + β)
        rw [Real.cos_add] at h
        nlinarith [mul_pos hsa hsb]
      have hc2 : Real.cos α * Real.cos β + Real.sin α * Real.sin β * t ≤ 1 := by
        have h := Real.cos_le_one (α - β)
        rw [Real.cos_sub] at h
        nlinarith [mul_pos hsa hsb]
      have hnn : 0 ≤ (r * Real.sin α) ^ 2 + (s * Real.sin β) ^ 2
          - 2 * (r * Real.sin α) * (s * Real.sin β) * t := by
        have hA : 0 < r * Real.sin α := mul_pos hr hsa
        have hB : 0 < s * Real.sin β := mul_pos hs hsb
        nlinarith [mul_pos hA hB, sq_nonneg (r * Real.sin α - s * Real.sin β)]
      rw [min_eq_left (Real.arccos_le_pi _), Real.cos_arccos hc1 hc2, Real.sq_sqrt hnn]
      congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α
        + (-s ^ 2) * Real.sin_sq_add_cos_sq β

/-- Splitting off the first coordinate of Euclidean space. -/
noncomputable def consE (k : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) :=
  ((Equiv.refl ℝ).prodCongr (WithLp.equiv 2 (Fin k → ℝ))).trans
    ((Fin.consEquiv (fun _ : Fin (k + 1) => ℝ)).trans (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm)

theorem consE_zero (k : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    consE k (a, u) 0 = a := rfl

theorem consE_succ (k : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    consE k (a, u) i.succ = u i := rfl

theorem consE_dist (k : ℕ) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin k)) :
    dist (consE k (a, u)) (consE k (b, v)) ^ 2 = (a - b) ^ 2 + dist u v ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  simp only [consE_zero, consE_succ]
  rw [Real.dist_eq, sq_abs]

theorem step_exists (Y X : Type) (dY : Y → Y → ℝ) (d : X → X → ℝ) (k : ℕ)
    (h : ∃ e : ConePt Y ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
      ∀ p q : ConePt Y, coneDist dY p q =
        Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2)) :
    ∃ e : ConePt (SuspPt Y) ≃ EuclideanSpace ℝ (Fin (k + 1)) × ConePt X,
      ∀ p q : ConePt (SuspPt Y), coneDist (suspDist dY) p q =
        Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun p => (consE k ((fwd p).1, (e (fwd p).2).1), (e (fwd p).2).2),
    fun z => bwd (((consE k).symm z.1).1, e.symm (((consE k).symm z.1).2, z.2)), ?_, ?_⟩, ?_⟩
  · intro p
    simp [bwd_fwd]
  · intro z
    simp [fwd_bwd]
  · intro p q
    show coneDist (suspDist dY) p q =
      Real.sqrt (dist (consE k ((fwd p).1, (e (fwd p).2).1)) (consE k ((fwd q).1, (e (fwd q).2).1)) ^ 2
        + coneDist d (e (fwd p).2).2 (e (fwd q).2).2 ^ 2)
    rw [consE_dist, step_dist, he, Real.sq_sqrt (by positivity), add_assoc]

theorem general (k : ℕ) : ∀ (X : Type) (d : X → X → ℝ),
    ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
      ∀ p q : ConePt (IterSusp k X),
        coneDist (iterSuspDist k d) p q =
          Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2) := by
  induction k with
  | zero =>
    intro X d
    refine ⟨⟨fun p => (0, p), fun z => z.2, fun p => rfl, fun z => ?_⟩, fun p q => ?_⟩
    · exact Prod.ext (Subsingleton.elim _ _) rfl
    · show coneDist d p q = Real.sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 + coneDist d p q ^ 2)
      rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (coneDist_nonneg d p q)]
  | succ k ih =>
    intro X d
    exact step_exists (IterSusp k X) X (iterSuspDist k d) d k (ih X d)

end OMA.Aux500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  intro k X _
  exact OMA.Aux500323.general k X dist
