import OMAStatements.S_mo_500323
import Mathlib

/-!
# Proof for MathOverflow 500323

Proves `OMA.S_mo_500323.main`:
1. Constructs an explicit polar-coordinate equivalence `stepEquiv : ConePt (SuspPt X) ≃ ℝ × ConePt X`
   preserving the Euclidean cone distance via `coneDist (suspDist d) p q ^ 2 = ((e p).1 - (e q).1) ^ 2 + coneDist d (e p).2 (e q).2 ^ 2`.
2. Iterates `k` times by induction on `k` using `Fin.cons` on `EuclideanSpace ℝ (Fin (k + 1))`.
-/

namespace OMA.P_mo_500323

open OMA.S_mo_500323

private lemma coneDist_nonneg {X : Type} (d : X → X → ℝ) (p q : ConePt X) :
    0 ≤ coneDist d p q := by
  cases p <;> cases q <;> simp only [coneDist]
  · exact le_rfl
  · rename_i r hr; exact hr.le
  · rename_i r hr; exact hr.le
  · exact Real.sqrt_nonneg _

private lemma coneDist_sq {X : Type} (d : X → X → ℝ) (p q : ConePt X) :
    coneDist d p q ^ 2 = match p, q with
      | .apex, .apex => 0
      | .apex, .pt _ s _ => s ^ 2
      | .pt _ r _, .apex => r ^ 2
      | .pt x r _, .pt y s _ => r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (d x y) Real.pi) := by
  cases p with
  | apex =>
    cases q with
    | apex => simp [coneDist]
    | pt y s hs => simp [coneDist]
  | pt x r hr =>
    cases q with
    | apex => simp [coneDist]
    | pt y s hs =>
      simp only [coneDist]
      refine Real.sq_sqrt ?_
      have hcos : Real.cos (min (d x y) Real.pi) ≤ 1 := Real.cos_le_one _
      nlinarith [sq_nonneg (r - s), mul_nonneg hr.le hs.le]

private noncomputable def stepToFun {X : Type} : ConePt (SuspPt X) → ℝ × ConePt X
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid x θ hθ) r hr =>
      (r * Real.cos θ, .pt x (r * Real.sin θ) (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

private noncomputable def stepInvFun {X : Type} : ℝ × ConePt X → ConePt (SuspPt X)
  | (z, .apex) =>
      if hz0 : z = 0 then .apex
      else if hzpos : 0 < z then .pt .north z hzpos
      else .pt .south (-z) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hzpos) hz0))
  | (z, .pt x ρ hρ) =>
      let r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hzr1 : z / r < 1 := by
        rw [div_lt_one hr]
        nlinarith [Real.sq_sqrt (show 0 ≤ z ^ 2 + ρ ^ 2 by positivity), sq_pos_of_pos hρ, sq_nonneg r]
      have hzr2 : -1 < z / r := by
        rw [lt_div_iff₀ hr]
        nlinarith [Real.sq_sqrt (show 0 ≤ z ^ 2 + ρ ^ 2 by positivity), sq_pos_of_pos hρ, sq_nonneg r]
      .pt (.mid x (Real.arccos (z / r)) ⟨Real.arccos_pos.mpr hzr1, Real.arccos_lt_pi.mpr hzr2⟩) r hr

private noncomputable def stepEquiv (X : Type) : ConePt (SuspPt X) ≃ ℝ × ConePt X where
  toFun := stepToFun
  invFun := stepInvFun
  left_inv p := by
    cases p with
    | apex => simp [stepToFun, stepInvFun]
    | pt u r hr =>
      cases u with
      | north =>
        simp [stepToFun, stepInvFun, hr.ne', hr]
      | south =>
        have hnr : ¬ (-r = 0) := by linarith
        have hng : ¬ (0 < -r) := by linarith
        simp [stepToFun, stepInvFun, hnr, hng]
      | mid x θ hθ =>
        dsimp [stepToFun, stepInvFun]
        have hsq : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
          have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc
              (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [h1, Real.sqrt_sq hr.le]
        simp only [hsq, mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hθ.1.le hθ.2.le]
  right_inv q := by
    rcases q with ⟨z, c⟩
    cases c with
    | apex =>
      dsimp [stepInvFun]
      split_ifs with h0 hpos
      · simp [stepToFun, h0]
      · simp [stepToFun]
      · simp [stepToFun]
    | pt x ρ hρ =>
      dsimp [stepInvFun, stepToFun]
      set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr2 : r ^ 2 = z ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
      have hle1 : z / r ≤ 1 := by
        rw [div_le_one hr]
        nlinarith [sq_nonneg ρ, sq_nonneg (z - r)]
      have hge1 : -1 ≤ z / r := by
        rw [le_div_iff₀ hr]
        nlinarith [sq_nonneg ρ, sq_nonneg (z + r)]
      have hcos : r * Real.cos (Real.arccos (z / r)) = z := by
        rw [Real.cos_arccos hge1 hle1, mul_div_cancel₀ _ hr.ne']
      have hsin : r * Real.sin (Real.arccos (z / r)) = ρ := by
        rw [Real.sin_arccos]
        have hsub : 1 - (z / r) ^ 2 = (ρ / r) ^ 2 := by
          field_simp [hr.ne']
          linarith
        rw [hsub, Real.sqrt_sq (div_nonneg hρ.le hr.le), mul_div_cancel₀ _ hr.ne']
      refine Prod.ext hcos ?_
      dsimp
      congr 1

private lemma cos_min_arccos_mid {X : Type} (d : X → X → ℝ) (x y : X)
    {α β : ℝ} (hα : 0 < α ∧ α < Real.pi) (hβ : 0 < β ∧ β < Real.pi) :
    Real.cos (min (suspDist d (.mid x α hα) (.mid y β hβ)) Real.pi) =
      Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos (min (d x y) Real.pi) := by
  dsimp [suspDist]
  set c := Real.cos (min (d x y) Real.pi)
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hc2 : c ≤ 1 := Real.cos_le_one _
  have hsα : 0 ≤ Real.sin α := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).le
  have hsβ : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).le
  have hs : 0 ≤ Real.sin α * Real.sin β := mul_nonneg hsα hsβ
  have hw1 : -1 ≤ Real.cos α * Real.cos β + Real.sin α * Real.sin β * c := by
    have h1 := Real.neg_one_le_cos (α + β)
    rw [Real.cos_add] at h1
    nlinarith
  have hw2 : Real.cos α * Real.cos β + Real.sin α * Real.sin β * c ≤ 1 := by
    have h2 := Real.cos_le_one (α - β)
    rw [Real.cos_sub] at h2
    nlinarith
  rw [min_eq_left (Real.arccos_le_pi _), Real.cos_arccos hw1 hw2]

private lemma stepEquiv_dist_sq {X : Type} (d : X → X → ℝ) (p q : ConePt (SuspPt X)) :
    coneDist (suspDist d) p q ^ 2 =
      ((stepEquiv X p).1 - (stepEquiv X q).1) ^ 2 +
        coneDist d (stepEquiv X p).2 (stepEquiv X q).2 ^ 2 := by
  dsimp [stepEquiv]
  cases p with
  | apex =>
    cases q with
    | apex => simp [stepToFun, coneDist_sq]
    | pt v s hs =>
      cases v with
      | north => simp [stepToFun, coneDist_sq]
      | south => simp [stepToFun, coneDist_sq]
      | mid y β hβ =>
        simp only [stepToFun, coneDist_sq, zero_sub, neg_sq]
        calc
          s ^ 2 = s ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2 := by ring
  | pt u r hr =>
    cases q with
    | apex =>
      cases u with
      | north => simp [stepToFun, coneDist_sq]
      | south => simp [stepToFun, coneDist_sq]
      | mid x α hα =>
        simp only [stepToFun, coneDist_sq, sub_zero]
        calc
          r ^ 2 = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 := by ring
    | pt v s hs =>
      cases u with
      | north =>
        cases v with
        | north =>
          simp only [stepToFun, coneDist_sq, suspDist]
          rw [min_eq_left Real.pi_pos.le, Real.cos_zero]
          ring
        | south =>
          simp [stepToFun, coneDist_sq, suspDist]
          ring
        | mid y β hβ =>
          simp only [stepToFun, coneDist_sq, suspDist, min_eq_left hβ.2.le]
          calc
            r ^ 2 + s ^ 2 - 2 * r * s * Real.cos β
                = r ^ 2 + s ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) - 2 * r * s * Real.cos β := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (r - s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2 := by ring
      | south =>
        cases v with
        | north =>
          simp [stepToFun, coneDist_sq, suspDist]
          ring
        | south =>
          simp only [stepToFun, coneDist_sq, suspDist]
          rw [min_eq_left Real.pi_pos.le, Real.cos_zero]
          ring
        | mid y β hβ =>
          simp only [stepToFun, coneDist_sq, suspDist,
            min_eq_left (by linarith [hβ.1] : Real.pi - β ≤ Real.pi), Real.cos_pi_sub]
          calc
            r ^ 2 + s ^ 2 - 2 * r * s * (-Real.cos β)
                = r ^ 2 + s ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) + 2 * r * s * Real.cos β := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]; ring
            _ = (-r - s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2 := by ring
      | mid x α hα =>
        cases v with
        | north =>
          simp only [stepToFun, coneDist_sq, suspDist, min_eq_left hα.2.le]
          calc
            r ^ 2 + s ^ 2 - 2 * r * s * Real.cos α
                = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) + s ^ 2 - 2 * r * s * Real.cos α := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (r * Real.cos α - s) ^ 2 + (r * Real.sin α) ^ 2 := by ring
        | south =>
          simp only [stepToFun, coneDist_sq, suspDist,
            min_eq_left (by linarith [hα.1] : Real.pi - α ≤ Real.pi), Real.cos_pi_sub]
          calc
            r ^ 2 + s ^ 2 - 2 * r * s * (-Real.cos α)
                = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) + s ^ 2 + 2 * r * s * Real.cos α := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]; ring
            _ = (r * Real.cos α - -s) ^ 2 + (r * Real.sin α) ^ 2 := by ring
        | mid y β hβ =>
          simp only [stepToFun, coneDist_sq, cos_min_arccos_mid d x y hα hβ]
          calc
            r ^ 2 + s ^ 2 - 2 * r * s *
                (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos (min (d x y) Real.pi))
                = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) +
                    s ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) -
                    2 * r * s *
                      (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos (min (d x y) Real.pi)) := by
                  rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
            _ = (r * Real.cos α - s * Real.cos β) ^ 2 +
                  ((r * Real.sin α) ^ 2 + (s * Real.sin β) ^ 2 -
                    2 * (r * Real.sin α) * (s * Real.sin β) * Real.cos (min (d x y) Real.pi)) := by
                  ring

private noncomputable def euclidConsEquiv (k : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (Fin.cons p.1 (WithLp.equiv 2 (Fin k → ℝ) p.2))
  invFun w := (w 0, (WithLp.equiv 2 (Fin k → ℝ)).symm (Fin.tail w))
  left_inv p := by
    rcases p with ⟨z, v⟩
    ext <;> simp
  right_inv w := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma euclidConsEquiv_dist_sq (k : ℕ) (z₁ z₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    dist (euclidConsEquiv k (z₁, v₁)) (euclidConsEquiv k (z₂, v₂)) ^ 2 =
      (z₁ - z₂) ^ 2 + dist v₁ v₂ ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  simp only [euclidConsEquiv, Equiv.coe_fn_mk, Real.dist_eq, sq_abs]
  rfl

private theorem proof_main :
    ∀ (k : ℕ) (X : Type) [MetricSpace X],
      ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
        ∀ p q : ConePt (IterSusp k X),
          coneDist (iterSuspDist k dist) p q =
            Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro X _
    let e0 : ConePt (IterSusp 0 X) ≃ EuclideanSpace ℝ (Fin 0) × ConePt X :=
      { toFun := fun p => (0, p)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (Subsingleton.elim _ _) rfl }
    refine ⟨e0, fun p q => ?_⟩
    have h1 : (e0 p).1 = 0 := rfl
    have h2 : (e0 q).1 = 0 := rfl
    have h3 : coneDist (iterSuspDist 0 dist) p q = coneDist dist (e0 p).2 (e0 q).2 := rfl
    rw [h1, h2, ← h3, dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (coneDist_nonneg _ p q)]
  | succ k ih =>
    intro X _
    obtain ⟨ek, hek⟩ := ih X
    let e : ConePt (IterSusp (k + 1) X) ≃ EuclideanSpace ℝ (Fin (k + 1)) × ConePt X :=
      (stepEquiv (IterSusp k X)).trans
        ((Equiv.prodCongr (Equiv.refl ℝ) ek).trans
          ((Equiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin k)) (ConePt X)).symm.trans
            (Equiv.prodCongr (euclidConsEquiv k) (Equiv.refl (ConePt X)))))
    refine ⟨e, fun p q => ?_⟩
    have hstep := stepEquiv_dist_sq (iterSuspDist k dist) p q
    set sp := stepEquiv (IterSusp k X) p
    set sq := stepEquiv (IterSusp k X) q
    have hih := hek sp.2 sq.2
    have hih_sq : coneDist (iterSuspDist k dist) sp.2 sq.2 ^ 2 =
        dist (ek sp.2).1 (ek sq.2).1 ^ 2 + coneDist dist (ek sp.2).2 (ek sq.2).2 ^ 2 := by
      rw [hih]
      exact Real.sq_sqrt (by positivity)
    have hdist_sq : coneDist (iterSuspDist (k + 1) dist) p q ^ 2 =
        dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2 := by
      change coneDist (suspDist (iterSuspDist k dist)) p q ^ 2 = _
      rw [hstep, hih_sq]
      have he1 : (e p).1 = euclidConsEquiv k (sp.1, (ek sp.2).1) := rfl
      have he2 : (e q).1 = euclidConsEquiv k (sq.1, (ek sq.2).1) := rfl
      have hc1 : (e p).2 = (ek sp.2).2 := rfl
      have hc2 : (e q).2 = (ek sq.2).2 := rfl
      rw [he1, he2, hc1, hc2, euclidConsEquiv_dist_sq]
      ring
    rw [← hdist_sq, Real.sqrt_sq (coneDist_nonneg _ p q)]

end OMA.P_mo_500323

/-- Proves `OMA.S_mo_500323.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_500323.main :=
  OMA.P_mo_500323.proof_main
