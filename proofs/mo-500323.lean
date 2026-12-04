import OMAStatements.S_mo_500323
import Mathlib

namespace OMA.P_mo_500323

open OMA.S_mo_500323

lemma coneDist_nonneg {X : Type} (d : X → X → ℝ) (p q : ConePt X) :
    0 ≤ coneDist d p q := by
  cases p with
  | apex =>
    cases q with
    | apex => simp [coneDist]
    | pt _ r hr => simpa [coneDist] using le_of_lt hr
  | pt _ r hr =>
    cases q with
    | apex => simpa [coneDist] using le_of_lt hr
    | pt _ _ _ => exact Real.sqrt_nonneg _

lemma cone_radicand_nonneg {r s γ : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ := by
  have hcos : Real.cos γ ≤ 1 := Real.cos_le_one γ
  have h1 : 0 ≤ (r - s) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * r * s * (1 - Real.cos γ) := by
    have : 0 ≤ 1 - Real.cos γ := by linarith
    positivity
  linarith

lemma coneDist_sq_pt {X : Type} (d : X → X → ℝ) {x y : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    coneDist d (.pt x r hr) (.pt y s hs) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (d x y) Real.pi) := by
  simp only [coneDist]
  exact Real.sq_sqrt (cone_radicand_nonneg hr hs)

lemma suspDist_le_pi {X : Type} (d : X → X → ℝ) (u v : SuspPt X) :
    suspDist d u v ≤ Real.pi := by
  cases u with
  | north =>
    cases v with
    | north => simp [suspDist, le_of_lt Real.pi_pos]
    | south => simp [suspDist]
    | mid _ θ hθ => simpa [suspDist] using le_of_lt hθ.2
  | south =>
    cases v with
    | north => simp [suspDist]
    | south => simp [suspDist, le_of_lt Real.pi_pos]
    | mid _ θ hθ => simp only [suspDist]; linarith [hθ.1]
  | mid _ α hα =>
    cases v with
    | north => simpa [suspDist] using le_of_lt hα.2
    | south => simp only [suspDist]; linarith [hα.1]
    | mid _ _ _ => exact Real.arccos_le_pi _

lemma sph_cos_bounds {α β γ : ℝ} (hα : 0 < α ∧ α < Real.pi) (hβ : 0 < β ∧ β < Real.pi) :
    -1 ≤ Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos γ ∧
      Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos γ ≤ 1 := by
  have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le hα.2.le
  have hsb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1.le hβ.2.le
  have hsab : 0 ≤ Real.sin α * Real.sin β := mul_nonneg hsa hsb
  have h1 : Real.cos (α + β) ≤
      Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos γ := by
    rw [Real.cos_add]
    nlinarith [Real.neg_one_le_cos γ]
  have h2 : Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos γ ≤
      Real.cos (α - β) := by
    rw [Real.cos_sub]
    nlinarith [Real.cos_le_one γ]
  exact ⟨le_trans (Real.neg_one_le_cos _) h1, le_trans h2 (Real.cos_le_one _)⟩

lemma cos_min_suspDist {X : Type} (d : X → X → ℝ) (u v : SuspPt X) :
    Real.cos (min (suspDist d u v) Real.pi) = Real.cos (suspDist d u v) := by
  rw [min_eq_left (suspDist_le_pi d u v)]

noncomputable def coneSuspToProd {X : Type} : ConePt (SuspPt X) → ℝ × ConePt X
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid x θ hθ) r hr =>
      (r * Real.cos θ,
        .pt x (r * Real.sin θ) (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

noncomputable def prodToConeSusp {X : Type} : ℝ × ConePt X → ConePt (SuspPt X)
  | (t, .apex) =>
      if hpos : 0 < t then .pt .north t hpos
      else if hneg : t < 0 then .pt .south (-t) (neg_pos.mpr hneg)
      else .apex
  | (t, .pt x ρ hρ) =>
      let r : ℝ := Real.sqrt (t ^ 2 + ρ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hdiv_lt : t / r < 1 := by
        rw [div_lt_one hr]
        have hsq : t ^ 2 < r ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [abs_lt.mp (sq_lt_sq.mp (by simpa [sq_abs] using hsq))]
      have hneg_lt : -1 < t / r := by
        rw [lt_div_iff₀ hr]
        have hsq : t ^ 2 < r ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [abs_lt.mp (sq_lt_sq.mp (by simpa [sq_abs] using hsq))]
      have hθ : 0 < Real.arccos (t / r) ∧ Real.arccos (t / r) < Real.pi :=
        ⟨Real.arccos_pos.mpr hdiv_lt, Real.arccos_lt_pi.mpr hneg_lt⟩
      .pt (.mid x (Real.arccos (t / r)) hθ) r hr

lemma prodToConeSusp_coneSuspToProd {X : Type} (p : ConePt (SuspPt X)) :
    prodToConeSusp (coneSuspToProd p) = p := by
  cases p with
  | apex =>
    simp [coneSuspToProd, prodToConeSusp]
  | pt u r hr =>
    cases u with
    | north =>
      simp [coneSuspToProd, prodToConeSusp, hr]
    | south =>
      have hnot : ¬ (0 < -r) := by linarith
      have hneg : -r < 0 := by linarith
      simp [coneSuspToProd, prodToConeSusp, hnot, hneg]
    | mid x θ hθ =>
      simp only [coneSuspToProd, prodToConeSusp]
      have hsum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hr_eq : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [hsum, Real.sqrt_sq hr.le]
      have hθ_eq : Real.arccos ((r * Real.cos θ) /
          Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) = θ := by
        rw [hr_eq, mul_div_cancel_left₀ _ (ne_of_gt hr), Real.arccos_cos hθ.1.le hθ.2.le]
      congr 1
      congr 1

lemma coneSuspToProd_prodToConeSusp {X : Type} (q : ℝ × ConePt X) :
    coneSuspToProd (prodToConeSusp q) = q := by
  rcases q with ⟨t, c⟩
  cases c with
  | apex =>
    simp only [prodToConeSusp]
    by_cases hpos : 0 < t
    · simp [hpos, coneSuspToProd]
    · by_cases hneg : t < 0
      · simp [hpos, hneg, coneSuspToProd]
      · have ht0 : t = 0 := by linarith
        simp [ht0, coneSuspToProd]
  | pt x ρ hρ =>
    simp only [prodToConeSusp, coneSuspToProd]
    set r : ℝ := Real.sqrt (t ^ 2 + ρ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = t ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
    have htr_le : t / r ≤ 1 := by
      rw [div_le_one hr]
      nlinarith [sq_nonneg ρ, Real.sqrt_nonneg (t ^ 2 + ρ ^ 2)]
    have htr_ge : -1 ≤ t / r := by
      rw [le_div_iff₀ hr]
      nlinarith [sq_nonneg ρ, Real.sqrt_nonneg (t ^ 2 + ρ ^ 2)]
    have hcos : r * Real.cos (Real.arccos (t / r)) = t := by
      rw [Real.cos_arccos htr_ge htr_le, mul_div_cancel₀ _ (ne_of_gt hr)]
    have hsin : r * Real.sin (Real.arccos (t / r)) = ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (t / r) ^ 2 = (ρ / r) ^ 2 := by
        field_simp [ne_of_gt hr]
        linarith
      rw [h1, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (ne_of_gt hr)]
    refine Prod.ext hcos ?_
    change ConePt.pt x (r * Real.sin (Real.arccos (t / r))) _ = ConePt.pt x ρ hρ
    congr 1

noncomputable def coneSuspEquiv (X : Type) : ConePt (SuspPt X) ≃ ℝ × ConePt X where
  toFun := coneSuspToProd
  invFun := prodToConeSusp
  left_inv := prodToConeSusp_coneSuspToProd
  right_inv := coneSuspToProd_prodToConeSusp

lemma coneSuspEquiv_dist_sq {X : Type} (d : X → X → ℝ) (p q : ConePt (SuspPt X)) :
    coneDist (suspDist d) p q ^ 2 =
      ((coneSuspToProd p).1 - (coneSuspToProd q).1) ^ 2 +
        coneDist d (coneSuspToProd p).2 (coneSuspToProd q).2 ^ 2 := by
  cases p with
  | apex =>
    cases q with
    | apex => simp [coneSuspToProd, coneDist]
    | pt v s hs =>
      cases v with
      | north => simp [coneSuspToProd, coneDist]
      | south => simp [coneSuspToProd, coneDist]
      | mid y β hβ =>
        simp only [coneSuspToProd, coneDist, zero_sub, neg_sq]
        have hsc := Real.sin_sq_add_cos_sq β
        nlinarith
  | pt u r hr =>
    cases q with
    | apex =>
      cases u with
      | north => simp [coneSuspToProd, coneDist]
      | south => simp [coneSuspToProd, coneDist]
      | mid x α hα =>
        simp only [coneSuspToProd, coneDist, sub_zero]
        have hsc := Real.sin_sq_add_cos_sq α
        nlinarith
    | pt v s hs =>
      rw [coneDist_sq_pt (suspDist d) hr hs, cos_min_suspDist]
      cases u with
      | north =>
        cases v with
        | north =>
          simp only [coneSuspToProd, suspDist, Real.cos_zero, coneDist]
          ring
        | south =>
          simp only [coneSuspToProd, suspDist, Real.cos_pi, coneDist]
          ring
        | mid y β hβ =>
          simp only [coneSuspToProd, suspDist, coneDist]
          have hsc := Real.sin_sq_add_cos_sq β
          nlinarith
      | south =>
        cases v with
        | north =>
          simp only [coneSuspToProd, suspDist, Real.cos_pi, coneDist]
          ring
        | south =>
          simp only [coneSuspToProd, suspDist, Real.cos_zero, coneDist]
          ring
        | mid y β hβ =>
          simp only [coneSuspToProd, suspDist, Real.cos_pi_sub, coneDist]
          have hsc := Real.sin_sq_add_cos_sq β
          nlinarith
      | mid x α hα =>
        cases v with
        | north =>
          simp only [coneSuspToProd, suspDist, coneDist]
          have hsc := Real.sin_sq_add_cos_sq α
          nlinarith
        | south =>
          simp only [coneSuspToProd, suspDist, Real.cos_pi_sub, coneDist]
          have hsc := Real.sin_sq_add_cos_sq α
          nlinarith
        | mid y β hβ =>
          simp only [coneSuspToProd, suspDist]
          have hb := sph_cos_bounds (γ := min (d x y) Real.pi) hα hβ
          rw [Real.cos_arccos hb.1 hb.2]
          have hr' : 0 < r * Real.sin α := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
          have hs' : 0 < s * Real.sin β := mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
          rw [coneDist_sq_pt d hr' hs']
          have hsca := Real.sin_sq_add_cos_sq α
          have hscb := Real.sin_sq_add_cos_sq β
          nlinarith

lemma coneSuspEquiv_dist {X : Type} (d : X → X → ℝ) (p q : ConePt (SuspPt X)) :
    coneDist (suspDist d) p q =
      Real.sqrt (((coneSuspEquiv X p).1 - (coneSuspEquiv X q).1) ^ 2 +
        coneDist d (coneSuspEquiv X p).2 (coneSuspEquiv X q).2 ^ 2) := by
  have h1 := coneSuspEquiv_dist_sq d p q
  have hnonneg : 0 ≤ coneDist (suspDist d) p q := coneDist_nonneg _ _ _
  calc coneDist (suspDist d) p q
      = Real.sqrt (coneDist (suspDist d) p q ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ = Real.sqrt (((coneSuspEquiv X p).1 - (coneSuspEquiv X q).1) ^ 2 +
          coneDist d (coneSuspEquiv X p).2 (coneSuspEquiv X q).2 ^ 2) := by
        rw [h1]; rfl

noncomputable def consEuclidEquiv (k : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.cons p.1 (fun i => p.2 i))
  invFun v := (v 0, (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => v i.succ))
  left_inv p := by
    rcases p with ⟨a, v⟩
    ext
    · simp
    · rename_i i
      simp
  right_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

lemma consEuclidEquiv_dist_sq (k : ℕ) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin k)) :
    dist (consEuclidEquiv k (a, v)) (consEuclidEquiv k (b, w)) ^ 2 =
      (a - b) ^ 2 + dist v w ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  simp [consEuclidEquiv, Real.dist_eq]

end OMA.P_mo_500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  intro k X _
  induction k with
  | zero =>
    let e0 : OMA.S_mo_500323.ConePt (OMA.S_mo_500323.IterSusp 0 X) ≃
        EuclideanSpace ℝ (Fin 0) × OMA.S_mo_500323.ConePt X := {
      toFun := fun p => (0, p)
      invFun := fun q => q.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) rfl
    }
    refine ⟨e0, fun p q => ?_⟩
    have h1 : (e0 p).1 = (0 : EuclideanSpace ℝ (Fin 0)) := rfl
    have h2 : (e0 q).1 = (0 : EuclideanSpace ℝ (Fin 0)) := rfl
    have h3 : (e0 p).2 = p := rfl
    have h4 : (e0 q).2 = q := rfl
    rw [h1, h2, h3, h4, dist_self]
    simp only [OMA.S_mo_500323.iterSuspDist, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    exact (Real.sqrt_sq (OMA.P_mo_500323.coneDist_nonneg (dist : X → X → ℝ) p q)).symm
  | succ k ih =>
    obtain ⟨ek, hek⟩ := ih
    let e1 : OMA.S_mo_500323.ConePt (OMA.S_mo_500323.IterSusp (k + 1) X) ≃
        ℝ × OMA.S_mo_500323.ConePt (OMA.S_mo_500323.IterSusp k X) :=
      OMA.P_mo_500323.coneSuspEquiv (OMA.S_mo_500323.IterSusp k X)
    let e2 : ℝ × OMA.S_mo_500323.ConePt (OMA.S_mo_500323.IterSusp k X) ≃
        ℝ × (EuclideanSpace ℝ (Fin k) × OMA.S_mo_500323.ConePt X) :=
      Equiv.prodCongr (Equiv.refl ℝ) ek
    let e3 : ℝ × (EuclideanSpace ℝ (Fin k) × OMA.S_mo_500323.ConePt X) ≃
        (ℝ × EuclideanSpace ℝ (Fin k)) × OMA.S_mo_500323.ConePt X :=
      (Equiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin k)) (OMA.S_mo_500323.ConePt X)).symm
    let e4 : (ℝ × EuclideanSpace ℝ (Fin k)) × OMA.S_mo_500323.ConePt X ≃
        EuclideanSpace ℝ (Fin (k + 1)) × OMA.S_mo_500323.ConePt X :=
      Equiv.prodCongr (OMA.P_mo_500323.consEuclidEquiv k) (Equiv.refl _)
    let e := ((e1.trans e2).trans e3).trans e4
    refine ⟨e, fun p q => ?_⟩
    have hstep := OMA.P_mo_500323.coneSuspEquiv_dist
      (OMA.S_mo_500323.iterSuspDist k dist) p q
    have hih := hek (e1 p).2 (e1 q).2
    have hih_sq : OMA.S_mo_500323.coneDist (OMA.S_mo_500323.iterSuspDist k dist) (e1 p).2 (e1 q).2 ^ 2 =
        dist (ek (e1 p).2).1 (ek (e1 q).2).1 ^ 2 +
          OMA.S_mo_500323.coneDist dist (ek (e1 p).2).2 (ek (e1 q).2).2 ^ 2 := by
      rw [hih, Real.sq_sqrt (by positivity)]
    change OMA.S_mo_500323.coneDist (OMA.S_mo_500323.suspDist (OMA.S_mo_500323.iterSuspDist k dist)) p q = _
    rw [hstep]
    congr 1
    have he_p1 : (e p).1 = OMA.P_mo_500323.consEuclidEquiv k ((e1 p).1, (ek (e1 p).2).1) := rfl
    have he_q1 : (e q).1 = OMA.P_mo_500323.consEuclidEquiv k ((e1 q).1, (ek (e1 q).2).1) := rfl
    have he_p2 : (e p).2 = (ek (e1 p).2).2 := rfl
    have he_q2 : (e q).2 = (ek (e1 q).2).2 := rfl
    rw [he_p1, he_q1, he_p2, he_q2, OMA.P_mo_500323.consEuclidEquiv_dist_sq]
    change ((e1 p).1 - (e1 q).1) ^ 2 +
        OMA.S_mo_500323.coneDist (OMA.S_mo_500323.iterSuspDist k dist) (e1 p).2 (e1 q).2 ^ 2 = _
    rw [hih_sq]
    ring
