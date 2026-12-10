import OMAStatements.S_mo_446330

/-!
# Proof of MO 446330

We prove that for every discrete torsion-free Fuchsian group `Γ` acting on the hyperboloid model
`H2`, there exist three centers `x₁, x₂, x₃ ∈ H2` whose Dirichlet domains are fundamental regions
for `Γ` such that every complete unit-speed geodesic in `H2` is non-exceptional relative to at
least one of `x₁, x₂, x₃`.

## Proof Outline
1. Establish Minkowski bilinear form bounds (`-⟨a, c⟩ ≤ 2(-⟨a, b⟩)(-⟨b, c⟩)`) and prove that
   `dirichletDomain Γ x` with interior `dirichletInterior Γ x` is a fundamental region for every
   `x ∈ H2` (using radial projective contraction toward `x` for `closure U = R`).
2. Fix `x₁ := originH2`, whose `Γ`-orbit of Dirichlet vertices `V₁_orb` is countable. Choose `x₂`
   outside the countable bad locus `Bad₂` so that `V₁_orb ∩ V₂_orb = ∅`.
3. Show that every complete geodesic exceptional for both `x₁` and `x₂` has image contained in a
   countable family `C` of geodesics (side-bisectors of `x₁`, side-bisectors of `x₂`, and geodesics
   joining a point of `V₁_orb` to a point of `V₂_orb`).
4. Prove via elementary Lipschitz box coverings and Fubini slice finiteness that for each `η ∈ C`,
   the 2D coordinate locus of centers `x₃` for which a `Γ`-lift of `η` hits a vertex or lies in a
   side-bisector of `dirichletDomain Γ x₃` has Lebesgue measure zero. Choosing `x₃` outside this
   countable union of null sets yields the result.
-/

namespace MO446330Proof

open OMA.S_mo_446330
open scoped ENNReal

/-! ### Section 1: Minkowski Geometry and Hyperbolic Distance -/

lemma mink_symm (x y : Fin 3 → ℝ) : mink x y = mink y x := by
  unfold mink; ring

lemma mink_add_left (x y z : Fin 3 → ℝ) : mink (x + y) z = mink x z + mink y z := by
  simp only [mink, Pi.add_apply]; ring

lemma mink_add_right (x y z : Fin 3 → ℝ) : mink x (y + z) = mink x y + mink x z := by
  simp only [mink, Pi.add_apply]; ring

lemma mink_sub_left (x y z : Fin 3 → ℝ) : mink (x - y) z = mink x z - mink y z := by
  simp only [mink, Pi.sub_apply]; ring

lemma mink_sub_right (x y z : Fin 3 → ℝ) : mink x (y - z) = mink x y - mink x z := by
  simp only [mink, Pi.sub_apply]; ring

lemma mink_smul_left (c : ℝ) (x y : Fin 3 → ℝ) : mink (c • x) y = c * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

lemma mink_smul_right (c : ℝ) (x y : Fin 3 → ℝ) : mink x (c • y) = c * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

lemma mink_zero_left (y : Fin 3 → ℝ) : mink 0 y = 0 := by
  simp [mink]

lemma mink_zero_right (x : Fin 3 → ℝ) : mink x 0 = 0 := by
  simp [mink]

lemma mink_neg_left (x y : Fin 3 → ℝ) : mink (-x) y = -mink x y := by
  simp only [mink, Pi.neg_apply]; ring

lemma mink_neg_right (x y : Fin 3 → ℝ) : mink x (-y) = -mink x y := by
  simp only [mink, Pi.neg_apply]; ring

lemma H2.ext {x y : H2} (h : x.1 = y.1) : x = y := Subtype.ext h

lemma neg_mink_pos (x y : H2) : 0 < -mink x.1 y.1 := by
  have hx := x.2.1; have hy := y.2.1; have hx0 := x.2.2; have hy0 := y.2.2
  unfold mink at hx hy ⊢
  have hsq : (x.1 1 * y.1 1 + x.1 2 * y.1 2) ^ 2 < (x.1 0 * y.1 0) ^ 2 := by
    have h1 : (x.1 0) ^ 2 = 1 + (x.1 1) ^ 2 + (x.1 2) ^ 2 := by linarith
    have h2 : (y.1 0) ^ 2 = 1 + (y.1 1) ^ 2 + (y.1 2) ^ 2 := by linarith
    have h3 : (x.1 0 * y.1 0) ^ 2 - (x.1 1 * y.1 1 + x.1 2 * y.1 2) ^ 2 =
        1 + (x.1 1) ^ 2 + (x.1 2) ^ 2 + (y.1 1) ^ 2 + (y.1 2) ^ 2 +
          (x.1 1 * y.1 2 - x.1 2 * y.1 1) ^ 2 := by
      calc (x.1 0 * y.1 0) ^ 2 - (x.1 1 * y.1 1 + x.1 2 * y.1 2) ^ 2
          = (x.1 0) ^ 2 * (y.1 0) ^ 2 - (x.1 1 * y.1 1 + x.1 2 * y.1 2) ^ 2 := by ring
        _ = (1 + (x.1 1) ^ 2 + (x.1 2) ^ 2) * (1 + (y.1 1) ^ 2 + (y.1 2) ^ 2) -
            (x.1 1 * y.1 1 + x.1 2 * y.1 2) ^ 2 := by rw [h1, h2]
        _ = _ := by ring
    nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (y.1 1), sq_nonneg (y.1 2),
      sq_nonneg (x.1 1 * y.1 2 - x.1 2 * y.1 1)]
  nlinarith [mul_pos hx0 hy0]

lemma neg_mink_ge_one (x y : H2) : 1 ≤ -mink x.1 y.1 := by
  have hx := x.2.1; have hy := y.2.1; have hx0 := x.2.2; have hy0 := y.2.2
  have hpos := neg_mink_pos x y
  unfold mink at hx hy hpos ⊢
  have hdiff : (x.1 0 + y.1 0) * (x.1 0 - y.1 0) =
      (x.1 1 + y.1 1) * (x.1 1 - y.1 1) + (x.1 2 + y.1 2) * (x.1 2 - y.1 2) := by
    linear_combination hy - hx
  have hS_eq : (x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2 =
      2 + 2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2) := by
    linear_combination -hx - hy
  have hS : 2 < (x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2 := by
    linarith
  have hid : (x.1 0 + y.1 0) ^ 2 * (2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1)) =
      ((x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2) *
        ((x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2) +
      ((x.1 1 + y.1 1) * (x.1 2 - y.1 2) - (x.1 2 + y.1 2) * (x.1 1 - y.1 1)) ^ 2 := by
    have h2 : 2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1) =
        -(x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2 := by
      linear_combination -hx - hy
    rw [h2]
    linear_combination -((x.1 0 + y.1 0) * (x.1 0 - y.1 0) +
      ((x.1 1 + y.1 1) * (x.1 1 - y.1 1) + (x.1 2 + y.1 2) * (x.1 2 - y.1 2))) * hdiff
  have hnn : 0 ≤ (x.1 0 + y.1 0) ^ 2 *
      (2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1)) := by
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have hSpos : 0 < (x.1 0 + y.1 0) ^ 2 := by positivity
  have hge0 : 0 ≤ 2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1) :=
    nonneg_of_mul_nonneg_right hnn hSpos
  linarith

lemma neg_mink_eq_one_iff (x y : H2) : -mink x.1 y.1 = 1 ↔ x = y := by
  constructor
  · intro h
    have hx := x.2.1; have hy := y.2.1; have hx0 := x.2.2; have hy0 := y.2.2
    have hpos := neg_mink_pos x y
    unfold mink at hx hy hpos h
    have hdiff : (x.1 0 + y.1 0) * (x.1 0 - y.1 0) =
        (x.1 1 + y.1 1) * (x.1 1 - y.1 1) + (x.1 2 + y.1 2) * (x.1 2 - y.1 2) := by
      linear_combination hy - hx
    have hS_eq : (x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2 =
        2 + 2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2) := by
      linear_combination -hx - hy
    have hS : 2 < (x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2 := by
      linarith
    have hid : (x.1 0 + y.1 0) ^ 2 * (2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1)) =
        ((x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2) *
          ((x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2) +
        ((x.1 1 + y.1 1) * (x.1 2 - y.1 2) - (x.1 2 + y.1 2) * (x.1 1 - y.1 1)) ^ 2 := by
      have h2 : 2 * (x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1) =
          -(x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2 := by
        linear_combination -hx - hy
      rw [h2]
      linear_combination -((x.1 0 + y.1 0) * (x.1 0 - y.1 0) +
        ((x.1 1 + y.1 1) * (x.1 1 - y.1 1) + (x.1 2 + y.1 2) * (x.1 2 - y.1 2))) * hdiff
    have h0 : x.1 0 * y.1 0 - x.1 1 * y.1 1 - x.1 2 * y.1 2 - 1 = 0 := by linarith
    rw [h0, mul_zero, mul_zero] at hid
    have h12 : (x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2 = 0 := by
      by_contra hne
      have hpos12 : 0 < (x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne)
      have hmul : 0 < ((x.1 0 + y.1 0) ^ 2 - (x.1 1 + y.1 1) ^ 2 - (x.1 2 + y.1 2) ^ 2) *
          ((x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2) := mul_pos (by linarith) hpos12
      linarith [sq_nonneg ((x.1 1 + y.1 1) * (x.1 2 - y.1 2) - (x.1 2 + y.1 2) * (x.1 1 - y.1 1))]
    have hx1 : x.1 1 = y.1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (x.1 1 - y.1 1), sq_nonneg (x.1 2 - y.1 2)]))
    have hx2 : x.1 2 = y.1 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (x.1 1 - y.1 1), sq_nonneg (x.1 2 - y.1 2)]))
    have hx0' : x.1 0 = y.1 0 := by
      rw [hx1, hx2] at hdiff
      have hprod : (x.1 0 + y.1 0) * (x.1 0 - y.1 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by linarith))
    apply H2.ext
    ext i
    match i with
    | 0 => exact hx0'
    | 1 => exact hx1
    | 2 => exact hx2
  · rintro rfl; rw [x.2.1]; norm_num

lemma neg_mink_gt_one_of_ne {x y : H2} (h : x ≠ y) : 1 < -mink x.1 y.1 :=
  lt_of_le_of_ne (neg_mink_ge_one x y) fun heq => h ((neg_mink_eq_one_iff x y).mp heq.symm)

noncomputable def arccoshR (u : ℝ) : ℝ :=
  Real.log (u + Real.sqrt (u ^ 2 - 1))

lemma arccoshR_strictMono : StrictMonoOn arccoshR (Set.Ici 1) := by
  intro u hu v hv huv
  unfold arccoshR
  have h1 : 0 < u + Real.sqrt (u ^ 2 - 1) := by
    have : 0 ≤ Real.sqrt (u ^ 2 - 1) := Real.sqrt_nonneg _
    linarith [Set.mem_Ici.mp hu]
  have hsq : u ^ 2 - 1 < v ^ 2 - 1 := by nlinarith [Set.mem_Ici.mp hu]
  have hsr : Real.sqrt (u ^ 2 - 1) ≤ Real.sqrt (v ^ 2 - 1) := Real.sqrt_le_sqrt hsq.le
  exact Real.log_lt_log h1 (by linarith)

lemma hypDist_le_iff (x y z w : H2) :
    hypDist x y ≤ hypDist z w ↔ -mink x.1 y.1 ≤ -mink z.1 w.1 :=
  arccoshR_strictMono.le_iff_le (neg_mink_ge_one x y) (neg_mink_ge_one z w)

lemma hypDist_lt_iff (x y z w : H2) :
    hypDist x y < hypDist z w ↔ -mink x.1 y.1 < -mink z.1 w.1 :=
  arccoshR_strictMono.lt_iff_lt (neg_mink_ge_one x y) (neg_mink_ge_one z w)

lemma hypDist_eq_iff (x y z w : H2) :
    hypDist x y = hypDist z w ↔ -mink x.1 y.1 = -mink z.1 w.1 := by
  constructor
  · intro h
    exact le_antisymm ((hypDist_le_iff _ _ _ _).mp h.le) ((hypDist_le_iff _ _ _ _).mp h.ge)
  · intro h; unfold hypDist; rw [h]

lemma hypDist_symm (x y : H2) : hypDist x y = hypDist y x := by
  unfold hypDist; rw [mink_symm]

lemma hypDist_self (x : H2) : hypDist x x = 0 := by
  unfold hypDist; rw [x.2.1]; norm_num

lemma hypDist_act (g : HypIsom) (x y : H2) : hypDist (g.act x) (g.act y) = hypDist x y := by
  unfold hypDist HypIsom.act; rw [g.pres_mink]

lemma mink_orth_nonneg {b : H2} {u : Fin 3 → ℝ} (h : mink b.1 u = 0) : 0 ≤ mink u u := by
  have hb := b.2.1; have hb0 := b.2.2
  unfold mink at hb h ⊢
  have h1 : b.1 0 * u 0 = b.1 1 * u 1 + b.1 2 * u 2 := by linarith
  have hcs : (b.1 0 * u 0) ^ 2 ≤ ((b.1 1) ^ 2 + (b.1 2) ^ 2) * (u 1 ^ 2 + u 2 ^ 2) := by
    rw [h1]
    nlinarith [sq_nonneg (b.1 1 * u 2 - b.1 2 * u 1)]
  have hb12 : (b.1 1) ^ 2 + (b.1 2) ^ 2 = (b.1 0) ^ 2 - 1 := by linarith
  rw [hb12] at hcs
  have h2 : (b.1 0) ^ 2 * (-u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ≥ u 1 ^ 2 + u 2 ^ 2 := by nlinarith
  have hpos : 0 < (b.1 0) ^ 2 := by positivity
  nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]

lemma mink_orth_pos {b : H2} {u : Fin 3 → ℝ} (h : mink b.1 u = 0) (hu : u ≠ 0) : 0 < mink u u := by
  have hb := b.2.1; have hb0 := b.2.2
  unfold mink at hb h ⊢
  have h1 : b.1 0 * u 0 = b.1 1 * u 1 + b.1 2 * u 2 := by linarith
  have hcs : (b.1 0 * u 0) ^ 2 ≤ ((b.1 1) ^ 2 + (b.1 2) ^ 2) * (u 1 ^ 2 + u 2 ^ 2) := by
    rw [h1]
    nlinarith [sq_nonneg (b.1 1 * u 2 - b.1 2 * u 1)]
  have hb12 : (b.1 1) ^ 2 + (b.1 2) ^ 2 = (b.1 0) ^ 2 - 1 := by linarith
  rw [hb12] at hcs
  have h2 : (b.1 0) ^ 2 * (-u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ≥ u 1 ^ 2 + u 2 ^ 2 := by nlinarith
  have hu12 : 0 < u 1 ^ 2 + u 2 ^ 2 := by
    by_contra hle
    have hle' : u 1 ^ 2 + u 2 ^ 2 ≤ 0 := not_lt.mp hle
    have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u 1), sq_nonneg (u 2)])
    have hu2 : u 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u 1), sq_nonneg (u 2)])
    have hu0 : u 0 = 0 := by
      have : b.1 0 * u 0 = 0 := by rw [h1, hu1, hu2]; ring
      exact (mul_eq_zero.mp this).resolve_left hb0.ne'
    apply hu; ext i
    match i with
    | 0 => exact hu0
    | 1 => exact hu1
    | 2 => exact hu2
  have hpos : 0 < (b.1 0) ^ 2 := by positivity
  nlinarith

lemma neg_mink_le_two_mul (a b c : H2) :
    -mink a.1 c.1 ≤ 2 * (-mink a.1 b.1) * (-mink b.1 c.1) := by
  let α : ℝ := -mink a.1 b.1
  let β : ℝ := -mink b.1 c.1
  have hα : 1 ≤ α := neg_mink_ge_one a b
  have hβ : 1 ≤ β := neg_mink_ge_one b c
  let u : Fin 3 → ℝ := a.1 - α • b.1
  let v : Fin 3 → ℝ := c.1 - β • b.1
  have hub : mink b.1 u = 0 := by
    simp only [u, α, mink_sub_right, mink_smul_right, b.2.1, mink_symm b.1 a.1]; ring
  have hvb : mink b.1 v = 0 := by
    simp only [v, β, mink_sub_right, mink_smul_right, b.2.1]; ring
  have hwb : mink b.1 (β • u + α • v) = 0 := by
    rw [mink_add_right, mink_smul_right, mink_smul_right, hub, hvb]; ring
  have hnn : 0 ≤ mink (β • u + α • v) (β • u + α • v) := mink_orth_nonneg hwb
  have huu : mink u u = α ^ 2 - 1 := by
    simp only [u, α, mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, a.2.1, b.2.1,
      mink_symm b.1 a.1]
    ring
  have hvv : mink v v = β ^ 2 - 1 := by
    simp only [v, β, mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, c.2.1, b.2.1,
      mink_symm c.1 b.1]
    ring
  have huv : mink u v = mink a.1 c.1 + α * β := by
    simp only [u, v, α, β, mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, b.2.1]
    ring
  have hexp : mink (β • u + α • v) (β • u + α • v) =
      β ^ 2 * mink u u + 2 * α * β * mink u v + α ^ 2 * mink v v := by
    simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_symm v u]; ring
  rw [hexp, huu, hvv, huv] at hnn
  have h2αβ : 0 < 2 * α * β := by positivity
  nlinarith

lemma hypDist_le_of_neg_mink_le {x y : H2} {M : ℝ} (h : -mink x.1 y.1 ≤ M) :
    hypDist x y ≤ Real.log (2 * M) := by
  unfold hypDist
  have hu : 1 ≤ -mink x.1 y.1 := neg_mink_ge_one x y
  have hpos : 0 < -mink x.1 y.1 + Real.sqrt ((-mink x.1 y.1) ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg ((-mink x.1 y.1) ^ 2 - 1)]
  have hsr : Real.sqrt ((-mink x.1 y.1) ^ 2 - 1) ≤ -mink x.1 y.1 := by
    have : Real.sqrt ((-mink x.1 y.1) ^ 2 - 1) ^ 2 ≤ (-mink x.1 y.1) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; linarith
    nlinarith [Real.sqrt_nonneg ((-mink x.1 y.1) ^ 2 - 1)]
  exact Real.log_le_log hpos (by linarith)

/-! ### Section 2: Fuchsian Groups, Countability, and Dirichlet Fundamental Regions -/

lemma HypIsom.ext {g₁ g₂ : HypIsom} (h : g₁.mat = g₂.mat) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only [HypIsom.mk.injEq]; exact h

lemma HypIsom.act_of_mat_one {g : HypIsom} (h : g.mat = 1) (x : H2) : g.act x = x := by
  apply H2.ext; simp [HypIsom.act, h]

lemma HypIsom.act_of_mat_mul {g h gh : HypIsom} (hm : gh.mat = g.mat * h.mat) (x : H2) :
    gh.act x = g.act (h.act x) := by
  apply H2.ext; simp [HypIsom.act, hm, Matrix.mulVec_mulVec]

lemma HypIsom.act_inv_left {g h : HypIsom} (hi : h.mat * g.mat = 1) (x : H2) :
    h.act (g.act x) = x := by
  apply H2.ext; simp [HypIsom.act, Matrix.mulVec_mulVec, hi]

lemma HypIsom.act_inv_right {g h : HypIsom} (hi : g.mat * h.mat = 1) (x : H2) :
    g.act (h.act x) = x := by
  apply H2.ext; simp [HypIsom.act, Matrix.mulVec_mulVec, hi]

def originH2 : H2 :=
  ⟨![1, 0, 0], by simp [mink], by norm_num⟩

lemma proper_mink (Γ : FuchsianGroup) (x z : H2) (M : ℝ) :
    {g : HypIsom | g ∈ Γ.carrier ∧ -mink (g.act x).1 z.1 ≤ M}.Finite := by
  let M' : ℝ := max 1 (2 * M * (-mink z.1 x.1))
  refine (Γ.proper x (Real.log (2 * M'))).subset ?_
  rintro g ⟨hg, hle⟩
  refine ⟨hg, ?_⟩
  have h1 : -mink (g.act x).1 x.1 ≤ 2 * (-mink (g.act x).1 z.1) * (-mink z.1 x.1) :=
    neg_mink_le_two_mul (g.act x) z x
  have h2 : 2 * (-mink (g.act x).1 z.1) * (-mink z.1 x.1) ≤ 2 * M * (-mink z.1 x.1) := by
    have hzx : 0 < -mink z.1 x.1 := neg_mink_pos z x
    nlinarith
  exact hypDist_le_of_neg_mink_le (le_trans (le_trans h1 h2) (le_max_right _ _))

lemma countable_carrier (Γ : FuchsianGroup) : Γ.carrier.Countable := by
  have hunion : Γ.carrier ⊆
      ⋃ n : ℕ, {g : HypIsom | g ∈ Γ.carrier ∧ hypDist (g.act originH2) originH2 ≤ (n : ℝ)} := by
    intro g hg
    obtain ⟨n, hn⟩ := exists_nat_ge (hypDist (g.act originH2) originH2)
    exact Set.mem_iUnion.mpr ⟨n, hg, hn⟩
  exact (Set.countable_iUnion fun n : ℕ => (Γ.proper originH2 (n : ℝ)).countable).mono hunion

lemma continuous_mink_H2 (y : H2) : Continuous (fun z : H2 => -mink z.1 y.1) := by
  have h0 : Continuous (fun z : H2 => z.1 0) := (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous (fun z : H2 => z.1 1) := (continuous_apply 1).comp continuous_subtype_val
  have h2 : Continuous (fun z : H2 => z.1 2) := (continuous_apply 2).comp continuous_subtype_val
  have heq : (fun z : H2 => -mink z.1 y.1) =
      fun z => z.1 0 * y.1 0 - z.1 1 * y.1 1 - z.1 2 * y.1 2 := by
    ext z; unfold mink; ring
  rw [heq]
  exact ((h0.mul continuous_const).sub (h1.mul continuous_const)).sub (h2.mul continuous_const)

lemma isFundamentalRegion_dirichlet (Γ : FuchsianGroup) (x : H2) :
    IsFundamentalRegion Γ (dirichletDomain Γ x) (dirichletInterior Γ x) := by
  have hclosed : IsClosed (dirichletDomain Γ x) := by
    have heq : dirichletDomain Γ x =
        ⋂ g ∈ Γ.carrier, {z : H2 | -mink z.1 x.1 ≤ -mink z.1 (g.act x).1} := by
      ext z; simp only [dirichletDomain, Set.mem_ofPred_eq, Set.mem_iInter, hypDist_le_iff]
    rw [heq]
    exact isClosed_biInter fun g _ => isClosed_le (continuous_mink_H2 x) (continuous_mink_H2 _)
  have hopen : IsOpen (dirichletInterior Γ x) := by
    rw [isOpen_iff_forall_mem_open]
    intro z₀ hz₀
    let M : ℝ := -mink z₀.1 x.1 + 1
    have hM_pos : 0 < M := by linarith [neg_mink_ge_one z₀ x]
    let U₁ : Set H2 := {z : H2 | -mink z.1 z₀.1 < 2 ∧ -mink z.1 x.1 < M}
    have hU₁_open : IsOpen U₁ :=
      (isOpen_lt (continuous_mink_H2 z₀) continuous_const).inter
        (isOpen_lt (continuous_mink_H2 x) continuous_const)
    have hz₀_U₁ : z₀ ∈ U₁ := by
      refine ⟨?_, by linarith⟩
      rw [z₀.2.1]; norm_num
    let S : Set HypIsom := {g : HypIsom | g ∈ Γ.carrier ∧ -mink (g.act x).1 z₀.1 ≤ 4 * M}
    have hS_fin : S.Finite := proper_mink Γ x z₀ (4 * M)
    let S' : Set HypIsom := {g ∈ S | g.mat ≠ 1}
    have hS'_fin : S'.Finite := hS_fin.subset fun _ h => h.1
    let U : Set H2 := U₁ ∩ ⋂ g ∈ S', {z : H2 | -mink z.1 x.1 < -mink z.1 (g.act x).1}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro z hz g hg hg1
      rw [hypDist_lt_iff]
      by_cases hle : -mink z.1 (g.act x).1 ≤ M
      · have hgS' : g ∈ S' := by
          refine ⟨⟨hg, ?_⟩, hg1⟩
          have h1 := neg_mink_le_two_mul (g.act x) z z₀
          rw [mink_symm (g.act x).1 z.1] at h1
          have h2 : -mink z.1 z₀.1 < 2 := hz.1.1
          have h3 : 0 < -mink z.1 (g.act x).1 := neg_mink_pos z (g.act x)
          nlinarith
        exact Set.mem_iInter₂.mp hz.2 g hgS'
      · push Not at hle
        exact lt_trans hz.1.2 hle
    · refine hU₁_open.inter (hS'_fin.isOpen_biInter fun g _ => ?_)
      exact isOpen_lt (continuous_mink_H2 x) (continuous_mink_H2 _)
    · refine ⟨hz₀_U₁, Set.mem_iInter₂.mpr fun g hg => ?_⟩
      exact (hypDist_lt_iff _ _ _ _).mp (hz₀ g hg.1.1 hg.2)
  have hsub : dirichletInterior Γ x ⊆ dirichletDomain Γ x := by
    intro z hz g hg
    by_cases h1 : g.mat = 1
    · rw [HypIsom.act_of_mat_one h1]
    · exact le_of_lt (hz g hg h1)
  have hclos : closure (dirichletInterior Γ x) = dirichletDomain Γ x := by
    apply subset_antisymm (closure_minimal hsub hclosed)
    intro z hz
    let u : ℝ → Fin 3 → ℝ := fun τ => (1 - τ) • z.1 + τ • x.1
    have hu_neg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 ≤ -mink (u τ) (u τ) := by
      intro τ hτ
      have hzx : 1 ≤ -mink z.1 x.1 := neg_mink_ge_one z x
      have hexp : -mink (u τ) (u τ) =
          (1 - τ) ^ 2 + 2 * τ * (1 - τ) * (-mink z.1 x.1) + τ ^ 2 := by
        simp only [u, mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, z.2.1, x.2.1,
          mink_symm x.1 z.1]; ring
      rw [hexp]
      have hprod : 0 ≤ τ * (1 - τ) := mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)
      have h1 : (1 - τ) ^ 2 + 2 * τ * (1 - τ) + τ ^ 2 = 1 := by ring
      nlinarith
    have hu_pos0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < u τ 0 := by
      intro τ hτ
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz0 := z.2.2; have hx0 := x.2.2
      by_cases hτ0 : τ = 0
      · subst hτ0; linarith
      · have hτp : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        have h1 : 0 ≤ (1 - τ) * z.1 0 := mul_nonneg (sub_nonneg.mpr hτ.2) hz0.le
        have h2 : 0 < τ * x.1 0 := mul_pos hτp hx0
        linarith
    let segVec : ℝ → Fin 3 → ℝ := fun τ => (1 / Real.sqrt (-mink (u τ) (u τ))) • u τ
    have hseg_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, mink (segVec τ) (segVec τ) = -1 ∧ 0 < segVec τ 0 := by
      intro τ hτ
      have h1 : 0 < -mink (u τ) (u τ) := lt_of_lt_of_le zero_lt_one (hu_neg τ hτ)
      have hsr : 0 < Real.sqrt (-mink (u τ) (u τ)) := Real.sqrt_pos.mpr h1
      constructor
      · simp only [segVec, mink_smul_left, mink_smul_right]
        have hsq : Real.sqrt (-mink (u τ) (u τ)) * Real.sqrt (-mink (u τ) (u τ)) =
            -mink (u τ) (u τ) := Real.mul_self_sqrt h1.le
        field_simp [hsr.ne']; linarith
      · simp only [segVec, Pi.smul_apply, smul_eq_mul]
        exact mul_pos (div_pos one_pos hsr) (hu_pos0 τ hτ)
    let seq : ℕ → H2 := fun n =>
      ⟨segVec (1 / ((n : ℝ) + 1)),
        hseg_mem _ ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
    have hseq_in : ∀ n : ℕ, seq n ∈ dirichletInterior Γ x := by
      intro n g hg hg1
      rw [hypDist_lt_iff]
      set τ : ℝ := 1 / ((n : ℝ) + 1)
      have hτ0 : 0 < τ := by positivity
      have hτ1 : τ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsr : 0 < Real.sqrt (-mink (u τ) (u τ)) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hu_neg τ ⟨hτ0.le, hτ1⟩))
      have hlin : mink (u τ) ((g.act x).1 - x.1) < 0 := by
        rw [mink_add_left, mink_smul_left, mink_smul_left, mink_sub_right, mink_sub_right]
        have hz_le : mink z.1 (g.act x).1 - mink z.1 x.1 ≤ 0 := by
          have := (hypDist_le_iff _ _ _ _).mp (hz g hg); linarith
        have hx_lt : mink x.1 (g.act x).1 - mink x.1 x.1 < 0 := by
          have hne : g.act x ≠ x := Γ.free g hg hg1 x
          have hgt : 1 < -mink x.1 (g.act x).1 := neg_mink_gt_one_of_ne hne.symm
          rw [x.2.1]; linarith
        nlinarith
      change -mink (segVec τ) x.1 < -mink (segVec τ) (g.act x).1
      have : mink (segVec τ) ((g.act x).1 - x.1) < 0 := by
        simp only [segVec, mink_smul_left]
        exact mul_neg_of_pos_of_neg (div_pos one_pos hsr) hlin
      rw [mink_sub_right] at this; linarith
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds z) := by
      refine tendsto_subtype_rng.mpr ?_
      have hτ_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcont_u : Continuous u := by
        refine continuous_pi fun i => ?_
        simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      have hcont_m : Continuous (fun τ => -mink (u τ) (u τ)) := by
        have heq : (fun τ => -mink (u τ) (u τ)) =
            fun τ => (u τ 0) ^ 2 - (u τ 1) ^ 2 - (u τ 2) ^ 2 := by
          ext τ; unfold mink; ring
        rw [heq]
        have c0 : Continuous (fun τ => u τ 0) := (continuous_apply 0).comp hcont_u
        have c1 : Continuous (fun τ => u τ 1) := (continuous_apply 1).comp hcont_u
        have c2 : Continuous (fun τ => u τ 2) := (continuous_apply 2).comp hcont_u
        exact ((c0.pow 2).sub (c1.pow 2)).sub (c2.pow 2)
      have hcont_seg : ContinuousAt segVec 0 := by
        have hsr0 : Real.sqrt (-mink (u 0) (u 0)) ≠ 0 := by
          have : u 0 = z.1 := by ext i; simp [u]
          rw [this, z.2.1]; norm_num
        have hc1 : ContinuousAt (fun τ => (1 : ℝ) / Real.sqrt (-mink (u τ) (u τ))) 0 :=
          continuousAt_const.div (Real.continuous_sqrt.comp hcont_m).continuousAt hsr0
        exact hc1.smul hcont_u.continuousAt
      have hseg0 : segVec 0 = z.1 := by
        have hu0 : u 0 = z.1 := by ext i; simp [u]
        simp [segVec, hu0, z.2.1]
      rw [← hseg0]
      exact hcont_seg.tendsto.comp hτ_lim
    exact mem_closure_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_in)
  have hcover : ∀ z : H2, ∃ g ∈ Γ.carrier, g.act z ∈ dirichletDomain Γ x := by
    intro z
    let S : Set HypIsom := {h : HypIsom | h ∈ Γ.carrier ∧ -mink (h.act x).1 z.1 ≤ -mink x.1 z.1}
    have hS_fin : S.Finite := proper_mink Γ x z (-mink x.1 z.1)
    obtain ⟨e, he, he1⟩ := Γ.one_mem
    have heS : e ∈ hS_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨he, by rw [HypIsom.act_of_mat_one he1]⟩
    obtain ⟨h₀, hh₀_mem, hh₀_min⟩ :=
      Finset.exists_min_image hS_fin.toFinset (fun h => -mink (h.act x).1 z.1) ⟨e, heS⟩
    have hh₀ : h₀ ∈ Γ.carrier := (hS_fin.mem_toFinset.mp hh₀_mem).1
    have hh₀_le : ∀ k ∈ Γ.carrier, -mink (h₀.act x).1 z.1 ≤ -mink (k.act x).1 z.1 := by
      intro k hk
      by_cases hkS : -mink (k.act x).1 z.1 ≤ -mink x.1 z.1
      · exact hh₀_min k (hS_fin.mem_toFinset.mpr ⟨hk, hkS⟩)
      · push Not at hkS
        exact le_trans (hS_fin.mem_toFinset.mp hh₀_mem).2 hkS.le
    obtain ⟨g, hg, hgh, hhg⟩ := Γ.inv_mem h₀ hh₀
    refine ⟨g, hg, fun k hk => ?_⟩
    rw [hypDist_le_iff]
    obtain ⟨h₀k, hh₀k, hh₀k_mat⟩ := Γ.mul_mem h₀ hh₀ k hk
    have h1 : -mink (g.act z).1 x.1 = -mink (h₀.act x).1 z.1 := by
      have := h₀.pres_mink (g.act z).1 x.1
      rw [← this, show h₀.mat.mulVec (g.act z).1 = z.1 from
        congrArg Subtype.val (HypIsom.act_inv_right hgh z), mink_symm]
      rfl
    have h2 : -mink (g.act z).1 (k.act x).1 = -mink (h₀k.act x).1 z.1 := by
      have := h₀.pres_mink (g.act z).1 (k.act x).1
      rw [← this, show h₀.mat.mulVec (g.act z).1 = z.1 from
        congrArg Subtype.val (HypIsom.act_inv_right hgh z),
        show h₀.mat.mulVec (k.act x).1 = (h₀k.act x).1 from
          (congrArg Subtype.val (HypIsom.act_of_mat_mul hh₀k_mat x)).symm,
        mink_symm]
    rw [h1, h2]
    exact hh₀_le h₀k hh₀k
  have hdisj : ∀ g ∈ Γ.carrier, g.mat ≠ 1 →
      ∀ z ∈ dirichletInterior Γ x, g.act z ∉ dirichletInterior Γ x := by
    intro g hg hg1 z hz hgz
    obtain ⟨gi, hgi, hggi, hgig⟩ := Γ.inv_mem g hg
    have hgi1 : gi.mat ≠ 1 := by
      intro h0; rw [h0, Matrix.mul_one] at hggi; exact hg1 hggi
    have h1 : hypDist z x < hypDist z (gi.act x) := hz gi hgi hgi1
    have h2 : hypDist (g.act z) x < hypDist (g.act z) (g.act x) := hgz g hg hg1
    have heq1 : hypDist (g.act z) x = hypDist z (gi.act x) := by
      rw [← hypDist_act gi (g.act z) x, HypIsom.act_inv_left hgig]
    rw [heq1, hypDist_act] at h2
    exact lt_irrefl _ (lt_trans h1 h2)
  exact ⟨hclosed, hopen, hsub, hclos, hcover, hdisj⟩

/-! ### Section 3: Lorentzian Cross Product, Geodesics, and Equidistant Uniqueness -/

def minkCross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 0 * b 2 - a 2 * b 0, a 1 * b 0 - a 0 * b 1]

lemma mink_minkCross_left (a b : Fin 3 → ℝ) : mink (minkCross a b) a = 0 := by
  simp only [mink, minkCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

lemma mink_minkCross_right (a b : Fin 3 → ℝ) : mink (minkCross a b) b = 0 := by
  simp only [mink, minkCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

lemma minkCross_eq_zero_imp {a b : Fin 3 → ℝ} (hw : minkCross a b = 0) (ha : a ≠ 0) :
    ∃ c : ℝ, b = c • a := by
  have h0 : a 1 * b 2 - a 2 * b 1 = 0 := by
    have := congrFun hw 0; simpa [minkCross] using this
  have h1 : a 0 * b 2 - a 2 * b 0 = 0 := by
    have := congrFun hw 1; simpa [minkCross] using this
  have h2 : a 1 * b 0 - a 0 * b 1 = 0 := by
    have := congrFun hw 2; simpa [minkCross] using this
  by_cases ha0 : a 0 ≠ 0
  · refine ⟨b 0 / a 0, ?_⟩
    ext i
    match i with
    | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]
    | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]; linarith
    | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]; linarith
  · push Not at ha0
    by_cases ha1 : a 1 ≠ 0
    · refine ⟨b 1 / a 1, ?_⟩
      ext i
      match i with
      | 0 =>
        simp only [Pi.smul_apply, smul_eq_mul, ha0, mul_zero]
        rw [ha0, zero_mul, sub_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left ha1
      | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha1]
      | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha1]; linarith
    · push Not at ha1
      have ha2 : a 2 ≠ 0 := by
        intro h; apply ha; ext i
        match i with
        | 0 => exact ha0
        | 1 => exact ha1
        | 2 => exact h
      refine ⟨b 2 / a 2, ?_⟩
      ext i
      match i with
      | 0 =>
        simp only [Pi.smul_apply, smul_eq_mul, ha0, mul_zero]
        rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left ha2
      | 1 =>
        simp only [Pi.smul_apply, smul_eq_mul, ha1, mul_zero]
        rw [ha1, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha2
      | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha2]

lemma minkCross_ne_zero_of_three_distinct {v v₁ v₂ : H2}
    (h01 : v ≠ v₁) (h02 : v ≠ v₂) (h12 : v₁ ≠ v₂) :
    minkCross (v₁.1 - v.1) (v₂.1 - v.1) ≠ 0 := by
  intro hw
  have ha : v₁.1 - v.1 ≠ 0 := fun h => h01 (H2.ext (sub_eq_zero.mp h).symm)
  obtain ⟨c, hc⟩ := minkCross_eq_zero_imp hw ha
  have hv2 : v₂.1 = (1 - c) • v.1 + c • v₁.1 := by
    ext i
    have := congrFun hc i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
    linarith
  have hm : mink v₂.1 v₂.1 = -1 + 2 * c * (1 - c) * (1 + mink v.1 v₁.1) := by
    rw [hv2, mink_add_left, mink_add_right, mink_add_right, mink_smul_left, mink_smul_right,
      mink_smul_left, mink_smul_right, mink_smul_left, mink_smul_right, mink_smul_left,
      mink_smul_right, v.2.1, v₁.2.1, mink_symm v₁.1 v.1]
    ring
  rw [v₂.2.1] at hm
  have hgt : 1 < -mink v.1 v₁.1 := neg_mink_gt_one_of_ne h01
  have hzero : c * (1 - c) = 0 := by nlinarith
  rcases mul_eq_zero.mp hzero with rfl | hc1
  · apply h02; apply H2.ext; rw [hv2]; ext i; simp
  · have hc' : c = 1 := by linarith
    apply h12; apply H2.ext; rw [hv2, hc']; ext i; simp

lemma eq_smul_minkCross {a b x : Fin 3 → ℝ} (hw : minkCross a b ≠ 0)
    (ha : mink x a = 0) (hb : mink x b = 0) :
    ∃ s : ℝ, x = s • minkCross a b := by
  set w := minkCross a b
  have hc0 : x 1 * w 2 - x 2 * w 1 = 0 := by
    unfold mink at ha hb; simp only [w, minkCross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination b 0 * ha - a 0 * hb
  have hc1 : x 2 * w 0 - x 0 * w 2 = 0 := by
    unfold mink at ha hb; simp only [w, minkCross, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -b 1 * ha + a 1 * hb
  have hc2 : x 0 * w 1 - x 1 * w 0 = 0 := by
    unfold mink at ha hb; simp only [w, minkCross, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -b 2 * ha + a 2 * hb
  have hwnorm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≠ 0 := by
    intro h0; apply hw; ext i
    match i with
    | 0 => exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
    | 1 => exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
    | 2 => exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
  refine ⟨(x 0 * w 0 + x 1 * w 1 + x 2 * w 2) / (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2), ?_⟩
  ext i
  match i with
  | 0 =>
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hwnorm]
    linear_combination w 1 * hc2 - w 2 * hc1
  | 1 =>
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hwnorm]
    linear_combination w 2 * hc0 - w 0 * hc2
  | 2 =>
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hwnorm]
    linear_combination w 0 * hc1 - w 1 * hc0

lemma H2_eq_pm_of_eq_smul {w : Fin 3 → ℝ} {x : H2} {s : ℝ} (hx : x.1 = s • w) :
    mink w w < 0 ∧
      (x.1 = (1 / Real.sqrt (-mink w w)) • w ∨ x.1 = (-(1 / Real.sqrt (-mink w w))) • w) := by
  have hm : s ^ 2 * mink w w = -1 := by
    have := x.2.1; rw [hx, mink_smul_left, mink_smul_right] at this; linarith
  have hneg : mink w w < 0 := by nlinarith [sq_nonneg s]
  have hsr : 0 < Real.sqrt (-mink w w) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (1 / Real.sqrt (-mink w w)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    field_simp [hneg.ne]; linarith
  have hs_pm : s = 1 / Real.sqrt (-mink w w) ∨ s = -(1 / Real.sqrt (-mink w w)) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq
  refine ⟨hneg, ?_⟩
  rcases hs_pm with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

lemma unique_H2_of_mink_orth {a b : Fin 3 → ℝ} (hw : minkCross a b ≠ 0) {x y : H2}
    (hx1 : mink x.1 a = 0) (hx2 : mink x.1 b = 0)
    (hy1 : mink y.1 a = 0) (hy2 : mink y.1 b = 0) : x = y := by
  obtain ⟨sx, hsx⟩ := eq_smul_minkCross hw hx1 hx2
  obtain ⟨sy, hsy⟩ := eq_smul_minkCross hw hy1 hy2
  obtain ⟨_, hxpm⟩ := H2_eq_pm_of_eq_smul hsx
  obtain ⟨_, hypm⟩ := H2_eq_pm_of_eq_smul hsy
  rcases hxpm with hx' | hx' <;> rcases hypm with hy' | hy'
  · exact H2.ext (hx'.trans hy'.symm)
  · exfalso
    have hx0 := x.2.2; have hy0 := y.2.2
    rw [hx', Pi.smul_apply, smul_eq_mul] at hx0
    rw [hy', Pi.smul_apply, smul_eq_mul] at hy0
    linarith
  · exfalso
    have hx0 := x.2.2; have hy0 := y.2.2
    rw [hx', Pi.smul_apply, smul_eq_mul] at hx0
    rw [hy', Pi.smul_apply, smul_eq_mul] at hy0
    linarith
  · exact H2.ext (hx'.trans hy'.symm)

lemma cosh_add' (a b : ℝ) :
    Real.cosh (a + b) = Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b := by
  simp only [Real.cosh_eq, Real.sinh_eq, Real.exp_add, neg_add]; ring

lemma sinh_add' (a b : ℝ) :
    Real.sinh (a + b) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by
  simp only [Real.cosh_eq, Real.sinh_eq, Real.exp_add, neg_add]; ring

lemma vec_mem_H2 (γ : HypGeodesic) (t : ℝ) :
    mink (γ.vec t) (γ.vec t) = -1 ∧ 0 < γ.vec t 0 := by
  constructor
  · simp only [HypGeodesic.vec, mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
      γ.base.2.1, γ.dir_orth, γ.dir_unit, mink_symm γ.dir γ.base.1]
    have := Real.cosh_sq_sub_sinh_sq t; linarith
  · have hb := γ.base.2.1; have hb0 := γ.base.2.2; have ho := γ.dir_orth; have hu := γ.dir_unit
    unfold mink at hb ho hu
    have h1 : γ.base.1 0 * γ.dir 0 = γ.base.1 1 * γ.dir 1 + γ.base.1 2 * γ.dir 2 := by linarith
    have hcs : (γ.base.1 0 * γ.dir 0) ^ 2 ≤
        ((γ.base.1 1) ^ 2 + (γ.base.1 2) ^ 2) * (γ.dir 1 ^ 2 + γ.dir 2 ^ 2) := by
      rw [h1]; nlinarith [sq_nonneg (γ.base.1 1 * γ.dir 2 - γ.base.1 2 * γ.dir 1)]
    have hb12 : (γ.base.1 1) ^ 2 + (γ.base.1 2) ^ 2 = (γ.base.1 0) ^ 2 - 1 := by linarith
    have hd12 : γ.dir 1 ^ 2 + γ.dir 2 ^ 2 = γ.dir 0 ^ 2 + 1 := by linarith
    rw [hb12, hd12] at hcs
    have hlt : γ.dir 0 ^ 2 < (γ.base.1 0) ^ 2 := by nlinarith
    have habs : |γ.dir 0| < γ.base.1 0 := by
      rw [← abs_of_pos hb0]; exact sq_lt_sq.mp hlt
    have hch : |Real.sinh t| < Real.cosh t := by
      have hsq : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
        have := Real.cosh_sq_sub_sinh_sq t; linarith
      rw [← abs_of_pos (Real.cosh_pos t)]; exact sq_lt_sq.mp hsq
    simp only [HypGeodesic.vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hprod : |Real.sinh t * γ.dir 0| < Real.cosh t * γ.base.1 0 := by
      rw [abs_mul]
      calc |Real.sinh t| * |γ.dir 0| ≤ |Real.sinh t| * γ.base.1 0 :=
            mul_le_mul_of_nonneg_left habs.le (abs_nonneg _)
        _ < Real.cosh t * γ.base.1 0 := mul_lt_mul_of_pos_right hch hb0
    linarith [neg_abs_le (Real.sinh t * γ.dir 0)]

noncomputable def evalGeodesic (γ : HypGeodesic) (t : ℝ) : H2 :=
  ⟨γ.vec t, vec_mem_H2 γ t⟩

def actGeodesic (h : HypIsom) (γ : HypGeodesic) : HypGeodesic where
  base := h.act γ.base
  dir := h.mat.mulVec γ.dir
  dir_orth := (h.pres_mink _ _).trans γ.dir_orth
  dir_unit := (h.pres_mink _ _).trans γ.dir_unit

lemma actGeodesic_vec (h : HypIsom) (γ : HypGeodesic) (t : ℝ) :
    (actGeodesic h γ).vec t = h.mat.mulVec (γ.vec t) := by
  simp [actGeodesic, HypGeodesic.vec, HypIsom.act, Matrix.mulVec_add, Matrix.mulVec_smul]

noncomputable def geodesicThrough {a b : H2} (hab : a ≠ b) : HypGeodesic where
  base := a
  dir := (1 / Real.sqrt ((-mink a.1 b.1) ^ 2 - 1)) • (b.1 + (mink a.1 b.1) • a.1)
  dir_orth := by
    simp only [mink_smul_right, mink_add_right, a.2.1]; ring
  dir_unit := by
    have hc : 1 < -mink a.1 b.1 := neg_mink_gt_one_of_ne hab
    have hpos : 0 < mink a.1 b.1 ^ 2 - 1 := by nlinarith
    have hsr : 0 < Real.sqrt (mink a.1 b.1 ^ 2 - 1) := Real.sqrt_pos.mpr hpos
    simp only [mink_smul_left, mink_smul_right, mink_add_left, mink_add_right, a.2.1, b.2.1,
      mink_symm b.1 a.1, neg_sq]
    have hsq : Real.sqrt (mink a.1 b.1 ^ 2 - 1) ^ 2 = mink a.1 b.1 ^ 2 - 1 := Real.sq_sqrt hpos.le
    field_simp [hsr.ne']
    rw [hsq]; ring

lemma geodesic_range_subset_through {a b : H2} (hab : a ≠ b) (γ : HypGeodesic)
    {t₁ t₂ : ℝ} (ha : γ.vec t₁ = a.1) (hb : γ.vec t₂ = b.1) :
    ∀ t : ℝ, ∃ s : ℝ, γ.vec t = (geodesicThrough hab).vec s := by
  let v : Fin 3 → ℝ := Real.sinh t₁ • γ.base.1 + Real.cosh t₁ • γ.dir
  have hreparam : ∀ τ : ℝ, γ.vec (t₁ + τ) = Real.cosh τ • a.1 + Real.sinh τ • v := by
    intro τ
    rw [← ha]
    ext i
    simp only [HypGeodesic.vec, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cosh_add', sinh_add']
    ring
  have hv_orth : mink a.1 v = 0 := by
    rw [← ha]
    simp only [HypGeodesic.vec, v, mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
      γ.base.2.1, γ.dir_orth, γ.dir_unit, mink_symm γ.dir γ.base.1]
    ring
  have hτ : b.1 = Real.cosh (t₂ - t₁) • a.1 + Real.sinh (t₂ - t₁) • v := by
    have := hreparam (t₂ - t₁); rw [add_sub_cancel, hb] at this; exact this
  have hmab : mink a.1 b.1 = -Real.cosh (t₂ - t₁) := by
    rw [hτ, mink_add_right, mink_smul_right, mink_smul_right, a.2.1, hv_orth]; ring
  have hsub : b.1 + (mink a.1 b.1) • a.1 = Real.sinh (t₂ - t₁) • v := by
    rw [hmab, hτ]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc : 1 < -mink a.1 b.1 := neg_mink_gt_one_of_ne hab
  have hpos : 0 < (-mink a.1 b.1) ^ 2 - 1 := by nlinarith
  have hsr : 0 < Real.sqrt ((-mink a.1 b.1) ^ 2 - 1) := Real.sqrt_pos.mpr hpos
  have hsh_sq : Real.sinh (t₂ - t₁) ^ 2 = Real.sqrt ((-mink a.1 b.1) ^ 2 - 1) ^ 2 := by
    rw [Real.sq_sqrt hpos.le, hmab]
    have := Real.cosh_sq_sub_sinh_sq (t₂ - t₁); linarith
  have hpm : Real.sinh (t₂ - t₁) = Real.sqrt ((-mink a.1 b.1) ^ 2 - 1) ∨
      Real.sinh (t₂ - t₁) = -Real.sqrt ((-mink a.1 b.1) ^ 2 - 1) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsh_sq
  have hv_eq : v = (geodesicThrough hab).dir ∨ v = -(geodesicThrough hab).dir := by
    rcases hpm with h | h
    · left
      simp only [geodesicThrough, hsub, h, smul_smul]
      rw [one_div_mul_cancel hsr.ne', one_smul]
    · right
      simp only [geodesicThrough, hsub, h, smul_smul]
      have h1 : (1 / Real.sqrt ((-mink a.1 b.1) ^ 2 - 1)) *
          (-Real.sqrt ((-mink a.1 b.1) ^ 2 - 1)) = -1 := by
        rw [mul_neg, one_div_mul_cancel hsr.ne']
      rw [h1]; ext i; simp
  intro t
  have ht := hreparam (t - t₁)
  rw [add_sub_cancel] at ht
  rcases hv_eq with hvd | hvd
  · refine ⟨t - t₁, ?_⟩
    rw [ht, hvd]; rfl
  · refine ⟨-(t - t₁), ?_⟩
    rw [ht, hvd]
    simp only [HypGeodesic.vec, geodesicThrough, Real.cosh_neg, Real.sinh_neg, smul_neg, neg_smul]

lemma geodesic_range_eq_of_subset {γ η : HypGeodesic}
    (h : ∀ t : ℝ, ∃ s : ℝ, γ.vec t = η.vec s) :
    ∀ s : ℝ, ∃ t : ℝ, η.vec s = γ.vec t := by
  have hne : evalGeodesic γ 0 ≠ evalGeodesic γ 1 := by
    intro heq
    have h01 : γ.vec 0 = γ.vec 1 := congrArg Subtype.val heq
    have hm : mink (γ.vec 0) (γ.vec 1) = -Real.cosh 1 := by
      simp only [HypGeodesic.vec, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero,
        mink_add_right, mink_smul_right, γ.base.2.1, γ.dir_orth]; ring
    rw [h01, (vec_mem_H2 γ 1).1] at hm
    have hch : (1 : ℝ) < Real.cosh 1 := by
      have : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
      have hsh : Real.sinh 1 ≠ 0 := by
        rw [Real.sinh_eq]
        have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      nlinarith [Real.cosh_pos 1, sq_pos_of_ne_zero hsh]
    linarith
  obtain ⟨s₀, hs₀⟩ := h 0
  obtain ⟨s₁, hs₁⟩ := h 1
  intro s
  obtain ⟨r, hr⟩ := geodesic_range_subset_through hne η hs₀.symm hs₁.symm s
  have hγ_eq : ∀ u : ℝ, ∃ t : ℝ, (geodesicThrough hne).vec u = γ.vec t := by
    have hdir : (geodesicThrough hne).dir = γ.dir ∨ (geodesicThrough hne).dir = -γ.dir := by
      have hm : mink (evalGeodesic γ 0).1 (evalGeodesic γ 1).1 = -Real.cosh 1 := by
        simp only [evalGeodesic, HypGeodesic.vec, Real.cosh_zero, Real.sinh_zero, one_smul,
          zero_smul, add_zero, mink_add_right, mink_smul_right, γ.base.2.1, γ.dir_orth]; ring
      have hsub : (evalGeodesic γ 1).1 +
          mink (evalGeodesic γ 0).1 (evalGeodesic γ 1).1 • (evalGeodesic γ 0).1 =
          Real.sinh 1 • γ.dir := by
        rw [hm]; ext i
        simp only [evalGeodesic, HypGeodesic.vec, Real.cosh_zero, Real.sinh_zero, one_smul,
          zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsh_pos : 0 < Real.sinh 1 := by
        rw [Real.sinh_eq]
        have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      have hsr : Real.sqrt ((-mink (evalGeodesic γ 0).1 (evalGeodesic γ 1).1) ^ 2 - 1) =
          Real.sinh 1 := by
        rw [hm]
        have hsq : (- -Real.cosh 1) ^ 2 - 1 = Real.sinh 1 ^ 2 := by
          have := Real.cosh_sq_sub_sinh_sq 1; linarith
        rw [hsq, Real.sqrt_sq hsh_pos.le]
      left
      simp only [geodesicThrough, hsub, hsr, smul_smul, one_div_mul_cancel hsh_pos.ne', one_smul]
    have hbase : (geodesicThrough hne).base.1 = γ.base.1 := by
      simp [geodesicThrough, evalGeodesic, HypGeodesic.vec]
    intro u
    rcases hdir with hd | hd
    · exact ⟨u, by simp [HypGeodesic.vec, hbase, hd]⟩
    · exact ⟨-u, by simp [HypGeodesic.vec, hbase, hd, Real.cosh_neg, Real.sinh_neg]⟩
  obtain ⟨t, ht⟩ := hγ_eq r
  exact ⟨t, hr.trans ht⟩

lemma bisector_mid_mem (x : H2) (g : HypIsom) (hne : g.act x ≠ x) :
    let c := -mink x.1 (g.act x).1
    let m := (1 / Real.sqrt (2 * (c + 1))) • (x.1 + (g.act x).1)
    mink m m = -1 ∧ 0 < m 0 := by
  intro c m
  have hc : 1 < c := neg_mink_gt_one_of_ne hne.symm
  have hpos : 0 < 2 * (c + 1) := by linarith
  have hsr : 0 < Real.sqrt (2 * (c + 1)) := Real.sqrt_pos.mpr hpos
  constructor
  · simp only [m, mink_smul_left, mink_smul_right, mink_add_left, mink_add_right,
      x.2.1, (g.act x).2.1, mink_symm (g.act x).1 x.1]
    have hsq : Real.sqrt (2 * (c + 1)) ^ 2 = 2 * (c + 1) := Real.sq_sqrt hpos.le
    field_simp [hsr.ne']
    rw [hsq]; dsimp only [c]; ring
  · simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_pos (div_pos one_pos hsr) (add_pos x.2.2 (g.act x).2.2)

noncomputable def bisectorGeodesic (x : H2) (g : HypIsom) (hne : g.act x ≠ x) : HypGeodesic :=
  let c := -mink x.1 (g.act x).1
  let m : H2 := ⟨(1 / Real.sqrt (2 * (c + 1))) • (x.1 + (g.act x).1), bisector_mid_mem x g hne⟩
  let n : Fin 3 → ℝ := (g.act x).1 - x.1
  let w : Fin 3 → ℝ := minkCross m.1 n
  { base := m
    dir := (1 / Real.sqrt (mink w w)) • w
    dir_orth := by
      rw [mink_smul_right, mink_symm m.1, mink_minkCross_left, mul_zero]
    dir_unit := by
      have hmn : mink m.1 n = 0 := by
        simp only [m, n, mink_smul_left, mink_add_left, mink_sub_right, x.2.1, (g.act x).2.1,
          mink_symm (g.act x).1 x.1]; ring
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hm_ne : m.1 ≠ 0 := fun h => by have := m.2.2; rw [h] at this; simp at this
        obtain ⟨k, hk⟩ := minkCross_eq_zero_imp hw0 hm_ne
        have hk0 : k = 0 := by
          rw [hk, mink_smul_right, m.2.1] at hmn; linarith
        rw [hk0, zero_smul] at hk
        exact hne (H2.ext (sub_eq_zero.mp hk))
      have hww : 0 < mink w w :=
        mink_orth_pos (by rw [mink_symm]; exact mink_minkCross_left _ _) hw_ne
      have hsr : 0 < Real.sqrt (mink w w) := Real.sqrt_pos.mpr hww
      simp only [mink_smul_left, mink_smul_right]
      have hsq : Real.sqrt (mink w w) ^ 2 = mink w w := Real.sq_sqrt hww.le
      field_simp [hsr.ne']
      linarith }

lemma mem_bisectorGeodesic_of_orth {x : H2} {g : HypIsom} (hne : g.act x ≠ x) {z : H2}
    (hz : mink z.1 ((g.act x).1 - x.1) = 0) :
    ∃ s : ℝ, z.1 = (bisectorGeodesic x g hne).vec s := by
  let η := bisectorGeodesic x g hne
  let m : H2 := η.base
  let d : Fin 3 → ℝ := η.dir
  let n : Fin 3 → ℝ := (g.act x).1 - x.1
  let w : Fin 3 → ℝ := minkCross m.1 n
  have hmd : mink m.1 d = 0 := η.dir_orth
  have hdd : mink d d = 1 := η.dir_unit
  have hzn : mink z.1 n = 0 := hz
  have hmn : mink m.1 n = 0 := by
    simp only [m, η, bisectorGeodesic, n, mink_smul_left, mink_add_left, mink_sub_right,
      x.2.1, (g.act x).2.1, mink_symm (g.act x).1 x.1]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hm_ne : m.1 ≠ 0 := fun h => by have := m.2.2; rw [h] at this; simp at this
    obtain ⟨k, hk⟩ := minkCross_eq_zero_imp hw0 hm_ne
    have hk0 : k = 0 := by rw [hk, mink_smul_right, m.2.1] at hmn; linarith
    rw [hk0, zero_smul] at hk
    exact hne (H2.ext (sub_eq_zero.mp hk))
  have hdn : mink d n = 0 := by
    simp only [d, η, bisectorGeodesic, mink_smul_left]
    rw [mink_minkCross_right, mul_zero]
  let α : ℝ := -mink z.1 m.1
  let β : ℝ := mink z.1 d
  let r : Fin 3 → ℝ := z.1 - α • m.1 - β • d
  have hrm : mink r m.1 = 0 := by
    simp only [r, α, β, mink_sub_left, mink_smul_left, m.2.1, mink_symm d m.1, hmd]; ring
  have hrn : mink r n = 0 := by
    simp only [r, mink_sub_left, mink_smul_left, hzn, hmn, hdn]; ring
  have hrd : mink r d = 0 := by
    simp only [r, β, mink_sub_left, mink_smul_left, hmd, hdd]; ring
  obtain ⟨k, hk⟩ := eq_smul_minkCross hw_ne hrm hrn
  have hww : 0 < mink w w :=
    mink_orth_pos (by rw [mink_symm]; exact mink_minkCross_left _ _) hw_ne
  have hsr : 0 < Real.sqrt (mink w w) := Real.sqrt_pos.mpr hww
  have hkd : mink r d = k * Real.sqrt (mink w w) := by
    rw [hk, mink_smul_left]
    change k * mink w ((1 / Real.sqrt (mink w w)) • w) = k * Real.sqrt (mink w w)
    rw [mink_smul_right]
    have hsq : Real.sqrt (mink w w) ^ 2 = mink w w := Real.sq_sqrt hww.le
    field_simp [hsr.ne']; rw [hsq]
  have hk0 : k = 0 := by
    rw [hrd] at hkd
    exact (mul_eq_zero.mp hkd.symm).resolve_right hsr.ne'
  have hr0 : r = 0 := by rw [hk, hk0, zero_smul]
  have hz_eq : z.1 = α • m.1 + β • d := by
    ext i; have := congrFun hr0 i
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply] at this ⊢
    linarith
  have hαβ : α ^ 2 = 1 + β ^ 2 := by
    have hm := z.2.1
    rw [hz_eq, mink_add_left, mink_add_right, mink_add_right, mink_smul_left, mink_smul_right,
      mink_smul_left, mink_smul_right, mink_smul_left, mink_smul_right, mink_smul_left,
      mink_smul_right, m.2.1, mink_symm d m.1, hmd, hdd] at hm
    linarith
  have hα_pos : 0 < α := neg_mink_pos z m
  have hα_sr : α = Real.sqrt (1 + β ^ 2) := by
    rw [← hαβ, Real.sqrt_sq hα_pos.le]
  let s : ℝ := Real.log (β + Real.sqrt (1 + β ^ 2))
  have hsum_pos : 0 < β + Real.sqrt (1 + β ^ 2) := by
    have h1 : β ^ 2 < Real.sqrt (1 + β ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    have h2 : |β| < Real.sqrt (1 + β ^ 2) := by
      rw [← abs_of_pos (Real.sqrt_pos.mpr (by positivity))]; exact sq_lt_sq.mp h1
    linarith [neg_abs_le β]
  have hexp_s : Real.exp s = β + Real.sqrt (1 + β ^ 2) := Real.exp_log hsum_pos
  have hexp_ns : Real.exp (-s) = Real.sqrt (1 + β ^ 2) - β := by
    rw [Real.exp_neg, hexp_s]
    apply inv_eq_of_mul_eq_one_right
    have hsq : Real.sqrt (1 + β ^ 2) ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hch : Real.cosh s = α := by
    rw [Real.cosh_eq, hexp_s, hexp_ns, hα_sr]; ring
  have hsh : Real.sinh s = β := by
    rw [Real.sinh_eq, hexp_s, hexp_ns]; ring
  refine ⟨s, ?_⟩
  rw [hz_eq, ← hch, ← hsh]; rfl

/-! ### Section 4: 2D Measure Zero of C¹ Curves and Hyperbolic Slices -/

def projH2 (x : H2) : ℝ × ℝ := (x.1 1, x.1 2)

noncomputable def liftH2 (y : ℝ × ℝ) : H2 :=
  ⟨![Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2), y.1, y.2],
    by
      have hpos : 0 ≤ 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
      simp only [mink, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hsq : Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) * Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) =
          1 + y.1 ^ 2 + y.2 ^ 2 := Real.mul_self_sqrt hpos
      linarith,
    by
      simp only [Matrix.cons_val_zero]
      exact Real.sqrt_pos.mpr (by positivity)⟩

lemma liftH2_projH2 (x : H2) : liftH2 (projH2 x) = x := by
  apply H2.ext
  ext i
  match i with
  | 0 =>
    simp only [liftH2, projH2, Matrix.cons_val_zero]
    have hx := x.2.1; unfold mink at hx
    have h1 : 1 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = (x.1 0) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq x.2.2.le]
  | 1 => simp [liftH2, projH2]
  | 2 => simp [liftH2, projH2]

lemma projH2_liftH2 (y : ℝ × ℝ) : projH2 (liftH2 y) = y := by
  ext <;> simp [projH2, liftH2]

lemma measure_zero_of_bound_Icc {f₁ f₂ : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (h1 : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f₁ t - f₁ s| ≤ C * |t - s|)
    (h2 : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f₂ t - f₂ s| ≤ C * |t - s|) :
    MeasureTheory.volume ((fun t => (f₁ t, f₂ t)) '' Set.Icc a b) = 0 := by
  have hle : ∀ N : ℕ, MeasureTheory.volume ((fun t => (f₁ t, f₂ t)) '' Set.Icc a b) ≤
      ENNReal.ofReal (4 * C ^ 2 * (b - a) ^ 2 / ((N : ℝ) + 1)) := by
    intro N
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let δ : ℝ := (b - a) / (M : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (by linarith) hM_pos.le
    let tk : Fin M → ℝ := fun k => a + (k.1 : ℝ) * δ
    have htk_mem : ∀ k : Fin M, tk k ∈ Set.Icc a b := by
      intro k
      refine ⟨by dsimp [tk]; nlinarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ (k.1 : ℝ))], ?_⟩
      dsimp [tk, δ]
      have hk : (k.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.isLt.le
      have : (k.1 : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hk hδ_nn
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
    have hsub : ((fun t => (f₁ t, f₂ t)) '' Set.Icc a b) ⊆
        ⋃ k : Fin M, Set.Icc (f₁ (tk k) - C * δ) (f₁ (tk k) + C * δ) ×ˢ
          Set.Icc (f₂ (tk k) - C * δ) (f₂ (tk k) + C * δ) := by
      rintro ⟨y₁, y₂⟩ ⟨t, ht, rfl, rfl⟩
      rw [Set.mem_iUnion]
      by_cases hba : a = b
      · subst hba
        have ht_eq : t = a := le_antisymm ht.2 ht.1
        subst ht_eq
        refine ⟨⟨0, Nat.succ_pos N⟩, ?_, ?_⟩ <;> simp [tk, δ]
      · have hba_pos : 0 < b - a := lt_of_le_of_ne (by linarith) (fun h => hba (by linarith))
        have hδ_pos : 0 < δ := div_pos hba_pos hM_pos
        let idx : ℕ := min N ⌊(t - a) / δ⌋₊
        have hidx_lt : idx < M := Nat.lt_succ_of_le (Nat.min_le_left _ _)
        refine ⟨⟨idx, hidx_lt⟩, ?_⟩
        have hdt : |t - tk ⟨idx, hidx_lt⟩| ≤ δ := by
          dsimp only [tk, idx]
          by_cases hfl : ⌊(t - a) / δ⌋₊ ≤ N
          · rw [min_eq_right hfl]
            have hlo : (⌊(t - a) / δ⌋₊ : ℝ) ≤ (t - a) / δ :=
              Nat.floor_le (div_nonneg (by linarith [ht.1]) hδ_pos.le)
            have hhi : (t - a) / δ < (⌊(t - a) / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h1' : (⌊(t - a) / δ⌋₊ : ℝ) * δ ≤ t - a := (le_div_iff₀ hδ_pos).mp hlo
            have h2' : t - a < ((⌊(t - a) / δ⌋₊ : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hhi
            rw [abs_le]; constructor <;> linarith
          · push Not at hfl
            rw [min_eq_left hfl.le]
            have hge : ((N : ℝ) + 1) ≤ (t - a) / δ := by
              have h1' : N + 1 ≤ ⌊(t - a) / δ⌋₊ := hfl
              have h2' : ((N + 1 : ℕ) : ℝ) ≤ (⌊(t - a) / δ⌋₊ : ℝ) := by exact_mod_cast h1'
              have h3' : (⌊(t - a) / δ⌋₊ : ℝ) ≤ (t - a) / δ :=
                Nat.floor_le (div_nonneg (by linarith [ht.1]) hδ_pos.le)
              push_cast at h2'; linarith
            have hta : (N : ℝ) * δ + δ ≤ t - a := by
              have := (le_div_iff₀ hδ_pos).mp hge; linarith
            have htb : t - a ≤ (M : ℝ) * δ := by
              dsimp only [δ]; rw [mul_div_cancel₀ _ hM_pos.ne']; linarith [ht.2]
            have hMN : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
            rw [hMN] at htb
            rw [abs_le]; constructor <;> linarith
        have hf1 := le_trans (h1 (tk ⟨idx, hidx_lt⟩) (htk_mem _) t ht)
          (mul_le_mul_of_nonneg_left hdt hC)
        have hf2 := le_trans (h2 (tk ⟨idx, hidx_lt⟩) (htk_mem _) t ht)
          (mul_le_mul_of_nonneg_left hdt hC)
        rw [abs_le] at hf1 hf2
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hbox : ∀ k : Fin M,
        MeasureTheory.volume (Set.Icc (f₁ (tk k) - C * δ) (f₁ (tk k) + C * δ) ×ˢ
          Set.Icc (f₂ (tk k) - C * δ) (f₂ (tk k) + C * δ)) =
        ENNReal.ofReal (4 * C ^ 2 * δ ^ 2) := by
      intro k
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [mul_nonneg hC hδ_nn])]
      congr 1; ring
    calc MeasureTheory.volume ((fun t => (f₁ t, f₂ t)) '' Set.Icc a b)
        ≤ MeasureTheory.volume (⋃ k : Fin M, Set.Icc (f₁ (tk k) - C * δ) (f₁ (tk k) + C * δ) ×ˢ
            Set.Icc (f₂ (tk k) - C * δ) (f₂ (tk k) + C * δ)) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑ k : Fin M, MeasureTheory.volume (Set.Icc (f₁ (tk k) - C * δ) (f₁ (tk k) + C * δ) ×ˢ
            Set.Icc (f₂ (tk k) - C * δ) (f₂ (tk k) + C * δ)) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (4 * C ^ 2 * δ ^ 2) := by
          simp only [hbox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (4 * C ^ 2 * (b - a) ^ 2 / ((N : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
          congr 1
          have hMN : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
          have hN1 : (N : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
          dsimp only [δ]
          rw [hMN]; field_simp [hN1]
  have hlim : Filter.Tendsto
      (fun N : ℕ => ENNReal.ofReal (4 * C ^ 2 * (b - a) ^ 2 / ((N : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 4 * C ^ 2 * (b - a) ^ 2 / ((N : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [div_eq_mul_inv] using h1.const_mul (4 * C ^ 2 * (b - a) ^ 2)
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

lemma measure_zero_of_hasDerivAt_open {U : Set ℝ} (hU : IsOpen U) {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (h1 : ∀ t ∈ U, HasDerivAt f₁ (f₁' t) t) (h2 : ∀ t ∈ U, HasDerivAt f₂ (f₂' t) t)
    (hc1 : ContinuousOn f₁' U) (hc2 : ContinuousOn f₂' U) :
    MeasureTheory.volume ((fun t => (f₁ t, f₂ t)) '' U) = 0 := by
  let pairs : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) ≤ (pq.2 : ℝ) ∧ Set.Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
  have hcover : U = ⋃ pq ∈ pairs, Set.Icc (pq.1 : ℝ) (pq.2 : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro ht
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t ht
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - r / 2 < t by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + r / 2 by linarith)
      refine ⟨(p, q), ⟨by linarith, fun x hx => hball ?_⟩, ⟨hp2.le, hq1.le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · rintro ⟨pq, hpq, ht⟩; exact hpq.2 ht
  rw [hcover, Set.image_iUnion₂]
  refine (MeasureTheory.measure_biUnion_null_iff (Set.to_countable pairs)).mpr fun pq hpq => ?_
  have hne : (Set.Icc (pq.1 : ℝ) (pq.2 : ℝ)).Nonempty := ⟨pq.1, le_rfl, hpq.1⟩
  obtain ⟨t₁, _, ht₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne ((continuous_abs.comp_continuousOn (hc1.mono hpq.2)))
  obtain ⟨t₂, _, ht₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne ((continuous_abs.comp_continuousOn (hc2.mono hpq.2)))
  let C : ℝ := max |f₁' t₁| |f₂' t₂|
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  apply measure_zero_of_bound_Icc hpq.1 hC
  · intro s hs t ht
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (fun x hx => (h1 x (hpq.2 hx)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]; exact le_trans (ht₁ hx) (le_max_left |f₁' t₁| |f₂' t₂|))
      (convex_Icc _ _) hs ht
    simpa [Real.norm_eq_abs] using hb
  · intro s hs t ht
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (fun x hx => (h2 x (hpq.2 hx)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]; exact le_trans (ht₂ hx) (le_max_right |f₁' t₁| |f₂' t₂|))
      (convex_Icc _ _) hs ht
    simpa [Real.norm_eq_abs] using hb

lemma quadratic_roots_finite {A B C : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  by_cases hA : A ≠ 0
  · let r₁ := (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
    let r₂ := (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
    refine ({r₁, r₂} : Set ℝ).toFinite.subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hsq : (2 * A * t + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * ht
    have hnn : 0 ≤ B ^ 2 - 4 * A * C := by rw [← hsq]; positivity
    have hpm : 2 * A * t + B = Real.sqrt (B ^ 2 - 4 * A * C) ∨
        2 * A * t + B = -Real.sqrt (B ^ 2 - 4 * A * C) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, Real.sq_sqrt hnn])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hpm with h1 | h1
    · left; dsimp [r₁]; field_simp [hA]; linarith
    · right; dsimp [r₂]; field_simp [hA]; linarith
  · push Not at hA
    by_cases hB : B ≠ 0
    · refine ({-C / B} : Set ℝ).toFinite.subset ?_
      intro t ht; simp only [Set.mem_ofPred_eq, hA, zero_mul, zero_add] at ht
      simp only [Set.mem_singleton_iff]; field_simp [hB]; linarith
    · push Not at hB
      have hC : C ≠ 0 := by tauto
      have : {t : ℝ | A * t ^ 2 + B * t + C = 0} = ∅ := by
        ext t; simp [hA, hB, hC]
      rw [this]; exact Set.finite_empty

lemma measure_zero_mink_orth {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    MeasureTheory.volume {y : ℝ × ℝ | mink (liftH2 y).1 a = 0} = 0 := by
  let S : Set (ℝ × ℝ) := {y : ℝ × ℝ | mink (liftH2 y).1 a = 0}
  have hcont : Continuous (fun y : ℝ × ℝ => mink (liftH2 y).1 a) := by
    have heq : (fun y : ℝ × ℝ => mink (liftH2 y).1 a) =
        fun y => -Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) * a 0 + y.1 * a 1 + y.2 * a 2 := by
      ext y; simp [mink, liftH2]
    rw [heq]; fun_prop
  have hmeas : MeasurableSet S := (isClosed_eq hcont continuous_const).measurableSet
  by_cases ha2 : a 2 ≠ 0
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.measure_prod_null hmeas]
    refine Filter.Eventually.of_forall fun y₁ => ?_
    refine Set.Countable.measure_zero (Set.Finite.countable ?_) _
    have hsub : Prod.mk y₁ ⁻¹' S ⊆
        {y₂ : ℝ | (a 2 ^ 2 - a 0 ^ 2) * y₂ ^ 2 + (2 * a 1 * a 2 * y₁) * y₂ +
          ((a 1 * y₁) ^ 2 - a 0 ^ 2 * (1 + y₁ ^ 2)) = 0} := by
      intro y₂ hy₂
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, mink, liftH2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy₂ ⊢
      have hsr : Real.sqrt (1 + y₁ ^ 2 + y₂ ^ 2) * a 0 = y₁ * a 1 + y₂ * a 2 := by linarith
      have hsq : (Real.sqrt (1 + y₁ ^ 2 + y₂ ^ 2) * a 0) ^ 2 = (y₁ * a 1 + y₂ * a 2) ^ 2 :=
        congrArg (· ^ 2) hsr
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    refine (quadratic_roots_finite ?_).subset hsub
    by_contra hall; push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    have ha0_sq : a 0 ^ 2 = a 2 ^ 2 := by linarith
    have h1y : a 1 * y₁ = 0 := by
      have : a 2 * (a 1 * y₁) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha2
    rw [h1y] at h3
    nlinarith [sq_pos_of_ne_zero ha2, sq_nonneg y₁]
  · push Not at ha2
    by_cases ha1 : a 1 ≠ 0
    · let S' : Set (ℝ × ℝ) := Prod.swap ⁻¹' S
      have hmeas' : MeasurableSet S' := hmeas.preimage measurable_swap
      have hswap : MeasureTheory.volume S = MeasureTheory.volume S' := by
        calc MeasureTheory.volume S
            = (MeasureTheory.Measure.map Prod.swap
                (MeasureTheory.volume.prod MeasureTheory.volume)) S := by
              rw [MeasureTheory.Measure.prod_swap, ← MeasureTheory.Measure.volume_eq_prod]
          _ = MeasureTheory.volume S' := by
              rw [MeasureTheory.Measure.map_apply measurable_swap hmeas,
                ← MeasureTheory.Measure.volume_eq_prod]
      rw [hswap, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.measure_prod_null hmeas']
      refine Filter.Eventually.of_forall fun y₂ => ?_
      refine Set.Countable.measure_zero (Set.Finite.countable ?_) _
      have hsub : Prod.mk y₂ ⁻¹' S' ⊆
          {y₁ : ℝ | (a 1 ^ 2 - a 0 ^ 2) * y₁ ^ 2 + 0 * y₁ + (-a 0 ^ 2 * (1 + y₂ ^ 2)) = 0} := by
        intro y₁ hy₁
        simp only [Set.mem_preimage, S', S, Prod.swap, Set.mem_ofPred_eq, mink, liftH2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, ha2, mul_zero, add_zero] at hy₁ ⊢
        have hsr : Real.sqrt (1 + y₁ ^ 2 + y₂ ^ 2) * a 0 = y₁ * a 1 := by linarith
        have hsq : (Real.sqrt (1 + y₁ ^ 2 + y₂ ^ 2) * a 0) ^ 2 = (y₁ * a 1) ^ 2 :=
          congrArg (· ^ 2) hsr
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        linarith
      refine (quadratic_roots_finite ?_).subset hsub
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, -, h3⟩
      nlinarith [sq_pos_of_ne_zero ha1, sq_nonneg y₂]
    · push Not at ha1
      have ha0 : a 0 ≠ 0 := by
        intro h; apply ha; ext i
        match i with
        | 0 => exact h
        | 1 => exact ha1
        | 2 => exact ha2
      have hS_empty : S = ∅ := by
        ext y
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mink, liftH2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, ha1, ha2, mul_zero, add_zero, neg_mul, neg_eq_zero]
        exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' ha0
      change MeasureTheory.volume S = 0
      rw [hS_empty, MeasureTheory.measure_empty]

/-! ### Section 5: Choosing the Three Fundamental Region Centers `x₁, x₂, x₃` -/

lemma dirichletVertices_countable (Γ : FuchsianGroup) (x : H2) :
    (dirichletVertices Γ x).Countable := by
  let P : Set (HypIsom × HypIsom) :=
    {p | p.1 ∈ Γ.carrier ∧ p.2 ∈ Γ.carrier ∧ p.1.mat ≠ 1 ∧ p.2.mat ≠ 1 ∧ p.1.mat ≠ p.2.mat}
  have hP_cnt : P.Countable :=
    ((countable_carrier Γ).prod (countable_carrier Γ)).mono fun _ h => Set.mem_prod.mpr ⟨h.1, h.2.1⟩
  have hsub : dirichletVertices Γ x ⊆
      ⋃ p ∈ P, {v : H2 | mink v.1 ((p.1.act x).1 - x.1) = 0 ∧
        mink v.1 ((p.2.act x).1 - x.1) = 0} := by
    rintro v ⟨_, g₁, hg₁, g₂, hg₂, hg₁1, hg₂1, hg12, hd1, hd2⟩
    refine Set.mem_iUnion₂.mpr ⟨(g₁, g₂), ⟨hg₁, hg₂, hg₁1, hg₂1, hg12⟩, ?_, ?_⟩
    · have h1 := (hypDist_eq_iff _ _ _ _).mp hd1
      rw [mink_sub_right]; linarith
    · have h2 := (hypDist_eq_iff _ _ _ _).mp hd2
      rw [mink_sub_right]; linarith
  refine (Set.Countable.biUnion hP_cnt fun p hp => ?_).mono hsub
  have h01 : x ≠ p.1.act x := (Γ.free p.1 hp.1 hp.2.2.1 x).symm
  have h02 : x ≠ p.2.act x := (Γ.free p.2 hp.2.1 hp.2.2.2.1 x).symm
  have h12 : p.1.act x ≠ p.2.act x := by
    intro heq
    obtain ⟨g₁i, hg₁i, hg₁i_r, hg₁i_l⟩ := Γ.inv_mem p.1 hp.1
    obtain ⟨k, hk, hk_mat⟩ := Γ.mul_mem g₁i hg₁i p.2 hp.2.1
    have hk1 : k.mat ≠ 1 := by
      intro h1; apply hp.2.2.2.2
      calc p.1.mat = p.1.mat * 1 := (Matrix.mul_one _).symm
        _ = p.1.mat * (g₁i.mat * p.2.mat) := by rw [← hk_mat, h1]
        _ = (p.1.mat * g₁i.mat) * p.2.mat := by rw [Matrix.mul_assoc]
        _ = p.2.mat := by rw [hg₁i_r, Matrix.one_mul]
    apply Γ.free k hk hk1 x
    rw [HypIsom.act_of_mat_mul hk_mat, ← heq, HypIsom.act_inv_left hg₁i_l]
  have hw := minkCross_ne_zero_of_three_distinct h01 h02 h12
  exact Set.Subsingleton.countable fun v₁ hv₁ v₂ hv₂ =>
    unique_H2_of_mink_orth hw hv₁.1 hv₁.2 hv₂.1 hv₂.2

lemma badVertexCurve_measure_zero (η : HypGeodesic) (k₁ k₂ : HypIsom)
    (hk₁ : ∀ v : H2, k₁.act v ≠ v) (hk₂ : ∀ v : H2, k₂.act v ≠ v)
    (hk12 : ∀ v : H2, k₁.act v ≠ k₂.act v) :
    MeasureTheory.volume {y : ℝ × ℝ | ∃ t : ℝ,
      mink (liftH2 y).1 ((k₁.act (evalGeodesic η t)).1 - (evalGeodesic η t).1) = 0 ∧
      mink (liftH2 y).1 ((k₂.act (evalGeodesic η t)).1 - (evalGeodesic η t).1) = 0} = 0 := by
  let a : ℝ → Fin 3 → ℝ := fun t => (k₁.act (evalGeodesic η t)).1 - (evalGeodesic η t).1
  let b : ℝ → Fin 3 → ℝ := fun t => (k₂.act (evalGeodesic η t)).1 - (evalGeodesic η t).1
  let w : ℝ → Fin 3 → ℝ := fun t => minkCross (a t) (b t)
  let q : ℝ → ℝ := fun t => -mink (w t) (w t)
  let U : Set ℝ := {t : ℝ | 0 < q t}
  have ha_d : ∀ i : Fin 3, ∃ a' : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s => a s i) (a' t) t) ∧ Continuous a' := by
    intro i
    let v₁ := (actGeodesic k₁ η).base.1 - η.base.1
    let v₂ := (actGeodesic k₁ η).dir - η.dir
    have heq : (fun s => a s i) = fun s => Real.cosh s * v₁ i + Real.sinh s * v₂ i := by
      ext s
      simp only [a, v₁, v₂, evalGeodesic, HypIsom.act, actGeodesic, HypGeodesic.vec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨fun s => Real.sinh s * v₁ i + Real.cosh s * v₂ i, fun t => ?_, by fun_prop⟩
    rw [heq]
    exact ((Real.hasDerivAt_cosh t).mul_const _).add ((Real.hasDerivAt_sinh t).mul_const _)
  have hb_d : ∀ i : Fin 3, ∃ b' : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s => b s i) (b' t) t) ∧ Continuous b' := by
    intro i
    let v₁ := (actGeodesic k₂ η).base.1 - η.base.1
    let v₂ := (actGeodesic k₂ η).dir - η.dir
    have heq : (fun s => b s i) = fun s => Real.cosh s * v₁ i + Real.sinh s * v₂ i := by
      ext s
      simp only [b, v₁, v₂, evalGeodesic, HypIsom.act, actGeodesic, HypGeodesic.vec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨fun s => Real.sinh s * v₁ i + Real.cosh s * v₂ i, fun t => ?_, by fun_prop⟩
    rw [heq]
    exact ((Real.hasDerivAt_cosh t).mul_const _).add ((Real.hasDerivAt_sinh t).mul_const _)
  choose a' ha' hca' using ha_d
  choose b' hb' hcb' using hb_d
  have hca : ∀ i, Continuous (fun s => a s i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (ha' i t).continuousAt
  have hcb : ∀ i, Continuous (fun s => b s i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hb' i t).continuousAt
  have hw_d : ∀ i : Fin 3, ∃ w' : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s => w s i) (w' t) t) ∧ Continuous w' := by
    intro i
    match i with
    | 0 =>
      refine ⟨fun t => a' 1 t * b t 2 + a t 1 * b' 2 t - (a' 2 t * b t 1 + a t 2 * b' 1 t),
        fun t => ((ha' 1 t).mul (hb' 2 t)).sub ((ha' 2 t).mul (hb' 1 t)),
        (((hca' 1).mul (hcb 2)).add ((hca 1).mul (hcb' 2))).sub
          (((hca' 2).mul (hcb 1)).add ((hca 2).mul (hcb' 1)))⟩
    | 1 =>
      refine ⟨fun t => a' 0 t * b t 2 + a t 0 * b' 2 t - (a' 2 t * b t 0 + a t 2 * b' 0 t),
        fun t => ((ha' 0 t).mul (hb' 2 t)).sub ((ha' 2 t).mul (hb' 0 t)),
        (((hca' 0).mul (hcb 2)).add ((hca 0).mul (hcb' 2))).sub
          (((hca' 2).mul (hcb 0)).add ((hca 2).mul (hcb' 0)))⟩
    | 2 =>
      refine ⟨fun t => a' 1 t * b t 0 + a t 1 * b' 0 t - (a' 0 t * b t 1 + a t 0 * b' 1 t),
        fun t => ((ha' 1 t).mul (hb' 0 t)).sub ((ha' 0 t).mul (hb' 1 t)),
        (((hca' 1).mul (hcb 0)).add ((hca 1).mul (hcb' 0))).sub
          (((hca' 0).mul (hcb 1)).add ((hca 0).mul (hcb' 1)))⟩
  choose w' hw' hcw' using hw_d
  have hcw : ∀ i, Continuous (fun s => w s i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hw' i t).continuousAt
  let q' : ℝ → ℝ := fun t =>
    2 * w t 0 * w' 0 t - 2 * w t 1 * w' 1 t - 2 * w t 2 * w' 2 t
  have hq' : ∀ t, HasDerivAt q (q' t) t := by
    intro t
    have hq_eq : q = fun s => w s 0 * w s 0 - w s 1 * w s 1 - w s 2 * w s 2 := by
      ext s; simp only [q, mink]; ring
    rw [hq_eq]
    have hd := (((hw' 0 t).mul (hw' 0 t)).sub ((hw' 1 t).mul (hw' 1 t))).sub
      ((hw' 2 t).mul (hw' 2 t))
    exact hd.congr_deriv (by dsimp [q']; ring)
  have hcq' : Continuous q' :=
    ((continuous_const.mul (hcw 0)).mul (hcw' 0)).sub
      ((continuous_const.mul (hcw 1)).mul (hcw' 1)) |>.sub
      ((continuous_const.mul (hcw 2)).mul (hcw' 2))
  have hcq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq' t).continuousAt
  have hU_open : IsOpen U := isOpen_lt continuous_const hcq
  let sr : ℝ → ℝ := fun t => Real.sqrt (q t)
  let sr' : ℝ → ℝ := fun t => q' t / (2 * Real.sqrt (q t))
  have hsr' : ∀ t ∈ U, HasDerivAt sr (sr' t) t := fun t ht => (hq' t).sqrt (ne_of_gt ht)
  have hcsr' : ContinuousOn sr' U :=
    hcq'.continuousOn.div (continuous_const.mul (Real.continuous_sqrt.comp hcq)).continuousOn
      fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr ht).ne'
  have hcsr : Continuous sr := Real.continuous_sqrt.comp hcq
  let fp₁ : ℝ → ℝ := fun t => w t 1 / sr t
  let fp₂ : ℝ → ℝ := fun t => w t 2 / sr t
  let fm₁ : ℝ → ℝ := fun t => -(w t 1 / sr t)
  let fm₂ : ℝ → ℝ := fun t => -(w t 2 / sr t)
  have hsub : {y : ℝ × ℝ | ∃ t : ℝ,
      mink (liftH2 y).1 (a t) = 0 ∧ mink (liftH2 y).1 (b t) = 0} ⊆
      ((fun t => (fp₁ t, fp₂ t)) '' U) ∪ ((fun t => (fm₁ t, fm₂ t)) '' U) := by
    rintro y ⟨t, ht1, ht2⟩
    have hw_ne : w t ≠ 0 :=
      minkCross_ne_zero_of_three_distinct (hk₁ (evalGeodesic η t)).symm
        (hk₂ (evalGeodesic η t)).symm (hk12 (evalGeodesic η t))
    obtain ⟨s, hs⟩ := eq_smul_minkCross hw_ne ht1 ht2
    obtain ⟨hneg, hpm⟩ := H2_eq_pm_of_eq_smul hs
    have htU : t ∈ U := by show 0 < -mink (w t) (w t); linarith
    rcases hpm with h | h
    · left; refine ⟨t, htU, ?_⟩
      ext
      · have := congrFun h 1; simp only [liftH2, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
          one_div_mul_eq_div] at this; exact this.symm
      · have := congrFun h 2; simp only [liftH2, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div] at this
        exact this.symm
    · right; refine ⟨t, htU, ?_⟩
      ext
      · have := congrFun h 1; simp only [liftH2, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
          neg_mul, one_div_mul_eq_div] at this; exact this.symm
      · have := congrFun h 2; simp only [liftH2, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, neg_mul, one_div_mul_eq_div] at this
        exact this.symm
  have hzero_p : MeasureTheory.volume ((fun t => (fp₁ t, fp₂ t)) '' U) = 0 := by
    refine measure_zero_of_hasDerivAt_open hU_open
      (f₁' := fun t => (w' 1 t * sr t - w t 1 * sr' t) / sr t ^ 2)
      (f₂' := fun t => (w' 2 t * sr t - w t 2 * sr' t) / sr t ^ 2)
      (fun t ht => (hw' 1 t).div (hsr' t ht) (Real.sqrt_pos.mpr ht).ne')
      (fun t ht => (hw' 2 t).div (hsr' t ht) (Real.sqrt_pos.mpr ht).ne') ?_ ?_
    · exact (((hcw' 1).continuousOn.mul hcsr.continuousOn).sub
        ((hcw 1).continuousOn.mul hcsr')).div (hcsr.pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (Real.sqrt_pos.mpr ht).ne'
    · exact (((hcw' 2).continuousOn.mul hcsr.continuousOn).sub
        ((hcw 2).continuousOn.mul hcsr')).div (hcsr.pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (Real.sqrt_pos.mpr ht).ne'
  have hzero_m : MeasureTheory.volume ((fun t => (fm₁ t, fm₂ t)) '' U) = 0 := by
    refine measure_zero_of_hasDerivAt_open hU_open
      (f₁' := fun t => -((w' 1 t * sr t - w t 1 * sr' t) / sr t ^ 2))
      (f₂' := fun t => -((w' 2 t * sr t - w t 2 * sr' t) / sr t ^ 2))
      (fun t ht => ((hw' 1 t).div (hsr' t ht) (Real.sqrt_pos.mpr ht).ne').neg)
      (fun t ht => ((hw' 2 t).div (hsr' t ht) (Real.sqrt_pos.mpr ht).ne').neg) ?_ ?_
    · exact ((((hcw' 1).continuousOn.mul hcsr.continuousOn).sub
        ((hcw 1).continuousOn.mul hcsr')).div (hcsr.pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (Real.sqrt_pos.mpr ht).ne').neg
    · exact ((((hcw' 2).continuousOn.mul hcsr.continuousOn).sub
        ((hcw 2).continuousOn.mul hcsr')).div (hcsr.pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (Real.sqrt_pos.mpr ht).ne').neg
  exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hzero_p hzero_m)

lemma exists_not_mem_of_volume_zero {S : Set (ℝ × ℝ)} (hS : MeasureTheory.volume S = 0) :
    ∃ y : ℝ × ℝ, y ∉ S := by
  by_contra hall
  push Not at hall
  have huniv : S = Set.univ := Set.eq_univ_of_forall hall
  rw [huniv] at hS
  have hpos : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hpos.symm
      _ ≤ MeasureTheory.volume (Set.univ : Set (ℝ × ℝ)) :=
        MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 0 := hS
  exact one_ne_zero (le_antisymm hle zero_le)

/-! ### Section 6: Main Proof -/

theorem proof_main :
    ∀ (Γ : FuchsianGroup),
      ∃ x₁ x₂ x₃ : H2,
        IsFundamentalRegion Γ (dirichletDomain Γ x₁) (dirichletInterior Γ x₁) ∧
        IsFundamentalRegion Γ (dirichletDomain Γ x₂) (dirichletInterior Γ x₂) ∧
        IsFundamentalRegion Γ (dirichletDomain Γ x₃) (dirichletInterior Γ x₃) ∧
        ∀ γ : HypGeodesic,
          IsNonExceptional Γ x₁ γ ∨ IsNonExceptional Γ x₂ γ ∨ IsNonExceptional Γ x₃ γ := by
  intro Γ
  have hΓ_cnt : Γ.carrier.Countable := countable_carrier Γ
  have hfree_pair : ∀ g₁ ∈ Γ.carrier, ∀ g₂ ∈ Γ.carrier, g₁.mat ≠ g₂.mat →
      ∀ v : H2, g₁.act v ≠ g₂.act v := by
    intro g₁ hg₁ g₂ hg₂ h12 v heq
    obtain ⟨g₁i, hg₁i, hg₁i_r, hg₁i_l⟩ := Γ.inv_mem g₁ hg₁
    obtain ⟨k, hk, hk_mat⟩ := Γ.mul_mem g₁i hg₁i g₂ hg₂
    have hk1 : k.mat ≠ 1 := by
      intro h1; apply h12
      calc g₁.mat = g₁.mat * 1 := (Matrix.mul_one _).symm
        _ = g₁.mat * (g₁i.mat * g₂.mat) := by rw [← hk_mat, h1]
        _ = (g₁.mat * g₁i.mat) * g₂.mat := by rw [Matrix.mul_assoc]
        _ = g₂.mat := by rw [hg₁i_r, Matrix.one_mul]
    apply Γ.free k hk hk1 v
    rw [HypIsom.act_of_mat_mul hk_mat, ← heq, HypIsom.act_inv_left hg₁i_l]
  -- Step 1: First center `x₁`
  let x₁ : H2 := originH2
  let V₁_orb : Set H2 := {w | ∃ g ∈ Γ.carrier, ∃ v ∈ dirichletVertices Γ x₁, w = g.act v}
  have hV₁_cnt : V₁_orb.Countable := by
    have h1 : (Γ.carrier ×ˢ dirichletVertices Γ x₁).Countable :=
      hΓ_cnt.prod (dirichletVertices_countable Γ x₁)
    refine (h1.image (fun p : HypIsom × H2 => p.1.act p.2)).mono ?_
    rintro w ⟨g, hg, v, hv, rfl⟩; exact ⟨(g, v), Set.mem_prod.mpr ⟨hg, hv⟩, rfl⟩
  -- Step 2: Second center `x₂` with `Γ`-disjoint vertex sets `V₁_orb ∩ V₂_orb = ∅`
  let Kpairs : Set (HypIsom × HypIsom) :=
    {p | p.1 ∈ Γ.carrier ∧ p.2 ∈ Γ.carrier ∧ p.1.mat ≠ 1 ∧ p.2.mat ≠ 1 ∧ p.1.mat ≠ p.2.mat}
  have hKpairs_cnt : Kpairs.Countable :=
    (hΓ_cnt.prod hΓ_cnt).mono fun _ h => Set.mem_prod.mpr ⟨h.1, h.2.1⟩
  let Bad₂ : Set H2 :=
    ⋃ w ∈ V₁_orb, ⋃ p ∈ Kpairs,
      {x : H2 | mink x.1 ((p.1.act w).1 - w.1) = 0 ∧ mink x.1 ((p.2.act w).1 - w.1) = 0}
  have hBad₂_cnt : Bad₂.Countable := by
    refine hV₁_cnt.biUnion fun w _ => hKpairs_cnt.biUnion fun p hp => ?_
    have hw := minkCross_ne_zero_of_three_distinct
      (Γ.free p.1 hp.1 hp.2.2.1 w).symm (Γ.free p.2 hp.2.1 hp.2.2.2.1 w).symm
      (hfree_pair p.1 hp.1 p.2 hp.2.1 hp.2.2.2.2 w)
    exact Set.Subsingleton.countable fun y₁ hy₁ y₂ hy₂ =>
      unique_H2_of_mink_orth hw hy₁.1 hy₁.2 hy₂.1 hy₂.2
  have hBad₂_vol : MeasureTheory.volume (projH2 '' Bad₂) = 0 :=
    (hBad₂_cnt.image projH2).measure_zero _
  obtain ⟨y₂, hy₂⟩ := exists_not_mem_of_volume_zero hBad₂_vol
  let x₂ : H2 := liftH2 y₂
  have hx₂_not_bad : x₂ ∉ Bad₂ := fun h => hy₂ ⟨x₂, h, projH2_liftH2 y₂⟩
  let V₂_orb : Set H2 := {w | ∃ g ∈ Γ.carrier, ∃ v ∈ dirichletVertices Γ x₂, w = g.act v}
  have hV₂_cnt : V₂_orb.Countable := by
    have h1 : (Γ.carrier ×ˢ dirichletVertices Γ x₂).Countable :=
      hΓ_cnt.prod (dirichletVertices_countable Γ x₂)
    refine (h1.image (fun p : HypIsom × H2 => p.1.act p.2)).mono ?_
    rintro w ⟨g, hg, v, hv, rfl⟩; exact ⟨(g, v), Set.mem_prod.mpr ⟨hg, hv⟩, rfl⟩
  have hV_disj : ∀ a ∈ V₁_orb, ∀ b ∈ V₂_orb, a ≠ b := by
    rintro a ha b ⟨h, hh, v₂, hv₂, rfl⟩ hab
    apply hx₂_not_bad
    obtain ⟨_, g₁, hg₁, g₂, hg₂, hg₁1, hg₂1, hg12, hd1, hd2⟩ := hv₂
    obtain ⟨hi, hhi, _, hih⟩ := Γ.inv_mem h hh
    have hv₂_in_V₁ : v₂ ∈ V₁_orb := by
      rcases ha with ⟨g, hg, v₁, hv₁, rfl⟩
      obtain ⟨k, hk, hk_mat⟩ := Γ.mul_mem hi hhi g hg
      refine ⟨k, hk, v₁, hv₁, ?_⟩
      rw [HypIsom.act_of_mat_mul hk_mat, hab, HypIsom.act_inv_left hih]
    obtain ⟨k₁, hk₁, hgk1, _⟩ := Γ.inv_mem g₁ hg₁
    obtain ⟨k₂, hk₂, hgk2, hkg2⟩ := Γ.inv_mem g₂ hg₂
    have hk₁1 : k₁.mat ≠ 1 := fun h0 => hg₁1 (by rw [h0, Matrix.mul_one] at hgk1; exact hgk1)
    have hk₂1 : k₂.mat ≠ 1 := fun h0 => hg₂1 (by rw [h0, Matrix.mul_one] at hgk2; exact hgk2)
    have hk12 : k₁.mat ≠ k₂.mat := by
      intro h0; apply hg12
      calc g₁.mat = g₁.mat * 1 := (Matrix.mul_one _).symm
        _ = g₁.mat * (k₂.mat * g₂.mat) := by rw [hkg2]
        _ = (g₁.mat * k₁.mat) * g₂.mat := by rw [← h0, Matrix.mul_assoc]
        _ = g₂.mat := by rw [hgk1, Matrix.one_mul]
    refine Set.mem_iUnion₂.mpr ⟨v₂, hv₂_in_V₁, Set.mem_iUnion₂.mpr
      ⟨(k₁, k₂), ⟨hk₁, hk₂, hk₁1, hk₂1, hk12⟩, ?_, ?_⟩⟩
    · have h1 : hypDist x₂ (k₁.act v₂) = hypDist x₂ v₂ := by
        rw [← hypDist_act g₁ x₂ (k₁.act v₂), HypIsom.act_inv_right hgk1, hypDist_symm,
          hypDist_symm x₂ v₂, hd1]
      have h1' := (hypDist_eq_iff _ _ _ _).mp h1
      rw [mink_sub_right]; linarith
    · have h2 : hypDist x₂ (k₂.act v₂) = hypDist x₂ v₂ := by
        rw [← hypDist_act g₂ x₂ (k₂.act v₂), HypIsom.act_inv_right hgk2, hypDist_symm,
          hypDist_symm x₂ v₂, hd2]
      have h2' := (hypDist_eq_iff _ _ _ _).mp h2
      rw [mink_sub_right]; linarith
  -- Step 3: Countable family `C` covering all geodesics exceptional for both `x₁` and `x₂`
  let Γne : Set HypIsom := {g ∈ Γ.carrier | g.mat ≠ 1}
  have hΓne_cnt : Γne.Countable := hΓ_cnt.mono fun _ h => h.1
  let S₁ : Set HypGeodesic :=
    {η | ∃ h ∈ Γ.carrier, ∃ (g : HypIsom) (hg : g ∈ Γne),
      η = actGeodesic h (bisectorGeodesic x₁ g (Γ.free g hg.1 hg.2 x₁))}
  let S₂ : Set HypGeodesic :=
    {η | ∃ h ∈ Γ.carrier, ∃ (g : HypIsom) (hg : g ∈ Γne),
      η = actGeodesic h (bisectorGeodesic x₂ g (Γ.free g hg.1 hg.2 x₂))}
  let G₁₂ : Set HypGeodesic :=
    {η | ∃ (a : H2) (ha : a ∈ V₁_orb) (b : H2) (hb : b ∈ V₂_orb),
      η = geodesicThrough (hV_disj a ha b hb)}
  have hS₁_cnt : S₁.Countable := by
    have : Countable Γ.carrier := hΓ_cnt.to_subtype
    have : Countable Γne := hΓne_cnt.to_subtype
    refine (Set.countable_range fun p : Γ.carrier × Γne =>
      actGeodesic p.1.1 (bisectorGeodesic x₁ p.2.1 (Γ.free p.2.1 p.2.2.1 p.2.2.2 x₁))).mono ?_
    rintro η ⟨h, hh, g, hg, rfl⟩; exact ⟨(⟨h, hh⟩, ⟨g, hg⟩), rfl⟩
  have hS₂_cnt : S₂.Countable := by
    have : Countable Γ.carrier := hΓ_cnt.to_subtype
    have : Countable Γne := hΓne_cnt.to_subtype
    refine (Set.countable_range fun p : Γ.carrier × Γne =>
      actGeodesic p.1.1 (bisectorGeodesic x₂ p.2.1 (Γ.free p.2.1 p.2.2.1 p.2.2.2 x₂))).mono ?_
    rintro η ⟨h, hh, g, hg, rfl⟩; exact ⟨(⟨h, hh⟩, ⟨g, hg⟩), rfl⟩
  have hG₁₂_cnt : G₁₂.Countable := by
    have : Countable V₁_orb := hV₁_cnt.to_subtype
    have : Countable V₂_orb := hV₂_cnt.to_subtype
    refine (Set.countable_range fun p : V₁_orb × V₂_orb =>
      geodesicThrough (hV_disj p.1.1 p.1.2 p.2.1 p.2.2)).mono ?_
    rintro η ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let C : Set HypGeodesic := S₁ ∪ S₂ ∪ G₁₂
  have hC_cnt : C.Countable := (hS₁_cnt.union hS₂_cnt).union hG₁₂_cnt
  have hexcept_in_C : ∀ γ : HypGeodesic, ¬ IsNonExceptional Γ x₁ γ → ¬ IsNonExceptional Γ x₂ γ →
      ∃ η ∈ C, ∀ t : ℝ, ∃ s : ℝ, γ.vec t = η.vec s := by
    intro γ h1 h2
    unfold IsNonExceptional at h1 h2
    by_cases hb1 : ∀ h ∈ Γ.carrier, ∀ g ∈ Γ.carrier, g.mat ≠ 1 →
        ∃ t : ℝ, mink (h.mat.mulVec (γ.vec t)) ((g.act x₁).1 - x₁.1) ≠ 0
    · by_cases hb2 : ∀ h ∈ Γ.carrier, ∀ g ∈ Γ.carrier, g.mat ≠ 1 →
          ∃ t : ℝ, mink (h.mat.mulVec (γ.vec t)) ((g.act x₂).1 - x₂.1) ≠ 0
      · have hv1 : ¬ ∀ t : ℝ, ∀ g ∈ Γ.carrier, ∀ v ∈ dirichletVertices Γ x₁,
            g.mat.mulVec (γ.vec t) ≠ v.1 := fun ha => h1 ⟨ha, hb1⟩
        have hv2 : ¬ ∀ t : ℝ, ∀ g ∈ Γ.carrier, ∀ v ∈ dirichletVertices Γ x₂,
            g.mat.mulVec (γ.vec t) ≠ v.1 := fun ha => h2 ⟨ha, hb2⟩
        push Not at hv1 hv2
        obtain ⟨t₁, g₁, hg₁, v₁, hv₁, hgv1⟩ := hv1
        obtain ⟨t₂, g₂, hg₂, v₂, hv₂, hgv2⟩ := hv2
        obtain ⟨g₁i, hg₁i, _, hg₁i_l⟩ := Γ.inv_mem g₁ hg₁
        obtain ⟨g₂i, hg₂i, _, hg₂i_l⟩ := Γ.inv_mem g₂ hg₂
        have ha_mem : g₁i.act v₁ ∈ V₁_orb := ⟨g₁i, hg₁i, v₁, hv₁, rfl⟩
        have hb_mem : g₂i.act v₂ ∈ V₂_orb := ⟨g₂i, hg₂i, v₂, hv₂, rfl⟩
        have ha_eq : γ.vec t₁ = (g₁i.act v₁).1 := by
          have := congrArg (g₁i.mat.mulVec) hgv1
          simp only [Matrix.mulVec_mulVec, hg₁i_l, Matrix.one_mulVec] at this
          exact this
        have hb_eq : γ.vec t₂ = (g₂i.act v₂).1 := by
          have := congrArg (g₂i.mat.mulVec) hgv2
          simp only [Matrix.mulVec_mulVec, hg₂i_l, Matrix.one_mulVec] at this
          exact this
        exact ⟨geodesicThrough (hV_disj _ ha_mem _ hb_mem),
          Or.inr ⟨_, ha_mem, _, hb_mem, rfl⟩,
          geodesic_range_subset_through _ γ ha_eq hb_eq⟩
      · push Not at hb2
        obtain ⟨h, hh, g, hg, hg1, hall⟩ := hb2
        obtain ⟨hi, hhi, _, hih⟩ := Γ.inv_mem h hh
        refine ⟨actGeodesic hi (bisectorGeodesic x₂ g (Γ.free g hg hg1 x₂)),
          Or.inl (Or.inr ⟨hi, hhi, g, ⟨hg, hg1⟩, rfl⟩), fun t => ?_⟩
        obtain ⟨s, hs⟩ := mem_bisectorGeodesic_of_orth (Γ.free g hg hg1 x₂)
          (z := h.act (evalGeodesic γ t)) (hall t)
        refine ⟨s, ?_⟩
        rw [actGeodesic_vec, ← hs]
        exact (congrArg Subtype.val (HypIsom.act_inv_left hih (evalGeodesic γ t))).symm
    · push Not at hb1
      obtain ⟨h, hh, g, hg, hg1, hall⟩ := hb1
      obtain ⟨hi, hhi, _, hih⟩ := Γ.inv_mem h hh
      refine ⟨actGeodesic hi (bisectorGeodesic x₁ g (Γ.free g hg hg1 x₁)),
        Or.inl (Or.inl ⟨hi, hhi, g, ⟨hg, hg1⟩, rfl⟩), fun t => ?_⟩
      obtain ⟨s, hs⟩ := mem_bisectorGeodesic_of_orth (Γ.free g hg hg1 x₁)
        (z := h.act (evalGeodesic γ t)) (hall t)
      refine ⟨s, ?_⟩
      rw [actGeodesic_vec, ← hs]
      exact (congrArg Subtype.val (HypIsom.act_inv_left hih (evalGeodesic γ t))).symm
  -- Step 4: Third center `x₃` outside countable union of measure-0 bad sets
  let Bad₃_vert : Set (ℝ × ℝ) :=
    ⋃ η ∈ C, ⋃ h ∈ Γ.carrier, ⋃ p ∈ Kpairs,
      {y : ℝ × ℝ | ∃ t : ℝ,
        mink (liftH2 y).1 ((p.1.act (evalGeodesic (actGeodesic h η) t)).1 -
          (evalGeodesic (actGeodesic h η) t).1) = 0 ∧
        mink (liftH2 y).1 ((p.2.act (evalGeodesic (actGeodesic h η) t)).1 -
          (evalGeodesic (actGeodesic h η) t).1) = 0}
  let Bad₃_side : Set (ℝ × ℝ) :=
    ⋃ η ∈ C, ⋃ h ∈ Γ.carrier, ⋃ k ∈ Γne,
      {y : ℝ × ℝ | mink (liftH2 y).1 ((k.act (evalGeodesic (actGeodesic h η) 0)).1 -
        (evalGeodesic (actGeodesic h η) 0).1) = 0}
  have hBad₃_vert_zero : MeasureTheory.volume Bad₃_vert = 0 :=
    (MeasureTheory.measure_biUnion_null_iff hC_cnt).mpr fun η _ =>
      (MeasureTheory.measure_biUnion_null_iff hΓ_cnt).mpr fun h _ =>
        (MeasureTheory.measure_biUnion_null_iff hKpairs_cnt).mpr fun p hp =>
          badVertexCurve_measure_zero (actGeodesic h η) p.1 p.2
            (Γ.free p.1 hp.1 hp.2.2.1) (Γ.free p.2 hp.2.1 hp.2.2.2.1)
            (hfree_pair p.1 hp.1 p.2 hp.2.1 hp.2.2.2.2)
  have hBad₃_side_zero : MeasureTheory.volume Bad₃_side = 0 :=
    (MeasureTheory.measure_biUnion_null_iff hC_cnt).mpr fun η _ =>
      (MeasureTheory.measure_biUnion_null_iff hΓ_cnt).mpr fun h _ =>
        (MeasureTheory.measure_biUnion_null_iff hΓne_cnt).mpr fun k hk =>
          measure_zero_mink_orth fun h0 =>
            Γ.free k hk.1 hk.2 (evalGeodesic (actGeodesic h η) 0) (H2.ext (sub_eq_zero.mp h0))
  obtain ⟨y₃, hy₃⟩ := exists_not_mem_of_volume_zero
    (MeasureTheory.measure_union_null hBad₃_vert_zero hBad₃_side_zero)
  let x₃ : H2 := liftH2 y₃
  refine ⟨x₁, x₂, x₃, isFundamentalRegion_dirichlet Γ x₁, isFundamentalRegion_dirichlet Γ x₂,
    isFundamentalRegion_dirichlet Γ x₃, fun γ => ?_⟩
  by_cases h1 : IsNonExceptional Γ x₁ γ
  · exact Or.inl h1
  by_cases h2 : IsNonExceptional Γ x₂ γ
  · exact Or.inr (Or.inl h2)
  right; right
  obtain ⟨η, hηC, hsub⟩ := hexcept_in_C γ h1 h2
  constructor
  · intro t h hh v hv hgv
    obtain ⟨s, hs⟩ := hsub t
    obtain ⟨_, g₁, hg₁, g₂, hg₂, hg₁1, hg₂1, hg12, hd1, hd2⟩ := hv
    obtain ⟨k₁, hk₁, hgk1, _⟩ := Γ.inv_mem g₁ hg₁
    obtain ⟨k₂, hk₂, hgk2, hkg2⟩ := Γ.inv_mem g₂ hg₂
    have hk₁1 : k₁.mat ≠ 1 := fun h0 => hg₁1 (by rw [h0, Matrix.mul_one] at hgk1; exact hgk1)
    have hk₂1 : k₂.mat ≠ 1 := fun h0 => hg₂1 (by rw [h0, Matrix.mul_one] at hgk2; exact hgk2)
    have hk12 : k₁.mat ≠ k₂.mat := by
      intro h0; apply hg12
      calc g₁.mat = g₁.mat * 1 := (Matrix.mul_one _).symm
        _ = g₁.mat * (k₂.mat * g₂.mat) := by rw [hkg2]
        _ = (g₁.mat * k₁.mat) * g₂.mat := by rw [← h0, Matrix.mul_assoc]
        _ = g₂.mat := by rw [hgk1, Matrix.one_mul]
    have hv_eq : v = evalGeodesic (actGeodesic h η) s := by
      apply H2.ext; rw [← hgv, hs]; exact (actGeodesic_vec h η s).symm
    apply hy₃; left
    refine Set.mem_iUnion₂.mpr ⟨η, hηC, Set.mem_iUnion₂.mpr ⟨h, hh, Set.mem_iUnion₂.mpr
      ⟨(k₁, k₂), ⟨hk₁, hk₂, hk₁1, hk₂1, hk12⟩, s, ?_, ?_⟩⟩⟩
    · rw [← hv_eq]
      have h1' : hypDist x₃ (k₁.act v) = hypDist x₃ v := by
        rw [← hypDist_act g₁ x₃ (k₁.act v), HypIsom.act_inv_right hgk1, hypDist_symm,
          hypDist_symm x₃ v, hd1]
      have h1'' := (hypDist_eq_iff _ _ _ _).mp h1'
      rw [mink_sub_right]; linarith
    · rw [← hv_eq]
      have h2' : hypDist x₃ (k₂.act v) = hypDist x₃ v := by
        rw [← hypDist_act g₂ x₃ (k₂.act v), HypIsom.act_inv_right hgk2, hypDist_symm,
          hypDist_symm x₃ v, hd2]
      have h2'' := (hypDist_eq_iff _ _ _ _).mp h2'
      rw [mink_sub_right]; linarith
  · intro h hh g hg hg1
    obtain ⟨t₀, ht₀⟩ := geodesic_range_eq_of_subset hsub 0
    refine ⟨t₀, fun h0 => ?_⟩
    obtain ⟨k, hk, hgk, _⟩ := Γ.inv_mem g hg
    have hk1 : k.mat ≠ 1 := fun h' => hg1 (by rw [h', Matrix.mul_one] at hgk; exact hgk)
    apply hy₃; right
    refine Set.mem_iUnion₂.mpr ⟨η, hηC, Set.mem_iUnion₂.mpr ⟨h, hh, Set.mem_iUnion₂.mpr
      ⟨k, ⟨hk, hk1⟩, ?_⟩⟩⟩
    have hv : h.mat.mulVec (γ.vec t₀) = (evalGeodesic (actGeodesic h η) 0).1 := by
      rw [← ht₀]; exact (actGeodesic_vec h η 0).symm
    rw [hv, mink_sub_right] at h0
    have h1' : mink (liftH2 y₃).1 (k.act (evalGeodesic (actGeodesic h η) 0)).1 =
        mink (evalGeodesic (actGeodesic h η) 0).1 (g.act x₃).1 := by
      have := g.pres_mink x₃.1 (k.act (evalGeodesic (actGeodesic h η) 0)).1
      rw [← this, show g.mat.mulVec (k.act (evalGeodesic (actGeodesic h η) 0)).1 =
          (evalGeodesic (actGeodesic h η) 0).1 from
        congrArg Subtype.val (HypIsom.act_inv_right hgk _), mink_symm]
      rfl
    show mink (liftH2 y₃).1
      ((k.act (evalGeodesic (actGeodesic h η) 0)).1 - (evalGeodesic (actGeodesic h η) 0).1) = 0
    rw [mink_sub_right, h1', mink_symm (liftH2 y₃).1]
    change mink (evalGeodesic (actGeodesic h η) 0).1 (g.act x₃).1 -
      mink (evalGeodesic (actGeodesic h η) 0).1 x₃.1 = 0
    exact h0

end MO446330Proof

theorem OMA.solution : type_of% @OMA.S_mo_446330.main :=
  MO446330Proof.proof_main
