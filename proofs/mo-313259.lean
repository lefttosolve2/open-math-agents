import OMAStatements.S_mo_313259
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof of MO 313259: Hodge-star 2-cyclic cocycle and Gauss-map degree

Proves all seven parts of `OMA.S_mo_313259.main`:
1. Existence and uniqueness of the partition-of-unity surface integral on any closed oriented
   smooth regular surface `S ⊆ ℝ³`.
2. Smoothness and pointwise inverse identities for `*₀ : Ω⁰(S) → Ω²(S)` and `*₂ : Ω²(S) → Ω⁰(S)`.
3. Codifferential reduction `τ(*f, *g, *h) = ∫_S f dg ∧ dh` via `(d* β) ∧ (d* γ) = d(*β) ∧ d(*γ)`.
4. `τ` is a `2`-cyclic cocycle on `(Ω²(S), mul2 S)` (Hochschild `bτ = 0` by Leibniz rule;
   cyclicity by planar Stokes theorem and symmetry of second derivatives).
5. For the Gauss unit normal `N = (f, g, h)`, `τ(*f, *g, *h) = (1/3) ∫_S K dA = (1/3) ∫_S N* ω`,
   and at every regular value `y ∈ S²` the fiber `N⁻¹(y) ∩ S` is finite with
   `τ(*f, *g, *h) = (4π / 3) * gaussDegree S y`.
6. On the unit sphere `S²` (`N = id`), `τ(*x, *y, *z) = 4π/3` and `τ` is not a Hochschild
   `2`-coboundary (via 6-term `S₃` antisymmetrization).
-/

namespace OMA.S_mo_313259

/-! ### Section 1: Euclidean `ℝ³` algebra, Hodge star, and normal smoothness -/

private lemma dot3_comm (u v : R3) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

private lemma dot3_add_left (u₁ u₂ v : R3) :
    dot3 (u₁ + u₂) v = dot3 u₁ v + dot3 u₂ v := by
  simp only [dot3, Pi.add_apply]; ring

private lemma dot3_add_right (u v₁ v₂ : R3) :
    dot3 u (v₁ + v₂) = dot3 u v₁ + dot3 u v₂ := by
  simp only [dot3, Pi.add_apply]; ring

private lemma dot3_sub_left (u₁ u₂ v : R3) :
    dot3 (u₁ - u₂) v = dot3 u₁ v - dot3 u₂ v := by
  simp only [dot3, Pi.sub_apply]; ring

private lemma dot3_smul_left (a : ℝ) (u v : R3) :
    dot3 (a • u) v = a * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_smul_right (a : ℝ) (u v : R3) :
    dot3 u (a • v) = a * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_self_nonneg (u : R3) : 0 ≤ dot3 u u := by
  simp only [dot3]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma dot3_self_eq_zero {u : R3} (h : dot3 u u = 0) : u = 0 := by
  funext i
  simp only [dot3] at h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  fin_cases i <;> assumption

private lemma cross3_self (u : R3) : cross3 u u = 0 := by
  funext i; fin_cases i <;> simp only [cross3, Pi.zero_apply] <;> ring

private lemma lagrange_cross3 (u v : R3) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - dot3 u v * dot3 u v := by
  simp only [dot3, cross3]; ring

private lemma det3_cyclic (u v w : R3) : det3 v w u = det3 u v w := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_swap23 (u v w : R3) : det3 u w v = -det3 u v w := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_self23 (u v : R3) : det3 u v v = 0 := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_self12 (u v : R3) : det3 u u v = 0 := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_add_left (u₁ u₂ v w : R3) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  simp only [det3, dot3, cross3, Pi.add_apply]; ring

private lemma det3_smul_left (a : ℝ) (u v w : R3) :
    det3 (a • u) v w = a * det3 u v w := by
  simp only [det3, dot3, cross3, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_add_mid (u v₁ v₂ w : R3) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3, dot3, cross3, Pi.add_apply]; ring

private lemma det3_smul_mid (u : R3) (a : ℝ) (v w : R3) :
    det3 u (a • v) w = a * det3 u v w := by
  simp only [det3, dot3, cross3, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_add_right (u v w₁ w₂ : R3) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3, dot3, cross3, Pi.add_apply]; ring

private lemma det3_smul_right (u v : R3) (a : ℝ) (w : R3) :
    det3 u v (a • w) = a * det3 u v w := by
  simp only [det3, dot3, cross3, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_projT (n v w : R3) :
    det3 n (projT n v) (projT n w) = det3 n v w := by
  simp only [det3, dot3, cross3, projT, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_normal_projT {n : R3} (hn : dot3 n n = 1) (v : R3) :
    dot3 n (projT n v) = 0 := by
  simp only [projT, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn ⊢
  linear_combination -(n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * hn

private lemma projT_of_perp {n v : R3} (hv : dot3 n v = 0) : projT n v = v := by
  simp [projT, hv]

private lemma projT_add (n v w : R3) : projT n (v + w) = projT n v + projT n w := by
  funext i; simp only [projT, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma projT_smul (n : R3) (a : ℝ) (v : R3) : projT n (a • v) = a • projT n v := by
  funext i; simp only [projT, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma cross3_eq_det3_smul {n v w : R3} (hn : dot3 n n = 1)
    (hv : dot3 n v = 0) (hw : dot3 n w = 0) :
    cross3 v w = det3 n v w • n := by
  apply sub_eq_zero.mp
  apply dot3_self_eq_zero
  have h1 : dot3 (cross3 n (cross3 v w)) (cross3 n (cross3 v w)) =
      dot3 n n * dot3 (cross3 v w) (cross3 v w) - det3 n v w * det3 n v w := by
    simp only [det3]; exact lagrange_cross3 n (cross3 v w)
  have h2 : cross3 n (cross3 v w) = 0 := by
    funext i
    simp only [dot3] at hv hw
    fin_cases i
    · simp only [cross3, Pi.zero_apply]; linear_combination v 0 * hw - w 0 * hv
    · simp only [cross3, Pi.zero_apply]; linear_combination v 1 * hw - w 1 * hv
    · simp only [cross3, Pi.zero_apply]; linear_combination v 2 * hw - w 2 * hv
  have h3 : dot3 (cross3 v w) (cross3 v w) = det3 n v w * det3 n v w := by
    rw [h2, hn, one_mul] at h1
    have h0 : dot3 (0 : R3) 0 = 0 := by simp [dot3]
    rw [h0] at h1
    linarith
  have hexp : dot3 (cross3 v w - det3 n v w • n) (cross3 v w - det3 n v w • n) =
      dot3 (cross3 v w) (cross3 v w) - 2 * det3 n v w * det3 n v w +
        det3 n v w * det3 n v w * dot3 n n := by
    simp only [det3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, h3, hn]; ring

private lemma normal_eq_inv_sqrt_cross3 {n v w : R3} (hn : dot3 n n = 1)
    (hv : dot3 n v = 0) (hw : dot3 n w = 0) (hpos : 0 < det3 n v w) :
    n = (Real.sqrt (dot3 (cross3 v w) (cross3 v w)))⁻¹ • cross3 v w := by
  have hc := cross3_eq_det3_smul hn hv hw
  have hnorm : dot3 (cross3 v w) (cross3 v w) = det3 n v w ^ 2 := by
    rw [hc, dot3_smul_left, dot3_smul_right, hn]; ring
  rw [hnorm, Real.sqrt_sq hpos.le, hc, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

private lemma basis_expand_R3 (n v₁ v₂ x : R3) :
    det3 n v₁ v₂ • x =
      det3 x v₁ v₂ • n + det3 n x v₂ • v₁ + det3 n v₁ x • v₂ := by
  funext i
  fin_cases i
  · change det3 n v₁ v₂ * x 0 = det3 x v₁ v₂ * n 0 + det3 n x v₂ * v₁ 0 + det3 n v₁ x * v₂ 0
    simp only [det3, dot3, cross3]; ring
  · change det3 n v₁ v₂ * x 1 = det3 x v₁ v₂ * n 1 + det3 n x v₂ * v₁ 1 + det3 n v₁ x * v₂ 1
    simp only [det3, dot3, cross3]; ring
  · change det3 n v₁ v₂ * x 2 = det3 x v₁ v₂ * n 2 + det3 n x v₂ * v₁ 2 + det3 n v₁ x * v₂ 2
    simp only [det3, dot3, cross3]; ring

private lemma basis_expand_plane {n v₁ v₂ x : R3} (hn : dot3 n n = 1)
    (hv₁ : dot3 n v₁ = 0) (hv₂ : dot3 n v₂ = 0) (hx : dot3 n x = 0) :
    det3 n v₁ v₂ • x = det3 n x v₂ • v₁ + det3 n v₁ x • v₂ := by
  have hx0 : det3 x v₁ v₂ = 0 := by
    rw [det3, cross3_eq_det3_smul hn hv₁ hv₂, dot3_smul_right, dot3_comm x n, hx, mul_zero]
  have h := basis_expand_R3 n v₁ v₂ x
  rw [hx0, zero_smul, zero_add] at h
  exact h

private lemma det3_linear_comb2 (n v₁ v₂ : R3) (a b c d : ℝ) :
    det3 n (a • v₁ + b • v₂) (c • v₁ + d • v₂) = (a * d - b * c) * det3 n v₁ v₂ := by
  simp only [det3, dot3, cross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_hodge_rot {n : R3} (hn : dot3 n n = 1) (v w : R3) :
    det3 n (cross3 n v) (cross3 n w) = det3 n v w := by
  have h : det3 n (cross3 n v) (cross3 n w) = dot3 n n * det3 n v w := by
    simp only [det3, dot3, cross3]; ring
  rw [h, hn, one_mul]

private lemma hodge2_hodge0_id (S : ClosedOrientedSurface) (f : R3 → ℝ)
    {p : R3} (hp : p ∈ S.carrier) :
    hodge2 S (hodge0 S f) p = f p := by
  have hn := S.normal_unit p hp
  simp only [hodge2, hodge0, areaForm, det3_projT]
  have h0 : det3 (S.normal p) (eb 1) (eb 2) = S.normal p 0 := by
    simp [det3, dot3, cross3, eb]
  have h1 : det3 (S.normal p) (eb 2) (eb 0) = S.normal p 1 := by
    simp [det3, dot3, cross3, eb]
  have h2 : det3 (S.normal p) (eb 0) (eb 1) = S.normal p 2 := by
    simp [det3, dot3, cross3, eb]
  rw [h0, h1, h2]
  simp only [dot3] at hn
  linear_combination f p * hn

private lemma alt2_eq_scale_det3 {n v₁ v₂ : R3} {α : R3 → R3 → ℝ}
    (hadd1 : ∀ a b w, α (a + b) w = α a w + α b w)
    (hsmul1 : ∀ (r : ℝ) a w, α (r • a) w = r * α a w)
    (hadd2 : ∀ v a b, α v (a + b) = α v a + α v b)
    (hsmul2 : ∀ (r : ℝ) v a, α v (r • a) = r * α v a)
    (halt : ∀ v, α v v = 0)
    (hnorm : ∀ w, α n w = 0)
    (hn : dot3 n n = 1) (hv₁ : dot3 n v₁ = 0) (hv₂ : dot3 n v₂ = 0)
    (hd : det3 n v₁ v₂ ≠ 0) (v w : R3) :
    α v w = (α v₁ v₂ / det3 n v₁ v₂) * det3 n v w := by
  have hanti : ∀ a b, α b a = -α a b := by
    intro a b
    have h0 := halt (a + b)
    rw [hadd1, hadd2, hadd2, halt, halt] at h0
    linarith
  have hnorm2 : ∀ a, α a n = 0 := fun a => by rw [hanti, hnorm, neg_zero]
  have hproj : α v w = α (projT n v) (projT n w) := by
    have hv : v = projT n v + dot3 n v • n := by simp [projT]
    have hw : w = projT n w + dot3 n w • n := by simp [projT]
    conv_lhs => rw [hv, hw]
    rw [hadd1, hadd2, hadd2, hsmul1, hsmul1, hsmul2, hsmul2, hnorm, hnorm2, hnorm]
    ring
  rw [hproj, ← det3_projT n v w]
  set pv := projT n v
  set pw := projT n w
  have ev := basis_expand_plane hn hv₁ hv₂ (dot3_normal_projT hn v)
  have ew := basis_expand_plane hn hv₁ hv₂ (dot3_normal_projT hn w)
  set d := det3 n v₁ v₂
  have h1 : d * (d * α pv pw) = α (d • pv) (d • pw) := by
    rw [hsmul1, hsmul2]
  rw [ev, ew, hadd1, hadd2, hadd2,
      hsmul1, hsmul1, hsmul2, hsmul2, hsmul1, hsmul2, hsmul1, hsmul2,
      halt v₁, halt v₂, hanti v₁ v₂] at h1
  have hdet_eq : det3 n pv v₂ * det3 n v₁ pw - det3 n v₁ pv * det3 n pw v₂ =
      d * det3 n pv pw := by
    have hcomb := det3_linear_comb2 n v₁ v₂ (det3 n pv v₂) (det3 n v₁ pv)
      (det3 n pw v₂) (det3 n v₁ pw)
    rw [← ev, ← ew, det3_smul_mid, det3_smul_right] at hcomb
    exact mul_left_cancel₀ hd (by linarith)
  have hfin : d * α pv pw = α v₁ v₂ * det3 n pv pw :=
    mul_left_cancel₀ hd (by linear_combination h1 + α v₁ v₂ * hdet_eq)
  field_simp [hd]
  linarith

private lemma hodge0_hodge2_id (S : ClosedOrientedSurface)
    {α : R3 → R3 → R3 → ℝ} (hα : IsSmooth2Form S α) :
    EqOn2 S (hodge0 S (hodge2 S α)) α := by
  intro p hp v w
  rcases hα with ⟨h1, h2, h3, h4, h5, h6, _⟩
  rcases S.has_chart p hp with ⟨c, u, hu, hcu⟩
  subst hcu
  have hd : det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) ≠ 0 :=
    (c.det_pos u hu).ne'
  set lam := α (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) /
      det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))
  have hrep : ∀ a b, α (c.map u) a b = lam * det3 (S.normal (c.map u)) a b :=
    alt2_eq_scale_det3 (h1 _ hp) (h2 _ hp) (h3 _ hp) (h4 _ hp) (h5 _ hp) (h6 _ hp)
      (S.normal_unit _ hp) (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu) hd
  have hval : hodge2 S α (c.map u) = lam := by
    have h := hodge2_hodge0_id S (fun _ => lam) hp
    simp only [hodge2, hodge0, areaForm] at h ⊢
    simpa only [hrep] using h
  simp only [hodge0, areaForm, hval, hrep]

private lemma contDiffOn_fderiv_of_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : R2 → F} {s : Set R2} (hs : IsOpen s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) s := by
  intro u hu
  have h := (hg.contDiffAt (hs.mem_nhds hu)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact h.contDiffWithinAt

private lemma chart_fderiv_contDiffOn {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ c.map) c.domain :=
  contDiffOn_fderiv_of_isOpen c.isOpen_domain c.contDiff_map

private lemma chart_e1_contDiffOn {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ c.map u (1, 0)) c.domain :=
  (ContinuousLinearMap.apply ℝ R3 ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
    (chart_fderiv_contDiffOn c)

private lemma chart_e2_contDiffOn {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ c.map u (0, 1)) c.domain :=
  (ContinuousLinearMap.apply ℝ R3 ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
    (chart_fderiv_contDiffOn c)

private lemma contDiffOn_det3 {s : Set R2} {a b c : R2 → R3}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a s)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b s)
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => det3 (a u) (b u) (c u)) s := by
  have hac : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => a u j) s :=
    fun j => (ContinuousLinearMap.proj (R :=
      ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
      ha
  have hbc : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => b u j) s :=
    fun j => (ContinuousLinearMap.proj (R :=
      ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
      hb
  have hcc : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c u j) s :=
    fun j => (ContinuousLinearMap.proj (R :=
      ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
      hc
  simp only [det3, dot3, cross3]
  exact (((hac 0).mul (((hbc 1).mul (hcc 2)).sub ((hbc 2).mul (hcc 1)))).add
         ((hac 1).mul (((hbc 2).mul (hcc 0)).sub ((hbc 0).mul (hcc 2))))).add
         ((hac 2).mul (((hbc 0).mul (hcc 1)).sub ((hbc 1).mul (hcc 0))))

private lemma normal_contDiffOn (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.normal (c.map u)) c.domain := by
  have he1 := chart_e1_contDiffOn c
  have he2 := chart_e2_contDiffOn c
  have ha : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ c.map u (1, 0) j) c.domain :=
    fun j => (ContinuousLinearMap.proj (R :=
      ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
      he1
  have hb : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ c.map u (0, 1) j) c.domain :=
    fun j => (ContinuousLinearMap.proj (R :=
      ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
      he2
  have hc_coord : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u => cross3 (fderiv ℝ c.map u (1, 0))
        (fderiv ℝ c.map u (0, 1)) i) c.domain := by
    intro i; fin_cases i <;> simp only [cross3] <;>
      exact ((ha _).mul (hb _)).sub ((ha _).mul (hb _))
  have hcr : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))) c.domain :=
    contDiffOn_pi.mpr hc_coord
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => dot3 (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))
        (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))) c.domain := by
    simp only [dot3]
    exact (((hc_coord 0).mul (hc_coord 0)).add ((hc_coord 1).mul (hc_coord 1))).add
      ((hc_coord 2).mul (hc_coord 2))
  have hsq_pos : ∀ u ∈ c.domain,
      0 < dot3 (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))
        (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))) := by
    intro u hu
    have hc := cross3_eq_det3_smul (S.normal_unit _ (c.mapsTo_S hu))
      (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu)
    rw [hc, dot3_smul_left, dot3_smul_right, S.normal_unit _ (c.mapsTo_S hu), mul_one]
    exact mul_self_pos.mpr (c.det_pos u hu).ne'
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => Real.sqrt (dot3 (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))
        (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))))) c.domain :=
    fun u hu => (ContDiffAt.sqrt (hsq.contDiffAt (c.isOpen_domain.mem_nhds hu))
      (hsq_pos u hu).ne').contDiffWithinAt
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (Real.sqrt (dot3 (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))
        (cross3 (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)))))⁻¹) c.domain :=
    hsqrt.inv (fun u hu => (Real.sqrt_pos.mpr (hsq_pos u hu)).ne')
  refine (hinv.smul hcr).congr ?_
  intro u hu
  exact normal_eq_inv_sqrt_cross3 (S.normal_unit _ (c.mapsTo_S hu))
    (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu) (c.det_pos u hu)

private lemma normal_coord_isSmooth (S : ClosedOrientedSurface) (i : Fin 3) :
    IsSmooth0Form S (fun p => S.normal p i) :=
  fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
    (normal_contDiffOn S c)

private lemma chart_det_contDiffOn (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0))
        (fderiv ℝ c.map u (0, 1))) c.domain :=
  contDiffOn_det3 (normal_contDiffOn S c) (chart_e1_contDiffOn c) (chart_e2_contDiffOn c)

private lemma hodge0_isSmooth2 (S : ClosedOrientedSurface) {f : R3 → ℝ} (hf : IsSmooth0Form S f) :
    IsSmooth2Form S (hodge0 S f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ v₁ v₂ w; simp only [hodge0, areaForm, det3_add_mid]; ring
  · intro p _ a v w; simp only [hodge0, areaForm, det3_smul_mid]; ring
  · intro p _ v w₁ w₂; simp only [hodge0, areaForm, det3_add_right]; ring
  · intro p _ a v w; simp only [hodge0, areaForm, det3_smul_right]; ring
  · intro p _ v; simp only [hodge0, areaForm, det3_self23, mul_zero]
  · intro p _ w; simp only [hodge0, areaForm, det3_self12, mul_zero]
  · intro c; exact (hf c).mul (chart_det_contDiffOn S c)

private lemma hodge2_isSmooth0 (S : ClosedOrientedSurface)
    {α : R3 → R3 → R3 → ℝ} (hα : IsSmooth2Form S α) :
    IsSmooth0Form S (hodge2 S α) := by
  intro c
  refine ((hα.2.2.2.2.2.2 c).div (chart_det_contDiffOn S c)
    (fun u hu => (c.det_pos u hu).ne')).congr ?_
  intro u hu
  have heq := hodge0_hodge2_id S hα (c.map u) (c.mapsTo_S hu)
    (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))
  simp only [hodge0, areaForm] at heq
  exact (eq_div_iff (c.det_pos u hu).ne').mpr heq

private lemma isSmooth0_const (S : ClosedOrientedSurface) (a : ℝ) :
    IsSmooth0Form S (fun _ => a) :=
  fun _ => contDiffOn_const

/-! ### Section 2: Chart transition diffeomorphisms, `extDeriv0`, and `gaussCurvature` -/

private lemma chart_hasFDerivAt {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ c.domain) :
    HasFDerivAt c.map (fderiv ℝ c.map u) u :=
  ((c.contDiff_map.contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
    (by simp)).hasFDerivAt

private lemma fderiv_R2_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : R2 →L[ℝ] F) (w : R2) :
    L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

private lemma chart_fderiv_perp {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ c.domain) (w : R2) :
    dot3 (S.normal (c.map u)) (fderiv ℝ c.map u w) = 0 := by
  rw [fderiv_R2_apply, dot3_add_right, dot3_smul_right, dot3_smul_right,
    c.normal_perp_e1 u hu, c.normal_perp_e2 u hu]
  ring

private lemma chart_fderiv_det_apply {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) (u : R2) (w₁ w₂ : R2) :
    det3 (S.normal (c.map u)) (fderiv ℝ c.map u w₁) (fderiv ℝ c.map u w₂) =
      (w₁.1 * w₂.2 - w₁.2 * w₂.1) *
        det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
  rw [fderiv_R2_apply (fderiv ℝ c.map u) w₁, fderiv_R2_apply (fderiv ℝ c.map u) w₂]
  exact det3_linear_comb2 _ _ _ _ _ _ _

private lemma clm_R2_det_formula (L : R2 →L[ℝ] R2) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  set B : Module.Basis (Fin 2) ℝ R2 :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have hB0 : B 0 = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [B, Module.Basis.ofEquivFun]
  have hB1 : B 1 = ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [B, Module.Basis.ofEquivFun]
  have hr0 : ∀ w : R2, B.repr w 0 = w.1 := fun _ => rfl
  have hr1 : ∀ w : R2, B.repr w 1 = w.2 := fun _ => rfl
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hB0, hB1, hr0, hr1]
  ring

private noncomputable def frameEquiv {n v₁ v₂ : R3} (hd : det3 n v₁ v₂ ≠ 0) :
    (R2 × ℝ) ≃L[ℝ] R3 :=
  let d := det3 n v₁ v₂
  let fwd : (R2 × ℝ) →ₗ[ℝ] R3 :=
    { toFun := fun p => p.1.1 • v₁ + p.1.2 • v₂ + p.2 • n
      map_add' := fun p q => by
        funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        funext i; simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  let inv : R3 →ₗ[ℝ] (R2 × ℝ) :=
    { toFun := fun x => ((det3 n x v₂ / d, det3 n v₁ x / d), det3 x v₁ v₂ / d)
      map_add' := fun x y => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, det3_add_left, det3_add_mid,
          det3_add_right, add_div]
      map_smul' := fun r x => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          det3_smul_left, det3_smul_mid, det3_smul_right, mul_div_assoc] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun p => by
        ext
        · dsimp [fwd, inv]
          have h : det3 n (p.1.1 • v₁ + p.1.2 • v₂ + p.2 • n) v₂ = p.1.1 * d := by
            simp only [d, det3, dot3, cross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h, mul_div_cancel_right₀ _ hd]
        · dsimp [fwd, inv]
          have h : det3 n v₁ (p.1.1 • v₁ + p.1.2 • v₂ + p.2 • n) = p.1.2 * d := by
            simp only [d, det3, dot3, cross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h, mul_div_cancel_right₀ _ hd]
        · dsimp [fwd, inv]
          have h : det3 (p.1.1 • v₁ + p.1.2 • v₂ + p.2 • n) v₁ v₂ = p.2 * d := by
            simp only [d, det3, dot3, cross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h, mul_div_cancel_right₀ _ hd]
      right_inv := fun x => by
        dsimp [fwd, inv]
        have he := basis_expand_R3 n v₁ v₂ x
        funext i
        have hi := congr_fun he i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        change det3 n x v₂ / d * v₁ i + det3 n v₁ x / d * v₂ i + det3 x v₁ v₂ / d * n i = x i
        have hd' : d ≠ 0 := hd
        field_simp [hd']
        linarith }

private lemma contDiffAt_comp_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R2 → F} {u : R2} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : R2 × ℝ => f p.1) (u, (0 : ℝ)) :=
  hf.comp (u, (0 : ℝ)) contDiffAt_fst

private lemma tubular_hasStrictFDerivAt (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) {u₀ : R2} (hu₀ : u₀ ∈ c.domain) :
    let Φ : R2 × ℝ → R3 := fun p => c.map p.1 + p.2 • S.normal (c.map p.1)
    let L := frameEquiv (c.det_pos u₀ hu₀).ne'
    ContDiffAt ℝ (⊤ : ℕ∞) Φ (u₀, 0) ∧ HasStrictFDerivAt Φ (L : (R2 × ℝ) →L[ℝ] R3) (u₀, 0) := by
  intro Φ L
  have hmc : ContDiffAt ℝ (⊤ : ℕ∞) c.map u₀ :=
    c.contDiff_map.contDiffAt (c.isOpen_domain.mem_nhds hu₀)
  let nf : R2 → R3 := fun u => S.normal (c.map u)
  have hnc : ContDiffAt ℝ (⊤ : ℕ∞) nf u₀ :=
    (normal_contDiffOn S c).contDiffAt (c.isOpen_domain.mem_nhds hu₀)
  have hΦ1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : R2 × ℝ => c.map p.1) (u₀, 0) :=
    hmc.comp (u₀, 0) contDiffAt_fst
  have hΦ2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : R2 × ℝ => nf p.1) (u₀, 0) :=
    contDiffAt_comp_fst hnc
  have hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ (u₀, 0) :=
    hΦ1.add (contDiffAt_snd.smul hΦ2)
  refine ⟨hΦ, ?_⟩
  have h1 := (chart_hasFDerivAt c hu₀).comp (u₀, (0 : ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (E := R2) (F := ℝ))
  have hnf_d := (hnc.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := R2) (F := ℝ)).smul
    (hnf_d.comp (u₀, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := R2) (F := ℝ)))
  have h12 := h1.add h2
  have hs := hΦ.hasStrictFDerivAt (by simp)
  have hLeq : fderiv ℝ Φ (u₀, (0 : ℝ)) = (L : (R2 × ℝ) →L[ℝ] R3) := by
    rw [hs.hasFDerivAt.unique h12]
    apply ContinuousLinearMap.ext; intro p; funext i
    change fderiv ℝ c.map u₀ p.1 i +
        ((0 : ℝ) * fderiv ℝ nf u₀ p.1 i + p.2 * nf u₀ i) =
      (p.1.1 • fderiv ℝ c.map u₀ (1, 0) + p.1.2 • fderiv ℝ c.map u₀ (0, 1) +
        p.2 • S.normal (c.map u₀)) i
    rw [fderiv_R2_apply (fderiv ℝ c.map u₀) p.1]
    change (p.1.1 * fderiv ℝ c.map u₀ (1, 0) i + p.1.2 * fderiv ℝ c.map u₀ (0, 1) i) +
        ((0 : ℝ) * fderiv ℝ nf u₀ p.1 i + p.2 * S.normal (c.map u₀) i) =
      (p.1.1 * fderiv ℝ c.map u₀ (1, 0) i + p.1.2 * fderiv ℝ c.map u₀ (0, 1) i) +
        p.2 * S.normal (c.map u₀) i
    ring
  rw [hLeq] at hs
  exact hs

private lemma exists_local_chart_retract (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) {u₀ : R2} (hu₀ : u₀ ∈ c.domain) :
    ∃ (W : Set R3) (ψ : R3 → R2),
      IsOpen W ∧ c.map u₀ ∈ W ∧ ContDiffAt ℝ (⊤ : ℕ∞) ψ (c.map u₀) ∧
      ∀ v ∈ c.domain, c.map v ∈ W → ψ (c.map v) = v := by
  set Φ : R2 × ℝ → R3 := fun p => c.map p.1 + p.2 • S.normal (c.map p.1)
  have htub := tubular_hasStrictFDerivAt S c hu₀
  set e := htub.2.toOpenPartialHomeomorph Φ
  have hmem_src : (u₀, (0 : ℝ)) ∈ e.source := htub.2.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ (u₀, 0) = c.map u₀ := by simp [Φ]
  have hmem_tgt : c.map u₀ ∈ e.target := by
    rw [← hΦ0]; exact e.map_source hmem_src
  have hsymm0 : e.symm (c.map u₀) = (u₀, 0) := by
    rw [← hΦ0]; exact e.left_inv hmem_src
  rcases Metric.isOpen_iff.mp e.open_source (u₀, 0) hmem_src with ⟨ε, hε, hball⟩
  rcases c.inv_cont u₀ hu₀ ε hε with ⟨δ, hδ, hinv⟩
  set W : Set R3 := e.target ∩ Metric.ball (c.map u₀) δ
  refine ⟨W, fun x => (e.symm x).1, e.open_target.inter Metric.isOpen_ball,
    ⟨hmem_tgt, Metric.mem_ball_self hδ⟩, ?_, ?_⟩
  · have hfd_symm : HasFDerivAt e (frameEquiv (c.det_pos u₀ hu₀).ne' : (R2 × ℝ) →L[ℝ] R3)
        (e.symm (c.map u₀)) := by
      rw [hsymm0]; exact htub.2.hasFDerivAt
    have hct_e : ContDiffAt ℝ (⊤ : ℕ∞) e (e.symm (c.map u₀)) := by
      rw [hsymm0]; exact htub.1
    exact contDiffAt_fst.comp (c.map u₀)
      (e.contDiffAt_symm hmem_tgt hfd_symm hct_e)
  · intro v hv hvw
    have hvball : ‖v - u₀‖ < ε := hinv v hv (by simpa [dist_eq_norm] using hvw.2)
    have hp_src : (v, (0 : ℝ)) ∈ e.source := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_eq_norm] using hvball, by simpa using hε⟩
    have hΦv : e (v, 0) = c.map v := by
      change Φ (v, 0) = c.map v; simp [Φ]
    have := e.left_inv hp_src
    rw [hΦv] at this
    exact congr_arg Prod.fst this

private noncomputable def chartTrans {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) (u : R2) : R2 :=
  Classical.epsilon (fun v => v ∈ c₂.domain ∧ c₂.map v = c₁.map u)

private def chartOverlap {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) : Set R2 :=
  {u ∈ c₁.domain | c₁.map u ∈ c₂.map '' c₂.domain}

private lemma chartOverlap_isOpen {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) : IsOpen (chartOverlap c₁ c₂) := by
  obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp c₂.isOpen_image
  have heq : chartOverlap c₁ c₂ = c₁.domain ∩ c₁.map ⁻¹' U := by
    ext u
    simp only [chartOverlap, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hu, hmem⟩
      refine ⟨hu, ?_⟩
      have : (⟨c₁.map u, c₁.mapsTo_S hu⟩ : S) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact hmem
      exact this
    · rintro ⟨hu, hmem⟩
      refine ⟨hu, ?_⟩
      have : (⟨c₁.map u, c₁.mapsTo_S hu⟩ : S) ∈ Subtype.val ⁻¹' U := hmem
      rw [hUeq] at this
      exact this
  rw [heq]
  exact c₁.contDiff_map.continuousOn.isOpen_inter_preimage c₁.isOpen_domain hUopen

private lemma chartTrans_spec {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) {u : R2} (hu : u ∈ chartOverlap c₁ c₂) :
    chartTrans c₁ c₂ u ∈ c₂.domain ∧ c₂.map (chartTrans c₁ c₂ u) = c₁.map u := by
  rcases hu.2 with ⟨v, hv, hvu⟩
  exact Classical.epsilon_spec (p := fun w => w ∈ c₂.domain ∧ c₂.map w = c₁.map u) ⟨v, hv, hvu⟩

private lemma chartTrans_eq_of_eq {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) {u v : R2}
    (hu : u ∈ c₁.domain) (hv : v ∈ c₂.domain) (heq : c₂.map v = c₁.map u) :
    chartTrans c₁ c₂ u = v := by
  have hspec := chartTrans_spec c₁ c₂ ⟨hu, v, hv, heq⟩
  exact c₂.injOn hspec.1 hv (hspec.2.trans heq.symm)

private lemma chartTrans_left_inv {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) {u : R2} (hu : u ∈ chartOverlap c₁ c₂) :
    chartTrans c₂ c₁ (chartTrans c₁ c₂ u) = u := by
  have hs := chartTrans_spec c₁ c₂ hu
  exact chartTrans_eq_of_eq c₂ c₁ hs.1 hu.1 hs.2.symm

private lemma chartTrans_mapsTo {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) :
    Set.MapsTo (chartTrans c₁ c₂) (chartOverlap c₁ c₂) (chartOverlap c₂ c₁) := by
  intro u hu
  have hs := chartTrans_spec c₁ c₂ hu
  exact ⟨hs.1, u, hu.1, hs.2.symm⟩

private lemma chartTrans_image {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) :
    chartTrans c₁ c₂ '' chartOverlap c₁ c₂ = chartOverlap c₂ c₁ := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩; exact chartTrans_mapsTo c₁ c₂ hu
  · intro hv
    refine ⟨chartTrans c₂ c₁ v, chartTrans_mapsTo c₂ c₁ hv, ?_⟩
    exact chartTrans_left_inv c₂ c₁ hv

private lemma chartTrans_injOn {S : Set R3} {N : R3 → R3}
    (c₁ c₂ : OrientedChart S N) :
    Set.InjOn (chartTrans c₁ c₂) (chartOverlap c₁ c₂) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 := chartTrans_left_inv c₁ c₂ hu₁
  have h2 := chartTrans_left_inv c₁ c₂ hu₂
  rw [heq] at h1
  exact h1.symm.trans h2

private lemma chartTrans_contDiffOn (S : ClosedOrientedSurface)
    (c₁ c₂ : OrientedChart S.carrier S.normal) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartTrans c₁ c₂) (chartOverlap c₁ c₂) := by
  intro u₁ hu₁
  have hs := chartTrans_spec c₁ c₂ hu₁
  rcases exists_local_chart_retract S c₂ hs.1 with ⟨W, ψ, hWopen, hWmem, hψ, hψ_eq⟩
  rw [hs.2] at hWmem hψ
  have hpre : IsOpen (chartOverlap c₁ c₂ ∩ c₁.map ⁻¹' W) :=
    (c₁.contDiff_map.continuousOn.mono (fun _ h => h.1)).isOpen_inter_preimage
      (chartOverlap_isOpen c₁ c₂) hWopen
  have hmem : u₁ ∈ chartOverlap c₁ c₂ ∩ c₁.map ⁻¹' W := ⟨hu₁, hWmem⟩
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => ψ (c₁.map u)) u₁ :=
    hψ.comp u₁ (c₁.contDiff_map.contDiffAt (c₁.isOpen_domain.mem_nhds hu₁.1))
  have hev : chartTrans c₁ c₂ =ᶠ[nhds u₁] fun u => ψ (c₁.map u) := by
    filter_upwards [hpre.mem_nhds hmem] with u hu
    have hsu := chartTrans_spec c₁ c₂ hu.1
    have hw : c₂.map (chartTrans c₁ c₂ u) ∈ W := by rw [hsu.2]; exact hu.2
    rw [← hsu.2]
    exact (hψ_eq _ hsu.1 hw).symm
  exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma chartTrans_fderiv_comp (S : ClosedOrientedSurface)
    (c₁ c₂ : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ chartOverlap c₁ c₂) :
    (fderiv ℝ c₂.map (chartTrans c₁ c₂ u)).comp (fderiv ℝ (chartTrans c₁ c₂) u) =
      fderiv ℝ c₁.map u := by
  have hs := chartTrans_spec c₁ c₂ hu
  have hτ : HasFDerivAt (chartTrans c₁ c₂) (fderiv ℝ (chartTrans c₁ c₂) u) u :=
    ((chartTrans_contDiffOn S c₁ c₂).contDiffAt
      ((chartOverlap_isOpen c₁ c₂).mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hc₂ := chart_hasFDerivAt c₂ hs.1
  have hcomp : HasFDerivAt (fun t => c₂.map (chartTrans c₁ c₂ t))
      ((fderiv ℝ c₂.map (chartTrans c₁ c₂ u)).comp (fderiv ℝ (chartTrans c₁ c₂) u)) u :=
    hc₂.comp u hτ
  have hev : (fun t => c₂.map (chartTrans c₁ c₂ t)) =ᶠ[nhds u] c₁.map := by
    filter_upwards [(chartOverlap_isOpen c₁ c₂).mem_nhds hu] with t ht
    exact (chartTrans_spec c₁ c₂ ht).2
  exact (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm ▸ rfl

private lemma chartTrans_det_formula (S : ClosedOrientedSurface)
    (c₁ c₂ : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ chartOverlap c₁ c₂) :
    (fderiv ℝ (chartTrans c₁ c₂) u).det *
      det3 (S.normal (c₂.map (chartTrans c₁ c₂ u)))
        (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (1, 0))
        (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (0, 1)) =
      det3 (S.normal (c₁.map u)) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1)) := by
  have hs := chartTrans_spec c₁ c₂ hu
  have hfc := chartTrans_fderiv_comp S c₁ c₂ hu
  have h1 : fderiv ℝ c₁.map u (1, 0) =
      fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (fderiv ℝ (chartTrans c₁ c₂) u (1, 0)) := by
    rw [← hfc]; rfl
  have h2 : fderiv ℝ c₁.map u (0, 1) =
      fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (fderiv ℝ (chartTrans c₁ c₂) u (0, 1)) := by
    rw [← hfc]; rfl
  conv_rhs => rw [h1, h2, ← hs.2, chart_fderiv_det_apply]
  rw [clm_R2_det_formula]

private lemma chartTrans_det_pos (S : ClosedOrientedSurface)
    (c₁ c₂ : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ chartOverlap c₁ c₂) :
    0 < (fderiv ℝ (chartTrans c₁ c₂) u).det := by
  have hs := chartTrans_spec c₁ c₂ hu
  have h := chartTrans_det_formula S c₁ c₂ hu
  have hp1 := c₁.det_pos u hu.1
  have hp2 := c₂.det_pos (chartTrans c₁ c₂ u) hs.1
  nlinarith

private lemma extDeriv0_chart_eq (S : ClosedOrientedSurface)
    {f : R3 → ℝ} (hf : IsSmooth0Form S f)
    (c : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ c.domain) (w : R2) :
    extDeriv0 S f (c.map u) (fderiv ℝ c.map u w) =
      fderiv ℝ (fun t => f (c.map t)) u w := by
  have hp := c.mapsTo_S hu
  have hproj : projT (S.normal (c.map u)) (fderiv ℝ c.map u w) = fderiv ℝ c.map u w :=
    projT_of_perp (chart_fderiv_perp c hu w)
  have hex : ∃ r : ℝ, ∃ (c' : OrientedChart S.carrier S.normal) (u' w' : R2),
      u' ∈ c'.domain ∧ c'.map u' = c.map u ∧
      fderiv ℝ c'.map u' w' = projT (S.normal (c.map u)) (fderiv ℝ c.map u w) ∧
      fderiv ℝ (fun t => f (c'.map t)) u' w' = r :=
    ⟨fderiv ℝ (fun t => f (c.map t)) u w, c, u, w, hu, rfl, hproj.symm, rfl⟩
  rcases Classical.epsilon_spec hex with ⟨c', u', w', hu', hcu', hw', hreq⟩
  dsimp only [extDeriv0]
  rw [← hreq]
  have hov : u' ∈ chartOverlap c' c := ⟨hu', u, hu, hcu'.symm⟩
  have hτu : chartTrans c' c u' = u := chartTrans_eq_of_eq c' c hu' hu hcu'.symm
  have hfc := chartTrans_fderiv_comp S c' c hov
  rw [hτu] at hfc
  have hw_eq : fderiv ℝ (chartTrans c' c) u' w' = w := by
    have hmul : fderiv ℝ c.map u (fderiv ℝ (chartTrans c' c) u' w') = fderiv ℝ c.map u w := by
      have : (fderiv ℝ c.map u).comp (fderiv ℝ (chartTrans c' c) u') w' =
          fderiv ℝ c'.map u' w' := by rw [hfc]
      simpa only [ContinuousLinearMap.comp_apply, hw', hproj] using this
    -- injectivity of `fderiv ℝ c.map u` from `c.det_pos u hu`
    have hd := (c.det_pos u hu).ne'
    set a := fderiv ℝ (chartTrans c' c) u' w' - w
    have ha0 : fderiv ℝ c.map u a = 0 := by simp [a, map_sub, hmul]
    rw [fderiv_R2_apply] at ha0
    have ha1 : a.1 = 0 := by
      have h := congr_arg (fun z => det3 (S.normal (c.map u)) z (fderiv ℝ c.map u (0, 1))) ha0
      rw [det3_add_mid, det3_smul_mid, det3_smul_mid, det3_self23, mul_zero, add_zero] at h
      have hz0 : det3 (S.normal (c.map u)) 0 (fderiv ℝ c.map u (0, 1)) = 0 := by
        simp [det3, dot3, cross3]
      have h' : a.1 * det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0))
          (fderiv ℝ c.map u (0, 1)) = 0 := h.trans hz0
      exact (mul_eq_zero.mp h').resolve_right hd
    have ha2 : a.2 = 0 := by
      have h := congr_arg (fun z => det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) z) ha0
      simp only [det3_add_right, det3_smul_right, det3_self23, mul_zero, zero_add] at h
      have h' : a.2 * det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0))
          (fderiv ℝ c.map u (0, 1)) = 0 := by
        simp only [det3, dot3, cross3, Pi.zero_apply] at h ⊢; linarith
      exact (mul_eq_zero.mp h').resolve_right hd
    ext
    · exact sub_eq_zero.mp ha1
    · exact sub_eq_zero.mp ha2
  have hτd : HasFDerivAt (chartTrans c' c) (fderiv ℝ (chartTrans c' c) u') u' :=
    ((chartTrans_contDiffOn S c' c).contDiffAt
      ((chartOverlap_isOpen c' c).mem_nhds hov)).differentiableAt (by simp) |>.hasFDerivAt
  have hfd : HasFDerivAt (fun t => f (c.map t)) (fderiv ℝ (fun t => f (c.map t)) u) u :=
    ((hf c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp : HasFDerivAt (fun t => f (c.map (chartTrans c' c t)))
      ((fderiv ℝ (fun t => f (c.map t)) u).comp (fderiv ℝ (chartTrans c' c) u')) u' := by
    rw [← hτu] at hfd ⊢
    exact hfd.comp u' hτd
  have hev : (fun t => f (c.map (chartTrans c' c t))) =ᶠ[nhds u'] (fun t => f (c'.map t)) := by
    filter_upwards [(chartOverlap_isOpen c' c).mem_nhds hov] with t ht
    rw [(chartTrans_spec c' c ht).2]
  have hfeq := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  have := congr_arg (fun L : R2 →L[ℝ] ℝ => L w') hfeq
  simpa only [ContinuousLinearMap.comp_apply, hw_eq] using this

private lemma chart_fderiv_surj_tangent (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ c.domain)
    {v : R3} (hv : dot3 (S.normal (c.map u)) v = 0) :
    ∃ w : R2, fderiv ℝ c.map u w = v := by
  set d := det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))
  have hd : d ≠ 0 := (c.det_pos u hu).ne'
  refine ⟨(det3 (S.normal (c.map u)) v (fderiv ℝ c.map u (0, 1)) / d,
           det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) v / d), ?_⟩
  rw [fderiv_R2_apply]
  have he := basis_expand_plane (S.normal_unit _ (c.mapsTo_S hu))
    (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu) hv
  funext i
  have hi := congr_fun he i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [hd]
  linarith

private lemma extDeriv0_projT (S : ClosedOrientedSurface) (f : R3 → ℝ) (p v : R3)
    (hp : p ∈ S.carrier) :
    extDeriv0 S f p (projT (S.normal p) v) = extDeriv0 S f p v := by
  have hpp : projT (S.normal p) (projT (S.normal p) v) = projT (S.normal p) v :=
    projT_of_perp (dot3_normal_projT (S.normal_unit p hp) v)
  simp only [extDeriv0, hpp]

private lemma extDeriv0_add_vec (S : ClosedOrientedSurface) {f : R3 → ℝ} (hf : IsSmooth0Form S f)
    {p : R3} (hp : p ∈ S.carrier) (v₁ v₂ : R3) :
    extDeriv0 S f p (v₁ + v₂) = extDeriv0 S f p v₁ + extDeriv0 S f p v₂ := by
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  rw [← extDeriv0_projT S f _ (v₁ + v₂) hp, ← extDeriv0_projT S f _ v₁ hp,
      ← extDeriv0_projT S f _ v₂ hp, projT_add]
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v₁) with ⟨w₁, hw₁⟩
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v₂) with ⟨w₂, hw₂⟩
  rw [← hw₁, ← hw₂, ← map_add,
      extDeriv0_chart_eq S hf c hu (w₁ + w₂),
      extDeriv0_chart_eq S hf c hu w₁,
      extDeriv0_chart_eq S hf c hu w₂, map_add]

private lemma extDeriv0_smul_vec (S : ClosedOrientedSurface) {f : R3 → ℝ} (hf : IsSmooth0Form S f)
    {p : R3} (hp : p ∈ S.carrier) (a : ℝ) (v : R3) :
    extDeriv0 S f p (a • v) = a * extDeriv0 S f p v := by
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  rw [← extDeriv0_projT S f _ (a • v) hp, ← extDeriv0_projT S f _ v hp, projT_smul]
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v) with ⟨w, hw⟩
  rw [← hw, ← map_smul, extDeriv0_chart_eq S hf c hu (a • w),
      extDeriv0_chart_eq S hf c hu w, map_smul, smul_eq_mul]

private lemma extDeriv0_normal (S : ClosedOrientedSurface) {f : R3 → ℝ} (hf : IsSmooth0Form S f)
    {p : R3} (hp : p ∈ S.carrier) :
    extDeriv0 S f p (S.normal p) = 0 := by
  have h : projT (S.normal p) (S.normal p) = 0 := by
    simp [projT, S.normal_unit p hp]
  rw [← extDeriv0_projT S f p (S.normal p) hp, h]
  have := extDeriv0_smul_vec S hf hp 0 0
  simpa using this

private lemma extDeriv0_mul (S : ClosedOrientedSurface) {f g : R3 → ℝ}
    (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g)
    {p : R3} (hp : p ∈ S.carrier) (v : R3) :
    extDeriv0 S (fun q => f q * g q) p v =
      f p * extDeriv0 S g p v + g p * extDeriv0 S f p v := by
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  rw [← extDeriv0_projT S _ _ v hp, ← extDeriv0_projT S g _ v hp, ← extDeriv0_projT S f _ v hp]
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v) with ⟨w, hw⟩
  rw [← hw, extDeriv0_chart_eq S (fun c' => (hf c').mul (hg c')) c hu w,
      extDeriv0_chart_eq S hg c hu w, extDeriv0_chart_eq S hf c hu w]
  have hdf : HasFDerivAt (fun t => f (c.map t)) (fderiv ℝ (fun t => f (c.map t)) u) u :=
    ((hf c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hdg : HasFDerivAt (fun t => g (c.map t)) (fderiv ℝ (fun t => g (c.map t)) u) u :=
    ((hg c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hmuld : HasFDerivAt (fun t => f (c.map t) * g (c.map t)) _ u := hdf.mul hdg
  rw [hmuld.fderiv]
  change f (c.map u) * (fderiv ℝ (fun t => g (c.map t)) u) w +
    g (c.map u) * (fderiv ℝ (fun t => f (c.map t)) u) w = _
  ring

private lemma wedge1_hodge1_eq {n v₁ v₂ : R3} {θ η : R3 → ℝ}
    (hθa : ∀ a b, θ (a + b) = θ a + θ b) (hθs : ∀ (r : ℝ) a, θ (r • a) = r * θ a)
    (hθn : θ n = 0)
    (hηa : ∀ a b, η (a + b) = η a + η b) (hηs : ∀ (r : ℝ) a, η (r • a) = r * η a)
    (hηn : η n = 0)
    (hn : dot3 n n = 1) (hv₁ : dot3 n v₁ = 0) (hv₂ : dot3 n v₂ = 0)
    (hd : det3 n v₁ v₂ ≠ 0) (v w : R3) :
    (-(θ (cross3 n v))) * (-(η (cross3 n w))) - (-(θ (cross3 n w))) * (-(η (cross3 n v))) =
      θ v * η w - θ w * η v := by
  have hα : ∀ a b, θ a * η b - θ b * η a =
      ((θ v₁ * η v₂ - θ v₂ * η v₁) / det3 n v₁ v₂) * det3 n a b :=
    alt2_eq_scale_det3
      (fun a b c => by rw [hθa, hηa]; ring)
      (fun r a c => by rw [hθs, hηs]; ring)
      (fun a b c => by rw [hθa, hηa]; ring)
      (fun r a c => by rw [hθs, hηs]; ring)
      (fun a => by ring)
      (fun a => by rw [hθn, hηn]; ring)
      hn hv₁ hv₂ hd
  have h1 : (-(θ (cross3 n v))) * (-(η (cross3 n w))) -
      (-(θ (cross3 n w))) * (-(η (cross3 n v))) =
      θ (cross3 n v) * η (cross3 n w) - θ (cross3 n w) * η (cross3 n v) := by ring
  rw [h1, hα (cross3 n v) (cross3 n w), hα v w, det3_hodge_rot hn v w]

private lemma wedge1_codiff2_eq (S : ClosedOrientedSurface)
    {β γ : R3 → R3 → R3 → ℝ} (hβ : IsSmooth2Form S β) (hγ : IsSmooth2Form S γ) :
    EqOn2 S (wedge1 (codiff2 S β) (codiff2 S γ))
      (wedge1 (extDeriv0 S (hodge2 S β)) (extDeriv0 S (hodge2 S γ))) := by
  intro p hp v w
  have hfβ := hodge2_isSmooth0 S hβ
  have hfγ := hodge2_isSmooth0 S hγ
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  simp only [wedge1, codiff2, hodge1, neg_neg]
  have h := wedge1_hodge1_eq
    (extDeriv0_add_vec S hfβ hp) (extDeriv0_smul_vec S hfβ hp) (extDeriv0_normal S hfβ hp)
    (extDeriv0_add_vec S hfγ hp) (extDeriv0_smul_vec S hfγ hp) (extDeriv0_normal S hfγ hp)
    (S.normal_unit _ hp) (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu) (c.det_pos u hu).ne' v w
  linarith

private lemma gaussCurvature_chart_eq (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) {u : R2} (hu : u ∈ c.domain) :
    det3 (S.normal (c.map u))
      (fderiv ℝ (fun t => S.normal (c.map t)) u (1, 0))
      (fderiv ℝ (fun t => S.normal (c.map t)) u (0, 1)) =
    gaussCurvature S (c.map u) *
      det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
  have hd : det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) ≠ 0 :=
    (c.det_pos u hu).ne'
  set k₀ := det3 (S.normal (c.map u))
      (fderiv ℝ (fun t => S.normal (c.map t)) u (1, 0))
      (fderiv ℝ (fun t => S.normal (c.map t)) u (0, 1)) /
      det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))
  have hex : ∃ k : ℝ, ∃ (c' : OrientedChart S.carrier S.normal) (u' : R2),
      u' ∈ c'.domain ∧ c'.map u' = c.map u ∧
      det3 (S.normal (c.map u))
        (fderiv ℝ (fun t => S.normal (c'.map t)) u' (1, 0))
        (fderiv ℝ (fun t => S.normal (c'.map t)) u' (0, 1)) =
      k * det3 (S.normal (c.map u))
        (fderiv ℝ c'.map u' (1, 0)) (fderiv ℝ c'.map u' (0, 1)) :=
    ⟨k₀, c, u, hu, rfl, by simp [k₀, div_mul_cancel₀ _ hd]⟩
  rcases Classical.epsilon_spec hex with ⟨c', u', hu', hcu', heq⟩
  set k := gaussCurvature S (c.map u)
  change _ = k * _
  have hov : u' ∈ chartOverlap c' c := ⟨hu', u, hu, hcu'.symm⟩
  have hτu : chartTrans c' c u' = u := chartTrans_eq_of_eq c' c hu' hu hcu'.symm
  have hdet_τ := chartTrans_det_formula S c' c hov
  rw [hτu, hcu'] at hdet_τ
  have hτpos := chartTrans_det_pos S c' c hov
  have hτd : HasFDerivAt (chartTrans c' c) (fderiv ℝ (chartTrans c' c) u') u' :=
    ((chartTrans_contDiffOn S c' c).contDiffAt
      ((chartOverlap_isOpen c' c).mem_nhds hov)).differentiableAt (by simp) |>.hasFDerivAt
  have hnd : HasFDerivAt (fun t => S.normal (c.map t))
      (fderiv ℝ (fun t => S.normal (c.map t)) u) u :=
    ((normal_contDiffOn S c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hcomp : HasFDerivAt (fun t => S.normal (c.map (chartTrans c' c t)))
      ((fderiv ℝ (fun t => S.normal (c.map t)) u).comp (fderiv ℝ (chartTrans c' c) u')) u' := by
    rw [← hτu] at hnd ⊢; exact hnd.comp u' hτd
  have hev : (fun t => S.normal (c.map (chartTrans c' c t))) =ᶠ[nhds u']
      (fun t => S.normal (c'.map t)) := by
    filter_upwards [(chartOverlap_isOpen c' c).mem_nhds hov] with t ht
    rw [(chartTrans_spec c' c ht).2]
  have hnfc := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  have hnum : det3 (S.normal (c.map u))
      (fderiv ℝ (fun t => S.normal (c'.map t)) u' (1, 0))
      (fderiv ℝ (fun t => S.normal (c'.map t)) u' (0, 1)) =
      (fderiv ℝ (chartTrans c' c) u').det *
        det3 (S.normal (c.map u))
          (fderiv ℝ (fun t => S.normal (c.map t)) u (1, 0))
          (fderiv ℝ (fun t => S.normal (c.map t)) u (0, 1)) := by
    rw [hnfc]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_R2_apply (fderiv ℝ
      (fun t => S.normal (c.map t)) u) ((fderiv ℝ (chartTrans c' c) u') (1, 0)),
        fderiv_R2_apply (fderiv ℝ
          (fun t => S.normal (c.map t)) u) ((fderiv ℝ (chartTrans c' c) u') (0, 1)),
        det3_linear_comb2, clm_R2_det_formula]
  have heq' : (fderiv ℝ (chartTrans c' c) u').det *
      det3 (S.normal (c.map u))
        (fderiv ℝ (fun t => S.normal (c.map t)) u (1, 0))
        (fderiv ℝ (fun t => S.normal (c.map t)) u (0, 1)) =
      (fderiv ℝ (chartTrans c' c) u').det *
        (k * det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))) := by
    rw [← hnum, heq, ← hdet_τ]; dsimp only [k, gaussCurvature]; ring
  exact mul_left_cancel₀ hτpos.ne' heq'

/-! ### Section 3: Smooth partitions of unity and well-definedness of `surfaceIntegral` -/

private noncomputable def unitStepBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def smoothStep (x : ℝ) : ℝ :=
  if x ≤ 1 then unitStepBump x else 1

private lemma smoothStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothStep := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x < 5 / 4
  · have hev : smoothStep =ᶠ[nhds x] fun t => unitStepBump t := by
      filter_upwards [isOpen_Iio.mem_nhds h] with t ht
      have ht' : t < 5 / 4 := ht
      by_cases ht1 : t ≤ 1
      · simp [smoothStep, ht1]
      · simp only [smoothStep, if_neg ht1]
        symm
        apply unitStepBump.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_of_pos (by linarith)]
        change t - 1 ≤ 1 / 2; linarith
    exact unitStepBump.contDiff.contDiffAt.congr_of_eventuallyEq hev
  · have hev : smoothStep =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 : ℝ) < x)] with t ht
      have ht' : (1 : ℝ) < t := ht
      simp [smoothStep, not_le.mpr ht']
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma smoothStep_nonneg (x : ℝ) : 0 ≤ smoothStep x := by
  by_cases h : x ≤ 1
  · simp only [smoothStep, if_pos h]; exact unitStepBump.nonneg
  · simp only [smoothStep, if_neg h]; norm_num

private lemma smoothStep_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothStep x = 0 := by
  simp only [smoothStep, if_pos (by linarith : x ≤ 1)]
  apply unitStepBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  change (1 : ℝ) ≤ -(x - 1); linarith

private lemma smoothStep_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep x = 1 := by
  by_cases h : x = 1
  · subst h
    simp only [smoothStep, le_refl, ite_true]
    exact unitStepBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitStepBump.rIn_pos.le)
  · simp [smoothStep, not_le.mpr (lt_of_le_of_ne hx (Ne.symm h))]

private lemma contDiff_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have heq : deriv f = fun x => fderiv ℝ f x 1 := by
    funext x
    rw [((hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt).fderiv]
    simp
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by simp))

private noncomputable def bump1D (a rIn rOut x : ℝ) : ℝ :=
  smoothStep ((rOut - (x - a)) / (rOut - rIn)) *
    smoothStep ((rOut + (x - a)) / (rOut - rIn))

private noncomputable def bump2D (u₀ : R2) (rIn rOut : ℝ) (u : R2) : ℝ :=
  bump1D u₀.1 rIn rOut u.1 * bump1D u₀.2 rIn rOut u.2

private lemma bump1D_contDiff (a rIn rOut : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bump1D a rIn rOut) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (rOut - (x - a)) / (rOut - rIn)) :=
    (contDiff_const.sub (contDiff_id.sub contDiff_const)).div_const _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (rOut + (x - a)) / (rOut - rIn)) :=
    (contDiff_const.add (contDiff_id.sub contDiff_const)).div_const _
  exact (smoothStep_contDiff.comp h1).mul (smoothStep_contDiff.comp h2)

private lemma bump2D_contDiff (u₀ : R2) (rIn rOut : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bump2D u₀ rIn rOut) :=
  ((bump1D_contDiff u₀.1 rIn rOut).comp contDiff_fst).mul
    ((bump1D_contDiff u₀.2 rIn rOut).comp contDiff_snd)

private lemma bump1D_nonneg (a rIn rOut x : ℝ) : 0 ≤ bump1D a rIn rOut x :=
  mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

private lemma bump2D_nonneg (u₀ : R2) (rIn rOut : ℝ) (u : R2) : 0 ≤ bump2D u₀ rIn rOut u :=
  mul_nonneg (bump1D_nonneg _ _ _ _) (bump1D_nonneg _ _ _ _)

private lemma bump1D_eq_one {a rIn rOut x : ℝ} (hIO : rIn < rOut) (hx : |x - a| ≤ rIn) :
    bump1D a rIn rOut x = 1 := by
  have hpos : 0 < rOut - rIn := sub_pos.mpr hIO
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  have ha : 1 ≤ (rOut - (x - a)) / (rOut - rIn) := (one_le_div hpos).mpr (by linarith)
  have hb : 1 ≤ (rOut + (x - a)) / (rOut - rIn) := (one_le_div hpos).mpr (by linarith)
  simp [bump1D, smoothStep_one_of_one_le ha, smoothStep_one_of_one_le hb]

private lemma bump2D_eq_one {u₀ : R2} {rIn rOut : ℝ} (hIO : rIn < rOut)
    {u : R2} (hu : u ∈ Metric.closedBall u₀ rIn) :
    bump2D u₀ rIn rOut u = 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hu
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hu
  simp [bump2D, bump1D_eq_one hIO hu.1, bump1D_eq_one hIO hu.2]

private lemma bump1D_eq_zero {a rIn rOut x : ℝ} (hIO : rIn < rOut) (hx : rOut ≤ |x - a|) :
    bump1D a rIn rOut x = 0 := by
  have hpos : 0 < rOut - rIn := sub_pos.mpr hIO
  rcases le_abs.mp hx with hhi | hlo
  · have ha : (rOut - (x - a)) / (rOut - rIn) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    simp [bump1D, smoothStep_zero_of_nonpos ha]
  · have hb : (rOut + (x - a)) / (rOut - rIn) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    simp [bump1D, smoothStep_zero_of_nonpos hb]

private lemma bump2D_supp {u₀ : R2} {rIn rOut : ℝ} (hIO : rIn < rOut)
    {u : R2} (hne : bump2D u₀ rIn rOut u ≠ 0) :
    u ∈ Metric.closedBall u₀ rOut := by
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  constructor
  · by_contra h; exact hne (by simp [bump2D, bump1D_eq_zero hIO (le_of_not_ge h)])
  · by_contra h; exact hne (by simp [bump2D, bump1D_eq_zero hIO (le_of_not_ge h)])

private noncomputable def chartBumpFun {S : Set R3} {N : R3 → R3}
    (c : OrientedChart S N) (u₀ : R2) (rIn rOut : ℝ) : R3 → ℝ :=
  fun p =>
    @dite ℝ (∃ u ∈ c.domain, c.map u = p) (Classical.propDecidable _)
      (fun h => bump2D u₀ rIn rOut (Classical.choose h)) (fun _ => 0)

private lemma chartBumpFun_eq_bump {S : Set R3} {N : R3 → R3}
    (c : OrientedChart S N) {u₀ : R2} {rIn rOut : ℝ} {u : R2} (hu : u ∈ c.domain) :
    chartBumpFun c u₀ rIn rOut (c.map u) = bump2D u₀ rIn rOut u := by
  classical
  have hex : ∃ v ∈ c.domain, c.map v = c.map u := ⟨u, hu, rfl⟩
  simp only [chartBumpFun, dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [c.injOn hs.1 hu hs.2]

private lemma chartBumpFun_nonneg {S : Set R3} {N : R3 → R3}
    (c : OrientedChart S N) (u₀ : R2) (rIn rOut : ℝ) (p : R3) :
    0 ≤ chartBumpFun c u₀ rIn rOut p := by
  classical
  by_cases h : ∃ u ∈ c.domain, c.map u = p
  · simp only [chartBumpFun, dif_pos h]; exact bump2D_nonneg _ _ _ _
  · simp only [chartBumpFun, dif_neg h, le_refl]

private lemma chartBumpFun_supp {S : Set R3} {N : R3 → R3}
    (c : OrientedChart S N) {u₀ : R2} {rIn rOut : ℝ} (hIO : rIn < rOut) (p : R3)
    (hne : chartBumpFun c u₀ rIn rOut p ≠ 0) :
    p ∈ c.map '' Metric.closedBall u₀ rOut := by
  classical
  by_cases h : ∃ u ∈ c.domain, c.map u = p
  · rcases h with ⟨u, hu, rfl⟩
    rw [chartBumpFun_eq_bump c hu] at hne
    exact ⟨u, bump2D_supp hIO hne, rfl⟩
  · simp only [chartBumpFun, dif_neg h, ne_eq, not_true_eq_false] at hne

private lemma chartBumpFun_isSmooth (S : ClosedOrientedSurface)
    (c : OrientedChart S.carrier S.normal) {u₀ : R2} {rIn rOut : ℝ}
    (hIO : rIn < rOut) (hsub : Metric.closedBall u₀ rOut ⊆ c.domain) :
    IsSmooth0Form S (chartBumpFun c u₀ rIn rOut) := by
  set K : Set R3 := c.map '' Metric.closedBall u₀ rOut
  have hKcomp : IsCompact K :=
    (isCompact_closedBall u₀ rOut).image_of_continuousOn
      (c.contDiff_map.continuousOn.mono hsub)
  have hKclosed : IsClosed K := hKcomp.isClosed
  intro c' u' hu'
  by_cases hmem : c'.map u' ∈ c.map '' c.domain
  · have hov : u' ∈ chartOverlap c' c := ⟨hu', hmem⟩
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => bump2D u₀ rIn rOut (chartTrans c' c t)) u' :=
      (bump2D_contDiff u₀ rIn rOut).contDiffAt.comp u'
        ((chartTrans_contDiffOn S c' c).contDiffAt
          ((chartOverlap_isOpen c' c).mem_nhds hov))
    have hev : (fun t => chartBumpFun c u₀ rIn rOut (c'.map t)) =ᶠ[nhds u']
        (fun t => bump2D u₀ rIn rOut (chartTrans c' c t)) := by
      filter_upwards [(chartOverlap_isOpen c' c).mem_nhds hov] with t ht
      have hs := chartTrans_spec c' c ht
      rw [← hs.2, chartBumpFun_eq_bump c hs.1]
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hnotK : c'.map u' ∈ Kᶜ := fun hk => hmem (Set.image_mono hsub hk)
    have hopen : IsOpen (c'.domain ∩ c'.map ⁻¹' Kᶜ) :=
      c'.contDiff_map.continuousOn.isOpen_inter_preimage c'.isOpen_domain hKclosed.isOpen_compl
    have hev : (fun t => chartBumpFun c u₀ rIn rOut (c'.map t)) =ᶠ[nhds u']
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds ⟨hu', hnotK⟩] with t ht
      by_contra hne
      exact ht.2 (chartBumpFun_supp c hIO _ hne)
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma exists_partition_of_unity (S : ClosedOrientedSurface) :
    ∃ (k : ℕ) (c : Fin k → OrientedChart S.carrier S.normal) (ρ : Fin k → R3 → ℝ),
      (∀ i, IsSmooth0Form S (ρ i)) ∧
      (∀ i, ∃ K : Set R2, IsCompact K ∧ K ⊆ (c i).domain ∧
        ∀ p ∈ S.carrier, ρ i p ≠ 0 → p ∈ (c i).map '' K) ∧
      (∀ p ∈ S.carrier, ∑ i : Fin k, ρ i p = 1) := by
  have hcover : ∀ p ∈ S.carrier, ∃ (U : Set R3) (c : OrientedChart S.carrier S.normal)
      (ψ : R3 → ℝ) (K : Set R2),
      IsOpen U ∧ p ∈ U ∧ IsSmooth0Form S ψ ∧ (∀ q, 0 ≤ ψ q) ∧
      (∀ q ∈ U ∩ S.carrier, 0 < ψ q) ∧
      IsCompact K ∧ K ⊆ c.domain ∧ (∀ q ∈ S.carrier, ψ q ≠ 0 → q ∈ c.map '' K) := by
    intro p hp
    rcases S.has_chart p hp with ⟨c, u₀, hu₀, hcu⟩
    rcases Metric.isOpen_iff.mp c.isOpen_domain u₀ hu₀ with ⟨R, hR, hballR⟩
    have hrIn : 0 < R / 4 := by linarith
    have hIO : R / 4 < R / 2 := by linarith
    have hsub : Metric.closedBall u₀ (R / 2) ⊆ c.domain :=
      (Metric.closedBall_subset_ball (by linarith)).trans hballR
    rcases c.inv_cont u₀ hu₀ (R / 4) hrIn with ⟨δ, hδ, hinv⟩
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp c.isOpen_image
    set U : Set R3 := V ∩ Metric.ball (c.map u₀) δ
    refine ⟨U, c, chartBumpFun c u₀ (R / 4) (R / 2), Metric.closedBall u₀ (R / 2),
      hVopen.inter Metric.isOpen_ball, ?_,
      chartBumpFun_isSmooth S c hIO hsub,
      chartBumpFun_nonneg c u₀ (R / 4) (R / 2),
      ?_, isCompact_closedBall u₀ (R / 2), hsub,
      fun q _ hne => chartBumpFun_supp c hIO q hne⟩
    · refine ⟨?_, hcu ▸ Metric.mem_ball_self hδ⟩
      have : (⟨p, hp⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := by
        rw [hVeq]; exact ⟨u₀, hu₀, hcu⟩
      exact this
    · rintro q ⟨⟨hqV, hqball⟩, hqS⟩
      have hqim : q ∈ c.map '' c.domain := by
        have : (⟨q, hqS⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := hqV
        rw [hVeq] at this; exact this
      rcases hqim with ⟨u, hu, rfl⟩
      rw [chartBumpFun_eq_bump c hu]
      have hdist : ‖u - u₀‖ < R / 4 := hinv u hu (by simpa [dist_eq_norm] using hqball)
      rw [bump2D_eq_one hIO (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist.le)]
      exact zero_lt_one
  choose U c ψ K hUopen hUmem hψsm hψnn hψpos hKcomp hKsub hKsupp using hcover
  classical
  have hsubcov := S.isCompact.elim_finite_subcover_image
    (c := fun p : R3 => if hp : p ∈ S.carrier then U p hp else ∅)
    (fun p hp => by rw [dif_pos hp]; exact hUopen p hp)
    (fun p hp => Set.mem_iUnion₂.mpr ⟨p, hp, by rw [dif_pos hp]; exact hUmem p hp⟩)
  rcases hsubcov with ⟨tSet, htSet_sub, htSet_fin, hcov⟩
  let t : Finset R3 := htSet_fin.toFinset
  have htS : ∀ p ∈ t, p ∈ S.carrier := fun p hp => htSet_sub (htSet_fin.mem_toFinset.mp hp)
  have hcov' : S.carrier ⊆ ⋃ p ∈ t, if hp : p ∈ S.carrier then U p hp else ∅ := by
    intro q hq
    have hm := hcov hq
    simp only [Set.mem_iUnion, exists_prop] at hm ⊢
    rcases hm with ⟨p, hpt, hqp⟩
    exact ⟨p, htSet_fin.mem_toFinset.mpr hpt, hqp⟩
  let e := t.equivFin
  let k := t.card
  let pt : Fin k → {p : R3 // p ∈ S.carrier} := fun i => ⟨(e.symm i).1, htS _ (e.symm i).2⟩
  let cf : Fin k → OrientedChart S.carrier S.normal := fun i => c (pt i).1 (pt i).2
  let ψf : Fin k → R3 → ℝ := fun i => ψ (pt i).1 (pt i).2
  let D : R3 → ℝ := fun q => ∑ i : Fin k, ψf i q
  have hDpos : ∀ q ∈ S.carrier, 0 < D q := by
    intro q hq
    have hqm := hcov' hq
    simp only [Set.mem_iUnion, exists_prop] at hqm
    rcases hqm with ⟨p, hpt, hqp⟩
    have hpS := htS p hpt
    simp only [dif_pos hpS] at hqp
    set i0 : Fin k := e ⟨p, hpt⟩
    have hpt_eq : (pt i0).1 = p := by simp [pt, i0]
    have hpos_i0 : 0 < ψf i0 q := by
      have := hψpos p hpS q ⟨hqp, hq⟩
      simpa only [ψf, pt, i0, Equiv.symm_apply_apply] using this
    exact Finset.sum_pos' (fun i _ => hψnn (pt i).1 (pt i).2 q) ⟨i0, Finset.mem_univ _, hpos_i0⟩
  have hDsm : IsSmooth0Form S D := fun ch =>
    ContDiffOn.sum (fun i _ => hψsm (pt i).1 (pt i).2 ch)
  refine ⟨k, cf, fun i q => ψf i q / D q, ?_, ?_, ?_⟩
  · intro i ch
    exact (hψsm (pt i).1 (pt i).2 ch).div (hDsm ch) (fun u hu => (hDpos _ (ch.mapsTo_S hu)).ne')
  · intro i
    refine ⟨K (pt i).1 (pt i).2, hKcomp (pt i).1 (pt i).2, hKsub (pt i).1 (pt i).2, ?_⟩
    intro q hq hne
    have hψne : ψf i q ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hne)
    exact hKsupp (pt i).1 (pt i).2 q hq hψne
  · intro q hq
    rw [← Finset.sum_div, div_self (hDpos q hq).ne']

private lemma integrableOn_chart_compact_supp {s : Set R2} {K : Set R2} {g : R2 → ℝ}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hg : ContinuousOn g s) (hsupp : ∀ u ∈ s, g u ≠ 0 → u ∈ K) :
    MeasureTheory.IntegrableOn g s := by
  have hintK : MeasureTheory.Integrable (K.indicator g) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff hK.isClosed.measurableSet).mpr
      ((hg.mono hKs).integrableOn_compact hK)
  have heq : s.indicator g = K.indicator g := by
    funext u
    by_cases hu : u ∈ s
    · by_cases hgu : g u = 0
      · simp [Set.indicator, hgu]
      · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hsupp u hu hgu)]
    · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hKs h))]
  exact (MeasureTheory.integrable_indicator_iff hs.measurableSet).mp (heq ▸ hintK)

private lemma setIntegral_congr_compact_supp {s t K : Set R2} {g : R2 → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hKs : K ⊆ s) (hKt : K ⊆ t) (hsupp : ∀ u, g u ≠ 0 → u ∈ K) :
    ∫ u in s, g u = ∫ u in t, g u := by
  rw [← MeasureTheory.integral_indicator hs, ← MeasureTheory.integral_indicator ht]
  congr 1; funext u
  by_cases hg : g u = 0
  · simp [Set.indicator, hg]
  · have huK := hsupp u hg
    simp [Set.indicator_of_mem (hKs huK), Set.indicator_of_mem (hKt huK)]

private lemma setIntegral_subset_zero_diff {s t : Set R2} {g : R2 → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hzero : ∀ u ∈ t, u ∉ s → g u = 0) :
    ∫ u in t, g u = ∫ u in s, g u := by
  rw [← MeasureTheory.integral_indicator ht, ← MeasureTheory.integral_indicator hs]
  congr 1; funext u
  by_cases hus : u ∈ s
  · simp [Set.indicator_of_mem (hst hus), Set.indicator_of_mem hus]
  · by_cases hut : u ∈ t
    · simp [Set.indicator_of_mem hut, Set.indicator_of_notMem hus, hzero u hut hus]
    · simp [Set.indicator_of_notMem hut, Set.indicator_of_notMem hus]

private lemma chart_overlap_integral_eq (S : ClosedOrientedSurface)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω)
    (c₁ c₂ : OrientedChart S.carrier S.normal)
    {ρ₁ ρ₂ : R3 → ℝ}
    {K₁ K₂ : Set R2} (hK₁s : K₁ ⊆ c₁.domain)
    (hsupp₁ : ∀ p ∈ S.carrier, ρ₁ p ≠ 0 → p ∈ c₁.map '' K₁)
    (hK₂s : K₂ ⊆ c₂.domain)
    (hsupp₂ : ∀ p ∈ S.carrier, ρ₂ p ≠ 0 → p ∈ c₂.map '' K₂) :
    ∫ u in c₁.domain, ρ₁ (c₁.map u) * ρ₂ (c₁.map u) *
        ω (c₁.map u) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1)) =
    ∫ v in c₂.domain, ρ₁ (c₂.map v) * ρ₂ (c₂.map v) *
        ω (c₂.map v) (fderiv ℝ c₂.map v (1, 0)) (fderiv ℝ c₂.map v (0, 1)) := by
  let g₁ : R2 → ℝ := fun u => ρ₁ (c₁.map u) * ρ₂ (c₁.map u) *
      ω (c₁.map u) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1))
  let g₂ : R2 → ℝ := fun v => ρ₁ (c₂.map v) * ρ₂ (c₂.map v) *
      ω (c₂.map v) (fderiv ℝ c₂.map v (1, 0)) (fderiv ℝ c₂.map v (0, 1))
  have hsub1 : ∫ u in c₁.domain, g₁ u = ∫ u in chartOverlap c₁ c₂, g₁ u := by
    apply setIntegral_subset_zero_diff (chartOverlap_isOpen c₁ c₂).measurableSet
      c₁.isOpen_domain.measurableSet (fun _ h => h.1)
    intro u hu1 hu2
    by_contra hne
    have hr2 : ρ₂ (c₁.map u) ≠ 0 := by
      intro hz; exact hne (by simp [g₁, hz])
    have him := hsupp₂ _ (c₁.mapsTo_S hu1) hr2
    exact hu2 ⟨hu1, Set.image_mono hK₂s him⟩
  have hsub2 : ∫ v in c₂.domain, g₂ v = ∫ v in chartOverlap c₂ c₁, g₂ v := by
    apply setIntegral_subset_zero_diff (chartOverlap_isOpen c₂ c₁).measurableSet
      c₂.isOpen_domain.measurableSet (fun _ h => h.1)
    intro v hv1 hv2
    by_contra hne
    have hr1 : ρ₁ (c₂.map v) ≠ 0 := by
      intro hz; exact hne (by simp [g₂, hz])
    have him := hsupp₁ _ (c₂.mapsTo_S hv1) hr1
    exact hv2 ⟨hv1, Set.image_mono hK₁s him⟩
  rw [hsub1, hsub2, ← chartTrans_image c₁ c₂]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      (chartOverlap_isOpen c₁ c₂).measurableSet
      (fun u hu => HasFDerivAt.hasFDerivWithinAt
        (((chartTrans_contDiffOn S c₁ c₂).contDiffAt
          ((chartOverlap_isOpen c₁ c₂).mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt)
      (chartTrans_injOn c₁ c₂) g₂]
  apply MeasureTheory.setIntegral_congr_fun (chartOverlap_isOpen c₁ c₂).measurableSet
  intro u hu
  have hs := chartTrans_spec c₁ c₂ hu
  have hdp := chartTrans_det_pos S c₁ c₂ hu
  have hω_eq := hodge0_hodge2_id S hω (c₁.map u) (c₁.mapsTo_S hu.1)
  have hω1 : ω (c₁.map u) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1)) =
      hodge2 S ω (c₁.map u) *
        det3 (S.normal (c₁.map u)) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1)) :=
    (hω_eq _ _).symm
  have hω2 : ω (c₂.map (chartTrans c₁ c₂ u))
      (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (1, 0))
      (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (0, 1)) =
      hodge2 S ω (c₂.map (chartTrans c₁ c₂ u)) *
        det3 (S.normal (c₂.map (chartTrans c₁ c₂ u)))
          (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (1, 0))
          (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (0, 1)) :=
    (hodge0_hodge2_id S hω _ (c₂.mapsTo_S hs.1) _ _).symm
  have hdf := chartTrans_det_formula S c₁ c₂ hu
  have hω1' : ω (c₁.map u) (fderiv ℝ c₁.map u (1, 0)) (fderiv ℝ c₁.map u (0, 1)) =
      hodge2 S ω (c₁.map u) * ((fderiv ℝ (chartTrans c₁ c₂) u).det *
        det3 (S.normal (c₂.map (chartTrans c₁ c₂ u)))
          (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (1, 0))
          (fderiv ℝ c₂.map (chartTrans c₁ c₂ u) (0, 1))) := by
    rw [hω1, hdf]
  dsimp only [g₁, g₂]
  rw [smul_eq_mul, abs_of_pos hdp, hω1', hω2, hs.2]
  ring

private lemma existsUnique_isSurfaceIntegral (S : ClosedOrientedSurface)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω) :
    ∃! I : ℝ, IsSurfaceIntegral S ω I := by
  have h_eq : ∀ (k₁ : ℕ) (c₁ : Fin k₁ → OrientedChart S.carrier S.normal) (ρ₁ : Fin k₁ → R3 → ℝ),
      (∀ i, IsSmooth0Form S (ρ₁ i)) →
      (∀ i, ∃ K : Set R2, IsCompact K ∧ K ⊆ (c₁ i).domain ∧
        ∀ p ∈ S.carrier, ρ₁ i p ≠ 0 → p ∈ (c₁ i).map '' K) →
      (∀ p ∈ S.carrier, ∑ i : Fin k₁, ρ₁ i p = 1) →
      ∀ (k₂ : ℕ) (c₂ : Fin k₂ → OrientedChart S.carrier S.normal) (ρ₂ : Fin k₂ → R3 → ℝ),
      (∀ j, IsSmooth0Form S (ρ₂ j)) →
      (∀ j, ∃ L : Set R2, IsCompact L ∧ L ⊆ (c₂ j).domain ∧
        ∀ p ∈ S.carrier, ρ₂ j p ≠ 0 → p ∈ (c₂ j).map '' L) →
      (∀ p ∈ S.carrier, ∑ j : Fin k₂, ρ₂ j p = 1) →
      (∑ i : Fin k₁, ∫ u in (c₁ i).domain, ρ₁ i ((c₁ i).map u) *
        ω ((c₁ i).map u) (fderiv ℝ (c₁ i).map u (1, 0)) (fderiv ℝ (c₁ i).map u (0, 1))) =
      (∑ j : Fin k₂, ∫ v in (c₂ j).domain, ρ₂ j ((c₂ j).map v) *
        ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1))) := by
    intro k₁ c₁ ρ₁ hρ₁ hK₁ hsum₁ k₂ c₂ ρ₂ hρ₂ hK₂ hsum₂
    have hint1 : ∀ i j, MeasureTheory.IntegrableOn
        (fun u => ρ₁ i ((c₁ i).map u) * ρ₂ j ((c₁ i).map u) *
          ω ((c₁ i).map u) (fderiv ℝ (c₁ i).map u (1, 0)) (fderiv ℝ (c₁ i).map u (0, 1)))
        (c₁ i).domain := by
      intro i j
      rcases hK₁ i with ⟨K, hKc, hKs, hKsp⟩
      exact integrableOn_chart_compact_supp (c₁ i).isOpen_domain hKc hKs
        ((((hρ₁ i (c₁ i)).mul (hρ₂ j (c₁ i))).mul (hω.2.2.2.2.2.2 (c₁ i))).continuousOn)
        (fun u hu hne => by
          have hr : ρ₁ i ((c₁ i).map u) ≠ 0 := fun hz => hne (by simp [hz])
          rcases hKsp _ ((c₁ i).mapsTo_S hu) hr with ⟨u', hu', heq⟩
          rwa [← (c₁ i).injOn (hKs hu') hu heq])
    have hint2 : ∀ i j, MeasureTheory.IntegrableOn
        (fun v => ρ₁ i ((c₂ j).map v) * ρ₂ j ((c₂ j).map v) *
          ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1)))
        (c₂ j).domain := by
      intro i j
      rcases hK₂ j with ⟨L, hLc, hLs, hLsp⟩
      exact integrableOn_chart_compact_supp (c₂ j).isOpen_domain hLc hLs
        ((((hρ₁ i (c₂ j)).mul (hρ₂ j (c₂ j))).mul (hω.2.2.2.2.2.2 (c₂ j))).continuousOn)
        (fun v hv hne => by
          have hr : ρ₂ j ((c₂ j).map v) ≠ 0 := fun hz => hne (by simp [hz])
          rcases hLsp _ ((c₂ j).mapsTo_S hv) hr with ⟨v', hv', heq⟩
          rwa [← (c₂ j).injOn (hLs hv') hv heq])
    calc ∑ i : Fin k₁, ∫ u in (c₁ i).domain, ρ₁ i ((c₁ i).map u) *
            ω ((c₁ i).map u) (fderiv ℝ (c₁ i).map u (1, 0)) (fderiv ℝ (c₁ i).map u (0, 1))
        = ∑ i : Fin k₁, ∫ u in (c₁ i).domain, ∑ j : Fin k₂,
            ρ₁ i ((c₁ i).map u) * ρ₂ j ((c₁ i).map u) *
            ω ((c₁ i).map u) (fderiv ℝ (c₁ i).map u (1, 0)) (fderiv ℝ (c₁ i).map u (0, 1)) := by
          refine Finset.sum_congr rfl fun i _ =>
            MeasureTheory.setIntegral_congr_fun (c₁ i).isOpen_domain.measurableSet fun u hu => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum₂ _ ((c₁ i).mapsTo_S hu), mul_one]
      _ = ∑ i : Fin k₁, ∑ j : Fin k₂, ∫ u in (c₁ i).domain,
            ρ₁ i ((c₁ i).map u) * ρ₂ j ((c₁ i).map u) *
            ω ((c₁ i).map u) (fderiv ℝ (c₁ i).map u (1, 0)) (fderiv ℝ (c₁ i).map u (0, 1)) := by
          refine Finset.sum_congr rfl fun i _ =>
            MeasureTheory.integral_finsetSum _ fun j _ => hint1 i j
      _ = ∑ i : Fin k₁, ∑ j : Fin k₂, ∫ v in (c₂ j).domain,
            ρ₁ i ((c₂ j).map v) * ρ₂ j ((c₂ j).map v) *
            ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rcases hK₁ i with ⟨K, hKc, hKs, hKsp⟩
          rcases hK₂ j with ⟨L, hLc, hLs, hLsp⟩
          exact chart_overlap_integral_eq S hω (c₁ i) (c₂ j) hKs hKsp hLs hLsp
      _ = ∑ j : Fin k₂, ∑ i : Fin k₁, ∫ v in (c₂ j).domain,
            ρ₁ i ((c₂ j).map v) * ρ₂ j ((c₂ j).map v) *
            ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1)) :=
          Finset.sum_comm
      _ = ∑ j : Fin k₂, ∫ v in (c₂ j).domain, ∑ i : Fin k₁,
            ρ₁ i ((c₂ j).map v) * ρ₂ j ((c₂ j).map v) *
            ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1)) := by
          refine Finset.sum_congr rfl fun j _ =>
            (MeasureTheory.integral_finsetSum _ fun i _ => hint2 i j).symm
      _ = ∑ j : Fin k₂, ∫ v in (c₂ j).domain, ρ₂ j ((c₂ j).map v) *
            ω ((c₂ j).map v) (fderiv ℝ (c₂ j).map v (1, 0)) (fderiv ℝ (c₂ j).map v (0, 1)) := by
          refine Finset.sum_congr rfl fun j _ =>
            MeasureTheory.setIntegral_congr_fun (c₂ j).isOpen_domain.measurableSet fun v hv => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, hsum₁ _ ((c₂ j).mapsTo_S hv), one_mul]
  rcases exists_partition_of_unity S with ⟨k₀, c₀, ρ₀, hρ₀, hK₀, hsum₀⟩
  let I₀ := ∑ i : Fin k₀, ∫ u in (c₀ i).domain, ρ₀ i ((c₀ i).map u) *
      ω ((c₀ i).map u) (fderiv ℝ (c₀ i).map u (1, 0)) (fderiv ℝ (c₀ i).map u (0, 1))
  refine ⟨I₀, fun k c ρ hρ hK hsum => h_eq k₀ c₀ ρ₀ hρ₀ hK₀ hsum₀ k c ρ hρ hK hsum, ?_⟩
  intro I hI
  exact hI k₀ c₀ ρ₀ hρ₀ hK₀ hsum₀

private lemma surfaceIntegral_spec (S : ClosedOrientedSurface)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω) :
    IsSurfaceIntegral S ω (surfaceIntegral S ω) :=
  Classical.epsilon_spec (existsUnique_isSurfaceIntegral S hω).exists

private lemma surfaceIntegral_eq_of_is (S : ClosedOrientedSurface)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω) {I : ℝ} (hI : IsSurfaceIntegral S ω I) :
    surfaceIntegral S ω = I :=
  (existsUnique_isSurfaceIntegral S hω).unique (surfaceIntegral_spec S hω) hI

private lemma surfaceIntegral_congr (S : ClosedOrientedSurface)
    {ω₁ ω₂ : R3 → R3 → R3 → ℝ} (hω₁ : IsSmooth2Form S ω₁) (heq : EqOn2 S ω₁ ω₂) :
    surfaceIntegral S ω₁ = surfaceIntegral S ω₂ := by
  have hω₂ : IsSmooth2Form S ω₂ := by
    rcases hω₁ with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨fun p hp v₁ v₂ w => by rw [← heq p hp, ← heq p hp, ← heq p hp]; exact a1 p hp v₁ v₂ w,
      fun p hp a v w => by rw [← heq p hp, ← heq p hp]; exact a2 p hp a v w,
      fun p hp v w₁ w₂ => by rw [← heq p hp, ← heq p hp, ← heq p hp]; exact a3 p hp v w₁ w₂,
      fun p hp a v w => by rw [← heq p hp, ← heq p hp]; exact a4 p hp a v w,
      fun p hp v => by rw [← heq p hp]; exact a5 p hp v,
      fun p hp w => by rw [← heq p hp]; exact a6 p hp w,
      fun c => (a7 c).congr (fun u hu => (heq _ (c.mapsTo_S hu) _ _).symm)⟩
  apply surfaceIntegral_eq_of_is S hω₁
  intro k c ρ hρ hK hsum
  rw [surfaceIntegral_spec S hω₂ k c ρ hρ hK hsum]
  refine Finset.sum_congr rfl fun i _ =>
    MeasureTheory.setIntegral_congr_fun (c i).isOpen_domain.measurableSet fun u hu => ?_
  rw [heq _ ((c i).mapsTo_S hu)]

private lemma surfaceIntegral_add (S : ClosedOrientedSurface)
    {ω₁ ω₂ : R3 → R3 → R3 → ℝ} (hω₁ : IsSmooth2Form S ω₁) (hω₂ : IsSmooth2Form S ω₂) :
    surfaceIntegral S (add2 ω₁ ω₂) = surfaceIntegral S ω₁ + surfaceIntegral S ω₂ := by
  rcases exists_partition_of_unity S with ⟨k, c, ρ, hρ, hK, hsum⟩
  have hadd : IsSmooth2Form S (add2 ω₁ ω₂) := by
    refine ⟨fun p hp v₁ v₂ w => by simp [add2, hω₁.1 p hp, hω₂.1 p hp]; ring,
      fun p hp a v w => by simp [add2, hω₁.2.1 p hp, hω₂.2.1 p hp]; ring,
      fun p hp v w₁ w₂ => by simp [add2, hω₁.2.2.1 p hp, hω₂.2.2.1 p hp]; ring,
      fun p hp a v w => by simp [add2, hω₁.2.2.2.1 p hp, hω₂.2.2.2.1 p hp]; ring,
      fun p hp v => by simp [add2, hω₁.2.2.2.2.1 p hp, hω₂.2.2.2.2.1 p hp],
      fun p hp w => by simp [add2, hω₁.2.2.2.2.2.1 p hp, hω₂.2.2.2.2.2.1 p hp],
      fun ch => (hω₁.2.2.2.2.2.2 ch).add (hω₂.2.2.2.2.2.2 ch)⟩
  rw [surfaceIntegral_spec S hadd k c ρ hρ hK hsum,
      surfaceIntegral_spec S hω₁ k c ρ hρ hK hsum,
      surfaceIntegral_spec S hω₂ k c ρ hρ hK hsum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hK i with ⟨K, hKc, hKs, hKsp⟩
  have hi1 : MeasureTheory.IntegrableOn (fun u => ρ i ((c i).map u) *
      ω₁ ((c i).map u) (fderiv ℝ (c i).map u (1, 0)) (fderiv ℝ (c i).map u (0, 1)))
      (c i).domain :=
    integrableOn_chart_compact_supp (c i).isOpen_domain hKc hKs
      (((hρ i (c i)).mul (hω₁.2.2.2.2.2.2 (c i))).continuousOn)
      (fun u hu hne => by
        rcases hKsp _ ((c i).mapsTo_S hu) (fun hz => hne (by simp [hz])) with ⟨u', hu', heq⟩
        rwa [← (c i).injOn (hKs hu') hu heq])
  have hi2 : MeasureTheory.IntegrableOn (fun u => ρ i ((c i).map u) *
      ω₂ ((c i).map u) (fderiv ℝ (c i).map u (1, 0)) (fderiv ℝ (c i).map u (0, 1)))
      (c i).domain :=
    integrableOn_chart_compact_supp (c i).isOpen_domain hKc hKs
      (((hρ i (c i)).mul (hω₂.2.2.2.2.2.2 (c i))).continuousOn)
      (fun u hu hne => by
        rcases hKsp _ ((c i).mapsTo_S hu) (fun hz => hne (by simp [hz])) with ⟨u', hu', heq⟩
        rwa [← (c i).injOn (hKs hu') hu heq])
  rw [← MeasureTheory.integral_add hi1 hi2]
  refine MeasureTheory.setIntegral_congr_fun (c i).isOpen_domain.measurableSet fun u _ => ?_
  simp only [add2]; ring

private lemma surfaceIntegral_smul (S : ClosedOrientedSurface) (a : ℝ)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω) :
    surfaceIntegral S (smul2 a ω) = a * surfaceIntegral S ω := by
  rcases exists_partition_of_unity S with ⟨k, c, ρ, hρ, hK, hsum⟩
  have hsm : IsSmooth2Form S (smul2 a ω) := by
    refine ⟨fun p hp v₁ v₂ w => by simp [smul2, hω.1 p hp]; ring,
      fun p hp r v w => by simp [smul2, hω.2.1 p hp]; ring,
      fun p hp v w₁ w₂ => by simp [smul2, hω.2.2.1 p hp]; ring,
      fun p hp r v w => by simp [smul2, hω.2.2.2.1 p hp]; ring,
      fun p hp v => by simp [smul2, hω.2.2.2.2.1 p hp],
      fun p hp w => by simp [smul2, hω.2.2.2.2.2.1 p hp],
      fun ch => contDiffOn_const.mul (hω.2.2.2.2.2.2 ch)⟩
  rw [surfaceIntegral_spec S hsm k c ρ hρ hK hsum,
      surfaceIntegral_spec S hω k c ρ hρ hK hsum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (c i).isOpen_domain.measurableSet fun u _ => ?_
  simp only [smul2]; ring

private lemma surfaceIntegral_single_chart (S : ClosedOrientedSurface)
    {ω : R3 → R3 → R3 → ℝ} (hω : IsSmooth2Form S ω)
    (c : OrientedChart S.carrier S.normal)
    {K : Set R2} (hKc : IsCompact K) (hKs : K ⊆ c.domain)
    (hsupp : ∀ p ∈ S.carrier, (∃ v w, ω p v w ≠ 0) → p ∈ c.map '' K) :
    surfaceIntegral S ω = ∫ u in c.domain,
      ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
  rcases exists_partition_of_unity S with ⟨k, d, σ, hσ, hL, hsum⟩
  rw [surfaceIntegral_spec S hω k d σ hσ hL hsum]
  -- Pick a single smooth cutoff `χ` equal to 1 on `c '' K` and supported inside `c.domain`,
  -- or apply `chart_overlap_integral_eq` with `ρ₁ = 1` on `c '' K`!
  -- Actually even simpler: directly substitute `ω = χ * ω` where `σ_j` already provides `ρ₂`!
  have hterm : ∀ j : Fin k,
      ∫ v in (d j).domain, σ j ((d j).map v) *
        ω ((d j).map v) (fderiv ℝ (d j).map v (1, 0)) (fderiv ℝ (d j).map v (0, 1)) =
      ∫ u in c.domain, σ j (c.map u) *
        ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
    intro j
    rcases hL j with ⟨L, hLc, hLs, hLsp⟩
    let g₁ : R2 → ℝ := fun u => σ j (c.map u) *
        ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))
    let g₂ : R2 → ℝ := fun v => σ j ((d j).map v) *
        ω ((d j).map v) (fderiv ℝ (d j).map v (1, 0)) (fderiv ℝ (d j).map v (0, 1))
    have h1 : ∫ u in c.domain, g₁ u = ∫ u in chartOverlap c (d j), g₁ u := by
      apply setIntegral_subset_zero_diff (chartOverlap_isOpen c (d j)).measurableSet
        c.isOpen_domain.measurableSet (fun _ h => h.1)
      intro u hu1 hu2
      by_contra hne
      have hsne : σ j (c.map u) ≠ 0 := fun hz => hne (by simp [g₁, hz])
      exact hu2 ⟨hu1, Set.image_mono hLs (hLsp _ (c.mapsTo_S hu1) hsne)⟩
    have h2 : ∫ v in (d j).domain, g₂ v = ∫ v in chartOverlap (d j) c, g₂ v := by
      apply setIntegral_subset_zero_diff (chartOverlap_isOpen (d j) c).measurableSet
        (d j).isOpen_domain.measurableSet (fun _ h => h.1)
      intro v hv1 hv2
      by_contra hne
      have hwne : ω ((d j).map v) (fderiv ℝ (d j).map v (1, 0)) (fderiv ℝ (d j).map v (0, 1)) ≠ 0 :=
        fun hz => hne (by simp [g₂, hz])
      exact hv2 ⟨hv1, Set.image_mono hKs (hsupp _ ((d j).mapsTo_S hv1) ⟨_, _, hwne⟩)⟩
    rw [h1, h2, ← chartTrans_image c (d j)]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
        (chartOverlap_isOpen c (d j)).measurableSet
        (fun u hu => HasFDerivAt.hasFDerivWithinAt
          (((chartTrans_contDiffOn S c (d j)).contDiffAt
            ((chartOverlap_isOpen c (d j)).mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt)
        (chartTrans_injOn c (d j)) g₂]
    apply MeasureTheory.setIntegral_congr_fun (chartOverlap_isOpen c (d j)).measurableSet
    intro u hu
    have hs := chartTrans_spec c (d j) hu
    have hdp := chartTrans_det_pos S c (d j) hu
    have hω1 : ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) =
        hodge2 S ω (c.map u) *
          det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) :=
      (hodge0_hodge2_id S hω (c.map u) (c.mapsTo_S hu.1) _ _).symm
    have hω2 : ω ((d j).map (chartTrans c (d j) u))
        (fderiv ℝ (d j).map (chartTrans c (d j) u) (1, 0))
        (fderiv ℝ (d j).map (chartTrans c (d j) u) (0, 1)) =
        hodge2 S ω ((d j).map (chartTrans c (d j) u)) *
          det3 (S.normal ((d j).map (chartTrans c (d j) u)))
            (fderiv ℝ (d j).map (chartTrans c (d j) u) (1, 0))
            (fderiv ℝ (d j).map (chartTrans c (d j) u) (0, 1)) :=
      (hodge0_hodge2_id S hω _ ((d j).mapsTo_S hs.1) _ _).symm
    have hdf := chartTrans_det_formula S c (d j) hu
    have hω1' : ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) =
        hodge2 S ω (c.map u) * ((fderiv ℝ (chartTrans c (d j)) u).det *
          det3 (S.normal ((d j).map (chartTrans c (d j) u)))
            (fderiv ℝ (d j).map (chartTrans c (d j) u) (1, 0))
            (fderiv ℝ (d j).map (chartTrans c (d j) u) (0, 1))) := by
      rw [hω1, hdf]
    dsimp only [g₁, g₂]
    rw [smul_eq_mul, abs_of_pos hdp, hω1', hω2, hs.2]
    ring
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum]
  · refine MeasureTheory.setIntegral_congr_fun c.isOpen_domain.measurableSet fun u hu => ?_
    rw [← Finset.sum_mul, hsum _ (c.mapsTo_S hu), one_mul]
  · intro j _
    exact integrableOn_chart_compact_supp c.isOpen_domain hKc hKs
      (((hσ j c).mul (hω.2.2.2.2.2.2 c)).continuousOn)
      (fun u hu hne => by
        have hwne : ω (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) ≠ 0 :=
          fun hz => hne (by simp [hz])
        rcases hsupp _ (c.mapsTo_S hu) ⟨_, _, hwne⟩ with ⟨u', hu', heq⟩
        rwa [← c.injOn (hKs hu') hu heq])

/-! ### Section 4: Stokes' theorem on `S` and proof that `τ` is a `2`-cyclic cocycle -/

private lemma ext0_compact_supp_contDiff {s K : Set R2} {g : R2 → ℝ}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) (hsupp : ∀ u ∈ s, g u ≠ 0 → u ∈ K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => @ite ℝ (u ∈ s) (Classical.propDecidable _) (g u) 0) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ s
  · have hev : (fun t => if t ∈ s then g t else 0) =ᶠ[nhds u] g := by
      filter_upwards [hs.mem_nhds hu] with t ht; simp [ht]
    exact (hg.contDiffAt (hs.mem_nhds hu)).congr_of_eventuallyEq hev
  · have huK : u ∈ Kᶜ := fun h => hu (hKs h)
    have hev : (fun t => if t ∈ s then g t else 0) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with t ht
      by_cases hts : t ∈ s
      · simp only [hts, ite_true]
        by_contra hne
        exact ht (hsupp t hts hne)
      · simp [hts]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma integral_deriv_x_eq_zero {Q : R2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hsupp : ∀ u : R2, Q u ≠ 0 → |u.1| ≤ M ∧ |u.2| ≤ M) :
    ∫ u : R2, fderiv ℝ Q u (1, 0) = 0 := by
  set dQ : R2 → ℝ := fun u => fderiv ℝ Q u (1, 0)
  have hdQ_cd : ContDiff ℝ (⊤ : ℕ∞) dQ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hQ.fderiv_right (by simp))
  have hdQ_supp : ∀ u : R2, dQ u ≠ 0 → |u.1| ≤ M + 1 ∧ |u.2| ≤ M + 1 := by
    intro u hne
    by_contra hnot
    have hev : Q =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : R2 | M < |t.1| ∨ M < |t.2|} :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
          (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
      have hum : u ∈ {t : R2 | M < |t.1| ∨ M < |t.2|} := by
        by_cases h1 : |u.1| ≤ M + 1
        · right; have h2 : ¬ |u.2| ≤ M + 1 := fun h => hnot ⟨h1, h⟩
          linarith [lt_of_not_ge h2]
        · left; linarith
      filter_upwards [hopen.mem_nhds hum] with t ht
      by_contra hqt
      rcases hsupp t hqt with ⟨h1, h2⟩
      rcases ht with ht | ht <;> linarith
    have hf0 : fderiv ℝ Q u = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    exact hne (by simp [dQ, hf0])
  have hint : MeasureTheory.Integrable dQ MeasureTheory.volume := by
    have hK : IsCompact (Set.Icc (-(M + 1)) (M + 1) ×ˢ Set.Icc (-(M + 1)) (M + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    exact MeasureTheory.integrableOn_univ.mp (integrableOn_chart_compact_supp
      isOpen_univ hK (Set.subset_univ _)
      hdQ_cd.continuous.continuousOn (fun u _ hne => by
        rcases hdQ_supp u hne with ⟨h1, h2⟩
        exact ⟨abs_le.mp h1, abs_le.mp h2⟩))
  change ∫ u : ℝ × ℝ, dQ u ∂(MeasureTheory.volume.prod MeasureTheory.volume) = 0
  rw [MeasureTheory.integral_prod_symm dQ hint]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have hslice_supp : ∀ x : ℝ, dQ (x, y) ≠ 0 → x ∈ Set.Ioc (-(M + 2)) (M + 2) := by
    intro x hne
    have h1 := (hdQ_supp (x, y) hne).1
    rcases abs_le.mp h1 with ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  have h1 : ∫ x : ℝ, dQ (x, y) = ∫ x in Set.Ioc (-(M + 2)) (M + 2), dQ (x, y) := by
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hne
    exact hx (hslice_supp x hne)
  change ∫ x : ℝ, dQ (x, y) = 0
  rw [h1, ← intervalIntegral.integral_of_le (by linarith : -(M + 2) ≤ M + 2)]
  have hderiv : ∀ x ∈ Set.uIcc (-(M + 2)) (M + 2),
      HasDerivAt (fun t : ℝ => Q (t, y)) (dQ (x, y)) x := by
    intro x _
    have hq : HasFDerivAt Q (fderiv ℝ Q (x, y)) (x, y) :=
      (hQ.differentiable (by simp) (x, y)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact hq.comp_hasDerivAt x hline
  have hint_iv : IntervalIntegrable (fun x => dQ (x, y)) MeasureTheory.volume (-(M + 2)) (M + 2) :=
    (hdQ_cd.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  have hR : Q (M + 2, y) = 0 := by
    by_contra hne
    have h := (hsupp (M + 2, y) hne).1
    rw [abs_of_pos (by linarith)] at h; linarith
  have hL : Q (-(M + 2), y) = 0 := by
    by_contra hne
    have h := (hsupp (-(M + 2), y) hne).1
    rw [abs_of_neg (by linarith)] at h; linarith
  rw [hR, hL, sub_self]

private lemma integral_deriv_y_eq_zero {P : R2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hsupp : ∀ u : R2, P u ≠ 0 → |u.1| ≤ M ∧ |u.2| ≤ M) :
    ∫ u : R2, fderiv ℝ P u (0, 1) = 0 := by
  let Q : R2 → ℝ := fun u => P (u.2, u.1)
  have hswap_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : R2 => (u.2, u.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := hP.comp hswap_cd
  have hQsupp : ∀ u : R2, Q u ≠ 0 → |u.1| ≤ M ∧ |u.2| ≤ M := fun u hne =>
    (hsupp (u.2, u.1) hne).symm
  have h0 := integral_deriv_x_eq_zero hM hQ hQsupp
  have heq : ∀ u : R2, fderiv ℝ Q u (1, 0) = fderiv ℝ P (u.2, u.1) (0, 1) := by
    intro u
    have hp : HasFDerivAt P (fderiv ℝ P (u.2, u.1)) (u.2, u.1) :=
      (hP.differentiable (by simp) _).hasFDerivAt
    have hs : HasFDerivAt (fun t : R2 => (t.2, t.1))
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : R2 →L[ℝ] R2) u :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    have hq : HasFDerivAt Q _ u := hp.comp u hs
    rw [hq.fderiv]; rfl
  simp_rw [heq] at h0
  refine Eq.trans ?_ h0
  have hmeas : MeasureTheory.MeasurePreserving (fun u : R2 => (u.2, u.1))
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.Measure.measurePreserving_swap
  exact (hmeas.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)
    (fun u : R2 => fderiv ℝ P u (0, 1))).symm

private lemma planar_stokes {P Q : R2 → ℝ} {K : Set R2} (hK : IsCompact K)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (hPs : ∀ u, P u ≠ 0 → u ∈ K) (hQs : ∀ u, Q u ≠ 0 → u ∈ K) :
    ∫ u : R2, (fderiv ℝ Q u (1, 0) - fderiv ℝ P u (0, 1)) = 0 := by
  rcases hK.isBounded.subset_closedBall (0 : R2) with ⟨R, hR⟩
  set M := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKM : ∀ u ∈ K, |u.1| ≤ M ∧ |u.2| ≤ M := by
    intro u hu
    have hb := hR hu
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hb
    exact ⟨hb.1.trans (le_max_left R 1), hb.2.trans (le_max_left R 1)⟩
  have hdQ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ Q u (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hQ.fderiv_right (by simp))
  have hdP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ P u (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hP.fderiv_right (by simp))
  have hbox : IsCompact (Set.Icc (-(M + 1)) (M + 1) ×ˢ Set.Icc (-(M + 1)) (M + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsupp_f : ∀ (F : R2 → ℝ) (v : R2), (∀ u, F u ≠ 0 → u ∈ K) →
      ∀ u, fderiv ℝ F u v ≠ 0 → u ∈ Set.Icc (-(M + 1)) (M + 1) ×ˢ Set.Icc (-(M + 1)) (M + 1) := by
    intro F v hFs u hne
    by_contra hnot
    have hev : F =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun huK => by
        rcases hKM u huK with ⟨h1, h2⟩
        rcases abs_le.mp h1 with ⟨a1, b1⟩
        rcases abs_le.mp h2 with ⟨a2, b2⟩
        exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)] with t ht
      by_contra hft; exact ht (hFs t hft)
    rw [hev.fderiv_eq, fderiv_const_apply] at hne; exact hne rfl
  have hiQ : MeasureTheory.Integrable (fun u => fderiv ℝ Q u (1, 0)) MeasureTheory.volume :=
    MeasureTheory.integrableOn_univ.mp (integrableOn_chart_compact_supp
      isOpen_univ hbox (Set.subset_univ _)
      hdQ_cd.continuous.continuousOn (fun u _ => hsupp_f Q (1, 0) hQs u))
  have hiP : MeasureTheory.Integrable (fun u => fderiv ℝ P u (0, 1)) MeasureTheory.volume :=
    MeasureTheory.integrableOn_univ.mp (integrableOn_chart_compact_supp
      isOpen_univ hbox (Set.subset_univ _)
      hdP_cd.continuous.continuousOn (fun u _ => hsupp_f P (0, 1) hPs u))
  rw [MeasureTheory.integral_sub hiQ hiP,
      integral_deriv_x_eq_zero hM hQ (fun u h => hKM u (hQs u h)),
      integral_deriv_y_eq_zero hM hP (fun u h => hKM u (hPs u h)),
      sub_self]

private lemma isSmooth2_mul_wedge_extDeriv0 (S : ClosedOrientedSurface)
    {f g h : R3 → ℝ} (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    IsSmooth2Form S (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v₁ v₂ w
    simp only [wedge1, extDeriv0_add_vec S hg hp, extDeriv0_add_vec S hh hp]; ring
  · intro p hp a v w
    simp only [wedge1, extDeriv0_smul_vec S hg hp, extDeriv0_smul_vec S hh hp]; ring
  · intro p hp v w₁ w₂
    simp only [wedge1, extDeriv0_add_vec S hg hp, extDeriv0_add_vec S hh hp]; ring
  · intro p hp a v w
    simp only [wedge1, extDeriv0_smul_vec S hg hp, extDeriv0_smul_vec S hh hp]; ring
  · intro p _ v; simp only [wedge1]; ring
  · intro p hp w
    simp only [wedge1, extDeriv0_normal S hg hp, extDeriv0_normal S hh hp]; ring
  · intro c
    have hdg : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun t => g (c.map t))) c.domain :=
      contDiffOn_fderiv_of_isOpen c.isOpen_domain (hg c)
    have hdh : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun t => h (c.map t))) c.domain :=
      contDiffOn_fderiv_of_isOpen c.isOpen_domain (hh c)
    have hg1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hdg
    have hg2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hdg
    have hh1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hdh
    have hh2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hdh
    refine ((hf c).mul ((hg1.mul hh2).sub (hg2.mul hh1))).congr ?_
    intro u hu
    simp only [wedge1, extDeriv0_chart_eq S hg c hu, extDeriv0_chart_eq S hh c hu]
    rfl

private lemma surfaceIntegral_wedge_exact (S : ClosedOrientedSurface)
    {F h : R3 → ℝ} (hF : IsSmooth0Form S F) (hh : IsSmooth0Form S h) :
    surfaceIntegral S (fun p v w => wedge1 (extDeriv0 S F) (extDeriv0 S h) p v w) = 0 := by
  rcases exists_partition_of_unity S with ⟨k, c, ρ, hρ, hK, hsum⟩
  have hterm : ∀ i : Fin k,
      surfaceIntegral S (fun p v w =>
        wedge1 (extDeriv0 S (fun q => ρ i q * F q)) (extDeriv0 S h) p v w) = 0 := by
    intro i
    rcases hK i with ⟨K, hKc, hKs, hKsp⟩
    set G : R3 → ℝ := fun q => ρ i q * F q
    have hG : IsSmooth0Form S G := fun ch => (hρ i ch).mul (hF ch)
    have hω : IsSmooth2Form S (fun p v w => wedge1 (extDeriv0 S G) (extDeriv0 S h) p v w) := by
      have := isSmooth2_mul_wedge_extDeriv0 S (isSmooth0_const S 1) hG hh
      simpa only [one_mul] using this
    have hsupp : ∀ p ∈ S.carrier,
        (∃ v w, wedge1 (extDeriv0 S G) (extDeriv0 S h) p v w ≠ 0) → p ∈ (c i).map '' K := by
      intro p hp ⟨v, w, hne⟩
      by_contra hnot
      have hKc_img : IsClosed ((c i).map '' K) :=
        (hKc.image_of_continuousOn ((c i).contDiff_map.continuousOn.mono hKs)).isClosed
      rcases S.has_chart p hp with ⟨ch, u, hu, rfl⟩
      have hopen : IsOpen (ch.domain ∩ ch.map ⁻¹' ((c i).map '' K)ᶜ) :=
        ch.contDiff_map.continuousOn.isOpen_inter_preimage ch.isOpen_domain hKc_img.isOpen_compl
      have hev : (fun t => G (ch.map t)) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hu, hnot⟩] with t ht
        by_cases hr : ρ i (ch.map t) = 0
        · simp [G, hr]
        · exact False.elim (ht.2 (hKsp _ (ch.mapsTo_S ht.1) hr))
      have hd0 : ∀ x : R3, extDeriv0 S G (ch.map u) x = 0 := by
        intro x
        rw [← extDeriv0_projT S G _ x hp]
        rcases chart_fderiv_surj_tangent S ch hu (dot3_normal_projT (S.normal_unit _ hp) x)
          with ⟨z, hz⟩
        rw [← hz, extDeriv0_chart_eq S hG ch hu z, hev.fderiv_eq, fderiv_const_apply]
        rfl
      exact hne (by simp [wedge1, hd0])
    rw [surfaceIntegral_single_chart S hω (c i) hKc hKs hsupp]
    let g0 : R2 → ℝ := fun u => G ((c i).map u)
    let h0 : R2 → ℝ := fun u => h ((c i).map u)
    classical
    let P : R2 → ℝ :=
      fun u => @ite ℝ (u ∈ (c i).domain) (Classical.propDecidable _) (g0 u * fderiv ℝ h0 u (1, 0)) 0
    let Q : R2 → ℝ :=
      fun u => @ite ℝ (u ∈ (c i).domain) (Classical.propDecidable _) (g0 u * fderiv ℝ h0 u (0, 1)) 0
    have hg0s : ∀ u ∈ (c i).domain, g0 u ≠ 0 → u ∈ K := by
      intro u hu hne
      have hr : ρ i ((c i).map u) ≠ 0 := fun hz => hne (by simp [g0, G, hz])
      rcases hKsp _ ((c i).mapsTo_S hu) hr with ⟨u', hu', heq⟩
      rwa [← (c i).injOn (hKs hu') hu heq]
    have hdh0 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ h0) (c i).domain :=
      contDiffOn_fderiv_of_isOpen (c i).isOpen_domain (hh (c i))
    have hPcd : ContDiff ℝ (⊤ : ℕ∞) P :=
      ext0_compact_supp_contDiff (c i).isOpen_domain hKc hKs
        ((hG (c i)).mul ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
          hdh0))
        (fun u hu hne => hg0s u hu (left_ne_zero_of_mul hne))
    have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
      ext0_compact_supp_contDiff (c i).isOpen_domain hKc hKs
        ((hG (c i)).mul ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
          hdh0))
        (fun u hu hne => hg0s u hu (left_ne_zero_of_mul hne))
    have hPs : ∀ u, P u ≠ 0 → u ∈ K := by
      intro u hne
      by_cases hu : u ∈ (c i).domain
      · dsimp only [P] at hne; rw [if_pos hu] at hne; exact hg0s u hu (left_ne_zero_of_mul hne)
      · dsimp only [P] at hne; rw [if_neg hu] at hne; exact False.elim (hne rfl)
    have hQs : ∀ u, Q u ≠ 0 → u ∈ K := by
      intro u hne
      by_cases hu : u ∈ (c i).domain
      · dsimp only [Q] at hne; rw [if_pos hu] at hne; exact hg0s u hu (left_ne_zero_of_mul hne)
      · dsimp only [Q] at hne; rw [if_neg hu] at hne; exact False.elim (hne rfl)
    have hst := planar_stokes hKc hPcd hQcd hPs hQs
    refine Eq.trans ?_ hst
    symm
    calc ∫ u : R2, (fderiv ℝ Q u (1, 0) - fderiv ℝ P u (0, 1))
        = ∫ u in (c i).domain, (fderiv ℝ Q u (1, 0) - fderiv ℝ P u (0, 1)) := by
          symm
          apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
          intro u hu
          have huK : u ∈ Kᶜ := fun hk => hu (hKs hk)
          have hevQ : Q =ᶠ[nhds u] fun _ => (0 : ℝ) := by
            filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds huK] with t ht
            by_contra hne; exact ht (hQs t hne)
          have hevP : P =ᶠ[nhds u] fun _ => (0 : ℝ) := by
            filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds huK] with t ht
            by_contra hne; exact ht (hPs t hne)
          have hq0 : fderiv ℝ Q u = 0 := by rw [hevQ.fderiv_eq]; exact fderiv_const_apply 0
          have hp0 : fderiv ℝ P u = 0 := by rw [hevP.fderiv_eq]; exact fderiv_const_apply 0
          simp [hq0, hp0]
      _ = ∫ u in (c i).domain, wedge1 (extDeriv0 S G) (extDeriv0 S h) ((c i).map u)
            (fderiv ℝ (c i).map u (1, 0)) (fderiv ℝ (c i).map u (0, 1)) := by
          refine MeasureTheory.setIntegral_congr_fun (c i).isOpen_domain.measurableSet
            fun u hu => ?_
          have hnb := (c i).isOpen_domain.mem_nhds hu
          have hevQ : Q =ᶠ[nhds u] fun t => g0 t * fderiv ℝ h0 t (0, 1) := by
            filter_upwards [hnb] with t ht; dsimp only [Q]; exact if_pos ht
          have hevP : P =ᶠ[nhds u] fun t => g0 t * fderiv ℝ h0 t (1, 0) := by
            filter_upwards [hnb] with t ht; dsimp only [P]; exact if_pos ht
          have hdg0 : HasFDerivAt g0 (fderiv ℝ g0 u) u :=
            ((hG (c i)).contDiffAt hnb).differentiableAt (by simp) |>.hasFDerivAt
          have hdh0_at : HasFDerivAt (fderiv ℝ h0) (fderiv ℝ (fderiv ℝ h0) u) u :=
            (hdh0.contDiffAt hnb).differentiableAt (by simp) |>.hasFDerivAt
          have hdh1 : HasFDerivAt (fun t => fderiv ℝ h0 t (1, 0))
              ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ h0) u)) u :=
            (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp u hdh0_at
          have hdh2 : HasFDerivAt (fun t => fderiv ℝ h0 t (0, 1))
              ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ h0) u)) u :=
            (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp u hdh0_at
          have hfq : fderiv ℝ Q u = _ := ((hdg0.mul hdh2).congr_of_eventuallyEq hevQ).fderiv
          have hfp : fderiv ℝ P u = _ := ((hdg0.mul hdh1).congr_of_eventuallyEq hevP).fderiv
          have hsymm : fderiv ℝ (fderiv ℝ h0) u (1, 0) (0, 1) =
              fderiv ℝ (fderiv ℝ h0) u (0, 1) (1, 0) :=
            ((hh (c i)).contDiffAt hnb).isSymmSndFDerivAt
              (by
                rw [minSmoothness_of_isRCLikeNormedField]
                exact WithTop.coe_le_coe.mpr le_top)
              (1, 0) (0, 1)
          rw [hfq, hfp]
          simp only [wedge1, extDeriv0_chart_eq S hG (c i) hu, extDeriv0_chart_eq S hh (c i) hu,
            add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
          change g0 u * (fderiv ℝ (fderiv ℝ h0) u (1, 0) (0, 1)) +
              fderiv ℝ h0 u (0, 1) * fderiv ℝ g0 u (1, 0) -
              (g0 u * (fderiv ℝ (fderiv ℝ h0) u (0, 1) (1, 0)) +
              fderiv ℝ h0 u (1, 0) * fderiv ℝ g0 u (0, 1)) = _
          rw [hsymm]; ring
  -- Now sum over `i : Fin k` using `∑ i, ρ i * F = F` on `S.carrier`
  have hsum_step : ∀ (s : Finset (Fin k)),
      surfaceIntegral S (fun p v w =>
        wedge1 (extDeriv0 S (fun q => ∑ i ∈ s, ρ i q * F q)) (extDeriv0 S h) p v w) =
      ∑ i ∈ s, surfaceIntegral S (fun p v w =>
        wedge1 (extDeriv0 S (fun q => ρ i q * F q)) (extDeriv0 S h) p v w) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : EqOn2 S (fun p v w => wedge1 (extDeriv0 S (fun _ => (0 : ℝ))) (extDeriv0 S h) p v w)
          (smul2 0 (areaForm S)) := by
        intro p hp v w
        simp only [smul2, zero_mul, wedge1]
        have hz : ∀ x, extDeriv0 S (fun _ => (0 : ℝ)) p x = 0 := by
          intro x
          rcases S.has_chart p hp with ⟨ch, u, hu, rfl⟩
          rw [← extDeriv0_projT S _ _ x hp]
          rcases chart_fderiv_surj_tangent S ch hu (dot3_normal_projT (S.normal_unit _ hp) x)
            with ⟨z, hz⟩
          rw [← hz, extDeriv0_chart_eq S (fun _ => contDiffOn_const) ch hu z, fderiv_const_apply]
          rfl
        simp [hz]
      have ha0 : IsSmooth2Form S (areaForm S) := by
        have h1 := hodge0_isSmooth2 S (isSmooth0_const S 1)
        have heq1 : hodge0 S (fun _ => (1 : ℝ)) = areaForm S := by
          funext p v w; simp [hodge0]
        rwa [heq1] at h1
      have hs0 : IsSmooth2Form S (fun p v w =>
          wedge1 (extDeriv0 S (fun _ => (0 : ℝ))) (extDeriv0 S h) p v w) := by
        have := isSmooth2_mul_wedge_extDeriv0 S (isSmooth0_const S 1)
          (isSmooth0_const S 0) hh
        simpa only [one_mul] using this
      rw [surfaceIntegral_congr S hs0 h0, surfaceIntegral_smul S 0 ha0, zero_mul]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hGa : IsSmooth0Form S (fun q => ρ a q * F q) := fun ch => (hρ a ch).mul (hF ch)
      have hGs : IsSmooth0Form S (fun q => ∑ i ∈ s, ρ i q * F q) := fun ch =>
        ContDiffOn.sum fun i _ => (hρ i ch).mul (hF ch)
      have hGadd : IsSmooth0Form S (fun q => ρ a q * F q + ∑ i ∈ s, ρ i q * F q) :=
        fun ch => (hGa ch).add (hGs ch)
      have heq : EqOn2 S
          (fun p v w => wedge1 (extDeriv0 S (fun q => ρ a q * F q + ∑ i ∈ s, ρ i q * F q))
            (extDeriv0 S h) p v w)
          (add2 (fun p v w => wedge1 (extDeriv0 S (fun q => ρ a q * F q)) (extDeriv0 S h) p v w)
            (fun p v w => wedge1 (extDeriv0 S (fun q => ∑ i ∈ s, ρ i q * F q))
              (extDeriv0 S h) p v w)) := by
        intro p hp v w
        have hlin : ∀ x, extDeriv0 S (fun q => ρ a q * F q + ∑ i ∈ s, ρ i q * F q) p x =
            extDeriv0 S (fun q => ρ a q * F q) p x +
            extDeriv0 S (fun q => ∑ i ∈ s, ρ i q * F q) p x := by
          intro x
          rcases S.has_chart p hp with ⟨ch, u, hu, rfl⟩
          rw [← extDeriv0_projT S _ _ x hp, ← extDeriv0_projT S _ _ x hp,
              ← extDeriv0_projT S _ _ x hp]
          rcases chart_fderiv_surj_tangent S ch hu (dot3_normal_projT (S.normal_unit _ hp) x)
            with ⟨z, hz⟩
          rw [← hz, extDeriv0_chart_eq S hGadd ch hu z,
              extDeriv0_chart_eq S hGa ch hu z, extDeriv0_chart_eq S hGs ch hu z]
          have hd1 : HasFDerivAt (fun t => ρ a (ch.map t) * F (ch.map t))
              (fderiv ℝ (fun t => ρ a (ch.map t) * F (ch.map t)) u) u :=
            ((hGa ch).contDiffAt (ch.isOpen_domain.mem_nhds hu)).differentiableAt (by simp)
              |>.hasFDerivAt
          have hd2 : HasFDerivAt (fun t => ∑ i ∈ s, ρ i (ch.map t) * F (ch.map t))
              (fderiv ℝ (fun t => ∑ i ∈ s, ρ i (ch.map t) * F (ch.map t)) u) u :=
            ((hGs ch).contDiffAt (ch.isOpen_domain.mem_nhds hu)).differentiableAt (by simp)
              |>.hasFDerivAt
          have hd12 : HasFDerivAt
            (fun t => ρ a (ch.map t) * F (ch.map t) + ∑ i ∈ s, ρ i (ch.map t) * F (ch.map t)) _ u :=
            hd1.add hd2
          rw [hd12.fderiv]; rfl
        simp only [add2, wedge1, hlin]; ring
      have hwa : IsSmooth2Form S (fun p v w =>
          wedge1 (extDeriv0 S (fun q => ρ a q * F q)) (extDeriv0 S h) p v w) := by
        simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
          (isSmooth0_const S 1) hGa hh
      have hws : IsSmooth2Form S (fun p v w =>
          wedge1 (extDeriv0 S (fun q => ∑ i ∈ s, ρ i q * F q)) (extDeriv0 S h) p v w) := by
        simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
          (isSmooth0_const S 1) hGs hh
      have hwas : IsSmooth2Form S (fun p v w =>
          wedge1 (extDeriv0 S (fun q => ρ a q * F q + ∑ i ∈ s, ρ i q * F q))
            (extDeriv0 S h) p v w) := by
        simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
          (isSmooth0_const S 1) hGadd hh
      rw [surfaceIntegral_congr S hwas heq, surfaceIntegral_add S hwa hws, ih]
  have hcongr_F : EqOn2 S
      (fun p v w => wedge1 (extDeriv0 S F) (extDeriv0 S h) p v w)
      (fun p v w => wedge1 (extDeriv0 S (fun q => ∑ i : Fin k, ρ i q * F q))
        (extDeriv0 S h) p v w) := by
    intro p hp v w
    have hd : ∀ x, extDeriv0 S F p x =
        extDeriv0 S (fun q => ∑ i : Fin k, ρ i q * F q) p x := by
      intro x
      rcases S.has_chart p hp with ⟨ch, u, hu, rfl⟩
      rw [← extDeriv0_projT S _ _ x hp, ← extDeriv0_projT S _ _ x hp]
      rcases chart_fderiv_surj_tangent S ch hu (dot3_normal_projT (S.normal_unit _ hp) x)
        with ⟨z, hz⟩
      have hGs : IsSmooth0Form S (fun q => ∑ i : Fin k, ρ i q * F q) := fun ch' =>
        ContDiffOn.sum fun i _ => (hρ i ch').mul (hF ch')
      rw [← hz, extDeriv0_chart_eq S hF ch hu z, extDeriv0_chart_eq S hGs ch hu z]
      have hev : (fun t => F (ch.map t)) =ᶠ[nhds u]
          (fun t => ∑ i : Fin k, ρ i (ch.map t) * F (ch.map t)) := by
        filter_upwards [ch.isOpen_domain.mem_nhds hu] with t ht
        rw [← Finset.sum_mul, hsum _ (ch.mapsTo_S ht), one_mul]
      rw [hev.fderiv_eq]
    simp only [wedge1, hd]
  have hwF : IsSmooth2Form S (fun p v w => wedge1 (extDeriv0 S F) (extDeriv0 S h) p v w) := by
    simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
      (isSmooth0_const S 1) hF hh
  rw [surfaceIntegral_congr S hwF hcongr_F, hsum_step Finset.univ]
  exact Finset.sum_eq_zero fun i _ => hterm i

private lemma connesCocycle_cyclic (S : ClosedOrientedSurface)
    {f g h : R3 → ℝ} (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    connesCocycle S g h f = connesCocycle S f g h := by
  have hfg : IsSmooth0Form S (fun q => f q * g q) := fun c => (hf c).mul (hg c)
  have hzero := surfaceIntegral_wedge_exact S hfg hh
  have heq : EqOn2 S
      (fun p v w => wedge1 (extDeriv0 S (fun q => f q * g q)) (extDeriv0 S h) p v w)
      (add2 (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)
        (smul2 (-1) (fun p v w => g p * wedge1 (extDeriv0 S h) (extDeriv0 S f) p v w))) := by
    intro p hp v w
    simp only [add2, smul2, wedge1, extDeriv0_mul S hf hg hp]; ring
  have hw1 := isSmooth2_mul_wedge_extDeriv0 S hf hg hh
  have hw2 := isSmooth2_mul_wedge_extDeriv0 S hg hh hf
  have hwfgh : IsSmooth2Form S
      (fun p v w => wedge1 (extDeriv0 S (fun q => f q * g q)) (extDeriv0 S h) p v w) := by
    simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
      (isSmooth0_const S 1) hfg hh
  have hsm : IsSmooth2Form S
      (smul2 (-1) (fun p v w => g p * wedge1 (extDeriv0 S h) (extDeriv0 S f) p v w)) := by
    refine ⟨fun p hp v₁ v₂ w => by simp [smul2, hw2.1 p hp]; ring,
      fun p hp r v w => by simp [smul2, hw2.2.1 p hp],
      fun p hp v w₁ w₂ => by simp [smul2, hw2.2.2.1 p hp]; ring,
      fun p hp r v w => by simp [smul2, hw2.2.2.2.1 p hp],
      fun p hp v => by simp [smul2, hw2.2.2.2.2.1 p hp],
      fun p hp w => by simp [smul2, hw2.2.2.2.2.2.1 p hp],
      fun c => contDiffOn_const.mul (hw2.2.2.2.2.2.2 c)⟩
  rw [surfaceIntegral_congr S hwfgh heq, surfaceIntegral_add S hw1 hsm,
      surfaceIntegral_smul S (-1) hw2] at hzero
  simp only [connesCocycle] at *
  linarith

private lemma connesCocycle_swap23 (S : ClosedOrientedSurface)
    {f g h : R3 → ℝ} (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    connesCocycle S f h g = -connesCocycle S f g h := by
  have heq : EqOn2 S
      (fun p v w => f p * wedge1 (extDeriv0 S h) (extDeriv0 S g) p v w)
      (smul2 (-1) (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)) := by
    intro p _ v w; simp only [smul2, wedge1]; ring
  rw [connesCocycle, surfaceIntegral_congr S (isSmooth2_mul_wedge_extDeriv0 S hf hh hg) heq,
      surfaceIntegral_smul S (-1) (isSmooth2_mul_wedge_extDeriv0 S hf hg hh)]
  simp only [connesCocycle]; ring

private lemma connesCocycle_hochschild (S : ClosedOrientedSurface)
    {f₀ f₁ f₂ f₃ : R3 → ℝ} (h0 : IsSmooth0Form S f₀) (h1 : IsSmooth0Form S f₁)
    (h2 : IsSmooth0Form S f₂) (h3 : IsSmooth0Form S f₃) :
    connesCocycle S (fun p => f₀ p * f₁ p) f₂ f₃ -
    connesCocycle S f₀ (fun p => f₁ p * f₂ p) f₃ +
    connesCocycle S f₀ f₁ (fun p => f₂ p * f₃ p) -
    connesCocycle S (fun p => f₃ p * f₀ p) f₁ f₂ = 0 := by
  have h01 : IsSmooth0Form S (fun p => f₀ p * f₁ p) := fun c => (h0 c).mul (h1 c)
  have h12 : IsSmooth0Form S (fun p => f₁ p * f₂ p) := fun c => (h1 c).mul (h2 c)
  have h23 : IsSmooth0Form S (fun p => f₂ p * f₃ p) := fun c => (h2 c).mul (h3 c)
  have h30 : IsSmooth0Form S (fun p => f₃ p * f₀ p) := fun c => (h3 c).mul (h0 c)
  have hA := isSmooth2_mul_wedge_extDeriv0 S h01 h2 h3
  have hB := isSmooth2_mul_wedge_extDeriv0 S h0 h12 h3
  have hC := isSmooth2_mul_wedge_extDeriv0 S h0 h1 h23
  have hD := isSmooth2_mul_wedge_extDeriv0 S h30 h1 h2
  have heq : EqOn2 S
      (add2 (fun p v w => (f₀ p * f₁ p) * wedge1 (extDeriv0 S f₂) (extDeriv0 S f₃) p v w)
            (fun p v w =>
              f₀ p * wedge1 (extDeriv0 S f₁) (extDeriv0 S (fun q => f₂ q * f₃ q)) p v w))
      (add2 (fun p v w => f₀ p * wedge1 (extDeriv0 S (fun q => f₁ q * f₂ q)) (extDeriv0 S f₃) p v w)
            (fun p v w => (f₃ p * f₀ p) * wedge1 (extDeriv0 S f₁) (extDeriv0 S f₂) p v w)) := by
    intro p hp v w
    simp only [add2, wedge1, extDeriv0_mul S h1 h2 hp, extDeriv0_mul S h2 h3 hp]; ring
  have hAC : IsSmooth2Form S (add2
      (fun p v w => (f₀ p * f₁ p) * wedge1 (extDeriv0 S f₂) (extDeriv0 S f₃) p v w)
      (fun p v w => f₀ p * wedge1 (extDeriv0 S f₁) (extDeriv0 S (fun q => f₂ q * f₃ q)) p v w)) :=
    ⟨fun p hp v₁ v₂ w => by simp [add2, hA.1 p hp, hC.1 p hp]; ring,
     fun p hp r v w => by simp [add2, hA.2.1 p hp, hC.2.1 p hp]; ring,
     fun p hp v w₁ w₂ => by simp [add2, hA.2.2.1 p hp, hC.2.2.1 p hp]; ring,
     fun p hp r v w => by simp [add2, hA.2.2.2.1 p hp, hC.2.2.2.1 p hp]; ring,
     fun p hp v => by simp [add2, hA.2.2.2.2.1 p hp, hC.2.2.2.2.1 p hp],
     fun p hp w => by simp [add2, hA.2.2.2.2.2.1 p hp, hC.2.2.2.2.2.1 p hp],
     fun c => (hA.2.2.2.2.2.2 c).add (hC.2.2.2.2.2.2 c)⟩
  have hsum := surfaceIntegral_congr S hAC heq
  rw [surfaceIntegral_add S hA hC, surfaceIntegral_add S hB hD] at hsum
  simp only [connesCocycle] at *
  linarith

private lemma tau_eq_connesCocycle_hodge2 (S : ClosedOrientedSurface)
    {α β γ : R3 → R3 → R3 → ℝ}
    (hα : IsSmooth2Form S α) (hβ : IsSmooth2Form S β) (hγ : IsSmooth2Form S γ) :
    tau S α β γ = connesCocycle S (hodge2 S α) (hodge2 S β) (hodge2 S γ) := by
  have heq : EqOn2 S
      (fun p v w => hodge2 S α p * wedge1 (codiff2 S β) (codiff2 S γ) p v w)
      (fun p v w => hodge2 S α p *
        wedge1 (extDeriv0 S (hodge2 S β)) (extDeriv0 S (hodge2 S γ)) p v w) := by
    intro p hp v w
    dsimp only; rw [wedge1_codiff2_eq S hβ hγ p hp v w]
  have hr := isSmooth2_mul_wedge_extDeriv0 S (hodge2_isSmooth0 S hα)
    (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ)
  have hl : IsSmooth2Form S
      (fun p v w => hodge2 S α p * wedge1 (codiff2 S β) (codiff2 S γ) p v w) := by
    rcases hr with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨fun p hp v₁ v₂ w => by rw [heq p hp, heq p hp, heq p hp]; exact a1 p hp v₁ v₂ w,
      fun p hp r v w => by rw [heq p hp, heq p hp]; exact a2 p hp r v w,
      fun p hp v w₁ w₂ => by rw [heq p hp, heq p hp, heq p hp]; exact a3 p hp v w₁ w₂,
      fun p hp r v w => by rw [heq p hp, heq p hp]; exact a4 p hp r v w,
      fun p hp v => by rw [heq p hp]; exact a5 p hp v,
      fun p hp w => by rw [heq p hp]; exact a6 p hp w,
      fun c => (a7 c).congr (fun u hu => heq _ (c.mapsTo_S hu) _ _)⟩
  exact surfaceIntegral_congr S hl heq

private lemma connesCocycle_congr (S : ClosedOrientedSurface)
    {f₁ f₂ g₁ g₂ h₁ h₂ : R3 → ℝ}
    (hf₁ : IsSmooth0Form S f₁) (hg₁ : IsSmooth0Form S g₁) (hh₁ : IsSmooth0Form S h₁)
    (hf : EqOn0 S f₁ f₂) (hg : EqOn0 S g₁ g₂) (hh : EqOn0 S h₁ h₂) :
    connesCocycle S f₁ g₁ h₁ = connesCocycle S f₂ g₂ h₂ := by
  have hg₂ : IsSmooth0Form S g₂ := fun c => (hg₁ c).congr (fun u hu => (hg _ (c.mapsTo_S hu)).symm)
  have hh₂ : IsSmooth0Form S h₂ := fun c => (hh₁ c).congr (fun u hu => (hh _ (c.mapsTo_S hu)).symm)
  have hd_eq : ∀ {a b : R3 → ℝ}, IsSmooth0Form S a → IsSmooth0Form S b → EqOn0 S a b →
      ∀ p ∈ S.carrier, ∀ v, extDeriv0 S a p v = extDeriv0 S b p v := by
    intro a b ha hb hab p hp v
    rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
    rw [← extDeriv0_projT S a _ v hp, ← extDeriv0_projT S b _ v hp]
    rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v) with ⟨w, hw⟩
    rw [← hw, extDeriv0_chart_eq S ha c hu w, extDeriv0_chart_eq S hb c hu w]
    have hev : (fun t => a (c.map t)) =ᶠ[nhds u] fun t => b (c.map t) := by
      filter_upwards [c.isOpen_domain.mem_nhds hu] with t ht
      exact hab _ (c.mapsTo_S ht)
    rw [hev.fderiv_eq]
  apply surfaceIntegral_congr S (isSmooth2_mul_wedge_extDeriv0 S hf₁ hg₁ hh₁)
  intro p hp v w
  simp only [wedge1, hf p hp, hd_eq hg₁ hg₂ hg p hp, hd_eq hh₁ hh₂ hh p hp]

private lemma tau_hodge0_eq_connesCocycle (S : ClosedOrientedSurface)
    {f g h : R3 → ℝ} (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) = connesCocycle S f g h := by
  rw [tau_eq_connesCocycle_hodge2 S (hodge0_isSmooth2 S hf)
    (hodge0_isSmooth2 S hg) (hodge0_isSmooth2 S hh)]
  exact connesCocycle_congr S
    (hodge2_isSmooth0 S (hodge0_isSmooth2 S hf))
    (hodge2_isSmooth0 S (hodge0_isSmooth2 S hg))
    (hodge2_isSmooth0 S (hodge0_isSmooth2 S hh))
    (fun p hp => hodge2_hodge0_id S f hp)
    (fun p hp => hodge2_hodge0_id S g hp)
    (fun p hp => hodge2_hodge0_id S h hp)

/-! ### Section 5: `IsCyclic2Cocycle`, Gaussian curvature identity, and Gauss degree formula -/

private lemma extDeriv0_add_fun (S : ClosedOrientedSurface) {f₁ f₂ : R3 → ℝ}
    (hf₁ : IsSmooth0Form S f₁) (hf₂ : IsSmooth0Form S f₂)
    {p : R3} (hp : p ∈ S.carrier) (v : R3) :
    extDeriv0 S (fun q => f₁ q + f₂ q) p v = extDeriv0 S f₁ p v + extDeriv0 S f₂ p v := by
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  rw [← extDeriv0_projT S _ _ v hp, ← extDeriv0_projT S f₁ _ v hp, ← extDeriv0_projT S f₂ _ v hp]
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v) with ⟨w, hw⟩
  rw [← hw, extDeriv0_chart_eq S (fun c' => (hf₁ c').add (hf₂ c')) c hu w,
      extDeriv0_chart_eq S hf₁ c hu w, extDeriv0_chart_eq S hf₂ c hu w]
  have hd1 : HasFDerivAt (fun t => f₁ (c.map t)) (fderiv ℝ (fun t => f₁ (c.map t)) u) u :=
    ((hf₁ c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hd2 : HasFDerivAt (fun t => f₂ (c.map t)) (fderiv ℝ (fun t => f₂ (c.map t)) u) u :=
    ((hf₂ c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hadd : HasFDerivAt (fun t => f₁ (c.map t) + f₂ (c.map t)) _ u := hd1.add hd2
  rw [hadd.fderiv]; rfl

private lemma extDeriv0_smul_fun (S : ClosedOrientedSurface) (a : ℝ) {f : R3 → ℝ}
    (hf : IsSmooth0Form S f) {p : R3} (hp : p ∈ S.carrier) (v : R3) :
    extDeriv0 S (fun q => a * f q) p v = a * extDeriv0 S f p v := by
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  rw [← extDeriv0_projT S _ _ v hp, ← extDeriv0_projT S f _ v hp]
  rcases chart_fderiv_surj_tangent S c hu (dot3_normal_projT (S.normal_unit _ hp) v) with ⟨w, hw⟩
  rw [← hw, extDeriv0_chart_eq S (fun c' => contDiffOn_const.mul (hf c')) c hu w,
      extDeriv0_chart_eq S hf c hu w]
  have hd : HasFDerivAt (fun t => f (c.map t)) (fderiv ℝ (fun t => f (c.map t)) u) u :=
    ((hf c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt (by simp) |>.hasFDerivAt
  have hsm : HasFDerivAt (fun t => a * f (c.map t)) _ u := hd.const_mul a
  rw [hsm.fderiv]; rfl

private lemma isSmooth2_add (S : ClosedOrientedSurface)
    {α β : R3 → R3 → R3 → ℝ} (hα : IsSmooth2Form S α) (hβ : IsSmooth2Form S β) :
    IsSmooth2Form S (add2 α β) :=
  ⟨fun p hp v₁ v₂ w => by simp [add2, hα.1 p hp, hβ.1 p hp]; ring,
   fun p hp r v w => by simp [add2, hα.2.1 p hp, hβ.2.1 p hp]; ring,
   fun p hp v w₁ w₂ => by simp [add2, hα.2.2.1 p hp, hβ.2.2.1 p hp]; ring,
   fun p hp r v w => by simp [add2, hα.2.2.2.1 p hp, hβ.2.2.2.1 p hp]; ring,
   fun p hp v => by simp [add2, hα.2.2.2.2.1 p hp, hβ.2.2.2.2.1 p hp],
   fun p hp w => by simp [add2, hα.2.2.2.2.2.1 p hp, hβ.2.2.2.2.2.1 p hp],
   fun c => (hα.2.2.2.2.2.2 c).add (hβ.2.2.2.2.2.2 c)⟩

private lemma isSmooth2_smul (S : ClosedOrientedSurface) (a : ℝ)
    {α : R3 → R3 → R3 → ℝ} (hα : IsSmooth2Form S α) :
    IsSmooth2Form S (smul2 a α) :=
  ⟨fun p hp v₁ v₂ w => by simp [smul2, hα.1 p hp]; ring,
   fun p hp r v w => by simp [smul2, hα.2.1 p hp]; ring,
   fun p hp v w₁ w₂ => by simp [smul2, hα.2.2.1 p hp]; ring,
   fun p hp r v w => by simp [smul2, hα.2.2.2.1 p hp]; ring,
   fun p hp v => by simp [smul2, hα.2.2.2.2.1 p hp],
   fun p hp w => by simp [smul2, hα.2.2.2.2.2.1 p hp],
   fun c => contDiffOn_const.mul (hα.2.2.2.2.2.2 c)⟩

private lemma isSmooth2_congr (S : ClosedOrientedSurface)
    {α β : R3 → R3 → R3 → ℝ} (hα : IsSmooth2Form S α) (heq : EqOn2 S α β) :
    IsSmooth2Form S β :=
  ⟨fun p hp v₁ v₂ w => by rw [← heq p hp, ← heq p hp, ← heq p hp]; exact hα.1 p hp v₁ v₂ w,
   fun p hp r v w => by rw [← heq p hp, ← heq p hp]; exact hα.2.1 p hp r v w,
   fun p hp v w₁ w₂ => by rw [← heq p hp, ← heq p hp, ← heq p hp]; exact hα.2.2.1 p hp v w₁ w₂,
   fun p hp r v w => by rw [← heq p hp, ← heq p hp]; exact hα.2.2.2.1 p hp r v w,
   fun p hp v => by rw [← heq p hp]; exact hα.2.2.2.2.1 p hp v,
   fun p hp w => by rw [← heq p hp]; exact hα.2.2.2.2.2.1 p hp w,
   fun c => (hα.2.2.2.2.2.2 c).congr (fun u hu => (heq _ (c.mapsTo_S hu) _ _).symm)⟩

private lemma hodge2_add (S : ClosedOrientedSurface) (α β : R3 → R3 → R3 → ℝ) (p : R3) :
    hodge2 S (add2 α β) p = hodge2 S α p + hodge2 S β p := by
  simp only [hodge2, add2]; ring

private lemma hodge2_smul (S : ClosedOrientedSurface) (a : ℝ) (α : R3 → R3 → R3 → ℝ) (p : R3) :
    hodge2 S (smul2 a α) p = a * hodge2 S α p := by
  simp only [hodge2, smul2]; ring

private lemma hodge2_congr (S : ClosedOrientedSurface) {α β : R3 → R3 → R3 → ℝ}
    (h : EqOn2 S α β) : EqOn0 S (hodge2 S α) (hodge2 S β) := by
  intro p hp; simp only [hodge2, h p hp]

private lemma connesCocycle_add1 (S : ClosedOrientedSurface) {f₁ f₂ g h : R3 → ℝ}
    (hf₁ : IsSmooth0Form S f₁) (hf₂ : IsSmooth0Form S f₂)
    (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    connesCocycle S (fun p => f₁ p + f₂ p) g h =
      connesCocycle S f₁ g h + connesCocycle S f₂ g h := by
  have heq : EqOn2 S
      (fun p v w => (f₁ p + f₂ p) * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)
      (add2 (fun p v w => f₁ p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)
            (fun p v w => f₂ p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)) :=
    fun _ _ _ _ => by simp only [add2]; ring
  rw [connesCocycle,
      surfaceIntegral_congr S
        (isSmooth2_mul_wedge_extDeriv0 S (fun c => (hf₁ c).add (hf₂ c)) hg hh) heq,
      surfaceIntegral_add S (isSmooth2_mul_wedge_extDeriv0 S hf₁ hg hh)
        (isSmooth2_mul_wedge_extDeriv0 S hf₂ hg hh)]
  rfl

private lemma connesCocycle_smul1 (S : ClosedOrientedSurface) (a : ℝ) {f g h : R3 → ℝ}
    (hf : IsSmooth0Form S f) (hg : IsSmooth0Form S g) (hh : IsSmooth0Form S h) :
    connesCocycle S (fun p => a * f p) g h = a * connesCocycle S f g h := by
  have heq : EqOn2 S
      (fun p v w => (a * f p) * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)
      (smul2 a (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)) :=
    fun _ _ _ _ => by simp only [smul2]; ring
  rw [connesCocycle,
      surfaceIntegral_congr S
        (isSmooth2_mul_wedge_extDeriv0 S (fun c => contDiffOn_const.mul (hf c)) hg hh) heq,
      surfaceIntegral_smul S a (isSmooth2_mul_wedge_extDeriv0 S hf hg hh)]
  rfl

private lemma tau_isCyclic2Cocycle (S : ClosedOrientedSurface) :
    IsCyclic2Cocycle S (tau S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α₁ α₂ β₁ β₂ γ₁ γ₂ hα₁ hβ₁ hγ₁ eα eβ eγ
    have hα₂ := isSmooth2_congr S hα₁ eα
    have hβ₂ := isSmooth2_congr S hβ₁ eβ
    have hγ₂ := isSmooth2_congr S hγ₁ eγ
    rw [tau_eq_connesCocycle_hodge2 S hα₁ hβ₁ hγ₁,
        tau_eq_connesCocycle_hodge2 S hα₂ hβ₂ hγ₂]
    exact connesCocycle_congr S (hodge2_isSmooth0 S hα₁) (hodge2_isSmooth0 S hβ₁)
      (hodge2_isSmooth0 S hγ₁) (hodge2_congr S eα) (hodge2_congr S eβ) (hodge2_congr S eγ)
  · intro α₁ α₂ β γ hα₁ hα₂ hβ hγ
    rw [tau_eq_connesCocycle_hodge2 S (isSmooth2_add S hα₁ hα₂) hβ hγ,
        tau_eq_connesCocycle_hodge2 S hα₁ hβ hγ,
        tau_eq_connesCocycle_hodge2 S hα₂ hβ hγ]
    have hc : EqOn0 S (hodge2 S (add2 α₁ α₂)) (fun p => hodge2 S α₁ p + hodge2 S α₂ p) :=
      fun p _ => hodge2_add S α₁ α₂ p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S (isSmooth2_add S hα₁ hα₂))
          (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_add1 S (hodge2_isSmooth0 S hα₁) (hodge2_isSmooth0 S hα₂)
      (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ)
  · intro a α β γ hα hβ hγ
    rw [tau_eq_connesCocycle_hodge2 S (isSmooth2_smul S a hα) hβ hγ,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ]
    have hc : EqOn0 S (hodge2 S (smul2 a α)) (fun p => a * hodge2 S α p) :=
      fun p _ => hodge2_smul S a α p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S (isSmooth2_smul S a hα))
          (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_smul1 S a (hodge2_isSmooth0 S hα)
      (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ)
  · intro α β₁ β₂ γ hα hβ₁ hβ₂ hγ
    have hβ := isSmooth2_add S hβ₁ hβ₂
    rw [tau_eq_connesCocycle_hodge2 S hα hβ hγ,
        tau_eq_connesCocycle_hodge2 S hα hβ₁ hγ,
        tau_eq_connesCocycle_hodge2 S hα hβ₂ hγ,
        ← connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ)
            (hodge2_isSmooth0 S hγ),
        ← connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ₁)
            (hodge2_isSmooth0 S hγ),
        ← connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ₂)
            (hodge2_isSmooth0 S hγ)]
    have hc : EqOn0 S (hodge2 S (add2 β₁ β₂)) (fun p => hodge2 S β₁ p + hodge2 S β₂ p) :=
      fun p _ => hodge2_add S β₁ β₂ p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S hβ) (hodge2_isSmooth0 S hγ)
          (hodge2_isSmooth0 S hα) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_add1 S (hodge2_isSmooth0 S hβ₁) (hodge2_isSmooth0 S hβ₂)
      (hodge2_isSmooth0 S hγ) (hodge2_isSmooth0 S hα)
  · intro a α β γ hα hβ hγ
    have hβa := isSmooth2_smul S a hβ
    rw [tau_eq_connesCocycle_hodge2 S hα hβa hγ,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ,
        ← connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβa)
            (hodge2_isSmooth0 S hγ),
        ← connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ)
            (hodge2_isSmooth0 S hγ)]
    have hc : EqOn0 S (hodge2 S (smul2 a β)) (fun p => a * hodge2 S β p) :=
      fun p _ => hodge2_smul S a β p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S hβa) (hodge2_isSmooth0 S hγ)
          (hodge2_isSmooth0 S hα) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_smul1 S a (hodge2_isSmooth0 S hβ)
      (hodge2_isSmooth0 S hγ) (hodge2_isSmooth0 S hα)
  · intro α β γ₁ γ₂ hα hβ hγ₁ hγ₂
    have hγ := isSmooth2_add S hγ₁ hγ₂
    rw [tau_eq_connesCocycle_hodge2 S hα hβ hγ,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ₁,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ₂,
        connesCocycle_cyclic S (hodge2_isSmooth0 S hγ) (hodge2_isSmooth0 S hα)
            (hodge2_isSmooth0 S hβ),
        connesCocycle_cyclic S (hodge2_isSmooth0 S hγ₁) (hodge2_isSmooth0 S hα)
            (hodge2_isSmooth0 S hβ),
        connesCocycle_cyclic S (hodge2_isSmooth0 S hγ₂) (hodge2_isSmooth0 S hα)
            (hodge2_isSmooth0 S hβ)]
    have hc : EqOn0 S (hodge2 S (add2 γ₁ γ₂)) (fun p => hodge2 S γ₁ p + hodge2 S γ₂ p) :=
      fun p _ => hodge2_add S γ₁ γ₂ p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S hγ) (hodge2_isSmooth0 S hα)
          (hodge2_isSmooth0 S hβ) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_add1 S (hodge2_isSmooth0 S hγ₁) (hodge2_isSmooth0 S hγ₂)
      (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ)
  · intro a α β γ hα hβ hγ
    have hγa := isSmooth2_smul S a hγ
    rw [tau_eq_connesCocycle_hodge2 S hα hβ hγa,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ,
        connesCocycle_cyclic S (hodge2_isSmooth0 S hγa) (hodge2_isSmooth0 S hα)
            (hodge2_isSmooth0 S hβ),
        connesCocycle_cyclic S (hodge2_isSmooth0 S hγ) (hodge2_isSmooth0 S hα)
            (hodge2_isSmooth0 S hβ)]
    have hc : EqOn0 S (hodge2 S (smul2 a γ)) (fun p => a * hodge2 S γ p) :=
      fun p _ => hodge2_smul S a γ p
    rw [connesCocycle_congr S (hodge2_isSmooth0 S hγa) (hodge2_isSmooth0 S hα)
          (hodge2_isSmooth0 S hβ) hc (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_smul1 S a (hodge2_isSmooth0 S hγ)
      (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ)
  · intro α β γ hα hβ hγ
    rw [tau_eq_connesCocycle_hodge2 S hβ hγ hα,
        tau_eq_connesCocycle_hodge2 S hα hβ hγ]
    exact connesCocycle_cyclic S (hodge2_isSmooth0 S hα) (hodge2_isSmooth0 S hβ)
      (hodge2_isSmooth0 S hγ)
  · intro α₀ α₁ α₂ α₃ h0 h1 h2 h3
    have hf0 := hodge2_isSmooth0 S h0
    have hf1 := hodge2_isSmooth0 S h1
    have hf2 := hodge2_isSmooth0 S h2
    have hf3 := hodge2_isSmooth0 S h3
    have hm01 : IsSmooth2Form S (mul2 S α₀ α₁) :=
      hodge0_isSmooth2 S (fun c => (hf0 c).mul (hf1 c))
    have hm12 : IsSmooth2Form S (mul2 S α₁ α₂) :=
      hodge0_isSmooth2 S (fun c => (hf1 c).mul (hf2 c))
    have hm23 : IsSmooth2Form S (mul2 S α₂ α₃) :=
      hodge0_isSmooth2 S (fun c => (hf2 c).mul (hf3 c))
    have hm30 : IsSmooth2Form S (mul2 S α₃ α₀) :=
      hodge0_isSmooth2 S (fun c => (hf3 c).mul (hf0 c))
    rw [tau_eq_connesCocycle_hodge2 S hm01 h2 h3,
        tau_eq_connesCocycle_hodge2 S h0 hm12 h3,
        tau_eq_connesCocycle_hodge2 S h0 h1 hm23,
        tau_eq_connesCocycle_hodge2 S hm30 h1 h2,
        connesCocycle_congr S (hodge2_isSmooth0 S hm01) hf2 hf3
          (fun p hp => hodge2_hodge0_id S _ hp) (fun _ _ => rfl) (fun _ _ => rfl),
        connesCocycle_congr S hf0 (hodge2_isSmooth0 S hm12) hf3
          (fun _ _ => rfl) (fun p hp => hodge2_hodge0_id S _ hp) (fun _ _ => rfl),
        connesCocycle_congr S hf0 hf1 (hodge2_isSmooth0 S hm23)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun p hp => hodge2_hodge0_id S _ hp),
        connesCocycle_congr S (hodge2_isSmooth0 S hm30) hf1 hf2
          (fun p hp => hodge2_hodge0_id S _ hp) (fun _ _ => rfl) (fun _ _ => rfl)]
    exact connesCocycle_hochschild S hf0 hf1 hf2 hf3

private lemma gaussPullback_eq_sum (S : ClosedOrientedSurface) :
    let f : R3 → ℝ := fun p => S.normal p 0
    let g : R3 → ℝ := fun p => S.normal p 1
    let h : R3 → ℝ := fun p => S.normal p 2
    EqOn2 S (pullback2 S S.normal sphereAreaForm)
      (add2 (add2 (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)
                  (fun p v w => g p * wedge1 (extDeriv0 S h) (extDeriv0 S f) p v w))
            (fun p v w => h p * wedge1 (extDeriv0 S f) (extDeriv0 S g) p v w)) := by
  intro f g h p _ v w
  simp only [pullback2, sphereAreaForm, diffMap, add2, wedge1, det3, dot3, cross3, f, g, h]
  ring

private lemma gaussPullback_isSmooth2 (S : ClosedOrientedSurface) :
    IsSmooth2Form S (pullback2 S S.normal sphereAreaForm) := by
  have hf := normal_coord_isSmooth S 0
  have hg := normal_coord_isSmooth S 1
  have hh := normal_coord_isSmooth S 2
  have hs := isSmooth2_add S
    (isSmooth2_add S (isSmooth2_mul_wedge_extDeriv0 S hf hg hh)
      (isSmooth2_mul_wedge_extDeriv0 S hg hh hf))
    (isSmooth2_mul_wedge_extDeriv0 S hh hf hg)
  exact isSmooth2_congr S hs (fun p hp v w => (gaussPullback_eq_sum S p hp v w).symm)

private lemma gaussPullback_eq_gaussCurvature (S : ClosedOrientedSurface) :
    EqOn2 S (pullback2 S S.normal sphereAreaForm)
      (fun p v w => gaussCurvature S p * areaForm S p v w) := by
  have hsm := gaussPullback_isSmooth2 S
  intro p hp v w
  rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
  have h1 := alt2_eq_scale_det3 (hsm.1 _ hp) (hsm.2.1 _ hp) (hsm.2.2.1 _ hp)
    (hsm.2.2.2.1 _ hp) (hsm.2.2.2.2.1 _ hp) (hsm.2.2.2.2.2.1 _ hp)
    (S.normal_unit _ hp) (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu) (c.det_pos u hu).ne' v w
  have hdm : ∀ z : R2, diffMap S S.normal (c.map u) (fderiv ℝ c.map u z) =
      fderiv ℝ (fun t => S.normal (c.map t)) u z := by
    intro z; funext i
    simp only [diffMap, extDeriv0_chart_eq S (normal_coord_isSmooth S i) c hu z]
    have hnd : HasFDerivAt (fun t => S.normal (c.map t))
        (fderiv ℝ (fun t => S.normal (c.map t)) u) u :=
      ((normal_contDiffOn S c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp) |>.hasFDerivAt
    have hpj : HasFDerivAt (fun t => S.normal (c.map t) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (fderiv ℝ (fun t => S.normal (c.map t)) u)) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp u hnd
    rw [hpj.fderiv]; rfl
  have hval : pullback2 S S.normal sphereAreaForm (c.map u)
      (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) =
      gaussCurvature S (c.map u) *
        det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
    simp only [pullback2, sphereAreaForm, hdm]
    exact gaussCurvature_chart_eq S c hu
  rw [h1, hval, mul_div_cancel_right₀ _ (c.det_pos u hu).ne']
  rfl

private lemma tau_gauss_eq_thirds (S : ClosedOrientedSurface) :
    let f : R3 → ℝ := fun p => S.normal p 0
    let g : R3 → ℝ := fun p => S.normal p 1
    let h : R3 → ℝ := fun p => S.normal p 2
    tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
      (1 / 3 : ℝ) * surfaceIntegral S (fun p v w => gaussCurvature S p * areaForm S p v w) ∧
    tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
      (1 / 3 : ℝ) * surfaceIntegral S (pullback2 S S.normal sphereAreaForm) := by
  intro f g h
  have hf := normal_coord_isSmooth S 0
  have hg := normal_coord_isSmooth S 1
  have hh := normal_coord_isSmooth S 2
  have hpb_eq : surfaceIntegral S (pullback2 S S.normal sphereAreaForm) =
      3 * connesCocycle S f g h := by
    rw [surfaceIntegral_congr S (gaussPullback_isSmooth2 S) (gaussPullback_eq_sum S),
        surfaceIntegral_add S
          (isSmooth2_add S (isSmooth2_mul_wedge_extDeriv0 S hf hg hh)
            (isSmooth2_mul_wedge_extDeriv0 S hg hh hf))
          (isSmooth2_mul_wedge_extDeriv0 S hh hf hg),
        surfaceIntegral_add S (isSmooth2_mul_wedge_extDeriv0 S hf hg hh)
          (isSmooth2_mul_wedge_extDeriv0 S hg hh hf)]
    change connesCocycle S f g h + connesCocycle S g h f + connesCocycle S h f g =
      3 * connesCocycle S f g h
    rw [connesCocycle_cyclic S hf hg hh,
        connesCocycle_cyclic S hg hh hf,
        connesCocycle_cyclic S hf hg hh]
    ring
  have hK_eq : surfaceIntegral S (pullback2 S S.normal sphereAreaForm) =
      surfaceIntegral S (fun p v w => gaussCurvature S p * areaForm S p v w) :=
    surfaceIntegral_congr S (gaussPullback_isSmooth2 S) (gaussPullback_eq_gaussCurvature S)
  rw [tau_hodge0_eq_connesCocycle S hf hg hh]
  constructor <;> linarith

/-! #### Gauss map topological degree formula -/

private lemma exists_oriented_onb (y : R3) (hy : dot3 y y = 1) :
    ∃ r₁ r₂ : R3,
      dot3 r₁ r₁ = 1 ∧ dot3 r₂ r₂ = 1 ∧
      dot3 r₁ r₂ = 0 ∧ dot3 r₁ y = 0 ∧ dot3 r₂ y = 0 ∧
      det3 y r₁ r₂ = 1 := by
  have hv_exists : ∃ v : R3, dot3 y v = 0 ∧ 0 < dot3 v v := by
    by_cases h0 : y 0 = 0
    · refine ⟨eb 0, ?_, ?_⟩ <;> simp [dot3, eb, h0]
    · refine ⟨fun i => match i with | 0 => -y 1 | 1 => y 0 | 2 => 0, ?_, ?_⟩
      · simp only [dot3]; ring
      · simp only [dot3]
        nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (y 1)]
  rcases hv_exists with ⟨v, hyv, hvpos⟩
  set s := Real.sqrt (dot3 v v)
  have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
  set r₁ := s⁻¹ • v
  have hr1_unit : dot3 r₁ r₁ = 1 := by
    simp only [r₁, dot3_smul_left, dot3_smul_right]
    have hsq : s * s = dot3 v v := Real.mul_self_sqrt hvpos.le
    field_simp [hspos.ne']; linarith
  have hr1_y : dot3 r₁ y = 0 := by
    rw [dot3_comm, dot3_smul_right, hyv, mul_zero]
  set r₂ := cross3 y r₁
  have hr2_unit : dot3 r₂ r₂ = 1 := by
    simp only [r₂, lagrange_cross3, hy, hr1_unit, dot3_comm y r₁, hr1_y]; ring
  have hr1_r2 : dot3 r₁ r₂ = 0 := by
    simp only [r₂, dot3, cross3]; ring
  have hr2_y : dot3 r₂ y = 0 := by
    simp only [r₂, dot3, cross3]; ring
  have hdet : det3 y r₁ r₂ = 1 := by
    have : det3 y r₁ r₂ = dot3 r₂ r₂ := by
      simp only [r₂, det3, dot3, cross3]; ring
    rw [this, hr2_unit]
  exact ⟨r₁, r₂, hr1_unit, hr2_unit, hr1_r2, hr1_y, hr2_y, hdet⟩

private lemma det3_onb_expand {r₁ r₂ y : R3}
    (hr1 : dot3 r₁ r₁ = 1) (hr2 : dot3 r₂ r₂ = 1) (hy : dot3 y y = 1)
    (h12 : dot3 r₁ r₂ = 0) (h1y : dot3 r₁ y = 0) (h2y : dot3 r₂ y = 0)
    (hdet : det3 y r₁ r₂ = 1) (x : R3) :
    x = dot3 r₁ x • r₁ + dot3 r₂ x • r₂ + dot3 y x • y := by
  have he := basis_expand_R3 y r₁ r₂ x
  rw [hdet, one_smul] at he
  have hcr1 : cross3 r₁ r₂ = y := by
    have := cross3_eq_det3_smul hy (dot3_comm r₁ y ▸ h1y) (dot3_comm r₂ y ▸ h2y)
    rw [hdet, one_smul] at this; exact this
  have hcr2 : cross3 r₂ y = r₁ := by
    have hcy : det3 r₁ r₂ y = 1 := by rw [det3_cyclic y r₁ r₂]; exact hdet
    have := cross3_eq_det3_smul hr1 h12 h1y
    rw [hcy, one_smul] at this; exact this
  have hcr3 : cross3 y r₁ = r₂ := by
    have hcy : det3 r₂ y r₁ = 1 := by
      have h1 : det3 r₁ r₂ y = 1 := by rw [det3_cyclic y r₁ r₂]; exact hdet
      rw [det3_cyclic r₁ r₂ y]; exact h1
    have := cross3_eq_det3_smul hr2 h2y (dot3_comm r₁ r₂ ▸ h12)
    rw [hcy, one_smul] at this; exact this
  have c1 : det3 x r₁ r₂ = dot3 y x := by simp only [det3, hcr1, dot3_comm]
  have c2 : det3 y x r₂ = dot3 r₁ x := by
    rw [det3_cyclic, det3_cyclic]; simp only [det3, hcr2, dot3_comm]
  have c3 : det3 y r₁ x = dot3 r₂ x := by
    rw [det3_cyclic]; simp only [det3, hcr3, dot3_comm]
  rw [c1, c2, c3] at he
  funext i; have := congr_fun he i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith

private lemma det3_proj_ratio {r₁ r₂ y n v w : R3}
    (hy : dot3 y y = 1) (h1y : dot3 r₁ y = 0) (h2y : dot3 r₂ y = 0)
    (hdet : det3 y r₁ r₂ = 1)
    (hn : dot3 n n = 1) (hv : dot3 n v = 0) (hw : dot3 n w = 0) :
    dot3 r₁ v * dot3 r₂ w - dot3 r₂ v * dot3 r₁ w =
      dot3 y n * det3 n v w := by
  have hc : cross3 v w = det3 n v w • n := cross3_eq_det3_smul hn hv hw
  have hcr : cross3 r₁ r₂ = y := by
    have := cross3_eq_det3_smul hy (dot3_comm r₁ y ▸ h1y) (dot3_comm r₂ y ▸ h2y)
    rw [hdet, one_smul] at this; exact this
  have hlag : dot3 (cross3 r₁ r₂) (cross3 v w) =
      dot3 r₁ v * dot3 r₂ w - dot3 r₂ v * dot3 r₁ w := by
    simp only [dot3, cross3]; ring
  rw [← hlag, hcr, hc, dot3_smul_right, mul_comm]

private lemma spherical_stokes_identity (y n n₁ n₂ : R3) (gt gpt : ℝ)
    (hy : dot3 y y = 1) (hn : dot3 n n = 1)
    (h1 : dot3 n n₁ = 0) (h2 : dot3 n n₂ = 0) :
    gpt * (dot3 y n₁ * det3 y n n₂ - dot3 y n₂ * det3 y n n₁) +
      2 * gt * det3 y n₁ n₂ =
    (-gpt * (1 - dot3 y n ^ 2) + 2 * dot3 y n * gt) * det3 n n₁ n₂ := by
  have hA : det3 y n₁ n₂ = dot3 y n * det3 n n₁ n₂ := by
    rw [det3, cross3_eq_det3_smul hn h1 h2, dot3_smul_right, mul_comm]
  have hB : dot3 y n₁ * det3 y n n₂ - dot3 y n₂ * det3 y n n₁ =
      dot3 y n * det3 y n₁ n₂ - dot3 y y * det3 n n₁ n₂ := by
    have he := basis_expand_R3 n n₁ n₂ y
    have hd := congr_arg (fun z => dot3 y z) he
    simp only [dot3_smul_right, dot3_add_right] at hd
    have s1 : det3 n y n₂ = -det3 y n n₂ := by simp only [det3, dot3, cross3]; ring
    have s2 : det3 n n₁ y = det3 y n n₁ := by simp only [det3, dot3, cross3]; ring
    rw [s1, s2] at hd
    linarith
  rw [hB, hA, hy]; ring

private lemma surfaceIntegral_spherical_cap_eq (S : ClosedOrientedSurface)
    {y : R3} (hy : dot3 y y = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ1 : ∀ t ≥ 1 - δ / 2, χ t = 1) :
    let ρ : ℝ → ℝ := fun t => χ t + (1 + t) * deriv χ t
    surfaceIntegral S (pullback2 S S.normal sphereAreaForm) =
      surfaceIntegral S (fun p v w =>
        ρ (dot3 y (S.normal p)) * pullback2 S S.normal sphereAreaForm p v w) := by
  intro ρ
  let g : ℝ → ℝ := fun t => if t < 1 - δ / 4 then -(1 - χ t) / (1 - t) else 0
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 1 - δ / 3
    · have hev : g =ᶠ[nhds t] fun s => -(1 - χ s) / (1 - s) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
        have hs' : s < 1 - δ / 3 := hs
        simp only [g, if_pos (by linarith [hδ0] : s < 1 - δ / 4)]
      exact ContDiffAt.congr_of_eventuallyEq
        (((contDiffAt_const.sub hχ.contDiffAt).neg).div
          (contDiffAt_const.sub contDiffAt_id) (by linarith [hδ0] : 1 - t ≠ 0)) hev
    · have hev : g =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hδ0] : 1 - δ / 2 < t)] with s hs
        by_cases hs' : s < 1 - δ / 4
        · simp only [g, if_pos hs', hχ1 s hs.le, sub_self, neg_zero, zero_div]
        · simp only [g, if_neg hs']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_ode : ∀ t : ℝ, -(deriv g t) * (1 - t ^ 2) + 2 * t * g t = 1 - ρ t := by
    intro t
    by_cases ht : t < 1 - δ / 3
    · have hne : 1 - t ≠ 0 := by linarith [hδ0]
      have hev : (fun s => g s * (1 - s)) =ᶠ[nhds t] fun s => -(1 - χ s) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
        have hs' : s < 1 - δ / 3 := hs
        simp only [g, if_pos (by linarith [hδ0] : s < 1 - δ / 4)]
        exact div_mul_cancel₀ _ (by linarith [hδ0] : 1 - s ≠ 0)
      have hL : HasDerivAt (fun s => g s * (1 - s)) (deriv g t * (1 - t) + g t * (0 - 1)) t :=
        (hg_cd.differentiable (by simp) t).hasDerivAt.mul
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have hR : HasDerivAt (fun s => -(1 - χ s)) (-(0 - deriv χ t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hχ.differentiable (by simp) t).hasDerivAt).neg
      have hdeq : deriv g t * (1 - t) - g t = deriv χ t := by
        have := (hL.congr_of_eventuallyEq hev.symm).unique hR
        linarith
      have hmul : g t * (1 - t) = -(1 - χ t) := by
        simp only [g, if_pos (by linarith [hδ0] : t < 1 - δ / 4)]
        exact div_mul_cancel₀ _ hne
      simp only [ρ]
      linear_combination -(1 + t) * hdeq - hmul
    · have hevg : g =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hδ0] : 1 - δ / 2 < t)] with s hs
        by_cases hs' : s < 1 - δ / 4
        · simp only [g, if_pos hs', hχ1 s hs.le, sub_self, neg_zero, zero_div]
        · simp only [g, if_neg hs']
      have hevχ : χ =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hδ0] : 1 - δ / 2 < t)] with s hs
        exact hχ1 s hs.le
      have hgt : g t = 0 := hevg.eq_of_nhds
      have hdg : deriv g t = 0 := by rw [hevg.deriv_eq, deriv_const]
      have hχt : χ t = 1 := hevχ.eq_of_nhds
      have hdχ : deriv χ t = 0 := by rw [hevχ.deriv_eq, deriv_const]
      simp only [ρ, hgt, hdg, hχt, hdχ]; ring
  let F : Fin 3 → R3 → ℝ := fun i p => g (dot3 y (S.normal p)) * cross3 y (S.normal p) i
  have hF_sm : ∀ i : Fin 3, IsSmooth0Form S (F i) := by
    intro i c
    have hny : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => dot3 y (S.normal (c.map u))) c.domain := by
      have hc0 := normal_coord_isSmooth S 0 c
      have hc1 := normal_coord_isSmooth S 1 c
      have hc2 := normal_coord_isSmooth S 2 c
      simp only [dot3]
      exact ((contDiffOn_const.mul hc0).add (contDiffOn_const.mul hc1)).add
        (contDiffOn_const.mul hc2)
    have hcr : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => cross3 y (S.normal (c.map u)) i) c.domain := by
      have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.normal (c.map u) 0) c.domain :=
        normal_coord_isSmooth S 0 c
      have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.normal (c.map u) 1) c.domain :=
        normal_coord_isSmooth S 1 c
      have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.normal (c.map u) 2) c.domain :=
        normal_coord_isSmooth S 2 c
      fin_cases i
      · exact (contDiffOn_const.mul hc2).sub (contDiffOn_const.mul hc1)
      · exact (contDiffOn_const.mul hc0).sub (contDiffOn_const.mul hc2)
      · exact (contDiffOn_const.mul hc1).sub (contDiffOn_const.mul hc0)
    exact (hg_cd.comp_contDiffOn hny).mul hcr
  have hz0 := surfaceIntegral_wedge_exact S (hF_sm 0) (normal_coord_isSmooth S 0)
  have hz1 := surfaceIntegral_wedge_exact S (hF_sm 1) (normal_coord_isSmooth S 1)
  have hz2 := surfaceIntegral_wedge_exact S (hF_sm 2) (normal_coord_isSmooth S 2)
  have hw0 : IsSmooth2Form S
      (fun p v w => wedge1 (extDeriv0 S (F 0)) (extDeriv0 S (fun q => S.normal q 0)) p v w) := by
    simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
      (isSmooth0_const S 1) (hF_sm 0) (normal_coord_isSmooth S 0)
  have hw1 : IsSmooth2Form S
      (fun p v w => wedge1 (extDeriv0 S (F 1)) (extDeriv0 S (fun q => S.normal q 1)) p v w) := by
    simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
      (isSmooth0_const S 1) (hF_sm 1) (normal_coord_isSmooth S 1)
  have hw2 : IsSmooth2Form S
      (fun p v w => wedge1 (extDeriv0 S (F 2)) (extDeriv0 S (fun q => S.normal q 2)) p v w) := by
    simpa only [one_mul] using isSmooth2_mul_wedge_extDeriv0 S
      (isSmooth0_const S 1) (hF_sm 2) (normal_coord_isSmooth S 2)
  have hsum_zero : surfaceIntegral S (add2
      (add2 (fun p v w => wedge1 (extDeriv0 S (F 0)) (extDeriv0 S (fun q => S.normal q 0)) p v w)
            (fun p v w => wedge1 (extDeriv0 S (F 1)) (extDeriv0 S (fun q => S.normal q 1)) p v w))
      (fun p v w => wedge1 (extDeriv0 S (F 2)) (extDeriv0 S (fun q => S.normal q 2)) p v w)) = 0 :=
        by
    rw [surfaceIntegral_add S (isSmooth2_add S hw0 hw1) hw2,
        surfaceIntegral_add S hw0 hw1, hz0, hz1, hz2]; ring
  have hρ_sm : IsSmooth0Form S (fun p => ρ (dot3 y (S.normal p))) := by
    intro c
    have hny : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => dot3 y (S.normal (c.map u))) c.domain := by
      simp only [dot3]
      exact ((contDiffOn_const.mul (normal_coord_isSmooth S 0 c)).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 1 c))).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 2 c))
    have hρcd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
      hχ.add ((contDiff_const.add contDiff_id).mul (contDiff_deriv_of_contDiff hχ))
    exact hρcd.comp_contDiffOn hny
  have hρpb_sm : IsSmooth2Form S
      (fun p v w => ρ (dot3 y (S.normal p)) * pullback2 S S.normal sphereAreaForm p v w) := by
    have hpb := gaussPullback_isSmooth2 S
    refine ⟨fun p hp v₁ v₂ w => by simp [hpb.1 p hp]; ring,
      fun p hp r v w => by simp [hpb.2.1 p hp]; ring,
      fun p hp v w₁ w₂ => by simp [hpb.2.2.1 p hp]; ring,
      fun p hp r v w => by simp [hpb.2.2.2.1 p hp]; ring,
      fun p hp v => by simp [hpb.2.2.2.2.1 p hp],
      fun p hp w => by simp [hpb.2.2.2.2.2.1 p hp],
      fun c => (hρ_sm c).mul (hpb.2.2.2.2.2.2 c)⟩
  have hdiff_eq : EqOn2 S
      (add2
        (add2 (fun p v w => wedge1 (extDeriv0 S (F 0)) (extDeriv0 S (fun q => S.normal q 0)) p v w)
              (fun p v w => wedge1 (extDeriv0 S (F 1)) (extDeriv0 S (fun q => S.normal q 1)) p v w))
        (fun p v w => wedge1 (extDeriv0 S (F 2)) (extDeriv0 S (fun q => S.normal q 2)) p v w))
      (add2 (pullback2 S S.normal sphereAreaForm)
        (smul2 (-1) (fun p v w =>
          ρ (dot3 y (S.normal p)) * pullback2 S S.normal sphereAreaForm p v w))) := by
    intro p hp v w
    have hlhs_sm := isSmooth2_add S (isSmooth2_add S hw0 hw1) hw2
    have hrhs_sm := isSmooth2_add S (gaussPullback_isSmooth2 S) (isSmooth2_smul S (-1) hρpb_sm)
    rcases S.has_chart p hp with ⟨c, u, hu, rfl⟩
    rw [alt2_eq_scale_det3 (hlhs_sm.1 _ hp) (hlhs_sm.2.1 _ hp) (hlhs_sm.2.2.1 _ hp)
          (hlhs_sm.2.2.2.1 _ hp) (hlhs_sm.2.2.2.2.1 _ hp) (hlhs_sm.2.2.2.2.2.1 _ hp)
          (S.normal_unit _ hp) (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu)
          (c.det_pos u hu).ne' v w,
        alt2_eq_scale_det3 (hrhs_sm.1 _ hp) (hrhs_sm.2.1 _ hp) (hrhs_sm.2.2.1 _ hp)
          (hrhs_sm.2.2.2.1 _ hp) (hrhs_sm.2.2.2.2.1 _ hp) (hrhs_sm.2.2.2.2.2.1 _ hp)
          (S.normal_unit _ hp) (c.normal_perp_e1 u hu) (c.normal_perp_e2 u hu)
          (c.det_pos u hu).ne' v w]
    congr 1; congr 1
    -- Now evaluate both sides on `(fderiv c.map u (1, 0), fderiv c.map u (0, 1))`
    set n : R2 → R3 := fun t => S.normal (c.map t)
    have hnd : HasFDerivAt n (fderiv ℝ n u) u :=
      ((normal_contDiffOn S c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp) |>.hasFDerivAt
    have hni : ∀ (i : Fin 3) (z : R2),
        extDeriv0 S (fun q => S.normal q i) (c.map u) (fderiv ℝ c.map u z) = fderiv ℝ n u z i := by
      intro i z
      rw [extDeriv0_chart_eq S (normal_coord_isSmooth S i) c hu z]
      have hpj : HasFDerivAt (fun t => n t i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (fderiv ℝ n u)) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp u hnd
      rw [hpj.fderiv]; rfl
    have hgn_sm : IsSmooth0Form S (fun q => g (dot3 y (S.normal q))) := by
      intro ch
      have hny : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => dot3 y (S.normal (ch.map t))) ch.domain := by
        simp only [dot3]
        exact ((contDiffOn_const.mul (normal_coord_isSmooth S 0 ch)).add
               (contDiffOn_const.mul (normal_coord_isSmooth S 1 ch))).add
               (contDiffOn_const.mul (normal_coord_isSmooth S 2 ch))
      exact hg_cd.comp_contDiffOn hny
    have hd_gn : ∀ z : R2,
        extDeriv0 S (fun q => g (dot3 y (S.normal q))) (c.map u) (fderiv ℝ c.map u z) =
          deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u z) := by
      intro z
      rw [extDeriv0_chart_eq S hgn_sm c hu z]
      have hdot_fd : HasFDerivAt (fun t => dot3 y (n t))
          (y 0 • ((ContinuousLinearMap.proj (R :=
            ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (fderiv ℝ n u)) +
           y 1 • ((ContinuousLinearMap.proj (R :=
             ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp (fderiv ℝ n u)) +
           y 2 • ((ContinuousLinearMap.proj (R :=
             ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp (fderiv ℝ n u))) u := by
        have h0 :=
          ((ContinuousLinearMap.proj (R :=
          ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp u hnd).const_mul (y 0)
        have h1 :=
          ((ContinuousLinearMap.proj (R :=
          ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp u hnd).const_mul (y 1)
        have h2 :=
          ((ContinuousLinearMap.proj (R :=
          ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u hnd).const_mul (y 2)
        exact (h0.add h1).add h2
      have hcomp :=
        (hg_cd.differentiable (by simp) (dot3 y (n u))).hasDerivAt.comp_hasFDerivAt u hdot_fd
      have hfeq : fderiv ℝ (fun t => g (dot3 y (n t))) u = _ := hcomp.fderiv
      rw [hfeq]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, dot3]
    have hcr_sm : ∀ i : Fin 3, IsSmooth0Form S (fun q => cross3 y (S.normal q) i) := by
      intro i ch; fin_cases i <;> simp only [cross3] <;>
        exact (contDiffOn_const.mul (normal_coord_isSmooth S _ ch)).sub
          (contDiffOn_const.mul (normal_coord_isSmooth S _ ch))
    have hd_cr : ∀ (i : Fin 3) (z : R2),
        extDeriv0 S (fun q => cross3 y (S.normal q) i) (c.map u) (fderiv ℝ c.map u z) =
          cross3 y (fderiv ℝ n u z) i := by
      intro i z
      fin_cases i
      · change extDeriv0 S (fun q => y 1 * S.normal q 2 - y 2 * S.normal q 1) _ _ = _
        have hf' : (fun q => y 1 * S.normal q 2 - y 2 * S.normal q 1) =
            (fun q => y 1 * S.normal q 2 + (-y 2) * S.normal q 1) := by funext q; ring
        rw [hf', extDeriv0_add_fun S (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 2 ch))
              (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 1 ch)) hp,
            extDeriv0_smul_fun S (y 1) (normal_coord_isSmooth S 2) hp,
            extDeriv0_smul_fun S (-y 2) (normal_coord_isSmooth S 1) hp, hni 2 z, hni 1 z]
        simp only [cross3]; ring
      · change extDeriv0 S (fun q => y 2 * S.normal q 0 - y 0 * S.normal q 2) _ _ = _
        have hf' : (fun q => y 2 * S.normal q 0 - y 0 * S.normal q 2) =
            (fun q => y 2 * S.normal q 0 + (-y 0) * S.normal q 2) := by funext q; ring
        rw [hf', extDeriv0_add_fun S (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 0 ch))
              (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 2 ch)) hp,
            extDeriv0_smul_fun S (y 2) (normal_coord_isSmooth S 0) hp,
            extDeriv0_smul_fun S (-y 0) (normal_coord_isSmooth S 2) hp, hni 0 z, hni 2 z]
        simp only [cross3]; ring
      · change extDeriv0 S (fun q => y 0 * S.normal q 1 - y 1 * S.normal q 0) _ _ = _
        have hf' : (fun q => y 0 * S.normal q 1 - y 1 * S.normal q 0) =
            (fun q => y 0 * S.normal q 1 + (-y 1) * S.normal q 0) := by funext q; ring
        rw [hf', extDeriv0_add_fun S (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 1 ch))
              (fun ch => contDiffOn_const.mul (normal_coord_isSmooth S 0 ch)) hp,
            extDeriv0_smul_fun S (y 0) (normal_coord_isSmooth S 1) hp,
            extDeriv0_smul_fun S (-y 1) (normal_coord_isSmooth S 0) hp, hni 1 z, hni 0 z]
        simp only [cross3]; ring
    have hdF : ∀ (i : Fin 3) (z : R2),
        extDeriv0 S (F i) (c.map u) (fderiv ℝ c.map u z) =
          g (dot3 y (n u)) * cross3 y (fderiv ℝ n u z) i +
          cross3 y (n u) i * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u z)) := by
      intro i z
      change extDeriv0 S (fun q => g (dot3 y (S.normal q)) * cross3 y (S.normal q) i) _ _ = _
      rw [extDeriv0_mul S hgn_sm (hcr_sm i) hp, hd_gn z, hd_cr i z]
    have hn_perp : ∀ z : R2, dot3 (n u) (fderiv ℝ n u z) = 0 := by
      intro z
      have h0 : HasFDerivAt (fun t => dot3 (n t) (n t))
          (0 : R2 →L[ℝ] ℝ) u := by
        have hev : (fun t => dot3 (n t) (n t)) =ᶠ[nhds u] fun _ => (1 : ℝ) := by
          filter_upwards [c.isOpen_domain.mem_nhds hu] with t ht
          exact S.normal_unit _ (c.mapsTo_S ht)
        exact (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hev
      have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp
        u hnd
      have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp
        u hnd
      have p2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp
        u hnd
      have h0' := ((p0.mul p0).add (p1.mul p1)).add (p2.mul p2)
      have heq0 := congr_arg (fun L : R2 →L[ℝ] ℝ => L z) (h0'.unique h0)
      simp only [add_apply, smul_apply, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        zero_apply, smul_eq_mul, dot3] at heq0 ⊢
      linarith
    have hid := spherical_stokes_identity y (n u) (fderiv ℝ n u (1, 0)) (fderiv ℝ n u (0, 1))
      (g (dot3 y (n u))) (deriv g (dot3 y (n u))) hy (S.normal_unit _ hp)
      (hn_perp (1, 0)) (hn_perp (0, 1))
    rw [hg_ode (dot3 y (n u))] at hid
    have hpb_val : pullback2 S S.normal sphereAreaForm (c.map u)
        (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) =
        det3 (n u) (fderiv ℝ n u (1, 0)) (fderiv ℝ n u (0, 1)) := by
      simp only [pullback2, sphereAreaForm]
      congr 1 <;> (funext i; exact hni i _)
    simp only [add2, smul2, wedge1, hdF, hni]
    rw [hpb_val]
    have halg :
        (g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (1, 0)) 0 +
          cross3 y (n u) 0 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (1, 0)))) *
            fderiv ℝ n u (0, 1) 0 -
        (g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (0, 1)) 0 +
          cross3 y (n u) 0 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (0, 1)))) *
            fderiv ℝ n u (1, 0) 0 +
        ((g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (1, 0)) 1 +
          cross3 y (n u) 1 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (1, 0)))) *
            fderiv ℝ n u (0, 1) 1 -
        (g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (0, 1)) 1 +
          cross3 y (n u) 1 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (0, 1)))) *
            fderiv ℝ n u (1, 0) 1) +
        ((g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (1, 0)) 2 +
          cross3 y (n u) 2 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (1, 0)))) *
            fderiv ℝ n u (0, 1) 2 -
        (g (dot3 y (n u)) * cross3 y (fderiv ℝ n u (0, 1)) 2 +
          cross3 y (n u) 2 * (deriv g (dot3 y (n u)) * dot3 y (fderiv ℝ n u (0, 1)))) *
            fderiv ℝ n u (1, 0) 2) =
        deriv g (dot3 y (n u)) *
          (dot3 y (fderiv ℝ n u (1, 0)) * det3 y (n u) (fderiv ℝ n u (0, 1)) -
           dot3 y (fderiv ℝ n u (0, 1)) * det3 y (n u) (fderiv ℝ n u (1, 0))) +
        2 * g (dot3 y (n u)) * det3 y (fderiv ℝ n u (1, 0)) (fderiv ℝ n u (0, 1)) := by
      simp only [det3, dot3, cross3]; ring
    linarith
  rw [surfaceIntegral_congr S (isSmooth2_add S (isSmooth2_add S hw0 hw1) hw2) hdiff_eq,
      surfaceIntegral_add S (gaussPullback_isSmooth2 S) (isSmooth2_smul S (-1) hρpb_sm),
      surfaceIntegral_smul S (-1) hρpb_sm] at hsum_zero
  linarith

private lemma disk_cap_integral_eq_four_pi_clean {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ0 : ∀ t ≤ 1 - δ, χ t = 0) (hχ1 : ∀ t ≥ 1 - δ / 2, χ t = 1) :
    let ρ : ℝ → ℝ := fun t => χ t + (1 + t) * deriv χ t
    ∫ x : R2, (if x.1 ^ 2 + x.2 ^ 2 < 2 * δ - δ ^ 2 then
      ρ (Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))) / Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))
      else 0) = 4 * Real.pi := by
  intro ρ
  let rMax := Real.sqrt (2 * δ - δ ^ 2)
  have h2d_pos : 0 < 2 * δ - δ ^ 2 := by nlinarith
  have h2d_lt1 : 2 * δ - δ ^ 2 < 1 := by nlinarith
  have hrMax_pos : 0 < rMax := Real.sqrt_pos.mpr h2d_pos
  have hrMax_lt1 : rMax < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h2d_pos.le h2d_lt1
  have hrMax_sq : rMax ^ 2 = 2 * δ - δ ^ 2 := Real.sq_sqrt h2d_pos.le
  let f : R2 → ℝ := fun x =>
    if x.1 ^ 2 + x.2 ^ 2 < 2 * δ - δ ^ 2 then
      ρ (Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))) / Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))
    else 0
  let base : ℝ → ℝ := fun r => r * (ρ (Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2))
  rw [← integral_comp_polarCoord_symm f]
  have htgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htgt]
  have hsub_eq :
      ∫ p : R2 in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • f (polarCoord.symm p) =
      ∫ p : R2 in Set.Ioo (0 : ℝ) rMax ×ˢ Set.Ioo (-Real.pi) Real.pi,
        base p.1 * (1 : ℝ) := by
    have h1 :
        ∫ p : R2 in Set.Ioo (0 : ℝ) rMax ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • f (polarCoord.symm p) =
        ∫ p : R2 in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • f (polarCoord.symm p) := by
      symm
      apply setIntegral_subset_zero_diff
        (measurableSet_Ioo.prod measurableSet_Ioo)
        (measurableSet_Ioi.prod measurableSet_Ioo)
        (Set.prod_mono (fun _ h => h.1) subset_rfl)
      intro p ⟨hp1, hp2⟩ hnot
      have hge : rMax ≤ p.1 := by
        by_contra hlt
        exact hnot ⟨⟨hp1, lt_of_not_ge hlt⟩, hp2⟩
      have hsq : 2 * δ - δ ^ 2 ≤ (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 := by
        have ht : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          have hc := Real.cos_sq_add_sin_sq p.2
          linear_combination p.1 ^ 2 * hc
        change 2 * δ - δ ^ 2 ≤ (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        rw [ht, ← hrMax_sq]
        nlinarith [hrMax_pos]
      simp only [f, if_neg (not_lt.mpr hsq), smul_zero]
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioo.prod measurableSet_Ioo) fun p ⟨⟨hp0, hplt⟩, _⟩ => ?_
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
      have hc := Real.cos_sq_add_sin_sq p.2
      linear_combination p.1 ^ 2 * hc
    have hlt2 : p.1 ^ 2 < 2 * δ - δ ^ 2 := by
      rw [← hrMax_sq]; nlinarith
    simp only [f, hsq, if_pos hlt2, base, smul_eq_mul, mul_one]
  rw [hsub_eq]
  change ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) rMax ×ˢ Set.Ioo (-Real.pi) Real.pi,
      base p.1 * (1 : ℝ) ∂(MeasureTheory.volume.prod MeasureTheory.volume) = 4 * Real.pi
  rw [MeasureTheory.setIntegral_prod_mul (f := base) (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hrad_int : ∫ r in Set.Ioo (0 : ℝ) rMax, base r = 2 := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hrMax_pos.le]
    let G : ℝ → ℝ := fun r => -((1 + Real.sqrt (1 - r ^ 2)) * χ (Real.sqrt (1 - r ^ 2)))
    have hGd : ∀ r ∈ Set.uIcc (0 : ℝ) rMax, HasDerivAt G (base r) r := by
      intro r hr
      rw [Set.uIcc_of_le hrMax_pos.le] at hr
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2, hrMax_lt1]
      have hspos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r
      have hinner : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - (2 : ℕ) * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
      have hsqd : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
          ((1 / (2 * Real.sqrt (1 - r ^ 2))) * (0 - (2 : ℕ) * r ^ (2 - 1))) r :=
        (Real.hasDerivAt_sqrt h1r.ne').comp r hinner
      have h1t : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) (Real.sqrt (1 - r ^ 2)) :=
        (hasDerivAt_const _ (1 : ℝ)).add (hasDerivAt_id _)
      have h2t := (hχ.differentiable (by simp) (Real.sqrt (1 - r ^ 2))).hasDerivAt
      have houter : HasDerivAt (fun t : ℝ => -((1 + t) * χ t))
          (-((0 + 1) * χ (Real.sqrt (1 - r ^ 2)) +
            (1 + Real.sqrt (1 - r ^ 2)) * deriv χ (Real.sqrt (1 - r ^ 2))))
          (Real.sqrt (1 - r ^ 2)) :=
        (h1t.mul h2t).neg
      have hcomp : HasDerivAt G
          ((-((0 + 1) * χ (Real.sqrt (1 - r ^ 2)) +
            (1 + Real.sqrt (1 - r ^ 2)) * deriv χ (Real.sqrt (1 - r ^ 2)))) *
           ((1 / (2 * Real.sqrt (1 - r ^ 2))) * (0 - (2 : ℕ) * r ^ (2 - 1)))) r := by
        simpa only [Function.comp_def, G] using houter.comp r hsqd
      have hval : (-((0 + 1) * χ (Real.sqrt (1 - r ^ 2)) +
            (1 + Real.sqrt (1 - r ^ 2)) * deriv χ (Real.sqrt (1 - r ^ 2)))) *
           ((1 / (2 * Real.sqrt (1 - r ^ 2))) * (0 - (2 : ℕ) * r ^ (2 - 1))) = base r := by
        simp only [base, ρ, Nat.cast_ofNat]
        field_simp [hspos.ne']; ring
      exact hval ▸ hcomp
    have hint_iv : IntervalIntegrable base MeasureTheory.volume 0 rMax := by
      have hρc : Continuous ρ := hχ.continuous.add
        ((continuous_const.add continuous_id).mul (contDiff_deriv_of_contDiff hχ).continuous)
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hrMax_pos.le]
      intro r hr
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2, hrMax_lt1]
      have hbase_at : ContinuousAt base r :=
        continuousAt_id.mul ((hρc.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_id.pow 2)))).div
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
          (Real.sqrt_pos.mpr h1r).ne')
      exact hbase_at.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint_iv]
    have hGr : G rMax = 0 := by
      simp only [G, hrMax_sq]
      have hrt : Real.sqrt (1 - (2 * δ - δ ^ 2)) = 1 - δ := by
        have heq : 1 - (2 * δ - δ ^ 2) = (1 - δ) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by linarith)]
      rw [hrt, hχ0 (1 - δ) le_rfl, mul_zero, neg_zero]
    have hG0 : G 0 = -2 := by
      simp only [G, sq, mul_zero, sub_zero, Real.sqrt_one, hχ1 1 (by linarith)]
      norm_num
    rw [hGr, hG0]; norm_num
  rw [hrad_int, htheta]; ring

private noncomputable def lin2Equiv {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) : R2 ≃L[ℝ] R2 :=
  let D := a * d - b * c
  let fwd : R2 →ₗ[ℝ] R2 :=
    { toFun := fun w => (a * w.1 + c * w.2, b * w.1 + d * w.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  let inv : R2 →ₗ[ℝ] R2 :=
    { toFun := fun z => ((d * z.1 - c * z.2) / D, (-b * z.1 + a * z.2) / D)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun w => by
        ext <;> dsimp [fwd, inv] <;> field_simp [show D ≠ 0 from hdet] <;>
          simp only [D] <;> ring
      right_inv := fun z => by
        ext <;> dsimp [fwd, inv] <;> field_simp [show D ≠ 0 from hdet] <;>
          simp only [D] <;> ring }

private lemma normal_continuousOn_carrier (S : ClosedOrientedSurface) :
    ContinuousOn S.normal S.carrier := by
  intro p hp
  rcases S.has_chart p hp with ⟨c, u₀, hu₀, hcu⟩
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp c.isOpen_image
  have hnc : ContinuousAt (fun u => S.normal (c.map u)) u₀ :=
    (normal_contDiffOn S c).continuousOn.continuousAt (c.isOpen_domain.mem_nhds hu₀)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hnc ε hε with ⟨η, hη, hη_map⟩
  rcases c.inv_cont u₀ hu₀ η hη with ⟨δ₁, hδ₁, hinv⟩
  have hpV : p ∈ V := by
    have : (⟨p, hp⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]; exact ⟨u₀, hu₀, hcu⟩
    exact this
  rcases Metric.isOpen_iff.mp hVopen p hpV with ⟨δ₂, hδ₂, hball2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist => ?_⟩
  have hqV : q ∈ V := hball2 (lt_of_lt_of_le hdist (min_le_right _ _))
  have hqim : q ∈ c.map '' c.domain := by
    have : (⟨q, hq⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := hqV
    rw [hVeq] at this; exact this
  rcases hqim with ⟨u, hu, rfl⟩
  have hdu : dist u u₀ < η := by
    rw [dist_eq_norm]
    exact hinv u hu (by
      rw [hcu]
      simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_left _ _))
  rw [← hcu]
  exact hη_map hdu

private lemma gauss_regular_local_diffeo (S : ClosedOrientedSurface)
    {r₁ r₂ y : R3}
    (hy : dot3 y y = 1) (h1y : dot3 r₁ y = 0) (h2y : dot3 r₂ y = 0)
    (hdet : det3 y r₁ r₂ = 1)
    {p : R3} (hp : p ∈ S.carrier) (hpy : S.normal p = y) (hK : gaussCurvature S p ≠ 0)
    {W0 : Set R3} (hW0_open : IsOpen W0) (hpW0 : p ∈ W0) :
    ∃ (c : OrientedChart S.carrier S.normal) (u₀ : R2)
      (e : OpenPartialHomeomorph R2 R2) (U : Set R2) (r : ℝ),
      u₀ ∈ U ∧ IsOpen U ∧ U ⊆ e.source ∧ U ⊆ c.domain ∧ c.map u₀ = p ∧
      (∀ u ∈ U, c.map u ∈ W0) ∧
      (∀ u ∈ U, e u = (dot3 r₁ (S.normal (c.map u)), dot3 r₂ (S.normal (c.map u)))) ∧
      0 < r ∧ r < 1 ∧
      (∀ u ∈ U, 0 < dot3 y (S.normal (c.map u))) ∧
      (∀ u ∈ U, 0 < gaussCurvature S p ↔
        0 < (fderiv ℝ (fun t => (dot3 r₁ (S.normal (c.map t)),
                                dot3 r₂ (S.normal (c.map t)))) u).det) ∧
      (∀ u ∈ U, (fderiv ℝ (fun t => (dot3 r₁ (S.normal (c.map t)),
                                     dot3 r₂ (S.normal (c.map t)))) u).det ≠ 0) ∧
      Metric.ball (0 : R2) r ⊆ e '' U := by
  rcases S.has_chart p hp with ⟨c, u₀, hu₀, hcu⟩
  let π : R2 → R2 := fun t => (dot3 r₁ (S.normal (c.map t)), dot3 r₂ (S.normal (c.map t)))
  have hπ_cd : ContDiffOn ℝ (⊤ : ℕ∞) π c.domain := by
    have hdot : ∀ a : R3, ContDiffOn ℝ (⊤ : ℕ∞) (fun t => dot3 a (S.normal (c.map t))) c.domain :=
      by
      intro a; simp only [dot3]
      exact ((contDiffOn_const.mul (normal_coord_isSmooth S 0 c)).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 1 c))).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 2 c))
    exact (hdot r₁).prodMk (hdot r₂)
  have hπ_det : ∀ u ∈ c.domain,
      (fderiv ℝ π u).det =
        dot3 y (S.normal (c.map u)) * gaussCurvature S (c.map u) *
          det3 (S.normal (c.map u)) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1)) := by
    intro u hu
    rw [clm_R2_det_formula]
    set n : R2 → R3 := fun t => S.normal (c.map t)
    have hnd : HasFDerivAt n (fderiv ℝ n u) u :=
      ((normal_contDiffOn S c).contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp) |>.hasFDerivAt
    have hdot_fd : ∀ (a : R3) (z : R2),
        fderiv ℝ (fun t => dot3 a (n t)) u z = dot3 a (fderiv ℝ n u z) := by
      intro a z
      have h0 :=
        ((ContinuousLinearMap.proj (R :=
        ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp u hnd).const_mul (a 0)
      have h1 :=
        ((ContinuousLinearMap.proj (R :=
        ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp u hnd).const_mul (a 1)
      have h2 :=
        ((ContinuousLinearMap.proj (R :=
        ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u hnd).const_mul (a 2)
      have hall : HasFDerivAt (fun t => dot3 a (n t)) _ u := (h0.add h1).add h2
      rw [hall.fderiv]
      change a 0 * fderiv ℝ n u z 0 + a 1 * fderiv ℝ n u z 1 + a 2 * fderiv ℝ n u z 2 = _
      simp only [dot3]
    have hπ1 : ∀ z : R2, (fderiv ℝ π u z).1 = dot3 r₁ (fderiv ℝ n u z) := by
      intro z
      have hfd := ((hπ_cd.contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp)).hasFDerivAt
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp u hfd
      have heq : fderiv ℝ (fun t => dot3 r₁ (n t)) u =
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ π u) := h1.fderiv
      rw [← hdot_fd r₁ z, heq]; rfl
    have hπ2 : ∀ z : R2, (fderiv ℝ π u z).2 = dot3 r₂ (fderiv ℝ n u z) := by
      intro z
      have hfd := ((hπ_cd.contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp u hfd
      have heq : fderiv ℝ (fun t => dot3 r₂ (n t)) u =
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ π u) := h2.fderiv
      rw [← hdot_fd r₂ z, heq]; rfl
    have hn_perp : ∀ z : R2, dot3 (n u) (fderiv ℝ n u z) = 0 := by
      intro z
      have h0 : HasFDerivAt (fun t => dot3 (n t) (n t)) (0 : R2 →L[ℝ] ℝ) u := by
        have hev : (fun t => dot3 (n t) (n t)) =ᶠ[nhds u] fun _ => (1 : ℝ) := by
          filter_upwards [c.isOpen_domain.mem_nhds hu] with t ht
          exact S.normal_unit _ (c.mapsTo_S ht)
        exact (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hev
      have p0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp u hnd
      have p1 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp u hnd
      have p2 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u hnd
      have hall : HasFDerivAt (fun t => dot3 (n t) (n t)) _ u :=
        ((p0.mul p0).add (p1.mul p1)).add (p2.mul p2)
      have heq0 := congr_arg (fun L : R2 →L[ℝ] ℝ => L z) (hall.unique h0)
      change (n u 0 * fderiv ℝ n u z 0 + n u 0 * fderiv ℝ n u z 0) +
             (n u 1 * fderiv ℝ n u z 1 + n u 1 * fderiv ℝ n u z 1) +
             (n u 2 * fderiv ℝ n u z 2 + n u 2 * fderiv ℝ n u z 2) = 0 at heq0
      simp only [dot3]; linarith
    rw [hπ1, hπ2, hπ1, hπ2,
        det3_proj_ratio hy h1y h2y hdet (S.normal_unit _ (c.mapsTo_S hu))
          (hn_perp (1, 0)) (hn_perp (0, 1)),
        gaussCurvature_chart_eq S c hu]
    ring
  have hd0 : (fderiv ℝ π u₀).det ≠ 0 := by
    rw [hπ_det u₀ hu₀, hcu, hpy, hy, one_mul]
    have hdp := (c.det_pos u₀ hu₀).ne'
    rw [hcu, hpy] at hdp
    exact mul_ne_zero hK hdp
  have hL_det : (fderiv ℝ π u₀ (1, 0)).1 * (fderiv ℝ π u₀ (0, 1)).2 -
      (fderiv ℝ π u₀ (1, 0)).2 * (fderiv ℝ π u₀ (0, 1)).1 ≠ 0 := by
    rwa [← clm_R2_det_formula]
  set L : R2 ≃L[ℝ] R2 := lin2Equiv hL_det
  have hLeq : (L : R2 →L[ℝ] R2) = fderiv ℝ π u₀ := by
    apply ContinuousLinearMap.ext; intro w
    ext
    · change (fderiv ℝ π u₀ (1, 0)).1 * w.1 + (fderiv ℝ π u₀ (0, 1)).1 * w.2 = (fderiv ℝ π u₀ w).1
      rw [fderiv_R2_apply (fderiv ℝ π u₀) w]; simp; ring
    · change (fderiv ℝ π u₀ (1, 0)).2 * w.1 + (fderiv ℝ π u₀ (0, 1)).2 * w.2 = (fderiv ℝ π u₀ w).2
      rw [fderiv_R2_apply (fderiv ℝ π u₀) w]; simp; ring
  have hstrict : HasStrictFDerivAt π (L : R2 →L[ℝ] R2) u₀ := by
    rw [hLeq]
    have hct := hπ_cd.contDiffAt (c.isOpen_domain.mem_nhds hu₀)
    have hs := hct.hasStrictFDerivAt (by simp)
    have hfd := (hct.differentiableAt (by simp)).hasFDerivAt
    rwa [hs.hasFDerivAt.unique hfd] at hs
  set e := hstrict.toOpenPartialHomeomorph π
  have hπ0 : π u₀ = (0 : R2) := by
    ext <;> simp [π, hcu, hpy, h1y, h2y]
  have hu0_src : u₀ ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hcont_ny : ContinuousOn (fun u => dot3 y (S.normal (c.map u))) c.domain := by
    simp only [dot3]
    exact (((continuousOn_const.mul (normal_coord_isSmooth S 0 c).continuousOn).add
            (continuousOn_const.mul (normal_coord_isSmooth S 1 c).continuousOn)).add
            (continuousOn_const.mul (normal_coord_isSmooth S 2 c).continuousOn))
  have hdet_cont : ContinuousOn (fun u => (fderiv ℝ π u).det) c.domain := by
    have hfd := contDiffOn_fderiv_of_isOpen c.isOpen_domain hπ_cd
    have h1 := ((ContinuousLinearMap.apply ℝ R2 ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      hfd).continuousOn
    have h2 := ((ContinuousLinearMap.apply ℝ R2 ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      hfd).continuousOn
    refine (((continuous_fst.comp_continuousOn h1).mul (continuous_snd.comp_continuousOn h2)).sub
      ((continuous_snd.comp_continuousOn h1).mul (continuous_fst.comp_continuousOn h2))).congr ?_
    intro u _; exact clm_R2_det_formula (fderiv ℝ π u)
  have hdet_u0_sign : 0 < gaussCurvature S p ↔ 0 < (fderiv ℝ π u₀).det := by
    rw [hπ_det u₀ hu₀, hcu, hpy, hy, one_mul]
    have hdp : 0 < det3 y (fderiv ℝ c.map u₀ (1, 0)) (fderiv ℝ c.map u₀ (0, 1)) := by
      rw [← hpy, ← hcu]; exact c.det_pos u₀ hu₀
    exact ⟨fun hk => mul_pos hk hdp, fun hm => pos_of_mul_pos_left hm hdp.le⟩
  set Upos : Set R2 :=
    if 0 < (fderiv ℝ π u₀).det then {u ∈ c.domain | 0 < (fderiv ℝ π u).det}
    else {u ∈ c.domain | (fderiv ℝ π u).det < 0}
  have hUpos_open : IsOpen Upos := by
    by_cases h : 0 < (fderiv ℝ π u₀).det
    · simp only [Upos, if_pos h]
      exact hdet_cont.isOpen_inter_preimage c.isOpen_domain isOpen_Ioi
    · simp only [Upos, if_neg h]
      exact hdet_cont.isOpen_inter_preimage c.isOpen_domain isOpen_Iio
  have hu0_Upos : u₀ ∈ Upos := by
    by_cases h : 0 < (fderiv ℝ π u₀).det
    · simp only [Upos, if_pos h]; exact ⟨hu₀, h⟩
    · simp only [Upos, if_neg h]; exact ⟨hu₀, lt_of_le_of_ne (not_lt.mp h) hd0⟩
  have hUny_open : IsOpen {u ∈ c.domain | 0 < dot3 y (S.normal (c.map u))} :=
    hcont_ny.isOpen_inter_preimage c.isOpen_domain isOpen_Ioi
  have hUW_open : IsOpen (c.domain ∩ c.map ⁻¹' W0) :=
    c.contDiff_map.continuousOn.isOpen_inter_preimage c.isOpen_domain hW0_open
  set U : Set R2 :=
    e.source ∩ Upos ∩ {u ∈ c.domain | 0 < dot3 y (S.normal (c.map u))} ∩ (c.domain ∩ c.map ⁻¹' W0)
  have hUopen : IsOpen U := ((e.open_source.inter hUpos_open).inter hUny_open).inter hUW_open
  have hu0_U : u₀ ∈ U :=
    ⟨⟨⟨hu0_src, hu0_Upos⟩, ⟨hu₀, by rw [hcu, hpy, hy]; exact zero_lt_one⟩⟩,
     ⟨hu₀, by rw [Set.mem_preimage, hcu]; exact hpW0⟩⟩
  have him_open : IsOpen (e '' U) := by
    have heq : e '' U = e.target ∩ e.symm ⁻¹' U := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨e.map_source hu.1.1.1, by rwa [Set.mem_preimage, e.left_inv hu.1.1.1]⟩
      · rintro ⟨hzt, hzu⟩
        exact ⟨e.symm z, hzu, e.right_inv hzt⟩
    rw [heq]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hUopen
  have h0_im : (0 : R2) ∈ e '' U := ⟨u₀, hu0_U, by change π u₀ = 0; exact hπ0⟩
  rcases Metric.isOpen_iff.mp him_open 0 h0_im with ⟨r₀, hr₀, hball_r₀⟩
  set r := min r₀ (1 / 2 : ℝ)
  refine ⟨c, u₀, e, U, r, hu0_U, hUopen, fun _ h => h.1.1.1, fun _ h => h.2.1, hcu,
    fun _ h => h.2.2, fun _ _ => rfl, lt_min hr₀ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun _ h => h.1.2.2, ?_, ?_, (Metric.ball_subset_ball (min_le_left _ _)).trans hball_r₀⟩
  · intro u hu
    rw [hdet_u0_sign]
    have hup := hu.1.1.2
    by_cases h : 0 < (fderiv ℝ π u₀).det
    · simp only [Upos, if_pos h] at hup; exact ⟨fun _ => hup.2, fun _ => h⟩
    · simp only [Upos, if_neg h] at hup
      exact ⟨fun hh => (h hh).elim, fun hh => (not_lt.mpr hup.2.le hh).elim⟩
  · intro u hu
    have hup := hu.1.1.2
    by_cases h : 0 < (fderiv ℝ π u₀).det
    · simp only [Upos, if_pos h] at hup; exact hup.2.ne'
    · simp only [Upos, if_neg h] at hup; exact hup.2.ne

private lemma chart_image_open_of_subset {S : ClosedOrientedSurface}
    (c : OrientedChart S.carrier S.normal) {U : Set R2} (hU : IsOpen U) (hUs : U ⊆ c.domain) :
    ∃ W : Set R3, IsOpen W ∧ W ∩ S.carrier = c.map '' U := by
  have him : IsOpen {p : S.carrier | p.1 ∈ c.map '' U} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨p, hp⟩ ⟨u₀, hu₀, rfl⟩
    rcases Metric.isOpen_iff.mp hU u₀ hu₀ with ⟨ε, hε, hballU⟩
    rcases c.inv_cont u₀ (hUs hu₀) ε hε with ⟨δ, hδ, hinv⟩
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp c.isOpen_image
    have hopen : IsOpen ({q : S.carrier | q.1 ∈ V ∩ Metric.ball (c.map u₀) δ}) :=
      (hVopen.inter Metric.isOpen_ball).preimage continuous_subtype_val
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨?_, Metric.mem_ball_self hδ⟩) ?_
    · have : (⟨c.map u₀, hp⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := by
        rw [hVeq]; exact ⟨u₀, hUs hu₀, rfl⟩
      exact this
    · rintro ⟨q, hq⟩ ⟨hqV, hqball⟩
      have hqim : q ∈ c.map '' c.domain := by
        have : (⟨q, hq⟩ : S.carrier) ∈ Subtype.val ⁻¹' V := hqV
        rw [hVeq] at this; exact this
      rcases hqim with ⟨u, hu, rfl⟩
      refine ⟨u, hballU ?_, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact hinv u hu (by simpa [dist_eq_norm] using hqball)
  obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp him
  refine ⟨W, hWopen, ?_⟩
  ext q; constructor
  · rintro ⟨hqW, hqS⟩
    have : (⟨q, hqS⟩ : S.carrier) ∈ Subtype.val ⁻¹' W := hqW
    rw [hWeq] at this; exact this
  · rintro ⟨u, hu, rfl⟩
    have hqS := c.mapsTo_S (hUs hu)
    have : (⟨c.map u, hqS⟩ : S.carrier) ∈ Subtype.val ⁻¹' W := by
      rw [hWeq]; exact ⟨u, hu, rfl⟩
    exact ⟨this, hqS⟩

private lemma gauss_degree_formula (S : ClosedOrientedSurface)
    {y : R3} (hreg : IsRegularGaussValue S y) :
    Set.Finite {p : R3 | p ∈ S.carrier ∧ S.normal p = y} ∧
    surfaceIntegral S (pullback2 S S.normal sphereAreaForm) =
      4 * Real.pi * (gaussDegree S y : ℝ) := by
  classical
  rcases hreg with ⟨hy, hKy⟩
  rcases exists_oriented_onb y hy with ⟨r₁, r₂, hr1, hr2, h12, h1y, h2y, hdet⟩
  set F : Set R3 := {p : R3 | p ∈ S.carrier ∧ S.normal p = y}
  have hF_closed : IsClosed F :=
    (normal_continuousOn_carrier S).preimage_isClosed_of_isClosed S.isCompact.isClosed
      isClosed_singleton
  have hF_comp : IsCompact F := S.isCompact.of_isClosed_subset hF_closed (fun _ h => h.1)
  have hF_fin : F.Finite := by
    have hiso : ∀ p ∈ F, ∃ W : Set R3, IsOpen W ∧ p ∈ W ∧ W ∩ F ⊆ {p} := by
      intro p hp
      rcases gauss_regular_local_diffeo S hy h1y h2y hdet hp.1 hp.2 (hKy p hp.1 hp.2)
          isOpen_univ (Set.mem_univ p) with
        ⟨c, u₀, e, U, _, hu₀, hUopen, hUe, hUs, hcu, _, heπ, _, _, _, _, _, _⟩
      rcases chart_image_open_of_subset c hUopen hUs with ⟨W, hWopen, hWeq⟩
      refine ⟨W, hWopen, by
        have : p ∈ W ∩ S.carrier := by rw [hWeq]; exact ⟨u₀, hu₀, hcu⟩
        exact this.1, ?_⟩
      rintro q ⟨hqW, hqS, hqy⟩
      have hqim : q ∈ c.map '' U := by rw [← hWeq]; exact ⟨hqW, hqS⟩
      rcases hqim with ⟨u, hu, rfl⟩
      have heq_e : e u = e u₀ := by
        rw [heπ u hu, heπ u₀ hu₀]; simp [hqy, hcu, hp.2]
      have huu0 := e.injOn (hUe hu) (hUe hu₀) heq_e
      simp [huu0, hcu]
    choose W hWopen hWmem hWsub using hiso
    have hcov := hF_comp.elim_finite_subcover_image
      (c := fun p => if hp : p ∈ F then W p hp else ∅)
      (fun p hp => by rw [dif_pos hp]; exact hWopen p hp)
      (fun p hp => Set.mem_iUnion₂.mpr ⟨p, hp, by rw [dif_pos hp]; exact hWmem p hp⟩)
    rcases hcov with ⟨t, htF, htfin, htcov⟩
    refine htfin.subset fun q hq => ?_
    have hm := htcov hq
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨p, hpt, hqp⟩
    rw [dif_pos (htF hpt)] at hqp
    have : q = p := Set.mem_singleton_iff.mp (hWsub p (htF hpt) ⟨hqp, hq⟩)
    rwa [this]
  refine ⟨hF_fin, ?_⟩
  set tF : Finset R3 := hF_fin.toFinset
  have htF_mem : ∀ p, p ∈ tF ↔ p ∈ F := fun p => hF_fin.mem_toFinset
  have hdeg_eq : (gaussDegree S y : ℝ) =
      ∑ p ∈ tF, if 0 < gaussCurvature S p then (1 : ℝ) else -1 := by
    have hft : Fintype {p : R3 // p ∈ S.carrier ∧ S.normal p = y} := hF_fin.fintype
    simp only [gaussDegree, @finsum_eq_sum_of_fintype _ _ _ hft]
    push_cast
    rw [← Finset.sum_coe_sort tF]
    refine Finset.sum_bij (fun p _ => (⟨p.1, (htF_mem p.1).mpr p.2⟩ : tF))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congr_arg (fun x : tF => (x : R3)) h))
      (fun b _ => ⟨⟨b.1, (htF_mem b.1).mp b.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun a _ => by by_cases h : 0 < gaussCurvature S a.1 <;> simp [h])
  rw [hdeg_eq]
  -- Pairwise separation distance `η > 0` among `tF`
  have hex_pair : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ tF, ∀ q ∈ tF, p ≠ q → η ≤ dist p q := by
    let pairs := (tF ×ˢ tF).filter (fun pq => pq.1 ≠ pq.2)
    by_cases hemp : pairs.Nonempty
    · rcases pairs.exists_min_image (fun pq => dist pq.1 pq.2) hemp with ⟨⟨p, q⟩, hpq, hmin⟩
      have hne : p ≠ q := (Finset.mem_filter.mp hpq).2
      refine ⟨dist p q, dist_pos.mpr hne, fun a ha b hb hab => ?_⟩
      exact hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩)
    · refine ⟨1, zero_lt_one, fun a ha b hb hab => False.elim ?_⟩
      exact hemp ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  rcases hex_pair with ⟨η, hη, hsep⟩
  -- For each `p ∈ F`, pick local diffeo with `c_p '' U_p ⊆ Metric.ball p (η / 2)`!
  have hloc : ∀ p (hp : p ∈ F),
      ∃ (c : OrientedChart S.carrier S.normal) (u₀ : R2)
        (e : OpenPartialHomeomorph R2 R2) (U : Set R2) (W : Set R3) (r : ℝ),
        u₀ ∈ U ∧ IsOpen U ∧ U ⊆ e.source ∧ U ⊆ c.domain ∧ c.map u₀ = p ∧
        IsOpen W ∧ W ∩ S.carrier = c.map '' U ∧ W ⊆ Metric.ball p (η / 2) ∧
        (∀ u ∈ U, e u = (dot3 r₁ (S.normal (c.map u)), dot3 r₂ (S.normal (c.map u)))) ∧
        0 < r ∧ r < 1 ∧
        (∀ u ∈ U, 0 < dot3 y (S.normal (c.map u))) ∧
        (∀ u ∈ U, 0 < gaussCurvature S p ↔
          0 < (fderiv ℝ (fun t => (dot3 r₁ (S.normal (c.map t)),
                                  dot3 r₂ (S.normal (c.map t)))) u).det) ∧
        (∀ u ∈ U, (fderiv ℝ (fun t => (dot3 r₁ (S.normal (c.map t)),
                                       dot3 r₂ (S.normal (c.map t)))) u).det ≠ 0) ∧
        Metric.ball (0 : R2) r ⊆ e '' U := by
    intro p hp
    rcases gauss_regular_local_diffeo S hy h1y h2y hdet hp.1 hp.2 (hKy p hp.1 hp.2)
        Metric.isOpen_ball (Metric.mem_ball_self (by linarith : 0 < η / 2)) with
      ⟨c, u₀, e, U, r, hu₀, hUopen, hUe, hUs, hcu, hUball, heπ, hr0, hr1', hny, hsg, hnz, hbl⟩
    rcases chart_image_open_of_subset c hUopen hUs with ⟨W₁, hW₁open, hW₁eq⟩
    refine ⟨c, u₀, e, U, W₁ ∩ Metric.ball p (η / 2), r, hu₀, hUopen, hUe, hUs, hcu,
      hW₁open.inter Metric.isOpen_ball, ?_, Set.inter_subset_right,
      heπ, hr0, hr1', hny, hsg, hnz, hbl⟩
    ext q; constructor
    · rintro ⟨⟨hqW, _⟩, hqS⟩; rw [← hW₁eq]; exact ⟨hqW, hqS⟩
    · rintro hq
      have hq' : q ∈ W₁ ∩ S.carrier := by rw [hW₁eq]; exact hq
      rcases hq with ⟨u, hu, rfl⟩
      exact ⟨⟨hq'.1, hUball u hu⟩, hq'.2⟩
  choose c u₀ e U W r hu₀ hUopen hUe hUs hcu hWopen hWeq hWball heπ hr0 hr1' hny hsg hnz hbl
    using hloc
  -- Disjointness of `W p`
  have hW_disj : ∀ p (hp : p ∈ F) q (hq : q ∈ F), p ≠ q → Disjoint (W p hp) (W q hq) := by
    intro p hp q hq hne
    rw [Set.disjoint_left]
    intro x hxp hxq
    have d1 : dist x p < η / 2 := hWball p hp hxp
    have d2 : dist x q < η / 2 := hWball q hq hxq
    have d3 := hsep p ((htF_mem p).mpr hp) q ((htF_mem q).mpr hq) hne
    have dtri := dist_triangle_left p q x
    linarith
  -- Choose uniform `δ ∈ (0, 1/2)` below both the outer gap and every `(r p)^2 / 4`
  let Uunion : Set R3 := ⋃ p ∈ tF, if hp : p ∈ F then W p hp else ∅
  have hUu_open : IsOpen Uunion := isOpen_biUnion fun p hp => by
    rw [dif_pos ((htF_mem p).mp hp)]; exact hWopen p _
  have hex_d1 : ∃ d₁ : ℝ, 0 < d₁ ∧ d₁ < 1 / 4 ∧
      ∀ q ∈ S.carrier \ Uunion, dot3 y (S.normal q) ≤ 1 - 2 * d₁ := by
    by_cases hemp : (S.carrier \ Uunion).Nonempty
    · have hcont : ContinuousOn (fun q => dot3 y (S.normal q)) (S.carrier \ Uunion) := by
        have hn : ContinuousOn S.normal (S.carrier \ Uunion) :=
          (normal_continuousOn_carrier S).mono Set.sdiff_subset
        simp only [dot3]
        exact ((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hn)).add
               (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hn))).add
               (continuousOn_const.mul ((continuous_apply 2).comp_continuousOn hn))
      rcases (S.isCompact.diff hUu_open).exists_isMaxOn hemp hcont with ⟨q₀, hq₀, hmax⟩
      have hlt1 : dot3 y (S.normal q₀) < 1 := by
        have hle : dot3 y (S.normal q₀) ≤ 1 := by
          have hnn := dot3_self_nonneg (y - S.normal q₀)
          have hexp : dot3 (y - S.normal q₀) (y - S.normal q₀) =
              dot3 y y - 2 * dot3 y (S.normal q₀) + dot3 (S.normal q₀) (S.normal q₀) := by
            simp only [dot3, Pi.sub_apply]; ring
          rw [hexp, hy, S.normal_unit q₀ hq₀.1] at hnn; linarith
        refine lt_of_le_of_ne hle fun heq => ?_
        have hny0 : S.normal q₀ = y := by
          apply sub_eq_zero.mp; apply dot3_self_eq_zero
          have hexp : dot3 (S.normal q₀ - y) (S.normal q₀ - y) =
              dot3 (S.normal q₀) (S.normal q₀) - 2 * dot3 y (S.normal q₀) + dot3 y y := by
            simp only [dot3, Pi.sub_apply]; ring
          rw [hexp, S.normal_unit q₀ hq₀.1, hy, heq]; ring
        have hqF : q₀ ∈ F := ⟨hq₀.1, hny0⟩
        have hqW : q₀ ∈ W q₀ hqF := by
          have : q₀ ∈ W q₀ hqF ∩ S.carrier := by
            rw [hWeq q₀ hqF]; exact ⟨u₀ q₀ hqF, hu₀ q₀ hqF, hcu q₀ hqF⟩
          exact this.1
        exact hq₀.2 (Set.mem_biUnion ((htF_mem q₀).mpr hqF) (by rw [dif_pos hqF]; exact hqW))
      refine ⟨min ((1 - dot3 y (S.normal q₀)) / 4) (1 / 8),
        lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        fun q hq => by
          have hqm : dot3 y (S.normal q) ≤ dot3 y (S.normal q₀) := hmax hq
          have hm : min ((1 - dot3 y (S.normal q₀)) / 4) (1 / 8 : ℝ) ≤
              (1 - dot3 y (S.normal q₀)) / 4 := min_le_left _ _
          linarith⟩
    · refine ⟨1 / 8, by norm_num, by norm_num, fun q hq => (hemp ⟨q, hq⟩).elim⟩
  have hex_rmin : ∃ rMin : ℝ, 0 < rMin ∧ ∀ p (hp : p ∈ F), rMin ≤ r p hp := by
    by_cases hemp : tF.Nonempty
    · let rfun : R3 → ℝ := fun p => if hp : p ∈ F then r p hp else 1
      rcases tF.exists_min_image rfun hemp with ⟨p₀, hp₀, hmin⟩
      have hp0F := (htF_mem p₀).mp hp₀
      refine ⟨r p₀ hp0F, hr0 p₀ hp0F, fun p hp => ?_⟩
      have h := hmin p ((htF_mem p).mpr hp)
      simpa [rfun, dif_pos hp, dif_pos hp0F] using h
    · refine ⟨1 / 2, by norm_num, fun p hp => (hemp ⟨p, (htF_mem p).mpr hp⟩).elim⟩
  rcases hex_d1 with ⟨d₁, hd₁0, hd₁1, hd₁⟩
  rcases hex_rmin with ⟨rMin, hrMin0, hrMin⟩
  set δ := min d₁ (rMin ^ 2 / 8)
  have hδ0 : 0 < δ := lt_min hd₁0 (by positivity)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2d_pos : 0 < 2 * δ - δ ^ 2 := by nlinarith
  have hδr : ∀ p (hp : p ∈ F), 2 * δ - δ ^ 2 < (r p hp) ^ 2 / 4 := by
    intro p hp
    have hrle := hrMin p hp
    have hδle : δ ≤ rMin ^ 2 / 8 := min_le_right _ _
    have hsq : rMin ^ 2 ≤ (r p hp) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hδ0]
  set rMax := Real.sqrt (2 * δ - δ ^ 2)
  have hrMax_pos : 0 < rMax := Real.sqrt_pos.mpr h2d_pos
  have hrMax_lt_r : ∀ p (hp : p ∈ F), rMax < r p hp := by
    intro p hp
    have h1 : 2 * δ - δ ^ 2 < (r p hp) ^ 2 := by nlinarith [hδr p hp, sq_nonneg (r p hp)]
    rw [← Real.sqrt_sq (hr0 p hp).le]
    exact Real.sqrt_lt_sqrt h2d_pos.le h1
  let χ : ℝ → ℝ := fun t => smoothStep ((t - (1 - δ)) / (δ / 2))
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const (δ / 2))
  have hχ0 : ∀ t ≤ 1 - δ, χ t = 0 := fun t ht =>
    smoothStep_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ t ≥ 1 - δ / 2, χ t = 1 := fun t ht =>
    smoothStep_one_of_one_le ((one_le_div (by linarith : 0 < δ / 2)).mpr (by linarith))
  let ρ : ℝ → ℝ := fun t => χ t + (1 + t) * deriv χ t
  have hρ0 : ∀ t < 1 - δ, ρ t = 0 := by
    intro t ht
    have hev : χ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; exact hχ0 s hs.le
    simp only [ρ, hev.eq_of_nhds, hev.deriv_eq, deriv_const, mul_zero, add_zero]
  have hρ0_le : ∀ t ≤ 1 - δ, ρ t = 0 := by
    intro t ht
    have hρc : Continuous ρ := hχ_cd.continuous.add
      ((continuous_const.add continuous_id).mul (contDiff_deriv_of_contDiff hχ_cd).continuous)
    have hlim : Filter.Tendsto (fun n : ℕ => t - (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds t) :=
      by
      simpa only [sub_zero] using (tendsto_const_nhds (x :=
        t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hev0 : ∀ n : ℕ, ρ (t - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
      hρ0 _ (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact tendsto_nhds_unique (hρc.continuousAt.tendsto.comp hlim)
      (by simp only [Function.comp_def, hev0]; exact tendsto_const_nhds)
  rw [surfaceIntegral_spherical_cap_eq S hy hδ0 χ hχ_cd hχ1]
  let ω_tot : R3 → R3 → R3 → ℝ := fun q v w =>
    ρ (dot3 y (S.normal q)) * pullback2 S S.normal sphereAreaForm q v w
  have hρ_sm : IsSmooth0Form S (fun q => ρ (dot3 y (S.normal q))) := by
    intro ch
    have hny_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => dot3 y (S.normal (ch.map t))) ch.domain := by
      simp only [dot3]
      exact ((contDiffOn_const.mul (normal_coord_isSmooth S 0 ch)).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 1 ch))).add
             (contDiffOn_const.mul (normal_coord_isSmooth S 2 ch))
    exact (hχ_cd.add ((contDiff_const.add contDiff_id).mul
      (contDiff_deriv_of_contDiff hχ_cd))).comp_contDiffOn hny_cd
  have hω_tot_sm : IsSmooth2Form S ω_tot := by
    have hpb := gaussPullback_isSmooth2 S
    refine ⟨fun q hq v₁ v₂ w => by simp [ω_tot, hpb.1 q hq]; ring,
      fun q hq a v w => by simp [ω_tot, hpb.2.1 q hq]; ring,
      fun q hq v w₁ w₂ => by simp [ω_tot, hpb.2.2.1 q hq]; ring,
      fun q hq a v w => by simp [ω_tot, hpb.2.2.2.1 q hq]; ring,
      fun q hq v => by simp [ω_tot, hpb.2.2.2.2.1 q hq],
      fun q hq w => by simp [ω_tot, hpb.2.2.2.2.2.1 q hq],
      fun ch => (hρ_sm ch).mul (hpb.2.2.2.2.2.2 ch)⟩
  let ω_p : R3 → R3 → R3 → R3 → ℝ := fun p q v w =>
    if hp : p ∈ F then if q ∈ W p hp then ω_tot q v w else 0 else 0
  have hKp_data : ∀ p (hp : p ∈ F),
      ∃ Kp : Set R2, IsCompact Kp ∧ Kp ⊆ U p hp ∧
        ∀ q ∈ S.carrier, (∃ v w, ω_p p q v w ≠ 0) → q ∈ (c p hp).map '' Kp := by
    intro p hp
    let B : Set R2 := Metric.closedBall (0 : R2) rMax
    have hB_sub_eU : B ⊆ (e p hp) '' U p hp :=
      (Metric.closedBall_subset_ball (hrMax_lt_r p hp)).trans (hbl p hp)
    have hB_sub_tgt : B ⊆ (e p hp).target :=
      hB_sub_eU.trans (fun z ⟨u, hu, hz⟩ => hz ▸ (e p hp).map_source (hUe p hp hu))
    let Kp : Set R2 := (e p hp).symm '' B
    have hKp_comp : IsCompact Kp :=
      (isCompact_closedBall 0 rMax).image_of_continuousOn
        ((e p hp).continuousOn_symm.mono hB_sub_tgt)
    have hKp_sub : Kp ⊆ U p hp := by
      rintro u ⟨z, hz, rfl⟩
      rcases hB_sub_eU hz with ⟨u', hu', rfl⟩
      rwa [(e p hp).left_inv (hUe p hp hu')]
    refine ⟨Kp, hKp_comp, hKp_sub, ?_⟩
    rintro q hq ⟨v, w, hne⟩
    simp only [ω_p, dif_pos hp] at hne
    by_cases hqW : q ∈ W p hp
    · simp only [if_pos hqW] at hne
      have hρne : ρ (dot3 y (S.normal q)) ≠ 0 := fun hz => hne (by simp [ω_tot, hz])
      have hgt : 1 - δ < dot3 y (S.normal q) := by
        by_contra hle; exact hρne (hρ0_le _ (not_lt.mp hle))
      have hqim : q ∈ (c p hp).map '' U p hp := by rw [← hWeq p hp]; exact ⟨hqW, hq⟩
      rcases hqim with ⟨u, hu, rfl⟩
      have hunit : (dot3 r₁ (S.normal ((c p hp).map u))) ^ 2 +
          (dot3 r₂ (S.normal ((c p hp).map u))) ^ 2 +
          (dot3 y (S.normal ((c p hp).map u))) ^ 2 = 1 := by
        have hx := det3_onb_expand hr1 hr2 hy h12 h1y h2y hdet (S.normal ((c p hp).map u))
        have hnu : dot3 (S.normal ((c p hp).map u)) (S.normal ((c p hp).map u)) = 1 :=
          S.normal_unit _ hq
        conv_lhs at hnu => rw [hx]
        simp only [dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right,
          hr1, hr2, hy, h12, h1y, h2y, dot3_comm r₂ r₁, dot3_comm y r₁, dot3_comm y r₂] at hnu
        linarith
      have hsq_le : (dot3 r₁ (S.normal ((c p hp).map u))) ^ 2 +
          (dot3 r₂ (S.normal ((c p hp).map u))) ^ 2 ≤ rMax ^ 2 := by
        rw [Real.sq_sqrt h2d_pos.le]; nlinarith
      have heu_B : e p hp u ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, heπ p hp u hu]
        simp only [Real.norm_eq_abs]
        constructor <;> nlinarith [sq_abs (dot3 r₁ (S.normal ((c p hp).map u))),
          sq_abs (dot3 r₂ (S.normal ((c p hp).map u))),
            sq_nonneg (dot3 r₁ (S.normal ((c p hp).map u))),
          sq_nonneg (dot3 r₂ (S.normal ((c p hp).map u))), hrMax_pos]
      exact ⟨u, ⟨e p hp u, heu_B, (e p hp).left_inv (hUe p hp hu)⟩, rfl⟩
    · simp [hqW] at hne
  have hω_p_sm : ∀ p (hp : p ∈ F), IsSmooth2Form S (ω_p p) := by
    intro p hp
    rcases hKp_data p hp with ⟨Kp, hKp_comp, hKp_sub, hKp_supp⟩
    have hKimg_closed : IsClosed ((c p hp).map '' Kp) :=
      (hKp_comp.image_of_continuousOn
        ((c p hp).contDiff_map.continuousOn.mono (hKp_sub.trans (hUs p hp)))).isClosed
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq v₁ v₂ w; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.1 q hq]
    · intro q hq a v w; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.2.1 q hq]
    · intro q hq v w₁ w₂; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.2.2.1 q hq]
    · intro q hq a v w; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.2.2.2.1 q hq]
    · intro q hq v; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.2.2.2.2.1 q hq]
    · intro q hq w; simp only [ω_p, dif_pos hp]; split_ifs <;> simp [hω_tot_sm.2.2.2.2.2.1 q hq]
    · intro ch u hu
      by_cases hqW : ch.map u ∈ W p hp
      · have hopen : IsOpen (ch.domain ∩ ch.map ⁻¹' W p hp) :=
          ch.contDiff_map.continuousOn.isOpen_inter_preimage ch.isOpen_domain (hWopen p hp)
        have hev : (fun t => ω_p p (ch.map t) (fderiv ℝ ch.map t (1, 0)) (fderiv ℝ ch.map t (0, 1)))
            =ᶠ[nhds u]
            (fun t => ω_tot (ch.map t) (fderiv ℝ ch.map t (1, 0)) (fderiv ℝ ch.map t (0, 1))) := by
          filter_upwards [hopen.mem_nhds ⟨hu, hqW⟩] with t ht
          dsimp only [ω_p]; rw [dif_pos hp, if_pos (show ch.map t ∈ W p hp from ht.2)]
        exact ((hω_tot_sm.2.2.2.2.2.2 ch).contDiffAt
          (ch.isOpen_domain.mem_nhds hu)).congr_of_eventuallyEq hev |>.contDiffWithinAt
      · have hnotK : ch.map u ∈ ((c p hp).map '' Kp)ᶜ := by
          intro hk
          have him : ch.map u ∈ (c p hp).map '' U p hp := Set.image_mono hKp_sub hk
          rw [← hWeq p hp] at him
          exact hqW him.1
        have hopen : IsOpen (ch.domain ∩ ch.map ⁻¹' ((c p hp).map '' Kp)ᶜ) :=
          ch.contDiff_map.continuousOn.isOpen_inter_preimage ch.isOpen_domain
            hKimg_closed.isOpen_compl
        have hev : (fun t => ω_p p (ch.map t) (fderiv ℝ ch.map t (1, 0)) (fderiv ℝ ch.map t (0, 1)))
            =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds ⟨hu, hnotK⟩] with t ht
          by_contra hne
          exact ht.2 (hKp_supp _ (ch.mapsTo_S ht.1) ⟨_, _, hne⟩)
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hω_p_int : ∀ p (hp : p ∈ F),
      surfaceIntegral S (ω_p p) =
        4 * Real.pi * (if 0 < gaussCurvature S p then (1 : ℝ) else -1) := by
    intro p hp
    rcases hKp_data p hp with ⟨Kp, hKp_comp, hKp_sub, hKp_supp⟩
    rw [surfaceIntegral_single_chart S (hω_p_sm p hp) (c p hp) hKp_comp
      (hKp_sub.trans (hUs p hp)) hKp_supp]
    let πp : R2 → R2 := fun t => (dot3 r₁ (S.normal ((c p hp).map t)),
                                  dot3 r₂ (S.normal ((c p hp).map t)))
    let gDisk : R2 → ℝ := fun x =>
      if x.1 ^ 2 + x.2 ^ 2 < 2 * δ - δ ^ 2 then
        ρ (Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))) / Real.sqrt (1 - (x.1 ^ 2 + x.2 ^ 2))
      else 0
    have hπp_cd : ContDiffOn ℝ (⊤ : ℕ∞) πp (c p hp).domain := by
      have hdot : ∀ a : R3, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun t => dot3 a (S.normal ((c p hp).map t))) (c p hp).domain := by
        intro a; simp only [dot3]
        exact ((contDiffOn_const.mul (normal_coord_isSmooth S 0 (c p hp))).add
               (contDiffOn_const.mul (normal_coord_isSmooth S 1 (c p hp)))).add
               (contDiffOn_const.mul (normal_coord_isSmooth S 2 (c p hp)))
      exact (hdot r₁).prodMk (hdot r₂)
    set sgnK : ℝ := if 0 < gaussCurvature S p then 1 else -1
    have hsubU :
        ∫ u in (c p hp).domain, ω_p p ((c p hp).map u)
          (fderiv ℝ (c p hp).map u (1, 0)) (fderiv ℝ (c p hp).map u (0, 1)) =
        ∫ u in U p hp, sgnK * (|(fderiv ℝ πp u).det| • gDisk (πp u)) := by
      have h1 :
          ∫ u in U p hp, ω_p p ((c p hp).map u)
            (fderiv ℝ (c p hp).map u (1, 0)) (fderiv ℝ (c p hp).map u (0, 1)) =
          ∫ u in (c p hp).domain, ω_p p ((c p hp).map u)
            (fderiv ℝ (c p hp).map u (1, 0)) (fderiv ℝ (c p hp).map u (0, 1)) := by
        symm
        apply setIntegral_subset_zero_diff
          (hUopen p hp).measurableSet (c p hp).isOpen_domain.measurableSet (hUs p hp)
        intro u hud huU
        by_contra hne
        have him := hKp_supp _ ((c p hp).mapsTo_S hud) ⟨_, _, hne⟩
        rcases him with ⟨u', hu', heq⟩
        exact huU ((c p hp).injOn ((hKp_sub.trans (hUs p hp)) hu') hud heq ▸ hKp_sub hu')
      rw [← h1]
      refine MeasureTheory.setIntegral_congr_fun (hUopen p hp).measurableSet fun u hu => ?_
      have hqS := (c p hp).mapsTo_S (hUs p hp hu)
      have hqW : (c p hp).map u ∈ W p hp := by
        have : (c p hp).map u ∈ W p hp ∩ S.carrier := by rw [hWeq p hp]; exact ⟨u, hu, rfl⟩
        exact this.1
      simp only [ω_p, dif_pos hp, if_pos hqW, ω_tot, smul_eq_mul]
      set n : R2 → R3 := fun t => S.normal ((c p hp).map t)
      have hny_pos : 0 < dot3 y (n u) := hny p hp u hu
      have hunit : (dot3 r₁ (n u)) ^ 2 + (dot3 r₂ (n u)) ^ 2 + (dot3 y (n u)) ^ 2 = 1 := by
        have hx := det3_onb_expand hr1 hr2 hy h12 h1y h2y hdet (n u)
        have hnu : dot3 (n u) (n u) = 1 := S.normal_unit _ hqS
        conv_lhs at hnu => rw [hx]
        simp only [dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right,
          hr1, hr2, hy, h12, h1y, h2y, dot3_comm r₂ r₁, dot3_comm y r₁, dot3_comm y r₂] at hnu
        linarith
      have hny_sqrt : Real.sqrt (1 - ((πp u).1 ^ 2 + (πp u).2 ^ 2)) = dot3 y (n u) := by
        have heq : 1 - ((πp u).1 ^ 2 + (πp u).2 ^ 2) = (dot3 y (n u)) ^ 2 := by
          simp only [πp]; linarith
        rw [heq, Real.sqrt_sq hny_pos.le]
      have hpb_eq : pullback2 S S.normal sphereAreaForm ((c p hp).map u)
          (fderiv ℝ (c p hp).map u (1, 0)) (fderiv ℝ (c p hp).map u (0, 1)) =
          (fderiv ℝ πp u).det / dot3 y (n u) := by
        have hnd : HasFDerivAt n (fderiv ℝ n u) u :=
          ((normal_contDiffOn S (c p hp)).contDiffAt
            ((c p hp).isOpen_domain.mem_nhds (hUs p hp hu))).differentiableAt
            (by simp) |>.hasFDerivAt
        have hdm : ∀ z : R2, diffMap S S.normal ((c p hp).map u)
            (fderiv ℝ (c p hp).map u z) = fderiv ℝ n u z := by
          intro z; funext i
          rw [diffMap, extDeriv0_chart_eq S (normal_coord_isSmooth S i) (c p hp) (hUs p hp hu) z]
          have hpj : HasFDerivAt (fun t => n t i) _ u :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp u hnd
          rw [hpj.fderiv]; rfl
        have hdot_fd : ∀ (a : R3) (z : R2),
            fderiv ℝ (fun t => dot3 a (n t)) u z = dot3 a (fderiv ℝ n u z) := by
          intro a z
          have h0 :=
            ((ContinuousLinearMap.proj (R :=
            ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp u hnd).const_mul (a 0)
          have h1' :=
            ((ContinuousLinearMap.proj (R :=
            ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp u hnd).const_mul (a 1)
          have h2' :=
            ((ContinuousLinearMap.proj (R :=
            ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u hnd).const_mul (a 2)
          have hall : HasFDerivAt (fun t => dot3 a (n t)) _ u := (h0.add h1').add h2'
          rw [hall.fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, dot3]
        have hπcd := hπp_cd.contDiffAt ((c p hp).isOpen_domain.mem_nhds (hUs p hp hu))
        have hπfd := (hπcd.differentiableAt (by simp)).hasFDerivAt
        have hπ1 : ∀ z, (fderiv ℝ πp u z).1 = dot3 r₁ (fderiv ℝ n u z) := fun z => by
          have heq : fderiv ℝ
            (fun t => dot3 r₁ (n t)) u = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ πp u) :=
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp u hπfd).fderiv
          rw [← hdot_fd r₁ z, heq]; rfl
        have hπ2 : ∀ z, (fderiv ℝ πp u z).2 = dot3 r₂ (fderiv ℝ n u z) := fun z => by
          have heq : fderiv ℝ
            (fun t => dot3 r₂ (n t)) u = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ πp u) :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp u hπfd).fderiv
          rw [← hdot_fd r₂ z, heq]; rfl
        have hn_perp : ∀ z, dot3 (n u) (fderiv ℝ n u z) = 0 := by
          intro z
          have h0 : HasFDerivAt (fun t => dot3 (n t) (n t)) (0 : R2 →L[ℝ] ℝ) u := by
            have hev : (fun t => dot3 (n t) (n t)) =ᶠ[nhds u] fun _ => (1 : ℝ) := by
              filter_upwards [(c p hp).isOpen_domain.mem_nhds (hUs p hp hu)] with t ht
              exact S.normal_unit _ ((c p hp).mapsTo_S ht)
            exact (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hev
          have p0 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp u hnd
          have p1 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp u hnd
          have p2 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u hnd
          have hall : HasFDerivAt (fun t => dot3 (n t) (n t)) _ u :=
            ((p0.mul p0).add (p1.mul p1)).add (p2.mul p2)
          have heq0 := congr_arg (fun L : R2 →L[ℝ] ℝ => L z) (hall.unique h0)
          change (n u 0 * fderiv ℝ n u z 0 + n u 0 * fderiv ℝ n u z 0) +
                 (n u 1 * fderiv ℝ n u z 1 + n u 1 * fderiv ℝ n u z 1) +
                 (n u 2 * fderiv ℝ n u z 2 + n u 2 * fderiv ℝ n u z 2) = 0 at heq0
          simp only [dot3]; linarith
        have hdet_eq : (fderiv ℝ πp u).det =
            dot3 y (n u) * det3 (n u) (fderiv ℝ n u (1, 0)) (fderiv ℝ n u (0, 1)) := by
          rw [clm_R2_det_formula, hπ1, hπ2, hπ1, hπ2]
          exact det3_proj_ratio hy h1y h2y hdet (S.normal_unit _ hqS)
            (hn_perp (1, 0)) (hn_perp (0, 1))
        simp only [pullback2, sphereAreaForm, hdm]
        rw [hdet_eq, mul_div_cancel_left₀ _ hny_pos.ne']
      have hsgn_eq : sgnK * |(fderiv ℝ πp u).det| = (fderiv ℝ πp u).det := by
        by_cases hk : 0 < gaussCurvature S p
        · have hdpos : 0 < (fderiv ℝ πp u).det := (hsg p hp u hu).mp hk
          simp [sgnK, hk, abs_of_pos hdpos]
        · have hdneg : (fderiv ℝ πp u).det < 0 :=
            lt_of_le_of_ne (not_lt.mp (fun h => hk ((hsg p hp u hu).mpr h))) (hnz p hp u hu)
          simp [sgnK, hk, abs_of_neg hdneg]
      by_cases hlt : (πp u).1 ^ 2 + (πp u).2 ^ 2 < 2 * δ - δ ^ 2
      · simp only [gDisk, if_pos hlt, hny_sqrt, hpb_eq]
        rw [← mul_assoc, hsgn_eq]; ring
      · have hle_ny : dot3 y (n u) ≤ 1 - δ := by
          have hge : 2 * δ - δ ^ 2 ≤ (dot3 r₁ (n u)) ^ 2 + (dot3 r₂ (n u)) ^ 2 := not_lt.mp hlt
          nlinarith [hny_pos]
        simp only [gDisk, if_neg hlt, mul_zero]; rw [hρ0_le _ hle_ny, zero_mul]
    rw [hsubU, MeasureTheory.integral_const_mul]
    have him_eq : πp '' U p hp = e p hp '' U p hp := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, heπ p hp u hu⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (heπ p hp u hu).symm⟩
    have hinj : Set.InjOn πp (U p hp) := by
      intro u₁ hu₁ u₂ hu₂ heq
      apply (e p hp).injOn (hUe p hp hu₁) (hUe p hp hu₂)
      rwa [heπ p hp u₁ hu₁, heπ p hp u₂ hu₂]
    rw [← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
          (hUopen p hp).measurableSet
          (fun u hu =>
            let hc := hπp_cd.contDiffAt ((c p hp).isOpen_domain.mem_nhds (hUs p hp hu))
            (hc.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
          hinj gDisk]
    have hfull : ∫ x in πp '' U p hp, gDisk x = ∫ x : R2, gDisk x := by
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_cases hlt : x.1 ^ 2 + x.2 ^ 2 < 2 * δ - δ ^ 2
      · exfalso; apply hx; rw [him_eq]; apply hbl p hp
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
        simp only [Real.norm_eq_abs]
        have hrp := hrMax_lt_r p hp
        have hsq : rMax ^ 2 = 2 * δ - δ ^ 2 := Real.sq_sqrt h2d_pos.le
        constructor <;> nlinarith [sq_abs x.1, sq_abs x.2, sq_nonneg x.1, sq_nonneg x.2, hrMax_pos]
      · simp [gDisk, hlt]
    rw [hfull, disk_cap_integral_eq_four_pi_clean hδ0 hδ1 χ hχ_cd hχ0 hχ1, mul_comm]
  -- Sum over `tF`
  have hsum_ind : ∀ s : Finset R3, (∀ p ∈ s, p ∈ F) →
      IsSmooth2Form S (fun q v w => ∑ p ∈ s, ω_p p q v w) ∧
      surfaceIntegral S (fun q v w => ∑ p ∈ s, ω_p p q v w) =
        ∑ p ∈ s, surfaceIntegral S (ω_p p) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      have ha0 : IsSmooth2Form S (areaForm S) :=
        isSmooth2_congr S (hodge0_isSmooth2 S (isSmooth0_const S 1))
          (fun _ _ _ _ => by simp [hodge0])
      have hz := isSmooth2_smul S 0 ha0
      have heq : EqOn2 S (fun _ _ _ => (0 : ℝ)) (smul2 0 (areaForm S)) :=
        fun _ _ _ _ => by simp [smul2]
      refine ⟨isSmooth2_congr S hz (fun q hq v w => (heq q hq v w).symm), ?_⟩
      simp only [Finset.sum_empty]
      rw [surfaceIntegral_congr S (isSmooth2_congr S hz (fun q hq v w => (heq q hq v w).symm)) heq,
          surfaceIntegral_smul S 0 ha0, zero_mul]
    | @insert a s ha ih =>
      intro hs
      have haF : a ∈ F := hs a (Finset.mem_insert_self a s)
      have ⟨hsm_s, hint_s⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      have heq : EqOn2 S (fun q v w => ∑ p ∈ insert a s, ω_p p q v w)
          (add2 (ω_p a) (fun q v w => ∑ p ∈ s, ω_p p q v w)) := by
        intro q _ v w; simp [Finset.sum_insert ha, add2]
      have hsm_ins := isSmooth2_congr S (isSmooth2_add S (hω_p_sm a haF) hsm_s)
        (fun q hq v w => (heq q hq v w).symm)
      refine ⟨hsm_ins, ?_⟩
      rw [Finset.sum_insert ha, surfaceIntegral_congr S hsm_ins heq,
          surfaceIntegral_add S (hω_p_sm a haF) hsm_s, hint_s]
  have htot_eq : EqOn2 S ω_tot (fun q v w => ∑ p ∈ tF, ω_p p q v w) := by
    intro q hq v w
    by_cases hqU : q ∈ Uunion
    · simp only [Uunion, Set.mem_iUnion, exists_prop] at hqU
      rcases hqU with ⟨p₀, hp₀t, hqW⟩
      have hp₀F := (htF_mem p₀).mp hp₀t
      rw [dif_pos hp₀F] at hqW
      dsimp only
      rw [Finset.sum_eq_single p₀]
      · simp only [ω_p, dif_pos hp₀F, if_pos hqW]
      · intro p hpt hne
        have hpF := (htF_mem p).mp hpt
        have hnot : q ∉ W p hpF :=
          fun h => Set.disjoint_left.mp (hW_disj p hpF p₀ hp₀F hne) h hqW
        simp only [ω_p, dif_pos hpF, if_neg hnot]
      · intro hnot; exact (hnot hp₀t).elim
    · have hle : dot3 y (S.normal q) ≤ 1 - δ := by
        have := hd₁ q ⟨hq, hqU⟩
        have hδle : δ ≤ d₁ := min_le_left _ _
        linarith
      have h0 : ω_tot q v w = 0 := by simp [ω_tot, hρ0_le _ hle]
      rw [h0]; symm
      refine Finset.sum_eq_zero fun p hpt => ?_
      have hpF := (htF_mem p).mp hpt
      have hnot : q ∉ W p hpF := fun h => hqU (Set.mem_biUnion hpt (by rw [dif_pos hpF]; exact h))
      simp only [ω_p, dif_pos hpF, if_neg hnot]
  rw [surfaceIntegral_congr S hω_tot_sm htot_eq,
      (hsum_ind tF (fun p hp => (htF_mem p).mp hp)).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => hω_p_int p ((htF_mem p).mp hp)

/-! ### Section 6: Unit sphere `S²` non-vacuity, `τ(*x, *y, *z) = 4π/3`, and nontriviality -/

private lemma isSmooth0_sqrt_sub_sq {s : Set R2}
    (hs : ∀ u ∈ s, u.1 ^ 2 + u.2 ^ 2 < 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : R2 => Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2))) s := by
  intro u hu
  have hpos : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) := by linarith [hs u hu]
  have hpoly : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : R2 => 1 - (t.1 ^ 2 + t.2 ^ 2)) u :=
    contDiffAt_const.sub ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))
  exact (hpoly.sqrt hpos.ne').contDiffWithinAt

private noncomputable def hemiMap (k : Fin 3) (sgn : ℝ) (u : R2) : R3 :=
  fun i =>
    let s := Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2))
    match k, i with
    | 0, 0 => sgn * s
    | 0, 1 => sgn * u.1
    | 0, 2 => u.2
    | 1, 0 => u.2
    | 1, 1 => sgn * s
    | 1, 2 => sgn * u.1
    | 2, 0 => sgn * u.1
    | 2, 1 => u.2
    | 2, 2 => sgn * s

private def hemiProj (k : Fin 3) (sgn : ℝ) (p : R3) : R2 :=
  match k with
  | 0 => (sgn * p 1, p 2)
  | 1 => (sgn * p 2, p 0)
  | 2 => (sgn * p 0, p 1)

private lemma hemiMap_mem_of_pos {k : Fin 3} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {p : R3} (hp : dot3 p p = 1) (hpos : 0 < sgn * p k) :
    (hemiProj k sgn p).1 ^ 2 + (hemiProj k sgn p).2 ^ 2 < 1 ∧
      hemiMap k sgn (hemiProj k sgn p) = p := by
  have hs2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hpdot : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by simp only [dot3] at hp; linarith
  have hpk : 0 < (p k) ^ 2 := sq_pos_of_ne_zero fun hz => by simp [hz] at hpos
  constructor
  · rcases k with ⟨_ | _ | _ | _, hk⟩
    · simp only [hemiProj]; have : 0 < p 0 ^ 2 := hpk; nlinarith [hs2]
    · simp only [hemiProj]; have : 0 < p 1 ^ 2 := hpk; nlinarith [hs2]
    · simp only [hemiProj]; have : 0 < p 2 ^ 2 := hpk; nlinarith [hs2]
    · omega
  · fin_cases k
    · have hinner : 1 - ((sgn * p 1) ^ 2 + p 2 ^ 2) = (sgn * p 0) ^ 2 := by nlinarith [hs2, hpdot]
      have hsq : Real.sqrt (1 - ((sgn * p 1) ^ 2 + p 2 ^ 2)) = sgn * p 0 := by
        rw [hinner, Real.sqrt_sq (by simpa using hpos.le)]
      funext i; fin_cases i <;> simp [hemiMap, hemiProj, hsq, ← mul_assoc, hs2]
    · have hinner : 1 - ((sgn * p 2) ^ 2 + p 0 ^ 2) = (sgn * p 1) ^ 2 := by nlinarith [hs2, hpdot]
      have hsq : Real.sqrt (1 - ((sgn * p 2) ^ 2 + p 0 ^ 2)) = sgn * p 1 := by
        rw [hinner, Real.sqrt_sq (by simpa using hpos.le)]
      funext i; fin_cases i <;> simp [hemiMap, hemiProj, hsq, ← mul_assoc, hs2]
    · have hinner : 1 - ((sgn * p 0) ^ 2 + p 1 ^ 2) = (sgn * p 2) ^ 2 := by nlinarith [hs2, hpdot]
      have hsq : Real.sqrt (1 - ((sgn * p 0) ^ 2 + p 1 ^ 2)) = sgn * p 2 := by
        rw [hinner, Real.sqrt_sq (by simpa using hpos.le)]
      funext i; fin_cases i <;> simp [hemiMap, hemiProj, hsq, ← mul_assoc, hs2]

private noncomputable def hemiChart (k : Fin 3) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    OrientedChart {p : R3 | dot3 p p = 1} id :=
  let D : Set R2 := {u : R2 | u.1 ^ 2 + u.2 ^ 2 < 1}
  let sqf : R2 → ℝ := fun u => Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2))
  have hs2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hD_open : IsOpen D :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) sqf D := isSmooth0_sqrt_sub_sq (fun _ h => h)
  have hmap_cd : ContDiffOn ℝ (⊤ : ℕ∞) (hemiMap k sgn) D := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases k <;> fin_cases i <;>
      simp only [hemiMap] <;>
      first
      | exact contDiffOn_const.mul hsq_cd
      | exact contDiffOn_const.mul contDiffOn_fst
      | exact contDiffOn_snd
  have hleft : ∀ u, hemiProj k sgn (hemiMap k sgn u) = u := by
    intro u; fin_cases k <;> ext <;> simp [hemiProj, hemiMap, ← mul_assoc, hs2]
  have hfd_sq : ∀ u ∈ D,
      HasFDerivAt sqf
        ((-u.1 / sqf u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-u.2 / sqf u) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    intro u hu
    have hpos : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) := by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu]
    have hsp : 0 < sqf u := Real.sqrt_pos.mpr hpos
    have hfst : HasFDerivAt (fun t : R2 => t.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun t : R2 => t.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u := hasFDerivAt_snd
    have h1 : HasFDerivAt (fun t : R2 => t.1 ^ 2)
        ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
      have hm : HasFDerivAt (fun t : R2 => t.1 * t.1)
          (u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
        hfst.mul hfst
      have hsq : (fun t : R2 => t.1 * t.1) = (fun t : R2 => t.1 ^ 2) := by funext t; ring
      have hd : u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro w; change u.1 * w.1 + u.1 * w.1 = 2 * u.1 * w.1; ring
      rw [hsq, hd] at hm; exact hm
    have h2 : HasFDerivAt (fun t : R2 => t.2 ^ 2)
        ((2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
      have hm : HasFDerivAt (fun t : R2 => t.2 * t.2)
          (u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
        hsnd.mul hsnd
      have hsq : (fun t : R2 => t.2 * t.2) = (fun t : R2 => t.2 ^ 2) := by funext t; ring
      have hd : u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ =
          (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro w; change u.2 * w.2 + u.2 * w.2 = 2 * u.2 * w.2; ring
      rw [hsq, hd] at hm; exact hm
    have hin : HasFDerivAt (fun t : R2 => 1 - (t.1 ^ 2 + t.2 ^ 2))
        (-((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u := by
      have h := (hasFDerivAt_const (1 : ℝ) u).sub (h1.add h2)
      rwa [zero_sub] at h
    have hrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt u hin
    have hd_eq : (1 / (2 * Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)))) •
        (-((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (-u.1 / sqf u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u.2 / sqf u) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro w
      change (1 / (2 * sqf u)) * -((2 * u.1) * w.1 + (2 * u.2) * w.2) =
        (-u.1 / sqf u) * w.1 + (-u.2 / sqf u) * w.2
      field_simp [hsp.ne']; ring
    rw [hd_eq] at hrt
    exact hrt
  have hmap_deriv : ∀ u ∈ D, ∀ w : R2,
      fderiv ℝ (hemiMap k sgn) u w = fun i =>
        let ds := (-u.1 * w.1 - u.2 * w.2) / sqf u
        match k, i with
        | 0, 0 => sgn * ds
        | 0, 1 => sgn * w.1
        | 0, 2 => w.2
        | 1, 0 => w.2
        | 1, 1 => sgn * ds
        | 1, 2 => sgn * w.1
        | 2, 0 => sgn * w.1
        | 2, 1 => w.2
        | 2, 2 => sgn * ds := by
    intro u hu w
    have hfd : HasFDerivAt (hemiMap k sgn) (fderiv ℝ (hemiMap k sgn) u) u :=
      ((hmap_cd.contDiffAt (hD_open.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have hcoord : ∀ i : Fin 3, HasFDerivAt (fun t => hemiMap k sgn t i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (fderiv ℝ (hemiMap k sgn) u)) u :=
      fun i => (ContinuousLinearMap.proj (R :=
        ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp u hfd
    funext i
    have hsqd := (hfd_sq u hu).const_mul sgn
    have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul sgn
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)
    have get_sq : ∀ j : Fin 3, (fun t => hemiMap k sgn t j) = (fun t => sgn * sqf t) →
        fderiv ℝ (hemiMap k sgn) u w j = sgn * ((-u.1 * w.1 - u.2 * w.2) / sqf u) := by
      intro j hj
      have hc := hcoord j; rw [hj] at hc
      have h := congr_arg (fun L : R2 →L[ℝ] ℝ => L w) (hc.unique hsqd)
      change fderiv ℝ (hemiMap k sgn) u w j =
        sgn * ((-u.1 / sqf u) * w.1 + (-u.2 / sqf u) * w.2) at h
      rw [h]; ring
    have get_f1 : ∀ j : Fin 3, (fun t => hemiMap k sgn t j) = (fun t => sgn * t.1) →
        fderiv ℝ (hemiMap k sgn) u w j = sgn * w.1 := by
      intro j hj
      have hc := hcoord j; rw [hj] at hc
      have h := congr_arg (fun L : R2 →L[ℝ] ℝ => L w) (hc.unique hfst)
      exact h
    have get_f2 : ∀ j : Fin 3, (fun t => hemiMap k sgn t j) = (fun t => t.2) →
        fderiv ℝ (hemiMap k sgn) u w j = w.2 := by
      intro j hj
      have hc := hcoord j; rw [hj] at hc
      have h := congr_arg (fun L : R2 →L[ℝ] ℝ => L w) (hc.unique hsnd)
      exact h
    fin_cases k <;> fin_cases i
    · exact get_sq 0 rfl
    · exact get_f1 1 rfl
    · exact get_f2 2 rfl
    · exact get_f2 0 rfl
    · exact get_sq 1 rfl
    · exact get_f1 2 rfl
    · exact get_f1 0 rfl
    · exact get_f2 1 rfl
    · exact get_sq 2 rfl
  { domain := D
    isOpen_domain := hD_open
    map := hemiMap k sgn
    contDiff_map := hmap_cd
    mapsTo_S := by
      intro u hu
      have hnn : 0 ≤ 1 - (u.1 ^ 2 + u.2 ^ 2) := by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu]
      have hsq : sqf u * sqf u = 1 - (u.1 ^ 2 + u.2 ^ 2) := Real.mul_self_sqrt hnn
      fin_cases k <;>
      · simp only [Set.mem_ofPred_eq, dot3, hemiMap]
        linear_combination (sqf u * sqf u + u.1 ^ 2) * hs2 + hsq
    injOn := fun u _ v _ heq => by
      have := congr_arg (hemiProj k sgn) heq
      rwa [hleft, hleft] at this
    isOpen_image := by
      let W : Set R3 := {p : R3 | 0 < sgn * p k}
      have hWopen : IsOpen W :=
        isOpen_lt continuous_const (continuous_const.mul (continuous_apply k))
      have heq : {p : {q : R3 | dot3 q q = 1} | p.1 ∈ hemiMap k sgn '' D} = Subtype.val ⁻¹' W := by
        ext ⟨p, hp⟩
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, W]
        constructor
        · rintro ⟨u, hu, heq⟩
          have hpos : 0 < sqf u :=
            Real.sqrt_pos.mpr (by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu])
          rw [← heq]
          fin_cases k <;> simp only [hemiMap] <;> rw [← mul_assoc, hs2, one_mul] <;> exact hpos
        · intro hpos
          rcases hemiMap_mem_of_pos hsgn hp hpos with ⟨hmem, hmap_eq⟩
          exact ⟨hemiProj k sgn p, hmem, hmap_eq⟩
      rw [heq]
      exact hWopen.preimage continuous_subtype_val
    inv_cont := by
      intro u _ ε hε
      refine ⟨ε, hε, fun v _ hv => ?_⟩
      rw [← hleft u, ← hleft v]
      have hcoord_le : ∀ i : Fin 3, |hemiMap k sgn v i - hemiMap k sgn u i| < ε := fun i =>
        lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs]
            using norm_le_pi_norm (hemiMap k sgn v - hemiMap k sgn u) i) hv
      have habs_s : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rw [Prod.norm_def, max_lt_iff]
      fin_cases k <;>
      · simp only [hemiProj, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        constructor
        · rw [← mul_sub, abs_mul, habs_s, one_mul]; exact hcoord_le _
        · exact hcoord_le _
    normal_perp_e1 := by
      intro u hu
      have hsp : sqf u ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu])).ne'
      rw [hmap_deriv u hu (1, 0)]
      fin_cases k <;> (simp only [id, dot3, hemiMap]; change _ = 0; field_simp [hsp]; ring)
    normal_perp_e2 := by
      intro u hu
      have hsp : sqf u ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu])).ne'
      rw [hmap_deriv u hu (0, 1)]
      have hdef : Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)) = sqf u := rfl
      fin_cases k <;>
      · simp only [id, dot3, hemiMap]
        rw [hdef]
        field_simp [hsp]
        linear_combination -u.2 * hs2
    det_pos := by
      intro u hu
      have hpos : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) := by linarith [show u.1 ^ 2 + u.2 ^ 2 < 1 from hu]
      have hsp : 0 < sqf u := Real.sqrt_pos.mpr hpos
      have hsq : sqf u * sqf u = 1 - (u.1 ^ 2 + u.2 ^ 2) := Real.mul_self_sqrt hpos.le
      rw [hmap_deriv u hu (1, 0), hmap_deriv u hu (0, 1)]
      fin_cases k <;>
      · simp only [id, det3, dot3, cross3, hemiMap]
        refine lt_of_lt_of_eq (inv_pos.mpr hsp) (Eq.symm ?_)
        field_simp [hsp.ne']
        linear_combination (sqf u ^ 2 + u.1 ^ 2 + u.2 ^ 2) * hs2 + hsq }

private noncomputable def unitSphereSurface : ClosedOrientedSurface where
  carrier := {p : R3 | dot3 p p = 1}
  isCompact := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hcont : Continuous (fun p : R3 => dot3 p p) := by
        simp only [dot3]
        exact (((continuous_apply 0).mul (continuous_apply 0)).add
               ((continuous_apply 1).mul (continuous_apply 1))).add
               ((continuous_apply 2).mul (continuous_apply 2))
      exact isClosed_eq hcont continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall (0 : R3)]
      refine ⟨1, fun p hp => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
        have hd : dot3 p p = 1 := hp; simp only [dot3] at hd; linarith
      rw [Real.norm_eq_abs]
      have hsq : p i ^ 2 ≤ 1 := by
        fin_cases i
        · change p 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
        · change p 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
        · change p 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
      nlinarith [sq_abs (p i), abs_nonneg (p i)]
  normal := id
  normal_unit := fun _ hp => hp
  has_chart := by
    intro p hp
    have hdot : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      have hd : dot3 p p = 1 := hp; simp only [dot3] at hd; linarith
    have hex : ∃ k : Fin 3, p k ≠ 0 := by
      by_contra hall
      have h0 : p 0 = 0 := by by_contra h; exact hall ⟨0, h⟩
      have h1 : p 1 = 0 := by by_contra h; exact hall ⟨1, h⟩
      have h2 : p 2 = 0 := by by_contra h; exact hall ⟨2, h⟩
      nlinarith
    rcases hex with ⟨k, hpk⟩
    rcases lt_or_gt_of_ne hpk with hneg | hpos
    · rcases hemiMap_mem_of_pos (k := k) (Or.inr rfl) hp (by linarith) with ⟨hmem, heq⟩
      refine ⟨hemiChart k (-1) (Or.inr rfl), hemiProj k (-1) p, ?_, heq⟩
      exact hmem
    · rcases hemiMap_mem_of_pos (k := k) (Or.inl rfl) hp (by linarith) with ⟨hmem, heq⟩
      refine ⟨hemiChart k 1 (Or.inl rfl), hemiProj k 1 p, ?_, heq⟩
      exact hmem

private lemma not_isHochschild2Coboundary_of_alt_ne_zero (S : ClosedOrientedSurface)
    {α β γ : R3 → R3 → R3 → ℝ}
    (hα : IsSmooth2Form S α) (hβ : IsSmooth2Form S β) (hγ : IsSmooth2Form S γ)
    (hne : tau S α β γ ≠ 0) :
    ¬ IsHochschild2Coboundary S (tau S) := by
  rintro ⟨ψ, hψ_cong, hψ_eq⟩
  have hcyc : ∀ a b c, IsSmooth2Form S a → IsSmooth2Form S b → IsSmooth2Form S c →
      tau S b c a = tau S a b c := (tau_isCyclic2Cocycle S).2.2.2.2.2.2.2.1
  have hswap : ∀ a b c, IsSmooth2Form S a → IsSmooth2Form S b → IsSmooth2Form S c →
      tau S a c b = -tau S a b c := by
    intro a b c ha hb hc
    rw [tau_eq_connesCocycle_hodge2 S ha hc hb, tau_eq_connesCocycle_hodge2 S ha hb hc]
    exact connesCocycle_swap23 S (hodge2_isSmooth0 S ha) (hodge2_isSmooth0 S hb)
      (hodge2_isSmooth0 S hc)
  have hm_sm : ∀ a b, IsSmooth2Form S a → IsSmooth2Form S b → IsSmooth2Form S (mul2 S a b) :=
    fun a b ha hb => hodge0_isSmooth2 S
      (fun c => (hodge2_isSmooth0 S ha c).mul (hodge2_isSmooth0 S hb c))
  have hm_comm : ∀ a b, EqOn2 S (mul2 S a b) (mul2 S b a) := fun a b p _ v w => by
    simp only [mul2, hodge0, areaForm]; ring
  have e1 := hψ_eq α β γ hα hβ hγ
  have e2 := hψ_eq β γ α hβ hγ hα
  have e3 := hψ_eq γ α β hγ hα hβ
  have e4 := hψ_eq β α γ hβ hα hγ
  have e5 := hψ_eq α γ β hα hγ hβ
  have e6 := hψ_eq γ β α hγ hβ hα
  have c_ab : ψ (mul2 S β α) γ = ψ (mul2 S α β) γ :=
    hψ_cong _ _ _ _ (hm_sm β α hβ hα) hγ (hm_comm β α) (fun _ _ _ _ => rfl)
  have c_bc : ψ (mul2 S γ β) α = ψ (mul2 S β γ) α :=
    hψ_cong _ _ _ _ (hm_sm γ β hγ hβ) hα (hm_comm γ β) (fun _ _ _ _ => rfl)
  have c_ca : ψ (mul2 S α γ) β = ψ (mul2 S γ α) β :=
    hψ_cong _ _ _ _ (hm_sm α γ hα hγ) hβ (hm_comm α γ) (fun _ _ _ _ => rfl)
  have r_ab : ψ γ (mul2 S β α) = ψ γ (mul2 S α β) :=
    hψ_cong _ _ _ _ hγ (hm_sm β α hβ hα) (fun _ _ _ _ => rfl) (hm_comm β α)
  have r_bc : ψ α (mul2 S γ β) = ψ α (mul2 S β γ) :=
    hψ_cong _ _ _ _ hα (hm_sm γ β hγ hβ) (fun _ _ _ _ => rfl) (hm_comm γ β)
  have r_ca : ψ β (mul2 S α γ) = ψ β (mul2 S γ α) :=
    hψ_cong _ _ _ _ hβ (hm_sm α γ hα hγ) (fun _ _ _ _ => rfl) (hm_comm α γ)
  have t2 : tau S β γ α = tau S α β γ := hcyc α β γ hα hβ hγ
  have t3 : tau S γ α β = tau S α β γ := (hcyc β γ α hβ hγ hα).trans t2
  have t5 : tau S α γ β = -tau S α β γ := hswap α β γ hα hβ hγ
  have t6 : tau S γ β α = -tau S α β γ := by rw [hswap γ α β hγ hα hβ, t3]
  have t4 : tau S β α γ = -tau S α β γ := by rw [← hcyc β α γ hβ hα hγ, t5]
  have hsum : tau S α β γ + tau S β γ α + tau S γ α β -
      tau S β α γ - tau S α γ β - tau S γ β α = 0 := by
    rw [e1, e2, e3, e4, e5, e6, c_ab, c_bc, c_ca, r_ab, r_bc, r_ca]; ring
  rw [t2, t3, t4, t5, t6] at hsum
  exact hne (by linarith)

private lemma unitSphere_tau_val :
    tau unitSphereSurface (hodge0 unitSphereSurface (fun p => p 0))
      (hodge0 unitSphereSurface (fun p => p 1))
      (hodge0 unitSphereSurface (fun p => p 2)) = 4 * Real.pi / 3 := by
  have hK1 : ∀ p ∈ unitSphereSurface.carrier, gaussCurvature unitSphereSurface p = 1 := by
    intro p hp
    rcases unitSphereSurface.has_chart p hp with ⟨c, u, hu, rfl⟩
    have h := gaussCurvature_chart_eq unitSphereSurface c hu
    have hid : (fun t => unitSphereSurface.normal (c.map t)) = c.map := rfl
    rw [hid] at h
    have hpos := (c.det_pos u hu).ne'
    exact mul_right_cancel₀ hpos (by linarith)
  have hreg : IsRegularGaussValue unitSphereSurface (eb 2) :=
    ⟨by simp [dot3, eb], fun p hp _ => by rw [hK1 p hp]; exact one_ne_zero⟩
  have hdeg := (gauss_degree_formula unitSphereSurface hreg).2
  have hdeg1 : gaussDegree unitSphereSurface (eb 2) = 1 := by
    let p₀ : {p : R3 // p ∈ unitSphereSurface.carrier ∧ unitSphereSurface.normal p = eb 2} :=
      ⟨eb 2, by simp [unitSphereSurface, dot3, eb], rfl⟩
    let huniq : Unique {p : R3 // p ∈ unitSphereSurface.carrier ∧
        unitSphereSurface.normal p = eb 2} :=
      { default := p₀
        uniq := fun q => Subtype.ext q.2.2 }
    have hft : Fintype {p : R3 // p ∈ unitSphereSurface.carrier ∧
        unitSphereSurface.normal p = eb 2} := @Unique.fintype _ huniq
    rw [gaussDegree, @finsum_eq_sum_of_fintype _ _ _ hft,
        @Finset.univ_unique _ hft huniq, Finset.sum_singleton]
    have h : gaussCurvature unitSphereSurface p₀.1 = 1 :=
      hK1 (eb 2) (by simp [unitSphereSurface, dot3, eb])
    change (if 0 < gaussCurvature unitSphereSurface p₀.1 then (1 : ℤ) else -1) = 1
    rw [h]; norm_num
  have hthird := (tau_gauss_eq_thirds unitSphereSurface).2
  rw [hdeg, hdeg1] at hthird
  change tau unitSphereSurface (hodge0 unitSphereSurface (fun p => p 0))
    (hodge0 unitSphereSurface (fun p => p 1))
    (hodge0 unitSphereSurface (fun p => p 2)) =
    1 / 3 * (4 * Real.pi * ((1 : ℤ) : ℝ)) at hthird
  push_cast at hthird
  linarith

private lemma unitSphere_tau_and_nontriv :
    ∃ S : ClosedOrientedSurface,
      S.carrier = {p : R3 | dot3 p p = 1} ∧
      (∀ p ∈ S.carrier, S.normal p = p) ∧
      tau S (hodge0 S (fun p => p 0)) (hodge0 S (fun p => p 1)) (hodge0 S (fun p => p 2)) =
        4 * Real.pi / 3 ∧
      ¬ IsHochschild2Coboundary S (tau S) := by
  refine ⟨unitSphereSurface, rfl, fun _ _ => rfl, unitSphere_tau_val, ?_⟩
  have hne : tau unitSphereSurface (hodge0 unitSphereSurface (fun p => p 0))
      (hodge0 unitSphereSurface (fun p => p 1))
      (hodge0 unitSphereSurface (fun p => p 2)) ≠ 0 := by
    rw [unitSphere_tau_val]; positivity
  exact not_isHochschild2Coboundary_of_alt_ne_zero unitSphereSurface
    (hodge0_isSmooth2 unitSphereSurface (normal_coord_isSmooth unitSphereSurface 0))
    (hodge0_isSmooth2 unitSphereSurface (normal_coord_isSmooth unitSphereSurface 1))
    (hodge0_isSmooth2 unitSphereSurface (normal_coord_isSmooth unitSphereSurface 2))
    hne

private lemma main_proved :
    (∀ (S : ClosedOrientedSurface) (ω : R3 → R3 → R3 → ℝ),
      IsSmooth2Form S ω → ∃! I : ℝ, IsSurfaceIntegral S ω I) ∧
    (∀ (S : ClosedOrientedSurface) (f : R3 → ℝ),
      IsSmooth0Form S f →
        IsSmooth2Form S (hodge0 S f) ∧ EqOn0 S (hodge2 S (hodge0 S f)) f) ∧
    (∀ (S : ClosedOrientedSurface) (α : R3 → R3 → R3 → ℝ),
      IsSmooth2Form S α →
        IsSmooth0Form S (hodge2 S α) ∧ EqOn2 S (hodge0 S (hodge2 S α)) α) ∧
    (∀ (S : ClosedOrientedSurface) (f g h : R3 → ℝ),
      IsSmooth0Form S f → IsSmooth0Form S g → IsSmooth0Form S h →
        tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) = connesCocycle S f g h) ∧
    (∀ (S : ClosedOrientedSurface), IsCyclic2Cocycle S (tau S)) ∧
    (∀ (S : ClosedOrientedSurface),
      let f : R3 → ℝ := fun p => S.normal p 0
      let g : R3 → ℝ := fun p => S.normal p 1
      let h : R3 → ℝ := fun p => S.normal p 2
      IsSmooth0Form S f ∧ IsSmooth0Form S g ∧ IsSmooth0Form S h ∧
      tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
        (1 / 3 : ℝ) * surfaceIntegral S (fun p v w => gaussCurvature S p * areaForm S p v w) ∧
      tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
        (1 / 3 : ℝ) * surfaceIntegral S (pullback2 S S.normal sphereAreaForm) ∧
      ∀ y : R3, IsRegularGaussValue S y →
        Set.Finite {p : R3 | p ∈ S.carrier ∧ S.normal p = y} ∧
        tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
          (4 * Real.pi / 3 : ℝ) * (gaussDegree S y : ℝ)) ∧
    (∃ S : ClosedOrientedSurface,
      S.carrier = {p : R3 | dot3 p p = 1} ∧
      (∀ p ∈ S.carrier, S.normal p = p) ∧
      tau S (hodge0 S (fun p => p 0)) (hodge0 S (fun p => p 1)) (hodge0 S (fun p => p 2)) =
        4 * Real.pi / 3 ∧
      ¬ IsHochschild2Coboundary S (tau S)) := by
  refine ⟨fun S _ hω => existsUnique_isSurfaceIntegral S hω,
    fun S f hf => ⟨hodge0_isSmooth2 S hf, fun _ hp => hodge2_hodge0_id S f hp⟩,
    fun S _ hα => ⟨hodge2_isSmooth0 S hα, hodge0_hodge2_id S hα⟩,
    fun S _ _ _ hf hg hh => tau_hodge0_eq_connesCocycle S hf hg hh,
    fun S => tau_isCyclic2Cocycle S,
    fun S => ?_,
    unitSphere_tau_and_nontriv⟩
  refine ⟨normal_coord_isSmooth S 0, normal_coord_isSmooth S 1, normal_coord_isSmooth S 2,
    (tau_gauss_eq_thirds S).1, (tau_gauss_eq_thirds S).2, fun y hreg => ?_⟩
  rcases gauss_degree_formula S hreg with ⟨hfin, hdeg⟩
  refine ⟨hfin, ?_⟩
  have hth := (tau_gauss_eq_thirds S).2
  linarith

end OMA.S_mo_313259

theorem OMA.solution : type_of% @OMA.S_mo_313259.main :=
  OMA.S_mo_313259.main_proved
