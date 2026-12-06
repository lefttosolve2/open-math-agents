import OMAStatements.S_mo_368113
import Mathlib

/-!
# Proof of MathOverflow 368113 (Coarse moduli space morphism and homeomorphism for `ℙ(a, b)`)

Given `a, b > 0`, let `g = gcd(a, b)`, `m = b / g`, `n = a / g`, so `a * m = b * n` and
`gcd(n, m) = 1`. We verify that `coordMorphism m n : (x, y) ↦ [x^m : y^n]` solves all parts:

1. **Topological homeomorphism & universal property**:
   - `P1 = WeightedP1 1 1` is Hausdorff (`T2Space`) via the continuous `ℂˣ`-invariant Hermitian
     rank-1 projector embedding `(x, y) ↦ (‖x‖² + ‖y‖²)⁻¹ (v ⊗ v*)` into `Fin 2 → Fin 2 → ℂ`.
   - `WeightedP1 a b` is compact (`CompactSpace`) because the intermediate value theorem scales
     every nonzero `(x, y)` into the compact unit sphere `Metric.sphere (0 : ℂ × ℂ) 1`.
   - Using Bézout's identity for `gcd(n, m) = 1` and complex `k`-th roots (`cpowInv`),
     `coordMorphism m n` descends to a continuous bijection `WeightedP1 a b → P1`, hence a
     homeomorphism `φ : WeightedP1 a b ≃ₜ P1`, giving the universal factorization property.

2. **Algebraic coarse moduli isomorphisms on `D(X₀), D(X₁), D(X₀ X₁)`**:
   - All three localizations `Localization.Away X0`, `Localization.Away X1`, and
     `Localization.Away (X0 * X1)` inject into the Laurent polynomial ring
     `L := AddMonoidAlgebra ℂ (ℤ × ℤ)`, intertwining `locAction` with weight scaling
     `(i, j) ↦ (u : ℂ) ^ (a * i + b * j)`.
   - Evaluating at `u = 2` forces every monomial `(i, j)` of an invariant function to satisfy
     `a * i + b * j = 0`, proving `ℂ[t₀] ≃ₐ[ℂ] invSubalgebra(D(X₀))`,
     `ℂ[t₁] ≃ₐ[ℂ] invSubalgebra(D(X₁))`, and `ℂ[t₀, t₀⁻¹] ≃ₐ[ℂ] invSubalgebra(D(X₀ X₁))`.
-/

namespace OMA.P_mo_368113

open OMA.S_mo_368113

/-! ### Complex root helper -/

private noncomputable def cpowInv (k : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / k)

private lemma cpowInv_pow {k : ℕ} (hk : 0 < k) (z : ℂ) : (cpowInv k z) ^ k = z := by
  by_cases hz : z = 0
  · subst hz
    simp [cpowInv, hk.ne']
  · simp only [cpowInv, hz, ↓reduceIte]
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [mul_div_cancel₀ _ hk0, Complex.exp_log hz]

private lemma cpowInv_ne_zero {k : ℕ} {z : ℂ} (hz : z ≠ 0) : cpowInv k z ≠ 0 := by
  simp only [cpowInv, hz, ↓reduceIte]
  exact Complex.exp_ne_zero _

/-! ### Part 1: `P1` is T2, `WeightedP1 a b` is compact, and `WeightedP1 a b ≃ₜ P1` -/

private noncomputable def projMat (p : PuncturedC2) : Fin 2 → Fin 2 → ℂ :=
  fun i j =>
    let x := p.1.1
    let y := p.1.2
    let denom : ℂ := ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)
    let v : Fin 2 → ℂ := fun t => if t = 0 then x else y
    denom⁻¹ * (v i * star (v j))

private lemma normSq_pos_of_punctured (p : PuncturedC2) :
    0 < ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := by
  by_contra h
  push Not at h
  have h1 : ‖p.1.1‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖p.1.2‖]
  have h2 : ‖p.1.2‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖p.1.1‖]
  have hx : p.1.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p.1.1])
  have hy : p.1.2 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p.1.2])
  exact p.2 (Prod.ext hx hy)

private lemma projMat_continuous : Continuous projMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hden : Continuous fun p : PuncturedC2 => ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    exact ((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).pow 2).add
      ((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).pow 2)
  have hne : ∀ p : PuncturedC2, ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun p =>
    Complex.ofReal_ne_zero.mpr (normSq_pos_of_punctured p).ne'
  have hv : ∀ t : Fin 2, Continuous fun p : PuncturedC2 => if t = 0 then p.1.1 else p.1.2 := by
    intro t
    fin_cases t
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  exact (hden.inv₀ hne).mul ((hv i).mul ((hv j).star))

private lemma projMat_invariant (u : ℂˣ) (p : PuncturedC2) :
    projMat (cAction 1 1 u p) = projMat p := by
  ext i j
  simp only [projMat, cAction, pow_one]
  set x := p.1.1
  set y := p.1.2
  set c : ℂ := (u : ℂ)
  have hc0 : c ≠ 0 := u.ne_zero
  have hcnorm1 : (‖c‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
  have hden : ((‖c * x‖ ^ 2 + ‖c * y‖ ^ 2 : ℝ) : ℂ) =
      (‖c‖ : ℂ) ^ 2 * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [norm_mul, mul_pow]
    push_cast
    ring
  have hmul : ∀ z w : ℂ, (c * z) * star (c * w) = (‖c‖ : ℂ) ^ 2 * (z * star w) := by
    intro z w
    have hcs : c * star c = (‖c‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc
      (c * z) * star (c * w) = (c * star c) * (z * star w) := by
        rw [star_mul]
        ring
      _ = (‖c‖ : ℂ) ^ 2 * (z * star w) := by rw [hcs]
  have hmain : ∀ a1 a2 : ℂ,
      ((‖c * x‖ ^ 2 + ‖c * y‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((c * a1) * star (c * a2)) =
        ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * (a1 * star a2) := by
    intro a1 a2
    rw [hden, mul_inv, hmul]
    field_simp [hcnorm1]
  fin_cases i <;> fin_cases j <;>
    exact hmain _ _

private lemma projMat_injective (p q : PuncturedC2) (h : projMat p = projMat q) :
    orbitSetoid 1 1 p q := by
  let vp : Fin 2 → ℂ := fun t => if t = 0 then p.1.1 else p.1.2
  let vq : Fin 2 → ℂ := fun t => if t = 0 then q.1.1 else q.1.2
  let dp : ℂ := ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)
  let dq : ℂ := ((‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 : ℝ) : ℂ)
  have hdp : dp ≠ 0 := Complex.ofReal_ne_zero.mpr (normSq_pos_of_punctured p).ne'
  have star_mul_self : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum_p : ∑ j : Fin 2, star (vp j) * vp j = dp := by
    rw [Fin.sum_univ_two]
    have h0 : star (vp 0) * vp 0 = ((‖p.1.1‖ ^ 2 : ℝ) : ℂ) := star_mul_self p.1.1
    have h1 : star (vp 1) * vp 1 = ((‖p.1.2‖ ^ 2 : ℝ) : ℂ) := star_mul_self p.1.2
    rw [h0, h1]
    dsimp [dp]
    push_cast
    rfl
  let c : ℂ := dq⁻¹ * ∑ j : Fin 2, star (vq j) * vp j
  have hvp_eq : ∀ i : Fin 2, vp i = c * vq i := by
    intro i
    have hi : ∑ j : Fin 2, projMat p i j * vp j = ∑ j : Fin 2, projMat q i j * vp j :=
      Finset.sum_congr rfl fun j _ => by rw [congrFun (congrFun h i) j]
    have lhs : ∑ j : Fin 2, projMat p i j * vp j = vp i := by
      calc
        ∑ j : Fin 2, dp⁻¹ * (vp i * star (vp j)) * vp j
            = dp⁻¹ * vp i * ∑ j : Fin 2, star (vp j) * vp j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = dp⁻¹ * vp i * dp := by rw [hsum_p]
        _ = vp i := by field_simp [hdp]
    have rhs : ∑ j : Fin 2, projMat q i j * vp j = c * vq i := by
      calc
        ∑ j : Fin 2, dq⁻¹ * (vq i * star (vq j)) * vp j
            = (dq⁻¹ * ∑ j : Fin 2, star (vq j) * vp j) * vq i := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = c * vq i := rfl
    rw [lhs, rhs] at hi
    exact hi
  have hc0 : c ≠ 0 := by
    intro hc
    apply p.2
    have hx := hvp_eq 0
    have hy := hvp_eq 1
    simp [vp, hc] at hx hy
    exact Prod.ext hx hy
  refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), Subtype.ext ?_⟩
  ext
  · have hx := hvp_eq 0
    simp only [vp, vq, ↓reduceIte] at hx
    simp only [cAction, pow_one, Units.val_mk0]
    rw [hx]
    field_simp [hc0]
  · have hy := hvp_eq 1
    simp only [vp, vq, one_ne_zero, ↓reduceIte] at hy
    simp only [cAction, pow_one, Units.val_mk0]
    rw [hy]
    field_simp [hc0]

private lemma t2Space_P1 : T2Space P1 := by
  let f : P1 → (Fin 2 → Fin 2 → ℂ) :=
    Quotient.lift projMat fun p q ⟨u, hu⟩ => hu ▸ (projMat_invariant u p).symm
  have hf_cont : Continuous f := projMat_continuous.quotient_lift _
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun p q h => Quotient.sound (projMat_injective p q h)) hxy
  refine ⟨fun {x y} hne => ?_⟩
  rcases t2_separation (fun heq => hne (hf_inj heq)) with ⟨U, V, hU, hV, hx, hy, hUV⟩
  exact ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage hf_cont, hV.preimage hf_cont, hx, hy, hUV.preimage f⟩

private lemma compactSpace_weightedP1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CompactSpace (WeightedP1 a b) := by
  let S : Set (ℂ × ℂ) := Metric.sphere (0 : ℂ × ℂ) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : ℂ × ℂ) 1
  have hS_ne : ∀ z ∈ S, z ≠ (0, 0) := by
    intro z hz h0
    simp only [S, Metric.mem_sphere, dist_zero_right, h0] at hz
    norm_num at hz
  let incl : S → WeightedP1 a b := fun z =>
    Quotient.mk (orbitSetoid a b) ⟨z.1, hS_ne z.1 z.2⟩
  have hincl_cont : Continuous incl :=
    continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have h_univ : Set.range incl = Set.univ := by
    ext q
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine Quotient.inductionOn q fun p => ?_
    let x := p.1.1
    let y := p.1.2
    let φ : ℝ → ℝ := fun r => max (r ^ a * ‖x‖) (r ^ b * ‖y‖)
    have hφ_cont : Continuous φ :=
      ((continuous_pow a).mul continuous_const).max ((continuous_pow b).mul continuous_const)
    have hφ0 : φ 0 = 0 := by simp [φ, ha.ne', hb.ne']
    let M : ℝ := max 1 (max ‖x‖⁻¹ ‖y‖⁻¹)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : 0 ≤ M := le_trans zero_le_one hM1
    have hMa : M ≤ M ^ a := le_self_pow₀ hM1 ha.ne'
    have hMb : M ≤ M ^ b := le_self_pow₀ hM1 hb.ne'
    have hφM : 1 ≤ φ M := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => p.2 (Prod.ext hx hy)
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hMy : ‖y‖⁻¹ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        have h1 : 1 ≤ M * ‖y‖ := (inv_le_iff_one_le_mul₀ hyn).mp hMy
        have h2 : M * ‖y‖ ≤ M ^ b * ‖y‖ := mul_le_mul_of_nonneg_right hMb (norm_nonneg y)
        exact le_trans h1 (le_trans h2 (le_max_right _ _))
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hMx : ‖x‖⁻¹ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have h1 : 1 ≤ M * ‖x‖ := (inv_le_iff_one_le_mul₀ hxn).mp hMx
        have h2 : M * ‖x‖ ≤ M ^ a * ‖x‖ := mul_le_mul_of_nonneg_right hMa (norm_nonneg x)
        exact le_trans h1 (le_trans h2 (le_max_left _ _))
    have h1mem : (1 : ℝ) ∈ Set.Icc (φ 0) (φ M) := ⟨by rw [hφ0]; norm_num, hφM⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hM0 hφ_cont.continuousOn h1mem
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0, hφ0] at hr_eq
      norm_num at hr_eq
    have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 hr_ne.symm
    let u : ℂˣ := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr_ne)
    let z : PuncturedC2 := cAction a b u p
    have hzS : z.1 ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, Prod.norm_def, z, cAction, u,
        Units.val_mk0, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_eq
    refine ⟨⟨z.1, hzS⟩, ?_⟩
    symm
    exact Quotient.sound ⟨u, rfl⟩
  have hcomp_univ : IsCompact (Set.univ : Set (WeightedP1 a b)) := by
    rw [← h_univ]
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
    exact isCompact_range hincl_cont
  exact ⟨hcomp_univ⟩

private lemma coordMorphism_continuous (m n : ℕ) :
    Continuous (coordMorphism m n) := by
  refine continuous_quotient_mk'.comp ?_
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_fst.comp continuous_subtype_val).pow m).prodMk
    ((continuous_snd.comp continuous_subtype_val).pow n)

/-! ### Part 2: Embedding `D(X₀), D(X₁), D(X₀ X₁)` into `ℂ[x±, y±]` -/

private lemma polyAction_X0 (a b : ℕ) (u : ℂˣ) :
    polyAction a b u X0 = (u : ℂ) ^ a • X0 := by
  simp [polyAction, X0]

private lemma polyAction_X1 (a b : ℕ) (u : ℂˣ) :
    polyAction a b u X1 = (u : ℂ) ^ b • X1 := by
  simp [polyAction, X1]

private lemma polyAction_X0_mul_X1 (a b : ℕ) (u : ℂˣ) :
    polyAction a b u (X0 * X1) = ((u : ℂ) ^ a * (u : ℂ) ^ b) • (X0 * X1) := by
  rw [map_mul, polyAction_X0, polyAction_X1, smul_mul_smul_comm]

private lemma isUnit_polyAction_X0 (a b : ℕ) (u : ℂˣ) :
    IsUnit (algebraMap CAlg (Localization.Away X0) (polyAction a b u X0)) := by
  rw [polyAction_X0, Algebra.smul_def, map_mul]
  exact ((Units.map (algebraMap ℂ (Localization.Away X0)).toMonoidHom (u ^ a)).isUnit).mul
    (IsLocalization.Away.algebraMap_isUnit X0)

private lemma isUnit_polyAction_X1 (a b : ℕ) (u : ℂˣ) :
    IsUnit (algebraMap CAlg (Localization.Away X1) (polyAction a b u X1)) := by
  rw [polyAction_X1, Algebra.smul_def, map_mul]
  exact ((Units.map (algebraMap ℂ (Localization.Away X1)).toMonoidHom (u ^ b)).isUnit).mul
    (IsLocalization.Away.algebraMap_isUnit X1)

private lemma isUnit_polyAction_X01 (a b : ℕ) (u : ℂˣ) :
    IsUnit (algebraMap CAlg (Localization.Away (X0 * X1)) (polyAction a b u (X0 * X1))) := by
  rw [polyAction_X0_mul_X1, Algebra.smul_def, map_mul]
  exact ((Units.map (algebraMap ℂ (Localization.Away (X0 * X1))).toMonoidHom
    (u ^ a * u ^ b)).isUnit).mul (IsLocalization.Away.algebraMap_isUnit (X0 * X1))

private abbrev LAlg : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

private lemma single_zero_one : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : ℂ) = 1 :=
  AddMonoidAlgebra.one_def.symm

private lemma coeff_single (m p : ℤ × ℤ) (r : ℂ) :
    (AddMonoidAlgebra.single m r).coeff p = if m = p then r else 0 := by
  change (Finsupp.single m r) p = _
  exact Finsupp.single_apply

private lemma single_pow (dp : ℤ × ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single dp (1 : ℂ)) ^ k =
      AddMonoidAlgebra.single ((k : ℤ) * dp.1, (k : ℤ) * dp.2) 1 := by
  induction k with
  | zero =>
      simp [single_zero_one]
  | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]
      congr 1
      · ext <;> simp [Nat.cast_succ] <;> ring
      · simp

private lemma single_neg_mul_pos (dp : ℤ × ℤ) (k : ℕ) :
    AddMonoidAlgebra.single (-(k : ℤ) * dp.1, -(k : ℤ) * dp.2) (1 : ℂ) *
      (AddMonoidAlgebra.single dp 1) ^ k = 1 := by
  rw [single_pow, AddMonoidAlgebra.single_mul_single]
  have h0 : (-(k : ℤ) * dp.1, -(k : ℤ) * dp.2) + ((k : ℤ) * dp.1, (k : ℤ) * dp.2) =
      ((0 : ℤ), (0 : ℤ)) := by
    ext <;> simp
  rw [h0, mul_one, single_zero_one]

private lemma single_sum_coeff (f : LAlg) :
    ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p (f.coeff p) = f := by
  apply AddMonoidAlgebra.ext
  ext q
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hq : q ∈ f.coeff.support
  · rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      simp [hpq]
    · intro hq'; exact absurd hq hq'
  · rw [Finsupp.notMem_support_iff.mp hq]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [hpq]

private lemma coeff_mul_ne_zero {f g : LAlg} {p : ℤ × ℤ} (hp : p ∈ (f * g).coeff.support) :
    ∃ p1 ∈ f.coeff.support, ∃ p2 ∈ g.coeff.support, p1 + p2 = p := by
  by_contra hno
  push Not at hno
  have hfg : f * g =
      ∑ p1 ∈ f.coeff.support, ∑ p2 ∈ g.coeff.support,
        AddMonoidAlgebra.single (p1 + p2) (f.coeff p1 * g.coeff p2) := by
    conv_lhs => rw [← single_sum_coeff f, ← single_sum_coeff g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    exact AddMonoidAlgebra.single_mul_single _ _ _ _
  have hzero : (f * g).coeff p = 0 := by
    rw [hfg, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p1 hp1 => ?_
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p2 hp2 => ?_
    rw [coeff_single, if_neg (hno p1 hp1 p2 hp2)]
  exact Finsupp.mem_support_iff.mp hp hzero

private noncomputable def toL : CAlg →ₐ[ℂ] LAlg :=
  MvPolynomial.aeval fun i =>
    if i = 0 then AddMonoidAlgebra.single (1, 0) 1
    else AddMonoidAlgebra.single (0, 1) 1

private lemma toL_X0 : toL X0 = AddMonoidAlgebra.single (1, 0) 1 := by
  simp [toL, X0]

private lemma toL_X1 : toL X1 = AddMonoidAlgebra.single (0, 1) 1 := by
  simp [toL, X1]

private lemma isUnit_toL_X0 : IsUnit (toL X0) := by
  rw [toL_X0]
  refine ⟨⟨AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (-1, 0) 1, ?_, ?_⟩, rfl⟩ <;>
    simp [AddMonoidAlgebra.single_mul_single, single_zero_one]

private lemma isUnit_toL_X1 : IsUnit (toL X1) := by
  rw [toL_X1]
  refine ⟨⟨AddMonoidAlgebra.single (0, 1) 1, AddMonoidAlgebra.single (0, -1) 1, ?_, ?_⟩, rfl⟩ <;>
    simp [AddMonoidAlgebra.single_mul_single, single_zero_one]

private lemma isUnit_toL_X01 : IsUnit (toL (X0 * X1)) := by
  rw [map_mul]
  exact isUnit_toL_X0.mul isUnit_toL_X1

private noncomputable def awayToL (f : CAlg) (hf : IsUnit (toL f)) :
    Localization.Away f →ₐ[ℂ] LAlg :=
  AlgHom.mk'
    (IsLocalization.Away.lift f (g := toL.toRingHom) hf)
    fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℂ CAlg (Localization.Away f)]
      erw [IsLocalization.Away.lift_eq f hf (algebraMap ℂ CAlg c)]
      exact (toL.commutes c)

private lemma awayToL_algebraMap (f : CAlg) (hf : IsUnit (toL f)) (x : CAlg) :
    awayToL f hf (algebraMap CAlg (Localization.Away f) x) = toL x := by
  dsimp [awayToL]
  exact IsLocalization.Away.lift_eq f (g := toL.toRingHom) hf x

private noncomputable def emb0 : Localization.Away X0 →ₐ[ℂ] LAlg :=
  awayToL X0 isUnit_toL_X0

private noncomputable def emb1 : Localization.Away X1 →ₐ[ℂ] LAlg :=
  awayToL X1 isUnit_toL_X1

private noncomputable def emb01 : Localization.Away (X0 * X1) →ₐ[ℂ] LAlg :=
  awayToL (X0 * X1) isUnit_toL_X01

private lemma emb0_algebraMap (x : CAlg) :
    emb0 (algebraMap CAlg (Localization.Away X0) x) = toL x :=
  awayToL_algebraMap X0 isUnit_toL_X0 x

private lemma emb1_algebraMap (x : CAlg) :
    emb1 (algebraMap CAlg (Localization.Away X1) x) = toL x :=
  awayToL_algebraMap X1 isUnit_toL_X1 x

private lemma emb01_algebraMap (x : CAlg) :
    emb01 (algebraMap CAlg (Localization.Away (X0 * X1)) x) = toL x :=
  awayToL_algebraMap (X0 * X1) isUnit_toL_X01 x

private lemma res0_algebraMap (x : CAlg) :
    res0 (algebraMap CAlg (Localization.Away X0) x) =
      algebraMap CAlg (Localization.Away (X0 * X1)) x := by
  dsimp [res0, awayToOverlap]
  erw [IsLocalization.Away.lift_eq]

private lemma res1_algebraMap (x : CAlg) :
    res1 (algebraMap CAlg (Localization.Away X1) x) =
      algebraMap CAlg (Localization.Away (X0 * X1)) x := by
  dsimp [res1, awayToOverlap]
  erw [IsLocalization.Away.lift_eq]

private lemma locAction_algebraMap (a b : ℕ) (f : CAlg)
    (hf : ∀ u : ℂˣ, IsUnit (algebraMap CAlg (Localization.Away f) (polyAction a b u f)))
    (u : ℂˣ) (x : CAlg) :
    locAction a b f hf u (algebraMap CAlg (Localization.Away f) x) =
      algebraMap CAlg (Localization.Away f) (polyAction a b u x) := by
  dsimp [locAction]
  erw [IsLocalization.Away.lift_eq]
  rfl

private lemma emb0_eq_emb01_comp_res0 : emb0 = emb01.comp res0 := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers X0) ?_
  apply MvPolynomial.ringHom_ext
  · intro c
    change emb0 (algebraMap CAlg (Localization.Away X0) (MvPolynomial.C c)) =
      emb01 (res0 (algebraMap CAlg (Localization.Away X0) (MvPolynomial.C c)))
    rw [emb0_algebraMap, res0_algebraMap, emb01_algebraMap]
  · intro i
    change emb0 (algebraMap CAlg (Localization.Away X0) (MvPolynomial.X i)) =
      emb01 (res0 (algebraMap CAlg (Localization.Away X0) (MvPolynomial.X i)))
    rw [emb0_algebraMap, res0_algebraMap, emb01_algebraMap]

private lemma emb1_eq_emb01_comp_res1 : emb1 = emb01.comp res1 := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers X1) ?_
  apply MvPolynomial.ringHom_ext
  · intro c
    change emb1 (algebraMap CAlg (Localization.Away X1) (MvPolynomial.C c)) =
      emb01 (res1 (algebraMap CAlg (Localization.Away X1) (MvPolynomial.C c)))
    rw [emb1_algebraMap, res1_algebraMap, emb01_algebraMap]
  · intro i
    change emb1 (algebraMap CAlg (Localization.Away X1) (MvPolynomial.X i)) =
      emb01 (res1 (algebraMap CAlg (Localization.Away X1) (MvPolynomial.X i)))
    rw [emb1_algebraMap, res1_algebraMap, emb01_algebraMap]

private lemma res0_injective : Function.Injective res0 := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  induction r using Localization.induction_on with
  | H p =>
      rcases p with ⟨s, ts⟩
      rw [Localization.mk_eq_mk'] at hr ⊢
      have hzero : res0 (algebraMap CAlg (Localization.Away X0) s) = 0 := by
        have hmk := congrArg res0 (IsLocalization.mk'_spec' (Localization.Away X0) s ts)
        rw [map_mul, hr, mul_zero] at hmk
        exact hmk.symm
      have hzero' : algebraMap CAlg (Localization.Away (X0 * X1)) s = 0 := by
        rw [res0_algebraMap] at hzero
        exact hzero
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (X0 * X1))
        (Localization.Away (X0 * X1))] at hzero'
      rcases hzero' with ⟨⟨d, hl⟩, hs⟩
      rcases hl with ⟨l, rfl⟩
      have hne : (X0 * X1) ^ l ≠ 0 :=
        pow_ne_zero l (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_left hne
      simp [hs0]

private lemma res1_injective : Function.Injective res1 := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  induction r using Localization.induction_on with
  | H p =>
      rcases p with ⟨s, ts⟩
      rw [Localization.mk_eq_mk'] at hr ⊢
      have hzero : res1 (algebraMap CAlg (Localization.Away X1) s) = 0 := by
        have hmk := congrArg res1 (IsLocalization.mk'_spec' (Localization.Away X1) s ts)
        rw [map_mul, hr, mul_zero] at hmk
        exact hmk.symm
      have hzero' : algebraMap CAlg (Localization.Away (X0 * X1)) s = 0 := by
        rw [res1_algebraMap] at hzero
        exact hzero
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (X0 * X1))
        (Localization.Away (X0 * X1))] at hzero'
      rcases hzero' with ⟨⟨d, hl⟩, hs⟩
      rcases hl with ⟨l, rfl⟩
      have hne : (X0 * X1) ^ l ≠ 0 :=
        pow_ne_zero l (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_left hne
      simp [hs0]

private lemma emb01_injective : Function.Injective emb01 := by
  have hX01 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X0 * X1)) (X0 * X1)
  rw [map_mul] at hX01
  have h0 : IsUnit (algebraMap CAlg (Localization.Away (X0 * X1)) X0) := (IsUnit.mul_iff.mp hX01).1
  have h1 : IsUnit (algebraMap CAlg (Localization.Away (X0 * X1)) X1) := (IsUnit.mul_iff.mp hX01).2
  let u0 : (Localization.Away (X0 * X1))ˣ := h0.unit
  let u1 : (Localization.Away (X0 * X1))ˣ := h1.unit
  let gHom : Multiplicative (ℤ × ℤ) →* Localization.Away (X0 * X1) :=
    { toFun := fun p => ((u0 ^ (Multiplicative.toAdd p).1 * u1 ^ (Multiplicative.toAdd p).2 :
        (Localization.Away (X0 * X1))ˣ) : Localization.Away (X0 * X1))
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        push_cast
        ring }
  let fromL : LAlg →ₐ[ℂ] Localization.Away (X0 * X1) :=
    AddMonoidAlgebra.lift ℂ (Localization.Away (X0 * X1)) (ℤ × ℤ) gHom
  have hcomp : fromL.comp emb01 = AlgHom.id ℂ (Localization.Away (X0 * X1)) := by
    apply AlgHom.coe_ringHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (X0 * X1)) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      change fromL (emb01 (algebraMap CAlg (Localization.Away (X0 * X1)) (MvPolynomial.C c))) =
        algebraMap CAlg (Localization.Away (X0 * X1)) (MvPolynomial.C c)
      rw [emb01_algebraMap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℂ CAlg (Localization.Away (X0 * X1))]
    · intro i
      fin_cases i
      · change fromL (emb01 (algebraMap CAlg _ X0)) = algebraMap CAlg _ X0
        rw [emb01_algebraMap, toL_X0]
        change AddMonoidAlgebra.lift ℂ _ (ℤ × ℤ) gHom (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1) = _
        rw [AddMonoidAlgebra.lift_single]
        simp [gHom, u0, IsUnit.unit_spec]
      · change fromL (emb01 (algebraMap CAlg _ X1)) = algebraMap CAlg _ X1
        rw [emb01_algebraMap, toL_X1]
        change AddMonoidAlgebra.lift ℂ _ (ℤ × ℤ) gHom (AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1) = _
        rw [AddMonoidAlgebra.lift_single]
        simp [gHom, u1, IsUnit.unit_spec]
  intro x y hxy
  exact (AlgHom.congr_fun hcomp x).symm.trans ((congrArg fromL hxy).trans (AlgHom.congr_fun hcomp y))

private lemma emb0_injective : Function.Injective emb0 := by
  rw [emb0_eq_emb01_comp_res0]
  exact emb01_injective.comp res0_injective

private lemma emb1_injective : Function.Injective emb1 := by
  rw [emb1_eq_emb01_comp_res1]
  exact emb01_injective.comp res1_injective

private noncomputable def actL (a b : ℕ) (u : ℂˣ) : LAlg →ₐ[ℂ] LAlg :=
  AddMonoidAlgebra.lift ℂ LAlg (ℤ × ℤ)
    { toFun := fun p =>
        AddMonoidAlgebra.single (Multiplicative.toAdd p)
          ((u : ℂ) ^ ((a : ℤ) * (Multiplicative.toAdd p).1 +
            (b : ℤ) * (Multiplicative.toAdd p).2))
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zpow_zero]
        exact AddMonoidAlgebra.one_def.symm
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.single_mul_single]
        congr 1
        have hadd : (a : ℤ) * ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1) +
            (b : ℤ) * ((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2) =
            ((a : ℤ) * (Multiplicative.toAdd p).1 + (b : ℤ) * (Multiplicative.toAdd p).2) +
            ((a : ℤ) * (Multiplicative.toAdd q).1 + (b : ℤ) * (Multiplicative.toAdd q).2) := by
          ring
        rw [hadd, zpow_add₀ u.ne_zero] }

private lemma actL_apply (a b : ℕ) (u : ℂˣ) (f : LAlg) (p : ℤ × ℤ) :
    (actL a b u f).coeff p = (u : ℂ) ^ ((a : ℤ) * p.1 + (b : ℤ) * p.2) * f.coeff p := by
  induction f using AddMonoidAlgebra.induction_on with
  | of m =>
      change (actL a b u (AddMonoidAlgebra.single m 1)).coeff p =
        (u : ℂ) ^ ((a : ℤ) * p.1 + (b : ℤ) * p.2) * (AddMonoidAlgebra.single m (1 : ℂ)).coeff p
      dsimp only [actL]
      rw [AddMonoidAlgebra.lift_single, one_smul]
      change (AddMonoidAlgebra.single (Multiplicative.toAdd (Multiplicative.ofAdd m)) _).coeff p = _
      rw [toAdd_ofAdd, coeff_single, coeff_single]
      by_cases hm : m = p
      · subst hm; simp
      · simp [hm]
  | add f g hf hg =>
      simp [map_add, hf, hg, mul_add]
  | smul r f hf =>
      rw [map_smul]
      simp [Finsupp.smul_apply, hf]
      ring

private lemma emb_locAction (a b : ℕ) (f : CAlg)
    (hf : ∀ u : ℂˣ, IsUnit (algebraMap CAlg (Localization.Away f) (polyAction a b u f)))
    (hfL : IsUnit (toL f)) (u : ℂˣ) (r : Localization.Away f) :
    awayToL f hfL (locAction a b f hf u r) = actL a b u (awayToL f hfL r) := by
  have hcomp : (awayToL f hfL).toRingHom.comp (locAction a b f hf u) =
      (actL a b u).toRingHom.comp (awayToL f hfL).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      change awayToL f hfL (locAction a b f hf u (algebraMap CAlg (Localization.Away f) (MvPolynomial.C c))) =
        actL a b u (awayToL f hfL (algebraMap CAlg (Localization.Away f) (MvPolynomial.C c)))
      rw [locAction_algebraMap, awayToL_algebraMap, awayToL_algebraMap,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    · intro i
      fin_cases i
      · change awayToL f hfL (locAction a b f hf u (algebraMap CAlg _ X0)) =
          actL a b u (awayToL f hfL (algebraMap CAlg _ X0))
        rw [locAction_algebraMap, awayToL_algebraMap, awayToL_algebraMap,
          polyAction_X0, map_smul, toL_X0, Algebra.smul_def]
        simp only [actL, AddMonoidAlgebra.lift_single, one_smul]
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single]
        simp [zpow_natCast]
      · change awayToL f hfL (locAction a b f hf u (algebraMap CAlg _ X1)) =
          actL a b u (awayToL f hfL (algebraMap CAlg _ X1))
        rw [locAction_algebraMap, awayToL_algebraMap, awayToL_algebraMap,
          polyAction_X1, map_smul, toL_X1, Algebra.smul_def]
        simp only [actL, AddMonoidAlgebra.lift_single, one_smul]
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single]
        simp [zpow_natCast]
  exact RingHom.congr_fun hcomp r

private lemma toL_support_nonneg (P : CAlg) :
    ∀ p ∈ (toL P).coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      intro p hp
      have : toL (MvPolynomial.C c) = AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) c := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          ← single_zero_one, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [this] at hp
      have hp0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      subst hp0
      exact ⟨le_rfl, le_rfl⟩
  | add P Q hP hQ =>
      intro p hp
      rw [map_add] at hp
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
      · exact hP p h
      · exact hQ p h
  | mul_X P i hP =>
      intro p hp
      rw [map_mul] at hp
      rcases coeff_mul_ne_zero hp with ⟨p1, hp1, p2, hp2, rfl⟩
      rcases hP p1 hp1 with ⟨h1a, h1b⟩
      fin_cases i
      · change p2 ∈ (toL X0).coeff.support at hp2
        rw [toL_X0] at hp2
        have hp20 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp2)
        subst hp20
        exact ⟨by simp; omega, by simp; omega⟩
      · change p2 ∈ (toL X1).coeff.support at hp2
        rw [toL_X1] at hp2
        have hp20 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp2)
        subst hp20
        exact ⟨by simp; omega, by simp; omega⟩

private lemma emb0_support_snd_nonneg (r : Localization.Away X0) :
    ∀ p ∈ (emb0 r).coeff.support, 0 ≤ p.2 := by
  induction r using Localization.induction_on with
  | H q =>
      rcases q with ⟨P, t⟩
      rcases t.2 with ⟨k, hk⟩
      rw [Localization.mk_eq_mk']
      have hmk : emb0 (IsLocalization.mk' (Localization.Away X0) P t) =
          toL P * AddMonoidAlgebra.single (-(k : ℤ), 0) 1 := by
        have hs := congrArg emb0 (IsLocalization.mk'_spec' (Localization.Away X0) P t)
        simp only [map_mul] at hs
        rw [← hk, map_pow, map_pow, emb0_algebraMap, emb0_algebraMap, toL_X0] at hs
        have hinv : AddMonoidAlgebra.single (-(k : ℤ), 0) (1 : ℂ) *
            (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1) ^ k = 1 := by
          simpa using single_neg_mul_pos (1, 0) k
        calc
          emb0 (IsLocalization.mk' (Localization.Away X0) P t)
              = emb0 (IsLocalization.mk' (Localization.Away X0) P t) *
                  (AddMonoidAlgebra.single (-(k : ℤ), 0) 1 *
                    (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1) ^ k) := by rw [hinv, mul_one]
          _ = ((AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1) ^ k *
                  emb0 (IsLocalization.mk' (Localization.Away X0) P t)) *
                  AddMonoidAlgebra.single (-(k : ℤ), 0) 1 := by ring
          _ = toL P * AddMonoidAlgebra.single (-(k : ℤ), 0) 1 := by rw [hs]
      rw [hmk]
      intro p hp
      rcases coeff_mul_ne_zero hp with ⟨p1, hp1, p2, hp2, rfl⟩
      have hp20 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp2)
      subst hp20
      simpa using (toL_support_nonneg P p1 hp1).2

private lemma emb1_support_fst_nonneg (r : Localization.Away X1) :
    ∀ p ∈ (emb1 r).coeff.support, 0 ≤ p.1 := by
  induction r using Localization.induction_on with
  | H q =>
      rcases q with ⟨P, t⟩
      rcases t.2 with ⟨k, hk⟩
      rw [Localization.mk_eq_mk']
      have hmk : emb1 (IsLocalization.mk' (Localization.Away X1) P t) =
          toL P * AddMonoidAlgebra.single (0, -(k : ℤ)) 1 := by
        have hs := congrArg emb1 (IsLocalization.mk'_spec' (Localization.Away X1) P t)
        simp only [map_mul] at hs
        rw [← hk, map_pow, map_pow, emb1_algebraMap, emb1_algebraMap, toL_X1] at hs
        have hinv : AddMonoidAlgebra.single (0, -(k : ℤ)) (1 : ℂ) *
            (AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1) ^ k = 1 := by
          simpa using single_neg_mul_pos (0, 1) k
        calc
          emb1 (IsLocalization.mk' (Localization.Away X1) P t)
              = emb1 (IsLocalization.mk' (Localization.Away X1) P t) *
                  (AddMonoidAlgebra.single (0, -(k : ℤ)) 1 *
                    (AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1) ^ k) := by rw [hinv, mul_one]
          _ = ((AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1) ^ k *
                  emb1 (IsLocalization.mk' (Localization.Away X1) P t)) *
                  AddMonoidAlgebra.single (0, -(k : ℤ)) 1 := by ring
          _ = toL P * AddMonoidAlgebra.single (0, -(k : ℤ)) 1 := by rw [hs]
      rw [hmk]
      intro p hp
      rcases coeff_mul_ne_zero hp with ⟨p1, hp1, p2, hp2, rfl⟩
      have hp20 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp2)
      subst hp20
      simpa using (toL_support_nonneg P p1 hp1).1

private lemma two_zpow_eq_one_iff {z : ℤ} (h : (2 : ℂ) ^ z = 1) : z = 0 := by
  have hnorm : ((2 : ℝ) ^ z) = 1 := by
    have := congrArg norm h
    simpa [norm_zpow] using this
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hnorm

private lemma aeval_single_coeff (dp : ℤ × ℤ) (hdp : dp ≠ 0) (P : Polynomial ℂ) (k : ℕ) :
    (Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single dp (1 : ℂ)) P).coeff
      ((k : ℤ) * dp.1, (k : ℤ) * dp.2) = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp [map_add, hP, hQ]
  | monomial d c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        single_pow, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        Polynomial.coeff_monomial, coeff_single]
      by_cases hdk : d = k
      · subst hdk; simp
      · have hne : ((d : ℤ) * dp.1, (d : ℤ) * dp.2) ≠ ((k : ℤ) * dp.1, (k : ℤ) * dp.2) := by
          intro heq
          apply hdk
          have h1 : (d : ℤ) * dp.1 = (k : ℤ) * dp.1 := congrArg Prod.fst heq
          have h2 : (d : ℤ) * dp.2 = (k : ℤ) * dp.2 := congrArg Prod.snd heq
          by_cases hd1 : dp.1 = 0
          · have hd2 : dp.2 ≠ 0 := fun hd2 => hdp (Prod.ext hd1 hd2)
            exact Int.ofNat.inj (mul_right_cancel₀ hd2 h2)
          · exact Int.ofNat.inj (mul_right_cancel₀ hd1 h1)
        simp [hne, hdk]

private lemma poly_aeval_single_inj {dp : ℤ × ℤ} (hdp : dp ≠ 0) :
    Function.Injective (Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single dp (1 : ℂ))) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext k
  rw [← aeval_single_coeff dp hdp P k, hP]
  simp

private lemma emb0_chartCoord0 (m n : ℕ) :
    emb0 (chartCoord0 m n) = AddMonoidAlgebra.single (-(m : ℤ), (n : ℤ)) 1 := by
  have hinv : emb0 (IsLocalization.Away.invSelf (S := Localization.Away X0) X0) =
      AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 := by
    have hs := congrArg emb0 (IsLocalization.Away.mul_invSelf (S := Localization.Away X0) X0)
    rw [map_mul, map_one, emb0_algebraMap, toL_X0] at hs
    have hmul : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℂ) *
        AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 = 1 := by
      simp [AddMonoidAlgebra.single_mul_single, single_zero_one]
    exact isUnit_toL_X0.mul_left_cancel (by rw [toL_X0, hs, ← hmul])
  have hX1 : emb0 (algebraMap CAlg (Localization.Away X0) (X1 ^ n)) =
      AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) 1 := by
    have h1 : emb0 (algebraMap CAlg (Localization.Away X0) X1) =
        AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1 := by
      rw [emb0_algebraMap, toL_X1]
    rw [map_pow, map_pow, h1, single_pow]
    simp
  have hpowm : (AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) (1 : ℂ)) ^ m =
      AddMonoidAlgebra.single (-(m : ℤ), (0 : ℤ)) 1 := by
    rw [single_pow]
    simp
  rw [chartCoord0, map_mul, map_pow, hinv, hpowm, hX1, AddMonoidAlgebra.single_mul_single]
  simp

private lemma emb1_chartCoord1 (m n : ℕ) :
    emb1 (chartCoord1 m n) = AddMonoidAlgebra.single ((m : ℤ), -(n : ℤ)) 1 := by
  have hinv : emb1 (IsLocalization.Away.invSelf (S := Localization.Away X1) X1) =
      AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 := by
    have hs := congrArg emb1 (IsLocalization.Away.mul_invSelf (S := Localization.Away X1) X1)
    rw [map_mul, map_one, emb1_algebraMap, toL_X1] at hs
    have hmul : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℂ) *
        AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 = 1 := by
      simp [AddMonoidAlgebra.single_mul_single, single_zero_one]
    exact isUnit_toL_X1.mul_left_cancel (by rw [toL_X1, hs, ← hmul])
  have hX0 : emb1 (algebraMap CAlg (Localization.Away X1) (X0 ^ m)) =
      AddMonoidAlgebra.single ((m : ℤ), (0 : ℤ)) 1 := by
    have h0 : emb1 (algebraMap CAlg (Localization.Away X1) X0) =
        AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1 := by
      rw [emb1_algebraMap, toL_X0]
    rw [map_pow, map_pow, h0, single_pow]
    simp
  have hpown : (AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : ℂ)) ^ n =
      AddMonoidAlgebra.single ((0 : ℤ), -(n : ℤ)) 1 := by
    rw [single_pow]
    simp
  rw [chartCoord1, map_mul, map_pow, hinv, hpown, hX0, AddMonoidAlgebra.single_mul_single]
  simp

theorem main_proof : type_of% @OMA.S_mo_368113.main := by
  intro a b ha hb
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let m := b / g
  let n := a / g
  have hga : g * n = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * m = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hcop : Nat.Coprime n m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : g * Nat.gcd n m ∣ a := by
      rw [← hga]
      exact mul_dvd_mul_left g (Nat.gcd_dvd_left n m)
    have hd2 : g * Nat.gcd n m ∣ b := by
      rw [← hgb]
      exact mul_dvd_mul_left g (Nat.gcd_dvd_right n m)
    have hd : g * Nat.gcd n m ∣ g := Nat.dvd_gcd hd1 hd2
    have hdle : g * Nat.gcd n m ≤ g := Nat.le_of_dvd hg hd
    have hgpos : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m hn
    nlinarith
  have hambn : a * m = b * n := by
    calc
      a * m = g * n * m := by rw [hga]
      _ = g * m * n := by ring
      _ = b * n := by rw [hgb]
  have hinv_orbit : ∀ p q : PuncturedC2, orbitSetoid a b p q →
      coordMorphism m n p = coordMorphism m n q := by
    rintro p q ⟨u, rfl⟩
    apply Quotient.sound
    refine ⟨u ^ (a * m), Subtype.ext ?_⟩
    ext
    · simp only [cAction, pow_one, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
    · simp only [cAction, pow_one, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, hambn]
  let fQ : WeightedP1 a b → P1 := Quotient.lift (coordMorphism m n) hinv_orbit
  have hfQ_cont : Continuous fQ := (coordMorphism_continuous m n).quotient_lift _
  have hfQ_surj : Function.Surjective fQ := by
    intro q
    refine Quotient.inductionOn q fun z => ?_
    let x := cpowInv m z.1.1
    let y := cpowInv n z.1.2
    have hxy : (x, y) ≠ (0, 0) := by
      intro h0
      apply z.2
      have hx0 : x = 0 := congrArg Prod.fst h0
      have hy0 : y = 0 := congrArg Prod.snd h0
      have hx' : z.1.1 = 0 := by rw [← cpowInv_pow hm z.1.1]; change x ^ m = 0; rw [hx0]; simp [hm.ne']
      have hy' : z.1.2 = 0 := by rw [← cpowInv_pow hn z.1.2]; change y ^ n = 0; rw [hy0]; simp [hn.ne']
      exact Prod.ext hx' hy'
    refine ⟨Quotient.mk (orbitSetoid a b) ⟨(x, y), hxy⟩, ?_⟩
    apply Quotient.sound
    refine ⟨1, Subtype.ext ?_⟩
    ext <;> simp [cAction, x, y, cpowInv_pow hm, cpowInv_pow hn]
  have hfQ_inj : Function.Injective fQ := by
    intro q1 q2 h12
    refine Quotient.inductionOn₂ q1 q2 (fun p1 p2 h => Quotient.sound ?_) h12
    rcases Quotient.exact h with ⟨c, hc⟩
    have hx12 : (c : ℂ) * p1.1.1 ^ m = p2.1.1 ^ m := by
      simpa [cAction] using congrArg (fun z : PuncturedC2 => z.1.1) hc
    have hy12 : (c : ℂ) * p1.1.2 ^ n = p2.1.2 ^ n := by
      simpa [cAction] using congrArg (fun z : PuncturedC2 => z.1.2) hc
    by_cases hx1 : p1.1.1 = 0
    · have hx2 : p2.1.1 = 0 := by
        rw [hx1, zero_pow hm.ne', mul_zero] at hx12
        by_contra hx2n
        exact pow_ne_zero m hx2n hx12.symm
      have hy1 : p1.1.2 ≠ 0 := fun hy => p1.2 (Prod.ext hx1 hy)
      have hy2 : p2.1.2 ≠ 0 := fun hy => p2.2 (Prod.ext hx2 hy)
      let r := cpowInv b (p2.1.2 / p1.1.2)
      have hr0 : r ≠ 0 := cpowInv_ne_zero (div_ne_zero hy2 hy1)
      refine ⟨Units.mk0 r hr0, Subtype.ext ?_⟩
      ext
      · simp [cAction, hx1, hx2]
      · simp only [cAction, Units.val_mk0, r, cpowInv_pow hb]
        exact div_mul_cancel₀ _ hy1
    · by_cases hy1 : p1.1.2 = 0
      · have hy2 : p2.1.2 = 0 := by
          rw [hy1, zero_pow hn.ne', mul_zero] at hy12
          by_contra hy2n
          exact pow_ne_zero n hy2n hy12.symm
        have hx2 : p2.1.1 ≠ 0 := fun hx => p2.2 (Prod.ext hx hy2)
        let r := cpowInv a (p2.1.1 / p1.1.1)
        have hr0 : r ≠ 0 := cpowInv_ne_zero (div_ne_zero hx2 hx1)
        refine ⟨Units.mk0 r hr0, Subtype.ext ?_⟩
        ext
        · simp only [cAction, Units.val_mk0, r, cpowInv_pow ha]
          exact div_mul_cancel₀ _ hx1
        · simp [cAction, hy1, hy2]
      · have hx2 : p2.1.1 ≠ 0 := by
          intro hx20
          rw [hx20, zero_pow hm.ne'] at hx12
          exact hx1 (by_contra fun h => pow_ne_zero m h ((mul_eq_zero.mp hx12).resolve_left c.ne_zero))
        have hy2 : p2.1.2 ≠ 0 := by
          intro hy20
          rw [hy20, zero_pow hn.ne'] at hy12
          exact hy1 (by_contra fun h => pow_ne_zero n h ((mul_eq_zero.mp hy12).resolve_left c.ne_zero))
        let α : ℂ := p2.1.1 / p1.1.1
        let β : ℂ := p2.1.2 / p1.1.2
        have hα0 : α ≠ 0 := div_ne_zero hx2 hx1
        have hβ0 : β ≠ 0 := div_ne_zero hy2 hy1
        have hαβ : α ^ m = β ^ n := by
          simp only [α, β, div_pow]
          rw [← hx12, ← hy12]
          field_simp [pow_ne_zero m hx1, pow_ne_zero n hy1]
        let sA : ℤ := Nat.gcdA n m
        let sB : ℤ := Nat.gcdB n m
        have hbez : (n : ℤ) * sA + (m : ℤ) * sB = 1 := by
          have := Nat.gcd_eq_gcd_ab n m
          rw [hcop.gcd_eq_one] at this
          simpa [sA, sB] using this.symm
        let w : ℂ := α ^ sA * β ^ sB
        have hw0 : w ≠ 0 := mul_ne_zero (zpow_ne_zero sA hα0) (zpow_ne_zero sB hβ0)
        have hwn : w ^ n = α := by
          calc
            w ^ n = (α ^ sA) ^ (n : ℤ) * (β ^ sB) ^ (n : ℤ) := by
              rw [mul_pow, ← zpow_natCast, ← zpow_natCast]
            _ = α ^ ((n : ℤ) * sA) * (β ^ (n : ℤ)) ^ sB := by
              rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm sA n, mul_comm sB n]
            _ = α ^ ((n : ℤ) * sA) * (α ^ (m : ℤ)) ^ sB := by
              have hmn' : β ^ (n : ℤ) = α ^ (m : ℤ) := by
                simpa [zpow_natCast] using hαβ.symm
              rw [hmn']
            _ = α ^ ((n : ℤ) * sA + (m : ℤ) * sB) := by
              rw [← zpow_mul, ← zpow_add₀ hα0]
            _ = α := by rw [hbez, zpow_one]
        have hwm : w ^ m = β := by
          calc
            w ^ m = (α ^ sA) ^ (m : ℤ) * (β ^ sB) ^ (m : ℤ) := by
              rw [mul_pow, ← zpow_natCast, ← zpow_natCast]
            _ = (α ^ (m : ℤ)) ^ sA * β ^ ((m : ℤ) * sB) := by
              rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm sA m, mul_comm sB m]
            _ = (β ^ (n : ℤ)) ^ sA * β ^ ((m : ℤ) * sB) := by
              have hmn' : α ^ (m : ℤ) = β ^ (n : ℤ) := by
                simpa [zpow_natCast] using hαβ
              rw [hmn']
            _ = β ^ ((n : ℤ) * sA + (m : ℤ) * sB) := by
              rw [← zpow_mul, ← zpow_add₀ hβ0]
            _ = β := by rw [hbez, zpow_one]
        let r := cpowInv g w
        have hr0 : r ≠ 0 := cpowInv_ne_zero hw0
        refine ⟨Units.mk0 r hr0, Subtype.ext ?_⟩
        ext
        · simp only [cAction, Units.val_mk0]
          calc
            r ^ a * p1.1.1 = (r ^ g) ^ n * p1.1.1 := by rw [← hga, pow_mul]
            _ = w ^ n * p1.1.1 := by rw [cpowInv_pow hg]
            _ = α * p1.1.1 := by rw [hwn]
            _ = p2.1.1 := div_mul_cancel₀ _ hx1
        · simp only [cAction, Units.val_mk0]
          calc
            r ^ b * p1.1.2 = (r ^ g) ^ m * p1.1.2 := by rw [← hgb, pow_mul]
            _ = w ^ m * p1.1.2 := by rw [cpowInv_pow hg]
            _ = β * p1.1.2 := by rw [hwm]
            _ = p2.1.2 := div_mul_cancel₀ _ hy1
  have : T2Space P1 := t2Space_P1
  have : CompactSpace (WeightedP1 a b) := compactSpace_weightedP1 ha hb
  let e : WeightedP1 a b ≃ P1 := Equiv.ofBijective fQ ⟨hfQ_inj, hfQ_surj⟩
  let φ : WeightedP1 a b ≃ₜ P1 := Continuous.homeoOfEquivCompactToT2 (f := e) hfQ_cont
  refine ⟨m, n, hm, hn, ?_, ?_, ?_, ?_⟩
  -- 1a. (a, b)-invariance of `coordMorphism m n`
  · intro u p
    exact (hinv_orbit _ _ ⟨u, rfl⟩).symm
  -- 1b. Homeomorphism `WeightedP1 a b ≃ₜ P1`
  · refine ⟨φ, fun p => rfl⟩
  -- 1c. Topological quotient universal property
  · intro T _ f hf_cont hf_inv
    let fBar : WeightedP1 a b → T := Quotient.lift f fun p q ⟨u, hu⟩ => hu ▸ (hf_inv u p).symm
    have hfBar_cont : Continuous fBar := hf_cont.quotient_lift _
    let gMap : P1 → T := fBar ∘ φ.symm
    refine ⟨gMap, ⟨hfBar_cont.comp φ.symm.continuous, fun p => ?_⟩, ?_⟩
    · change fBar (φ.symm (φ (Quotient.mk (orbitSetoid a b) p))) = f p
      rw [φ.symm_apply_apply]
      rfl
    · rintro g' ⟨_, hg'⟩
      funext y
      rcases hfQ_surj y with ⟨x, rfl⟩
      refine Quotient.inductionOn x (fun p => ?_)
      change g' (coordMorphism m n p) = fBar (φ.symm (φ (Quotient.mk (orbitSetoid a b) p)))
      rw [φ.symm_apply_apply, hg' p]
      rfl
  -- 2. Algebraic coarse moduli isomorphism on `D(X₀), D(X₁), D(X₀ X₁)`
  · let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    have ht0 : chartCoord0 m n ∈ invSubalgebra0 a b := by
      intro u
      apply emb0_injective
      dsimp only [emb0]
      rw [emb_locAction a b X0 (isUnit_polyAction_X0 a b) isUnit_toL_X0 u]
      change actL a b u (emb0 (chartCoord0 m n)) = emb0 (chartCoord0 m n)
      rw [emb0_chartCoord0 m n]
      apply AddMonoidAlgebra.ext
      ext p
      rw [actL_apply, coeff_single]
      split_ifs with h
      · subst h
        have hzero : (a : ℤ) * -(m : ℤ) + (b : ℤ) * (n : ℤ) = 0 := by
          have : (a : ℤ) * (m : ℤ) = (b : ℤ) * (n : ℤ) := by exact_mod_cast hambn
          linarith
        rw [hzero, zpow_zero, mul_one]
      · simp
    have ht1 : chartCoord1 m n ∈ invSubalgebra1 a b := by
      intro u
      apply emb1_injective
      dsimp only [emb1]
      rw [emb_locAction a b X1 (isUnit_polyAction_X1 a b) isUnit_toL_X1 u]
      change actL a b u (emb1 (chartCoord1 m n)) = emb1 (chartCoord1 m n)
      rw [emb1_chartCoord1 m n]
      apply AddMonoidAlgebra.ext
      ext p
      rw [actL_apply, coeff_single]
      split_ifs with h
      · subst h
        have hzero : (a : ℤ) * (m : ℤ) + (b : ℤ) * -(n : ℤ) = 0 := by
          have : (a : ℤ) * (m : ℤ) = (b : ℤ) * (n : ℤ) := by exact_mod_cast hambn
          linarith
        rw [hzero, zpow_zero, mul_one]
      · simp
    have h01_mul : res0 (chartCoord0 m n) * res1 (chartCoord1 m n) = 1 := by
      apply emb01_injective
      have hres0 : emb01 (res0 (chartCoord0 m n)) = emb0 (chartCoord0 m n) :=
        (AlgHom.congr_fun emb0_eq_emb01_comp_res0 (chartCoord0 m n)).symm
      have hres1 : emb01 (res1 (chartCoord1 m n)) = emb1 (chartCoord1 m n) :=
        (AlgHom.congr_fun emb1_eq_emb01_comp_res1 (chartCoord1 m n)).symm
      rw [map_mul, map_one, hres0, hres1, emb0_chartCoord0, emb1_chartCoord1,
        AddMonoidAlgebra.single_mul_single]
      have h0 : (-(m : ℤ), (n : ℤ)) + ((m : ℤ), -(n : ℤ)) = ((0 : ℤ), (0 : ℤ)) := by
        ext <;> simp
      rw [h0, mul_one, single_zero_one]
    have ht01 : res0 (chartCoord0 m n) ∈ invSubalgebra01 a b := by
      intro u
      apply emb01_injective
      dsimp only [emb01]
      rw [emb_locAction a b (X0 * X1) (isUnit_polyAction_X01 a b) isUnit_toL_X01 u]
      change actL a b u (emb01 (res0 (chartCoord0 m n))) = emb01 (res0 (chartCoord0 m n))
      have hres0 : emb01 (res0 (chartCoord0 m n)) = emb0 (chartCoord0 m n) :=
        (AlgHom.congr_fun emb0_eq_emb01_comp_res0 (chartCoord0 m n)).symm
      rw [hres0, emb0_chartCoord0]
      apply AddMonoidAlgebra.ext
      ext p
      rw [actL_apply, coeff_single]
      split_ifs with h
      · subst h
        have hzero : (a : ℤ) * -(m : ℤ) + (b : ℤ) * (n : ℤ) = 0 := by
          have : (a : ℤ) * (m : ℤ) = (b : ℤ) * (n : ℤ) := by exact_mod_cast hambn
          linarith
        rw [hzero, zpow_zero, mul_one]
      · simp
    have hdp0_ne : (-(m : ℤ), (n : ℤ)) ≠ (0, 0) := by
      intro h; have := congrArg Prod.snd h; omega
    have hdp1_ne : ((m : ℤ), -(n : ℤ)) ≠ (0, 0) := by
      intro h; have := congrArg Prod.fst h; omega
    refine ⟨ht0, ht1, ht01, ?_, ?_, h01_mul, ?_, ?_⟩
    -- 2a. Bijectivity on D(X₀)
    · constructor
      · intro P Q hPQ
        have h' := congrArg (fun x => emb0 x.1) hPQ
        have hcomp : ∀ R : Polynomial ℂ,
            emb0 ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord0 m n, ht0⟩ : invSubalgebra0 a b) R).1) =
            Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single (-(m : ℤ), (n : ℤ)) 1) R := by
          intro R
          rw [← emb0_chartCoord0 m n]
          have : ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord0 m n, ht0⟩ : invSubalgebra0 a b) R).1) =
              Polynomial.aeval (R := ℂ) (chartCoord0 m n) R := by
            induction R using Polynomial.induction_on' with
            | add p q hp hq => simp [map_add, hp, hq]
            | monomial d c => simp
          rw [this, Polynomial.aeval_algHom_apply]
        rw [hcomp P, hcomp Q] at h'
        exact poly_aeval_single_inj hdp0_ne h'
      · rintro ⟨r, hr⟩
        have hsupp : ∀ p ∈ (emb0 r).coeff.support,
            ∃ k : ℕ, p.1 = -(k : ℤ) * (m : ℤ) ∧ p.2 = (k : ℤ) * (n : ℤ) := by
          intro p hp
          have hj0 : 0 ≤ p.2 := emb0_support_snd_nonneg r p hp
          have h2 : actL a b u2 (emb0 r) = emb0 r := by
            dsimp only [emb0]
            rw [← emb_locAction a b X0 (isUnit_polyAction_X0 a b) isUnit_toL_X0 u2 r, hr u2]
          have hcoeff := congrArg (fun f : LAlg => f.coeff p) h2
          rw [actL_apply] at hcoeff
          have hp0 : (emb0 r).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
          have hpow1 : (2 : ℂ) ^ ((a : ℤ) * p.1 + (b : ℤ) * p.2) = 1 :=
            mul_right_cancel₀ hp0 (by simpa [u2] using hcoeff)
          have hdeg : (a : ℤ) * p.1 + (b : ℤ) * p.2 = 0 := two_zpow_eq_one_iff hpow1
          have hdeg' : (n : ℤ) * p.1 + (m : ℤ) * p.2 = 0 := by
            have hgaZ : (g : ℤ) * n = a := by exact_mod_cast hga
            have hgbZ : (g : ℤ) * m = b := by exact_mod_cast hgb
            have h1 : (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2) = 0 := by
              calc
                (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2)
                    = ((g : ℤ) * n) * p.1 + ((g : ℤ) * m) * p.2 := by ring
                _ = (a : ℤ) * p.1 + (b : ℤ) * p.2 := by rw [← hgaZ, ← hgbZ]
                _ = 0 := hdeg
            exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hg.ne')
          lift p.2 to ℕ using hj0 with j hj
          have hdvd : n ∣ m * j := by
            refine Int.natCast_dvd_natCast.mp ⟨-p.1, ?_⟩
            push_cast
            linarith
          have hnj : n ∣ j := hcop.dvd_of_dvd_mul_left hdvd
          rcases hnj with ⟨k, rfl⟩
          refine ⟨k, ?_, by push_cast; ring⟩
          have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
          apply mul_left_cancel₀ hnz
          push_cast at hdeg'
          linarith
        let P : Polynomial ℂ :=
          ∑ p ∈ (emb0 r).coeff.support, Polynomial.C ((emb0 r).coeff p) * Polynomial.X ^ (p.2.toNat / n)
        refine ⟨P, Subtype.ext ?_⟩
        apply emb0_injective
        have hcomp : emb0 ((Polynomial.aeval (R := ℂ)
            (⟨chartCoord0 m n, ht0⟩ : invSubalgebra0 a b) P).1) =
            Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single (-(m : ℤ), (n : ℤ)) 1) P := by
          rw [← emb0_chartCoord0 m n]
          have : ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord0 m n, ht0⟩ : invSubalgebra0 a b) P).1) =
              Polynomial.aeval (R := ℂ) (chartCoord0 m n) P := by
            induction P using Polynomial.induction_on' with
            | add u v hu hv => simp [map_add, hu, hv]
            | monomial d c => simp
          rw [this, Polynomial.aeval_algHom_apply]
        rw [hcomp]
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          single_pow]
        conv_rhs => rw [← single_sum_coeff (emb0 r)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases hsupp p hp with ⟨k, hp1, hp2⟩
        have hk : p.2.toNat / n = k := by
          have : p.2.toNat = k * n := by omega
          rw [this, Nat.mul_div_cancel _ hn]
        rw [hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
        have hpeq : ((k : ℤ) * -(m : ℤ), (k : ℤ) * (n : ℤ)) = p :=
          Prod.ext (by linarith) (by linarith)
        rw [hpeq]
    -- 2b. Bijectivity on D(X₁)
    · constructor
      · intro P Q hPQ
        have h' := congrArg (fun x => emb1 x.1) hPQ
        have hcomp : ∀ R : Polynomial ℂ,
            emb1 ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord1 m n, ht1⟩ : invSubalgebra1 a b) R).1) =
            Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single ((m : ℤ), -(n : ℤ)) 1) R := by
          intro R
          rw [← emb1_chartCoord1 m n]
          have : ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord1 m n, ht1⟩ : invSubalgebra1 a b) R).1) =
              Polynomial.aeval (R := ℂ) (chartCoord1 m n) R := by
            induction R using Polynomial.induction_on' with
            | add p q hp hq => simp [map_add, hp, hq]
            | monomial d c => simp
          rw [this, Polynomial.aeval_algHom_apply]
        rw [hcomp P, hcomp Q] at h'
        exact poly_aeval_single_inj hdp1_ne h'
      · rintro ⟨r, hr⟩
        have hsupp : ∀ p ∈ (emb1 r).coeff.support,
            ∃ k : ℕ, p.1 = (k : ℤ) * (m : ℤ) ∧ p.2 = -(k : ℤ) * (n : ℤ) := by
          intro p hp
          have hi0 : 0 ≤ p.1 := emb1_support_fst_nonneg r p hp
          have h2 : actL a b u2 (emb1 r) = emb1 r := by
            dsimp only [emb1]
            rw [← emb_locAction a b X1 (isUnit_polyAction_X1 a b) isUnit_toL_X1 u2 r, hr u2]
          have hcoeff := congrArg (fun f : LAlg => f.coeff p) h2
          rw [actL_apply] at hcoeff
          have hp0 : (emb1 r).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
          have hpow1 : (2 : ℂ) ^ ((a : ℤ) * p.1 + (b : ℤ) * p.2) = 1 :=
            mul_right_cancel₀ hp0 (by simpa [u2] using hcoeff)
          have hdeg : (a : ℤ) * p.1 + (b : ℤ) * p.2 = 0 := two_zpow_eq_one_iff hpow1
          have hdeg' : (n : ℤ) * p.1 + (m : ℤ) * p.2 = 0 := by
            have hgaZ : (g : ℤ) * n = a := by exact_mod_cast hga
            have hgbZ : (g : ℤ) * m = b := by exact_mod_cast hgb
            have h1 : (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2) = 0 := by
              calc
                (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2)
                    = ((g : ℤ) * n) * p.1 + ((g : ℤ) * m) * p.2 := by ring
                _ = (a : ℤ) * p.1 + (b : ℤ) * p.2 := by rw [← hgaZ, ← hgbZ]
                _ = 0 := hdeg
            exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hg.ne')
          lift p.1 to ℕ using hi0 with i hi
          have hdvd : m ∣ n * i := by
            refine Int.natCast_dvd_natCast.mp ⟨-p.2, ?_⟩
            push_cast
            linarith
          have hmi : m ∣ i := hcop.symm.dvd_of_dvd_mul_left hdvd
          rcases hmi with ⟨k, rfl⟩
          refine ⟨k, by push_cast; ring, ?_⟩
          have hmz : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
          apply mul_left_cancel₀ hmz
          push_cast at hdeg'
          linarith
        let P : Polynomial ℂ :=
          ∑ p ∈ (emb1 r).coeff.support, Polynomial.C ((emb1 r).coeff p) * Polynomial.X ^ (p.1.toNat / m)
        refine ⟨P, Subtype.ext ?_⟩
        apply emb1_injective
        have hcomp : emb1 ((Polynomial.aeval (R := ℂ)
            (⟨chartCoord1 m n, ht1⟩ : invSubalgebra1 a b) P).1) =
            Polynomial.aeval (R := ℂ) (AddMonoidAlgebra.single ((m : ℤ), -(n : ℤ)) 1) P := by
          rw [← emb1_chartCoord1 m n]
          have : ((Polynomial.aeval (R := ℂ)
              (⟨chartCoord1 m n, ht1⟩ : invSubalgebra1 a b) P).1) =
              Polynomial.aeval (R := ℂ) (chartCoord1 m n) P := by
            induction P using Polynomial.induction_on' with
            | add u v hu hv => simp [map_add, hu, hv]
            | monomial d c => simp
          rw [this, Polynomial.aeval_algHom_apply]
        rw [hcomp]
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          single_pow]
        conv_rhs => rw [← single_sum_coeff (emb1 r)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases hsupp p hp with ⟨k, hp1, hp2⟩
        have hk : p.1.toNat / m = k := by
          have : p.1.toNat = k * m := by omega
          rw [this, Nat.mul_div_cancel _ hm]
        rw [hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
        have hpeq : ((k : ℤ) * (m : ℤ), (k : ℤ) * -(n : ℤ)) = p :=
          Prod.ext (by linarith) (by linarith)
        rw [hpeq]
    -- 2c. Injectivity of `Polynomial.aeval (res0 (chartCoord0 m n))`
    · intro P Q hPQ
      have h' := congrArg emb01 hPQ
      have hres0 : emb01 (res0 (chartCoord0 m n)) = emb0 (chartCoord0 m n) :=
        (AlgHom.congr_fun emb0_eq_emb01_comp_res0 (chartCoord0 m n)).symm
      rw [← Polynomial.aeval_algHom_apply emb01, ← Polynomial.aeval_algHom_apply emb01, hres0,
        emb0_chartCoord0] at h'
      exact poly_aeval_single_inj hdp0_ne h'
    -- 2d. Overlap surjectivity on `D(X₀ * X₁)`
    · intro r hr
      let K : ℕ := (emb01 r).coeff.support.sup fun p => (-p.2).toNat
      let r' := (res0 (chartCoord0 m n)) ^ K * r
      have hr' : r' ∈ invSubalgebra01 a b :=
        mul_mem (pow_mem ht01 K) hr
      have hmul_eq : emb01 r' =
          AddMonoidAlgebra.single ((K : ℤ) * -(m : ℤ), (K : ℤ) * (n : ℤ)) 1 * emb01 r := by
        have hres0 : emb01 (res0 (chartCoord0 m n)) = emb0 (chartCoord0 m n) :=
          (AlgHom.congr_fun emb0_eq_emb01_comp_res0 (chartCoord0 m n)).symm
        rw [map_mul, map_pow, hres0, emb0_chartCoord0, single_pow]
      have hsupp : ∀ p ∈ (emb01 r').coeff.support,
          ∃ k : ℕ, p.1 = -(k : ℤ) * (m : ℤ) ∧ p.2 = (k : ℤ) * (n : ℤ) := by
        intro p hp
        have hp_nonneg : 0 ≤ p.2 := by
          rw [hmul_eq] at hp
          rcases coeff_mul_ne_zero hp with ⟨p1, hp1, p2, hp2, rfl⟩
          have hp10 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp1)
          subst hp10
          have hle : (-p2.2).toNat ≤ K := by
            change (-p2.2).toNat ≤ (emb01 r).coeff.support.sup fun p => (-p.2).toNat
            exact Finset.le_sup (f := fun p : ℤ × ℤ => (-p.2).toNat) hp2
          have : -p2.2 ≤ (K : ℤ) := by omega
          have hKn : (K : ℤ) ≤ (K : ℤ) * (n : ℤ) := by nlinarith
          simp only [Prod.snd_add]
          linarith
        have h2 : actL a b u2 (emb01 r') = emb01 r' := by
          dsimp only [emb01]
          rw [← emb_locAction a b (X0 * X1) (isUnit_polyAction_X01 a b) isUnit_toL_X01 u2 r', hr' u2]
        have hcoeff := congrArg (fun f : LAlg => f.coeff p) h2
        rw [actL_apply] at hcoeff
        have hp0 : (emb01 r').coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
        have hpow1 : (2 : ℂ) ^ ((a : ℤ) * p.1 + (b : ℤ) * p.2) = 1 :=
          mul_right_cancel₀ hp0 (by simpa [u2] using hcoeff)
        have hdeg : (a : ℤ) * p.1 + (b : ℤ) * p.2 = 0 := two_zpow_eq_one_iff hpow1
        have hdeg' : (n : ℤ) * p.1 + (m : ℤ) * p.2 = 0 := by
          have hgaZ : (g : ℤ) * n = a := by exact_mod_cast hga
          have hgbZ : (g : ℤ) * m = b := by exact_mod_cast hgb
          have h1 : (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2) = 0 := by
            calc
              (g : ℤ) * ((n : ℤ) * p.1 + (m : ℤ) * p.2)
                  = ((g : ℤ) * n) * p.1 + ((g : ℤ) * m) * p.2 := by ring
              _ = (a : ℤ) * p.1 + (b : ℤ) * p.2 := by rw [← hgaZ, ← hgbZ]
              _ = 0 := hdeg
          exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hg.ne')
        lift p.2 to ℕ using hp_nonneg with j hj
        have hdvd : n ∣ m * j := by
          refine Int.natCast_dvd_natCast.mp ⟨-p.1, ?_⟩
          push_cast
          linarith
        have hnj : n ∣ j := hcop.dvd_of_dvd_mul_left hdvd
        rcases hnj with ⟨k, rfl⟩
        refine ⟨k, ?_, by push_cast; ring⟩
        have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
        apply mul_left_cancel₀ hnz
        push_cast at hdeg'
        linarith
      let P : Polynomial ℂ :=
        ∑ p ∈ (emb01 r').coeff.support, Polynomial.C ((emb01 r').coeff p) * Polynomial.X ^ (p.2.toNat / n)
      refine ⟨P, K, ?_⟩
      apply emb01_injective
      change emb01 r' = emb01 (Polynomial.aeval (R := ℂ) (res0 (chartCoord0 m n)) P)
      have hres0 : emb01 (res0 (chartCoord0 m n)) = emb0 (chartCoord0 m n) :=
        (AlgHom.congr_fun emb0_eq_emb01_comp_res0 (chartCoord0 m n)).symm
      rw [← Polynomial.aeval_algHom_apply emb01, hres0, emb0_chartCoord0]
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, single_pow]
      conv_lhs => rw [← single_sum_coeff (emb01 r')]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases hsupp p hp with ⟨k, hp1, hp2⟩
      have hk : p.2.toNat / n = k := by
        have : p.2.toNat = k * n := by omega
        rw [this, Nat.mul_div_cancel _ hn]
      rw [hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
      have hpeq : ((k : ℤ) * -(m : ℤ), (k : ℤ) * (n : ℤ)) = p :=
        Prod.ext (by linarith) (by linarith)
      rw [hpeq]

end OMA.P_mo_368113

theorem OMA.solution : type_of% @OMA.S_mo_368113.main :=
  OMA.P_mo_368113.main_proof
