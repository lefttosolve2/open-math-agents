import OMAStatements.S_mo_481999

/-!
# Disproof of MO 481999 (Parametrization of indecomposable modules via quiver varieties)

We disprove the proposed parametrization over `k = ℂ` using the acyclic `3`-Kronecker quiver
`Q : 0 ⇒₃ 1` (two vertices `0, 1` and three parallel arrows `0, 1, 2 : 0 → 1`) with non-indivisible
dimension vector `α = (2, 2)`.

For every `(u, v) ∈ (ℂˣ)²`, choosing `a ∈ ℂ` with `a² = -u`, the representation
`M(u, v) = (I₂, diag(a, -a), [[0, -v], [1, 0]])` has scalar endomorphism ring `ℂ` (hence is
indecomposable), and an arbitrary `(2, 2)`-representation `(A₀, A₁, A₂)` is isomorphic to `M(u, v)`
if and only if `det A₀ ≠ 0` and the normalized matrices `B = A₀⁻¹ A₁`, `C = A₀⁻¹ A₂` satisfy
`tr B = 0`, `det B = u`, `tr C = 0`, `det C = v`, and `tr(B C) = 0`.

Suppose finitely many affine algebraic families `(V_i, A^{(i)})` (`i ∈ Fin n`) over `ℂ` produced
every indecomposable representation of `Q` of dimension `(2, 2)` up to isomorphism exactly once.
On each `V_i`, adjoining `(det A₀)^{-1}` and imposing `tr B = tr C = tr(B C) = 0` gives a finite-
type `ℂ`-algebra `S_i` with a `ℂ`-algebra map `φ_i : ℂ[u, v] → S_i` sending `(u, v)` to
`(det B, det C)`. For every minimal prime `𝔭` of `S_i`, the induced map
`φ_{i, 𝔭} : ℂ[u, v] → D = S_i / 𝔭` cannot be injective: since distinct `ℂ`-points of `D` over the
same `(u₀, v₀) ∈ (ℂˣ)²` would yield two distinct points of `V_i` giving isomorphic representations
`M(u₀, v₀)`, injectivity of `φ_{i, 𝔭}` forces `Frac(ℂ[u, v]) → Frac(D)` to be surjective (by
point-lifting and separability in characteristic `0`), pulling `(B, C)` back to `2 × 2` matrices
over `ℂ(u, v)` with `B² = -u I₂`, `C² = -v I₂`, and `B C + C B = 0`; yet the generic quaternion
algebra `(-u, -v)_{ℂ(u, v)}` is non-split because `P² + u R² + v W² = 0` has no nonzero solution in
`ℂ[u, v]`. Hence each `ker φ_{i, 𝔭}` contains a nonzero polynomial `h_{i, 𝔭} ∈ ℂ[u, v]`. As each
Noetherian ring `S_i` has only finitely many minimal primes, choosing `(u₀, v₀) ∈ (ℂˣ)²` outside
the zero locus of `∏_{i, 𝔭} h_{i, 𝔭}` yields an indecomposable `M(u₀, v₀)` missed by all `V_i`.
-/

namespace MO481999Proof

open OMA.S_mo_481999
open scoped BigOperators

/-! ## Section 1. The 3-Kronecker quiver and its `(2, 2)` quaternion representations -/

def mkAlgHomC {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) : R →ₐ[ℂ] S where
  toFun := f
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add
  commutes' := hf

abbrev Q3 : FiniteQuiver where
  Vertex := Fin 2
  Arrow := Fin 3
  instFintypeVertex := inferInstance
  instFintypeArrow := inferInstance
  src _ := 0
  tgt _ := 1

lemma hasNoOrientedCycles_Q3 : HasNoOrientedCycles Q3 := by
  rintro ⟨m, e, he⟩
  have h01 : (1 : Fin 2) = 0 := he 0
  exact absurd (congr_arg Fin.val h01) (by norm_num)

abbrev alpha2 : Q3.Vertex → ℕ := fun _ => 2

def matB (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; 0, -a]

def matC (v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -v; 1, 0]

def repAV (a v : ℂ) : QuiverRep ℂ Q3 alpha2
  | 0 => 1
  | 1 => matB a
  | 2 => matC v

lemma end_repAV_scalar {a v : ℂ} (ha : a ≠ 0)
    (E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hinter : ∀ f : Fin 3, E₁ * repAV a v f = repAV a v f * E₀) :
    ∃ c : ℂ, E₀ = c • 1 ∧ E₁ = c • 1 := by
  have h0 : E₁ = E₀ := by
    have := hinter 0
    change E₁ * 1 = 1 * E₀ at this
    simpa using this
  subst h0
  have h1 : E₁ * matB a = matB a * E₁ := hinter 1
  have h2 : E₁ * matC v = matC v * E₁ := hinter 2
  have h01 : E₁ 0 1 = 0 := by
    have := congr_fun (congr_fun h1 0) 1
    simp only [matB, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_neg] at this
    have h2a : (2 : ℂ) * a * E₁ 0 1 = 0 := by linear_combination -this
    exact (mul_eq_zero.mp h2a).resolve_left (mul_ne_zero two_ne_zero ha)
  have h10 : E₁ 1 0 = 0 := by
    have := congr_fun (congr_fun h1 1) 0
    simp only [matB, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, zero_add, add_zero, neg_mul] at this
    have h2a : (2 : ℂ) * a * E₁ 1 0 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2a).resolve_left (mul_ne_zero two_ne_zero ha)
  have h11 : E₁ 1 1 = E₁ 0 0 := by
    have := congr_fun (congr_fun h2 1) 0
    simp only [matC, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at this
    exact this
  refine ⟨E₁ 0 0, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

lemma isIndecomposableRep_repAV {a v : ℂ} (ha : a ≠ 0) :
    IsIndecomposableRep (repAV a v) := by
  refine ⟨⟨0, by norm_num⟩, ?_⟩
  rintro ⟨U, W, hcompl, hUne, hWne, hUinv, hWinv⟩
  let proj : ∀ i : Q3.Vertex, (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := fun i =>
    (U i).subtype.comp
      ((LinearMap.fst ℂ (U i) (W i)).comp (Submodule.prodEquivOfIsCompl (U i) (W i) (hcompl i)).symm.toLinearMap)
  have hproj_U : ∀ (i : Q3.Vertex) {x : Fin 2 → ℂ}, x ∈ U i → proj i x = x := by
    intro i x hx
    have heq : (Submodule.prodEquivOfIsCompl (U i) (W i) (hcompl i))
        (⟨x, hx⟩, ⟨0, (W i).zero_mem⟩) = x := by
      change x + 0 = x; exact add_zero x
    show ((U i).subtype ((LinearMap.fst ℂ (U i) (W i))
      (((U i).prodEquivOfIsCompl (W i) (hcompl i)).symm x))) = _
    conv_lhs => rw [← heq]
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hproj_W : ∀ (i : Q3.Vertex) {x : Fin 2 → ℂ}, x ∈ W i → proj i x = 0 := by
    intro i x hx
    have heq : (Submodule.prodEquivOfIsCompl (U i) (W i) (hcompl i))
        (⟨0, (U i).zero_mem⟩, ⟨x, hx⟩) = x := by
      change 0 + x = x; exact zero_add x
    show ((U i).subtype ((LinearMap.fst ℂ (U i) (W i))
      (((U i).prodEquivOfIsCompl (W i) (hcompl i)).symm x))) = _
    conv_lhs => rw [← heq]
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hdecomp : ∀ (i : Q3.Vertex) (x : Fin 2 → ℂ),
      proj i x ∈ U i ∧ x - proj i x ∈ W i := by
    intro i x
    let p := (Submodule.prodEquivOfIsCompl (U i) (W i) (hcompl i)).symm x
    have hsum : (p.1 : Fin 2 → ℂ) + (p.2 : Fin 2 → ℂ) = x :=
      (Submodule.prodEquivOfIsCompl (U i) (W i) (hcompl i)).apply_symm_apply x
    have hp1 : proj i x = (p.1 : Fin 2 → ℂ) := rfl
    refine ⟨hp1 ▸ p.1.2, ?_⟩
    have : x - proj i x = (p.2 : Fin 2 → ℂ) := by rw [hp1, ← hsum, add_sub_cancel_left]
    exact this ▸ p.2.2
  let E : Q3.Vertex → Matrix (Fin 2) (Fin 2) ℂ := fun i => LinearMap.toMatrix' (proj i)
  have hinter : ∀ f : Fin 3, E 1 * repAV a v f = repAV a v f * E 0 := by
    intro f
    apply Matrix.ext_of_mulVec_single
    intro j
    let x : Fin 2 → ℂ := Pi.single j 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hE0 : (E 0).mulVec x = proj 0 x := LinearMap.toMatrix'_mulVec (proj 0) x
    have hE1 : ∀ y, (E 1).mulVec y = proj 1 y := LinearMap.toMatrix'_mulVec (proj 1)
    rw [hE1, hE0]
    have ⟨hu, hw⟩ := hdecomp 0 x
    have hsplit : x = proj 0 x + (x - proj 0 x) := by abel
    have hmul : (repAV a v f).mulVec x =
        (repAV a v f).mulVec (proj 0 x) + (repAV a v f).mulVec (x - proj 0 x) := by
      conv_lhs => rw [hsplit]
      exact Matrix.mulVec_add _ _ _
    change proj 1 ((repAV a v f).mulVec x) = (repAV a v f).mulVec (proj 0 x)
    rw [hmul, map_add, hproj_U 1 (hUinv f _ hu), hproj_W 1 (hWinv f _ hw), add_zero]
  obtain ⟨c, hc0, hc1⟩ := end_repAV_scalar ha (E 0) (E 1) hinter
  have hE : ∀ i : Q3.Vertex, ∀ x : Fin 2 → ℂ, proj i x = c • x := by
    intro i x
    have hEi : E i = c • 1 := by fin_cases i <;> assumption
    rw [← LinearMap.toMatrix'_mulVec (proj i), show LinearMap.toMatrix' (proj i) = E i from rfl,
      hEi, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨iU, hiU⟩ := hUne
  obtain ⟨xU, hxU, hxUnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hiU
  have hc_one : c = 1 := by
    have := (hE iU xU).symm.trans (hproj_U iU hxU)
    have hsub : (c - 1) • xU = 0 := by rw [sub_smul, one_smul, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hxUnz)
  obtain ⟨iW, hiW⟩ := hWne
  obtain ⟨xW, hxW, hxWnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hiW
  have := (hE iW xW).symm.trans (hproj_W iW hxW)
  rw [hc_one, one_smul] at this
  exact hxWnz this

lemma mat2_sq_of_trace_zero {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (htr : M.trace = 0) : M * M = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h11 : M 1 1 = -M 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11] <;> ring

lemma mat2_anticomm_of_trace_zero {R : Type*} [CommRing R] (B C : Matrix (Fin 2) (Fin 2) R)
    (hB : B.trace = 0) (hC : C.trace = 0) (hBC : (B * C).trace = 0) :
    B * C + C * B = 0 := by
  have hB11 : B 1 1 = -B 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hB
    linear_combination hB
  have hC11 : C 1 1 = -C 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hC
    linear_combination hC
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hB11, hC11] at hBC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.zero_apply, hB11, hC11]
  · linear_combination hBC
  · ring
  · ring
  · linear_combination hBC

lemma quiverRepIso_repAV_iff {a v : ℂ} (ha : a ≠ 0) (hv : v ≠ 0)
    (N : QuiverRep ℂ Q3 alpha2) :
    QuiverRepIso N (repAV a v) ↔
      (N 0).det ≠ 0 ∧
      ∃ B C : Matrix (Fin 2) (Fin 2) ℂ,
        N 1 = N 0 * B ∧ N 2 = N 0 * C ∧
        B.trace = 0 ∧ B.det = -(a * a) ∧
        C.trace = 0 ∧ C.det = v ∧ (B * C).trace = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    let g0 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := g 0
    let g1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := g 1
    have h0 : g1.val * N 0 = g0.val := by simpa [repAV] using hg 0
    have h1 : g1.val * N 1 = matB a * g0.val := hg 1
    have h2 : g1.val * N 2 = matC v * g0.val := hg 2
    have hN0 : N 0 = g1.inv * g0.val := by
      calc N 0 = g1.inv * (g1.val * N 0) := by rw [← mul_assoc, g1.inv_val, one_mul]
        _ = g1.inv * g0.val := by rw [h0]
    have hdet0 : (N 0).det ≠ 0 := by
      have hu : IsUnit (N 0) := by rw [hN0]; exact (g1⁻¹ * g0).isUnit
      exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
    let B : Matrix (Fin 2) (Fin 2) ℂ := g0.inv * matB a * g0.val
    let C : Matrix (Fin 2) (Fin 2) ℂ := g0.inv * matC v * g0.val
    have hconj_tr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (g0.inv * X * g0.val).trace = X.trace := by
      intro X
      rw [Matrix.trace_mul_comm, ← mul_assoc, g0.val_inv, one_mul]
    have hconj_det : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (g0.inv * X * g0.val).det = X.det := by
      intro X
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul g0.inv, g0.inv_val,
        Matrix.det_one, one_mul]
    refine ⟨hdet0, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [B, hN0, mul_assoc]
      rw [← mul_assoc g0.val, g0.val_inv, one_mul, ← h1, ← mul_assoc, g1.inv_val, one_mul]
    · simp only [C, hN0, mul_assoc]
      rw [← mul_assoc g0.val, g0.val_inv, one_mul, ← h2, ← mul_assoc, g1.inv_val, one_mul]
    · rw [hconj_tr]; simp [matB, Matrix.trace, Fin.sum_univ_two]
    · rw [hconj_det]; simp [matB, Matrix.det_fin_two]
    · rw [hconj_tr]; simp [matC, Matrix.trace, Fin.sum_univ_two]
    · rw [hconj_det]; simp [matC, Matrix.det_fin_two]
    · have hBC : B * C = g0.inv * (matB a * matC v) * g0.val := by
        simp only [B, C, mul_assoc]
        rw [← mul_assoc g0.val, g0.val_inv, one_mul]
      rw [hBC, hconj_tr]; simp [matB, matC, Matrix.trace, Fin.sum_univ_two]
  · rintro ⟨hdet0, B, C, hN1, hN2, hBtr, hBdet, hCtr, hCdet, hBCtr⟩
    have hBsq : B * B = (a * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [mat2_sq_of_trace_zero B hBtr, hBdet, neg_neg]
    have hfact1 : (B - a • 1) * (B + a • 1) = 0 := by
      simp only [mul_add, sub_mul, hBsq, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
        smul_smul]
      abel
    have hne_pos : B + a • 1 ≠ 0 := by
      intro h
      have hB : B = (-a) • 1 := eq_neg_of_add_eq_zero_left h |>.trans (by simp)
      have : B.trace = -(2 * a) := by rw [Matrix.trace_fin_two, hB]; simp; ring
      exact mul_ne_zero two_ne_zero ha (neg_eq_zero.mp (this.symm.trans hBtr))
    have hne_neg : B - a • 1 ≠ 0 := by
      intro h
      have hB : B = a • 1 := sub_eq_zero.mp h
      have : B.trace = 2 * a := by rw [Matrix.trace_fin_two, hB]; simp; ring
      exact mul_ne_zero two_ne_zero ha (this.symm.trans hBtr)
    have hex_col : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ≠ 0 →
        ∃ j : Fin 2, (fun i => M i j) ≠ 0 := by
      intro M hM
      by_contra hall
      push Not at hall
      exact hM (Matrix.ext fun i j => congr_fun (hall j) i)
    obtain ⟨j₁, hj₁⟩ := hex_col (B + a • 1) hne_pos
    obtain ⟨j₂, hj₂⟩ := hex_col (B - a • 1) hne_neg
    let v₁ : Fin 2 → ℂ := fun i => (B + a • 1) i j₁
    let v₂ : Fin 2 → ℂ := fun i => (B - a • 1) i j₂
    have hv₁ : B.mulVec v₁ = a • v₁ := by
      have h0 : ((B - a • 1) * (B + a • 1)).mulVec (Pi.single j₁ 1) = 0 := by
        rw [hfact1, Matrix.zero_mulVec]
      have hv : (B + a • 1).mulVec (Pi.single j₁ 1) = v₁ := by
        ext i; fin_cases j₁ <;> simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← Matrix.mulVec_mulVec, hv, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h0
      exact sub_eq_zero.mp h0
    have hv₂ : B.mulVec v₂ = (-a) • v₂ := by
      have hfact2 : (B + a • 1) * (B - a • 1) = 0 := by
        simp only [mul_sub, add_mul, hBsq, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
          smul_smul]
        abel
      have h0 : ((B + a • 1) * (B - a • 1)).mulVec (Pi.single j₂ 1) = 0 := by
        rw [hfact2, Matrix.zero_mulVec]
      have hv : (B - a • 1).mulVec (Pi.single j₂ 1) = v₂ := by
        ext i; fin_cases j₂ <;> simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← Matrix.mulVec_mulVec, hv, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h0
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
    have hPdet : P.det ≠ 0 := by
      intro hdet
      obtain ⟨w, hwnz, hPw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hlin : w 0 • v₁ + w 1 • v₂ = 0 := by
        ext i
        have hi := congr_fun hPw i
        fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hi ⊢; linear_combination hi)
      have hBlin : (a * w 0) • v₁ - (a * w 1) • v₂ = 0 := by
        have := congr_arg B.mulVec hlin
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂, Matrix.mulVec_zero,
          smul_smul, neg_smul] at this
        ext i
        have hi := congr_fun this i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hi ⊢
        linear_combination hi
      have hw0 : w 0 = 0 := by
        have hsum : ((2 : ℂ) * a * w 0) • v₁ = 0 := by
          ext i
          have h1 := congr_fun hlin i
          have h2 := congr_fun hBlin i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
          linear_combination a * h1 + h2
        have hmul := (smul_eq_zero.mp hsum).resolve_right hj₁
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero ha)
      have hw1 : w 1 = 0 := by
        rw [hw0, zero_smul, zero_add] at hlin
        exact (smul_eq_zero.mp hlin).resolve_right hj₂
      exact hwnz (funext fun j => by fin_cases j <;> assumption)
    let Pu : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      (Matrix.isUnit_iff_isUnit_det P).mpr hPdet.isUnit |>.unit
    have hBP : B * Pu.val = Pu.val * matB a := by
      change B * P = P * matB a
      have hv10 := congr_fun hv₁ 0
      have hv11 := congr_fun hv₁ 1
      have hv20 := congr_fun hv₂ 0
      have hv21 := congr_fun hv₂ 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        neg_mul] at hv10 hv11 hv20 hv21
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [P, matB, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_neg];
         first | linear_combination hv10 | linear_combination hv11
               | linear_combination hv20 | linear_combination hv21)
    let C' : Matrix (Fin 2) (Fin 2) ℂ := Pu.inv * C * Pu.val
    have hC'tr : C'.trace = 0 := by
      change (Pu.inv * C * Pu.val).trace = 0
      rw [Matrix.trace_mul_comm, ← mul_assoc, Pu.val_inv, one_mul, hCtr]
    have hBC'tr : (matB a * C').trace = 0 := by
      have : matB a * C' = Pu.inv * (B * C) * Pu.val := by
        have hPB : Pu.inv * B = matB a * Pu.inv := by
          calc Pu.inv * B = Pu.inv * (B * Pu.val) * Pu.inv := by
                rw [mul_assoc, mul_assoc, Pu.val_inv, mul_one]
            _ = matB a * Pu.inv := by rw [hBP, ← mul_assoc, Pu.inv_val, one_mul]
        calc matB a * C' = (matB a * Pu.inv) * C * Pu.val := by simp only [C', mul_assoc]
        _ = Pu.inv * (B * C) * Pu.val := by rw [← hPB, mul_assoc Pu.inv B C]
      rw [this, Matrix.trace_mul_comm, ← mul_assoc, Pu.val_inv, one_mul, hBCtr]
    have hC'det : C'.det = v := by
      change (Pu.inv * C * Pu.val).det = v
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Pu.inv_val,
        Matrix.det_one, one_mul, hCdet]
    have hC'11 : C' 1 1 = -C' 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hC'tr
      linear_combination hC'tr
    have hC'00 : C' 0 0 = 0 := by
      simp only [matB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hC'11,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at hBC'tr
      have : (2 : ℂ) * a * C' 0 0 = 0 := by linear_combination hBC'tr
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero ha)
    rw [hC'00, neg_zero] at hC'11
    have hC'prod : C' 0 1 * C' 1 0 = -v := by
      simp only [Matrix.det_fin_two, hC'00, hC'11, mul_zero, zero_sub] at hC'det
      linear_combination -hC'det
    have hC'10 : C' 1 0 ≠ 0 := fun h => by rw [h, mul_zero] at hC'prod; exact hv (neg_eq_zero.mp hC'prod.symm)
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, C' 1 0]
    have hDdet : D.det ≠ 0 := by simp [D, Matrix.det_fin_two, hC'10]
    let Du : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      (Matrix.isUnit_iff_isUnit_det D).mpr hDdet.isUnit |>.unit
    have hBD : matB a * Du.val = Du.val * matB a := by
      change matB a * D = D * matB a
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [matB, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)
    have hC'D : C' * Du.val = Du.val * matC v := by
      change C' * D = D * matC v
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [D, matC, Matrix.mul_apply, Fin.sum_univ_two, hC'00, hC'11, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, mul_one, one_mul,
          add_zero, zero_add]
      exact hC'prod
    let Qu : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := Pu * Du
    let N0u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      (Matrix.isUnit_iff_isUnit_det (N 0)).mpr hdet0.isUnit |>.unit
    have hBQ : B * Qu.val = Qu.val * matB a := by
      change B * (Pu.val * Du.val) = Pu.val * Du.val * matB a
      rw [← mul_assoc, hBP, mul_assoc, hBD, mul_assoc]
    have hCQ : C * Qu.val = Qu.val * matC v := by
      change C * (Pu.val * Du.val) = Pu.val * Du.val * matC v
      have hPC : C * Pu.val = Pu.val * C' := by
        change C * Pu.val = Pu.val * (Pu.inv * C * Pu.val)
        rw [← mul_assoc, ← mul_assoc, Pu.val_inv, one_mul]
      rw [← mul_assoc, hPC, mul_assoc, hC'D, ← mul_assoc]
    refine ⟨fun i => if i = 0 then Qu⁻¹ else Qu⁻¹ * N0u⁻¹, fun f => ?_⟩
    change (Qu.inv * N0u.inv) * N f = repAV a v f * Qu.inv
    have hN0val : N 0 = N0u.val := rfl
    fin_cases f
    · change (Qu.inv * N0u.inv) * N0u.val = 1 * Qu.inv; rw [mul_assoc, N0u.inv_val, mul_one, one_mul]
    · change (Qu.inv * N0u.inv) * N 1 = matB a * Qu.inv
      rw [hN1, hN0val, mul_assoc Qu.inv, ← mul_assoc N0u.inv, N0u.inv_val, one_mul]
      calc Qu.inv * B = Qu.inv * (B * Qu.val) * Qu.inv := by
            rw [mul_assoc, mul_assoc, Qu.val_inv, mul_one]
        _ = matB a * Qu.inv := by rw [hBQ, ← mul_assoc, Qu.inv_val, one_mul]
    · change (Qu.inv * N0u.inv) * N 2 = matC v * Qu.inv
      rw [hN2, hN0val, mul_assoc Qu.inv, ← mul_assoc N0u.inv, N0u.inv_val, one_mul]
      calc Qu.inv * C = Qu.inv * (C * Qu.val) * Qu.inv := by
            rw [mul_assoc, mul_assoc, Qu.val_inv, mul_one]
        _ = matC v * Qu.inv := by rw [hCQ, ← mul_assoc, Qu.inv_val, one_mul]

/-! ## Section 2. Non-splitting of the generic quaternion algebra over `ℂ(u, v)` -/

abbrev P2 : Type := MvPolynomial (Fin 2) ℂ
abbrev K2 : Type := FractionRing P2

lemma no_poly_sq_relation :
    ∀ (d : ℕ) (P R W : Polynomial (Polynomial ℂ)),
      P.natDegree + R.natDegree + W.natDegree ≤ d →
      P ^ 2 + Polynomial.X * R ^ 2 + Polynomial.C Polynomial.X * W ^ 2 = 0 →
      P = 0 ∧ R = 0 ∧ W = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P R W hdeg heq
    have h1d : ∀ p w : Polynomial ℂ, p ^ 2 + Polynomial.X * w ^ 2 = 0 → p = 0 ∧ w = 0 := by
      intro p w hpw
      have hw : w = 0 := by
        by_contra hwnz
        have hrhs : -(Polynomial.X * w ^ 2) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hwnz))
        have hpeq : p ^ 2 = -(Polynomial.X * w ^ 2) := eq_neg_of_add_eq_zero_left hpw
        have hpnz : p ≠ 0 := fun h => hrhs (by simpa [h] using hpeq.symm)
        have hd := congr_arg Polynomial.natDegree hpeq
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow' (by simp [hpnz]),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hwnz),
          Polynomial.natDegree_X, Polynomial.natDegree_pow' (by simp [hwnz])] at hd
        omega
      subst hw
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        sq_eq_zero_iff] at hpw
      exact ⟨hpw, rfl⟩
    have hc0 : (P.coeff 0) ^ 2 + Polynomial.X * (W.coeff 0) ^ 2 = 0 := by
      have := congr_arg (fun F : Polynomial (Polynomial ℂ) => F.coeff 0) heq
      simpa [sq, Polynomial.mul_coeff_zero] using this
    obtain ⟨hP0, hW0⟩ := h1d _ _ hc0
    obtain ⟨P₁, hP₁⟩ := Polynomial.X_dvd_iff.mpr hP0
    obtain ⟨W₁, hW₁⟩ := Polynomial.X_dvd_iff.mpr hW0
    have heq1 : Polynomial.X * P₁ ^ 2 + R ^ 2 +
        Polynomial.X * Polynomial.C Polynomial.X * W₁ ^ 2 = 0 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := Polynomial ℂ))
      rw [mul_zero]
      linear_combination (hP₁ ▸ hW₁ ▸ heq :
        (Polynomial.X * P₁) ^ 2 + Polynomial.X * R ^ 2 +
          Polynomial.C Polynomial.X * (Polynomial.X * W₁) ^ 2 = 0)
    have hR0 : R.coeff 0 = 0 := by
      have := congr_arg (fun F : Polynomial (Polynomial ℂ) => F.coeff 0) heq1
      have hsq : (R.coeff 0) ^ 2 = 0 := by
        simpa [sq, Polynomial.mul_coeff_zero, mul_assoc] using this
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨R₁, hR₁⟩ := Polynomial.X_dvd_iff.mpr hR0
    have heq2 : P₁ ^ 2 + Polynomial.X * R₁ ^ 2 + Polynomial.C Polynomial.X * W₁ ^ 2 = 0 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := Polynomial ℂ))
      rw [mul_zero]
      linear_combination (hR₁ ▸ heq1 :
        Polynomial.X * P₁ ^ 2 + (Polynomial.X * R₁) ^ 2 +
          Polynomial.X * Polynomial.C Polynomial.X * W₁ ^ 2 = 0)
    by_cases hall : P₁ = 0 ∧ R₁ = 0 ∧ W₁ = 0
    · rcases hall with ⟨rfl, rfl, rfl⟩
      simp [hP₁, hR₁, hW₁]
    · have hdrop : ∀ (F F₁ : Polynomial (Polynomial ℂ)), F = Polynomial.X * F₁ →
          F₁.natDegree ≤ F.natDegree ∧ (F₁ ≠ 0 → F₁.natDegree + 1 = F.natDegree) := by
        intro F F₁ hF
        by_cases h0 : F₁ = 0
        · subst h0; simp
        · have : F.natDegree = 1 + F₁.natDegree := by
            rw [hF, Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
          exact ⟨by omega, fun _ => by omega⟩
      have dP := hdrop P P₁ hP₁
      have dR := hdrop R R₁ hR₁
      have dW := hdrop W W₁ hW₁
      have hlt : P₁.natDegree + R₁.natDegree + W₁.natDegree < d := by
        by_cases hP1 : P₁ = 0
        · by_cases hR1 : R₁ = 0
          · have hW1 : W₁ ≠ 0 := fun h => hall ⟨hP1, hR1, h⟩
            have := dW.2 hW1; omega
          · have := dR.2 hR1; omega
        · have := dP.2 hP1; omega
      obtain ⟨rfl, rfl, rfl⟩ := ih _ hlt P₁ R₁ W₁ le_rfl heq2
      exact absurd ⟨rfl, rfl, rfl⟩ hall

noncomputable def p2ToIter : P2 →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]

lemma p2ToIter_injective : Function.Injective p2ToIter := by
  let inv : Polynomial (Polynomial ℂ) →+* P2 :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
      (MvPolynomial.X 0)
  have hleft : Function.LeftInverse inv p2ToIter := by
    intro p
    change (inv.comp p2ToIter.toRingHom) p = RingHom.id P2 p
    refine RingHom.congr_fun ?_ p
    apply MvPolynomial.ringHom_ext
    · intro c; simp [inv, p2ToIter]
    · intro i; fin_cases i <;> simp [inv, p2ToIter]
  exact hleft.injective

lemma no_p2_sq_relation (p r w : P2)
    (h : p ^ 2 + MvPolynomial.X 0 * r ^ 2 + MvPolynomial.X 1 * w ^ 2 = 0) :
    p = 0 ∧ r = 0 ∧ w = 0 := by
  have himg := congr_arg p2ToIter h
  simp only [map_add, map_mul, map_pow, map_zero, p2ToIter, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at himg
  obtain ⟨hp, hr, hw⟩ := no_poly_sq_relation _ _ _ _ le_rfl himg
  exact ⟨p2ToIter_injective (by simpa [p2ToIter] using hp),
    p2ToIter_injective (by simpa [p2ToIter] using hr),
    p2ToIter_injective (by simpa [p2ToIter] using hw)⟩

lemma no_quat_matrices_K2 :
    ¬ ∃ B C : Matrix (Fin 2) (Fin 2) K2,
        B.trace = 0 ∧ B.det = algebraMap P2 K2 (MvPolynomial.X 0) ∧
        C.trace = 0 ∧ C.det = algebraMap P2 K2 (MvPolynomial.X 1) ∧
        (B * C).trace = 0 := by
  rintro ⟨B, C, hBtr, hBdet, hCtr, hCdet, hBCtr⟩
  let uK : K2 := algebraMap P2 K2 (MvPolynomial.X 0)
  let vK : K2 := algebraMap P2 K2 (MvPolynomial.X 1)
  have hBsq : B * B = (-uK) • 1 := by rw [mat2_sq_of_trace_zero B hBtr, hBdet]
  have hCsq : C * C = (-vK) • 1 := by rw [mat2_sq_of_trace_zero C hCtr, hCdet]
  have hanti : B * C + C * B = 0 := mat2_anticomm_of_trace_zero B C hBtr hCtr hBCtr
  have hno_eq : ∀ q₁ q₂ : K2, q₁ ^ 2 + uK * q₂ ^ 2 ≠ -vK := by
    intro q₁ q₂ heq
    obtain ⟨⟨p₁, s₁⟩, hs₁⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P2) q₁
    obtain ⟨⟨p₂, s₂⟩, hs₂⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P2) q₂
    have hs1nz : algebraMap P2 K2 s₁.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₁.2
    have hs2nz : algebraMap P2 K2 s₂.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₂.2
    have hq1 : q₁ * algebraMap P2 K2 s₁.1 = algebraMap P2 K2 p₁ := by
      rw [← hs₁, IsLocalization.mk'_spec]
    have hq2 : q₂ * algebraMap P2 K2 s₂.1 = algebraMap P2 K2 p₂ := by
      rw [← hs₂, IsLocalization.mk'_spec]
    let w : P2 := s₁.1 * s₂.1
    have hwnz : w ≠ 0 := mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
      (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
    have hcleared : algebraMap P2 K2
        ((p₁ * s₂.1) ^ 2 + MvPolynomial.X 0 * (p₂ * s₁.1) ^ 2 + MvPolynomial.X 1 * w ^ 2) = 0 := by
      simp only [w, map_add, map_mul, map_pow, ← hq1, ← hq2]
      have : (q₁ ^ 2 + uK * q₂ ^ 2 + vK) * (algebraMap P2 K2 s₁.1 * algebraMap P2 K2 s₂.1) ^ 2 = 0 := by
        rw [heq, neg_add_cancel, zero_mul]
      dsimp only [uK, vK] at this
      linear_combination this
    have hpoly := IsFractionRing.injective P2 K2 (hcleared.trans (map_zero _).symm)
    exact hwnz (no_p2_sq_relation _ _ _ hpoly).2.2
  have hB10 : B 1 0 ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun hBsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h0, mul_zero, add_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P2) (B 0 0)
    have hq : B 0 0 * algebraMap P2 K2 s.1 = algebraMap P2 K2 p := by
      rw [← hs, IsLocalization.mk'_spec]
    have hcleared : algebraMap P2 K2 (p ^ 2 + MvPolynomial.X 0 * s.1 ^ 2 + MvPolynomial.X 1 * 0 ^ 2) = 0 := by
      simp only [map_add, map_mul, map_pow, map_zero, ← hq]
      dsimp only [uK] at h00
      have h00' : B 0 0 * B 0 0 + algebraMap P2 K2 (MvPolynomial.X 0) = 0 := by
        linear_combination h00
      linear_combination h00' * (algebraMap P2 K2 s.1) ^ 2
    have hpoly := IsFractionRing.injective P2 K2 (hcleared.trans (map_zero _).symm)
    exact mem_nonZeroDivisors_iff_ne_zero.mp s.2 (no_p2_sq_relation _ _ _ hpoly).2.1
  let P : Matrix (Fin 2) (Fin 2) K2 := !![1, B 0 0; 0, B 1 0]
  have hPdet : P.det ≠ 0 := by simp [P, Matrix.det_fin_two, hB10]
  let Pu : (Matrix (Fin 2) (Fin 2) K2)ˣ :=
    (Matrix.isUnit_iff_isUnit_det P).mpr hPdet.isUnit |>.unit
  let B₀ : Matrix (Fin 2) (Fin 2) K2 := !![0, -uK; 1, 0]
  have hBP : B * Pu.val = Pu.val * B₀ := by
    change B * P = P * B₀
    have h00 := congr_fun (congr_fun hBsq 0) 0
    have h10 := congr_fun (congr_fun hBsq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one, mul_zero, Fin.isValue, one_ne_zero, ↓reduceIte] at h00 h10
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, P, B₀, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, one_mul, zero_mul,
        add_zero, zero_add]; try first | rfl | linear_combination h00 | linear_combination h10)
  have hBconj : Pu.inv * B * Pu.val = B₀ := by
    rw [mul_assoc, hBP, ← mul_assoc, Pu.inv_val, one_mul]
  let C' : Matrix (Fin 2) (Fin 2) K2 := Pu.inv * C * Pu.val
  have hanti' : B₀ * C' + C' * B₀ = 0 := by
    calc B₀ * C' + C' * B₀
        = Pu.inv * (B * C + C * B) * Pu.val := by
          simp only [← hBconj, C', mul_add, add_mul, mul_assoc]
          simp only [← mul_assoc Pu.val, Pu.val_inv, one_mul]
      _ = 0 := by rw [hanti, mul_zero, zero_mul]
  have hC'sq : C' * C' = (-vK) • 1 := by
    have : C' * C' = Pu.inv * (C * C) * Pu.val := by
      simp only [C', mul_assoc]; rw [← mul_assoc Pu.val, Pu.val_inv, one_mul]
    rw [this, hCsq, Matrix.mul_smul, Matrix.smul_mul, mul_one, Pu.inv_val]
  have hC'01 : C' 0 1 = uK * C' 1 0 := by
    have := congr_fun (congr_fun hanti' 0) 0
    simp only [B₀, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, neg_mul, zero_add, mul_zero, mul_one] at this
    linear_combination this
  have hsq00 := congr_fun (congr_fun hC'sq 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hC'01, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hsq00
  exact hno_eq (C' 0 0) (C' 1 0) (by linear_combination hsq00)

/-! ## Section 3. Point-lifting and birationality of injective algebraic maps from `ℂ[u, v]` -/

lemma exists_coeff_ne_zero_helper {R : Type*} [Semiring R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ k : ℕ, p.coeff k ≠ 0 := by
  by_contra h; push Not at h; exact hp (Polynomial.ext fun k => h k)

lemma exists_eval_ne_zero {p : P2} (hp : p ≠ 0) :
    ∃ u v : ℂ, MvPolynomial.eval ![u, v] p ≠ 0 := by
  have hF : p2ToIter p ≠ 0 := fun h => hp (p2ToIter_injective (by simpa using h))
  obtain ⟨k, hk⟩ := exists_coeff_ne_zero_helper hF
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((p2ToIter p).coeff k).roots.toFinset
  have hvnz : Polynomial.eval v ((p2ToIter p).coeff k) ≠ 0 := by
    intro h0
    apply hv
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hk]
    exact h0
  let q : Polynomial ℂ := (p2ToIter p).map (Polynomial.evalRingHom v)
  have hqnz : q ≠ 0 := fun h => hvnz (by simpa [q] using congr_arg (fun r => r.coeff k) h)
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset q.roots.toFinset
  have hunz : q.eval u ≠ 0 := fun h0 =>
    hu (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqnz).mpr h0))
  refine ⟨u, v, ?_⟩
  have heq : MvPolynomial.eval ![u, v] p = q.eval u := by
    let f1 : P2 →+* ℂ := MvPolynomial.eval ![u, v]
    let f2 : P2 →+* ℂ := (Polynomial.evalRingHom u).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom v)).comp p2ToIter.toRingHom)
    change f1 p = f2 p
    refine RingHom.congr_fun ?_ p
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f1, f2, p2ToIter]
    · intro i; fin_cases i <;> simp [f1, f2, p2ToIter]
  exact heq ▸ hunz

lemma exists_leading_integral_in_field {B L : Type*} [CommRing B] [IsDomain B] [Field L]
    [Algebra ℂ B] [Algebra ℂ L] [Algebra B L] (hinj : Function.Injective (algebraMap B L))
    {y : L} (hy : IsAlgebraic B y) :
    ∃ c : B, c ≠ 0 ∧ ∀ (A : Subalgebra ℂ L)
      (_hcomp : ∀ b : B, algebraMap B L b ∈ A),
      (algebraMap B L c)⁻¹ ∈ A → IsIntegral A y := by
  obtain ⟨P, hPnz, hPy⟩ := hy
  let d : ℕ := P.natDegree
  let c : B := P.leadingCoeff
  have hcnz : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPnz
  refine ⟨c, hcnz, fun A hcomp hcinv => ?_⟩
  have hcnzL : algebraMap B L c ≠ 0 := fun h => hcnz (hinj (h.trans (map_zero _).symm))
  let cinvA : A := ⟨(algebraMap B L c)⁻¹, hcinv⟩
  let f : B →+* A :=
    { toFun := fun b => ⟨algebraMap B L b, hcomp b⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let Q : Polynomial A := Polynomial.C cinvA * P.map f
  have hQmon : Q.Monic := by
    have hdeg : (P.map f).natDegree = d := by
      refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero f ?_
      intro h0
      exact hcnzL (congr_arg Subtype.val h0)
    have hlead : Q.coeff d = 1 := by
      simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      exact Subtype.ext (show (algebraMap B L c)⁻¹ * algebraMap B L (P.coeff d) = 1 from
        inv_mul_cancel₀ hcnzL)
    have hle : Q.natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans hdeg.le
    have hge : d ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, le_antisymm hle hge, hlead]
  refine ⟨Q, hQmon, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
  have hcomp' : (algebraMap A L).comp f = algebraMap B L := by ext b; rfl
  rw [hcomp']
  exact mul_eq_zero_of_right _ hPy

lemma lift_algHom_integral_subalgebra {L : Type*} [Field L] [Algebra ℂ L]
    {A C : Subalgebra ℂ L} (hAC : A ≤ C)
    (hint : ∀ z : C, IsIntegral A z.1)
    (χ : A →ₐ[ℂ] ℂ) :
    ∃ χ' : C →ₐ[ℂ] ℂ, ∀ a : A, χ' ⟨a.1, hAC a.2⟩ = χ a := by
  let inc : A →ₐ[ℂ] C := Subalgebra.inclusion hAC
  let _ : Algebra A C := inc.toRingHom.toAlgebra
  have : Algebra.IsIntegral A C := ⟨fun z => by
    obtain ⟨P, hPm, hPz⟩ := hint z
    refine ⟨P, hPm, Subtype.ext ?_⟩
    have h1 : (Polynomial.eval₂ (algebraMap A C) z P).1 =
        Polynomial.eval₂ (algebraMap A L) z.1 P := by
      have hrw := Polynomial.hom_eval₂ P inc.toRingHom C.val.toRingHom z
      exact hrw
    exact h1.trans hPz⟩
  have hsurj : Function.Surjective χ.toRingHom := fun w =>
    ⟨algebraMap ℂ A w, χ.commutes w⟩
  let 𝔪 : Ideal A := RingHom.ker χ.toRingHom
  have : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective χ.toRingHom hsurj
  have hbot : Ideal.comap (algebraMap A C) (⊥ : Ideal C) ≤ 𝔪 := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have ha0 : a = 0 := Subtype.ext (show (inc a).1 = 0 from congr_arg Subtype.val ha)
    rw [ha0]; exact 𝔪.zero_mem
  obtain ⟨𝔐, h𝔐max, h𝔐over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) 𝔪 hbot
  have : Field (C ⧸ 𝔐) := Ideal.Quotient.field 𝔐
  let qC : C →ₐ[ℂ] C ⧸ 𝔐 := Ideal.Quotient.mkₐ ℂ 𝔐
  -- Show `C ⧸ 𝔐` is integral over `ℂ`, hence `algebraMap ℂ (C ⧸ 𝔐)` is bijective.
  have hA_in_C : ∀ a : A, qC (inc a) = algebraMap ℂ (C ⧸ 𝔐) (χ a) := by
    intro a
    have hmem : a - algebraMap ℂ A (χ a) ∈ 𝔪 := by
      simp [𝔪, RingHom.mem_ker, map_sub, χ.commutes]
    rw [← h𝔐over, Ideal.mem_comap] at hmem
    have hmem' : inc a - inc (algebraMap ℂ A (χ a)) ∈ 𝔐 := by
      rw [← map_sub]; exact hmem
    have hq : qC (inc a - inc (algebraMap ℂ A (χ a))) = 0 := by
      change Ideal.Quotient.mk 𝔐 (inc a - inc (algebraMap ℂ A (χ a))) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem'
    rw [map_sub, AlgHom.commutes, AlgHom.commutes] at hq
    exact sub_eq_zero.mp hq
  have : Algebra.IsIntegral ℂ (C ⧸ 𝔐) := ⟨by
    intro u
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨P, hPm, hPz⟩ := Algebra.IsIntegral.isIntegral (R := A) z
    refine ⟨P.map χ.toRingHom, hPm.map χ.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hfun : (algebraMap ℂ (C ⧸ 𝔐)).comp χ.toRingHom = qC.toRingHom.comp inc.toRingHom := by
      ext a; exact (hA_in_C a).symm
    have hzeq : Ideal.Quotient.mk 𝔐 z = qC.toRingHom z := rfl
    rw [hfun, hzeq, ← Polynomial.hom_eval₂]
    change qC (Polynomial.eval₂ (algebraMap A C) z P) = 0
    rw [hPz, map_zero]⟩
  have hbij : Function.Bijective (algebraMap ℂ (C ⧸ 𝔐)) :=
    ⟨RingHom.injective _, (fun u => by
      have hint_u : IsIntegral ℂ u := Algebra.IsIntegral.isIntegral u
      let q : Polynomial ℂ := minpoly ℂ u
      have hqm : q.Monic := minpoly.monic hint_u
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q
        (by rw [Polynomial.degree_eq_natDegree hqm.ne_zero]
            exact_mod_cast (minpoly.natDegree_pos hint_u).ne')
      obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hqirr : Irreducible q := minpoly.irreducible hint_u
      have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C c) :=
        (Polynomial.irreducible_X_sub_C c).not_isUnit
      have hwunit : IsUnit w := (hqirr.isUnit_or_isUnit hw).resolve_left hnotunit
      have hqu : Polynomial.aeval u q = 0 := minpoly.aeval ℂ u
      rw [hw, map_mul] at hqu
      have hwu : IsUnit (Polynomial.aeval u w) := hwunit.map (Polynomial.aeval u).toRingHom.toMonoidHom
      have h0 : Polynomial.aeval u (Polynomial.X - Polynomial.C c) = 0 :=
        (mul_eq_zero.mp hqu).resolve_right hwu.ne_zero
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact ⟨c, (sub_eq_zero.mp h0).symm⟩)⟩
  let e : ℂ ≃+* (C ⧸ 𝔐) := RingEquiv.ofBijective (algebraMap ℂ (C ⧸ 𝔐)) hbij
  let invAlg : (C ⧸ 𝔐) →ₐ[ℂ] ℂ :=
    (mkAlgHomC (e.symm.toRingHom) (fun w => e.injective (by change e (e.symm (e w)) = e w; simp)))
  refine ⟨invAlg.comp qC, fun a => ?_⟩
  change invAlg (qC (inc a)) = χ a
  rw [hA_in_C a, invAlg.commutes]; rfl

lemma localize_away_lift_inj {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hf : Function.Injective (algebraMap R S)) (g : R) (hgu : IsUnit (algebraMap R S g)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away g) g hgu) := by
  let j : Localization.Away g →+* S := IsLocalization.Away.lift g hgu
  intro x y hxy
  obtain ⟨⟨a, sm⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
  obtain ⟨⟨b, sn⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) y
  dsimp only at hxy ⊢
  refine IsLocalization.mk'_eq_of_eq (by
    have heq : b * sm.1 = a * sn.1 := hf (by
      have hu : j (IsLocalization.mk' (Localization.Away g) a sm) *
          algebraMap R S sm.1 = algebraMap R S a := by
        rw [show algebraMap R S sm.1 = j (algebraMap R (Localization.Away g) sm.1) from
            (IsLocalization.Away.lift_eq (S := Localization.Away g) g hgu sm.1).symm,
          ← map_mul, IsLocalization.mk'_spec]
        exact IsLocalization.Away.lift_eq (S := Localization.Away g) g hgu a
      have hv : j (IsLocalization.mk' (Localization.Away g) b sn) *
          algebraMap R S sn.1 = algebraMap R S b := by
        rw [show algebraMap R S sn.1 = j (algebraMap R (Localization.Away g) sn.1) from
            (IsLocalization.Away.lift_eq (S := Localization.Away g) g hgu sn.1).symm,
          ← map_mul, IsLocalization.mk'_spec]
        exact IsLocalization.Away.lift_eq (S := Localization.Away g) g hgu b
      have hxy' : j (IsLocalization.mk' (Localization.Away g) a sm) =
          j (IsLocalization.mk' (Localization.Away g) b sn) := hxy
      rw [map_mul, map_mul, ← hu, ← hv, hxy', mul_assoc,
        mul_comm (algebraMap R S sn.1), ← mul_assoc])
    change sm.1 * b = sn.1 * a; rw [mul_comm, heq, mul_comm])

lemma isAlgebraic_inv_of_isIntegral {F L : Type*} [Field F] [Field L] [Algebra F L]
    {z : L} (hz : z ≠ 0) (hint : IsIntegral F z) : IsAlgebraic F z⁻¹ := by
  obtain ⟨Q, hQm, hQz⟩ := hint
  let d := Q.natDegree
  let R : Polynomial F := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (Q.coeff i)
  have hRnz : R ≠ 0 := fun h0 => by
    have hc := congr_arg (fun p => p.coeff 0) h0
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single d (fun b hb _ => if_neg (by
        have := Finset.mem_range.mp hb; omega))
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
      if_pos (Nat.sub_self d)] at hc
    exact one_ne_zero (hQm.symm.trans hc)
  refine ⟨R, hRnz, mul_left_cancel₀ (pow_ne_zero d hz) ?_⟩
  rw [mul_zero, Polynomial.aeval_def, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      z ^ d * Polynomial.eval₂ (algebraMap F L) z⁻¹ (Polynomial.monomial (d - i) (Q.coeff i)) =
      algebraMap F L (Q.coeff i) * z ^ i := fun i hi => by
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, ← mul_assoc, mul_comm (z ^ d), mul_assoc]; congr 1
    rw [show z ^ d = z ^ i * z ^ (d - i) by rw [← pow_add, Nat.add_sub_of_le hid],
      mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Polynomial.eval₂_eq_sum_range]
  exact hQz

lemma isAlgebraic_of_fractionRing {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L)) {z : L}
    (halg : let _ : Algebra (FractionRing R) L := (IsFractionRing.lift hinj).toAlgebra
      IsAlgebraic (FractionRing R) z) : IsAlgebraic R z := by
  classical
  let K : Type _ := FractionRing R
  let j : K →+* L := IsFractionRing.lift hinj
  let _ : Algebra K L := j.toAlgebra
  obtain ⟨P, hPn, hP0⟩ := halg
  have hpair : ∀ n : ℕ, ∃ (a : R) (s : nonZeroDivisors R),
      IsLocalization.mk' K a s = P.coeff n := fun n => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff n)
    exact ⟨a, s, h⟩
  choose num den hden using hpair
  let D : R := P.support.prod fun n => (den n).1
  let P₀ : Polynomial R := P.support.sum fun n =>
    Polynomial.monomial n (num n * (P.support.erase n).prod fun m => (den m).1)
  have hP₀c : ∀ n : ℕ, P₀.coeff n =
      if n ∈ P.support then num n * (P.support.erase n).prod (fun m => (den m).1) else 0 := by
    intro n; simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [if_pos hn, Finset.sum_eq_single n (fun m _ hm => if_neg (by rintro rfl; exact hm rfl))
        (fun h => absurd hn h), if_pos rfl]
    · rw [if_neg hn, Finset.sum_eq_zero fun m hm => if_neg (by rintro rfl; exact hn hm)]
  have hrel : ∀ n ∈ P.support, algebraMap R L (P₀.coeff n) = algebraMap R L D * j (P.coeff n) := by
    intro n hn; rw [hP₀c n, if_pos hn]
    have hD : D = (den n).1 * (P.support.erase n).prod fun m => (den m).1 :=
      (Finset.mul_prod_erase P.support (fun m => (den m).1) hn).symm
    have hmk : algebraMap R L (num n) = j (P.coeff n) * algebraMap R L (den n).1 := by
      have := congr_arg j (IsLocalization.mk'_spec K (num n) (den n))
      rw [hden n, map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at this
      exact this.symm
    rw [hD, map_mul, map_mul, hmk]; ring
  have hDnz : algebraMap R L D ≠ 0 := (map_ne_zero_iff _ hinj).mpr
    (Finset.prod_ne_zero_iff.mpr fun n _ => mem_nonZeroDivisors_iff_ne_zero.mp (den n).2)
  have hP₀n : P₀ ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hPn
    have hc := hrel n hn; rw [h0, Polynomial.coeff_zero, map_zero] at hc
    exact Polynomial.mem_support_iff.mp hn (j.injective
      (((mul_eq_zero.mp hc.symm).resolve_left hDnz).trans (map_zero j).symm))
  refine ⟨P₀, hP₀n, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hsub : P₀.support ⊆ P.support := fun n hn => by_contra fun hnp =>
    Polynomial.mem_support_iff.mp hn (by rw [hP₀c n, if_neg hnp])
  rw [Finset.sum_subset hsub (fun _ _ hn => by
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, zero_mul])]
  trans algebraMap R L D * Polynomial.aeval z P
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => by rw [hrel n hn, mul_assoc]; rfl
  · rw [hP0, mul_zero]

lemma isAlgebraic_inv_eval₂ {R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    (hinj : Function.Injective (algebraMap R L)) {x y : L} (hx : IsAlgebraic R x)
    (G : Polynomial R) (hy : y = Polynomial.eval₂ (algebraMap R L) x G) (hynz : y ≠ 0) :
    IsAlgebraic R y⁻¹ := by
  let K : Type _ := FractionRing R
  let _ : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  have hxK : IsAlgebraic K x := by
    obtain ⟨P, hPn, hP0⟩ := hx
    refine ⟨P.map (algebraMap R K),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hPn, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K L).comp (algebraMap R K) = algebraMap R L from
        RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r]
    exact hP0
  have hyK : IsIntegral K y := by
    rw [hy]
    exact Polynomial.induction_on' G
      (fun _ _ hp hq => by rw [Polynomial.eval₂_add]; exact hp.add hq)
      (fun n r => by
        rw [Polynomial.eval₂_monomial, show algebraMap R L r =
          algebraMap K L (algebraMap R K r) from (IsFractionRing.lift_algebraMap hinj r).symm]
        exact isIntegral_algebraMap.mul (hxK.isIntegral.pow n))
  exact isAlgebraic_of_fractionRing hinj (isAlgebraic_inv_of_isIntegral hynz hyK)

lemma lift_algHom_two_algebraic {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Field L] [Algebra ℂ L] (iRL : R →ₐ[ℂ] L) (hinj : Function.Injective iRL)
    {z₁ z₂ : L}
    (h1 : let _ : Algebra R L := iRL.toRingHom.toAlgebra; IsAlgebraic R z₁)
    (h2 : let _ : Algebra R L := iRL.toRingHom.toAlgebra; IsAlgebraic R z₂) :
    ∃ g : R, g ≠ 0 ∧ ∀ χ : R →ₐ[ℂ] ℂ, χ g ≠ 0 →
      ∃ (C : Subalgebra ℂ L) (χC : C →ₐ[ℂ] ℂ),
        z₁ ∈ C ∧ z₂ ∈ C ∧ ∀ r : R, ∃ hr : iRL r ∈ C, χC ⟨iRL r, hr⟩ = χ r := by
  let _ : Algebra R L := iRL.toRingHom.toAlgebra
  have hinjR : Function.Injective (algebraMap R L) := hinj
  obtain ⟨c₁, hc₁nz, hc₁int⟩ := exists_leading_integral_in_field hinjR h1
  obtain ⟨c₂, hc₂nz, hc₂int⟩ := exists_leading_integral_in_field hinjR h2
  let g : R := c₁ * c₂
  have hgnz : g ≠ 0 := mul_ne_zero hc₁nz hc₂nz
  refine ⟨g, hgnz, fun χ hχ => ?_⟩
  have hgL : algebraMap R L g ≠ 0 := (map_ne_zero_iff _ hinjR).mpr hgnz
  let locMap : Localization.Away g →ₐ[ℂ] L :=
    mkAlgHomC (IsLocalization.Away.lift g (Ne.isUnit hgL)) (fun c => by
      change IsLocalization.Away.lift g (Ne.isUnit hgL)
        (algebraMap R (Localization.Away g) (algebraMap ℂ R c)) = algebraMap ℂ L c
      rw [IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hgL)]
      exact iRL.commutes c)
  have hloc_inj : Function.Injective locMap := localize_away_lift_inj hinjR g (Ne.isUnit hgL)
  let A : Subalgebra ℂ L := locMap.range
  have hR_in_A : ∀ r : R, algebraMap R L r ∈ A := fun r =>
    ⟨algebraMap R (Localization.Away g) r,
      IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hgL) r⟩
  have hginv_in_A : (algebraMap R L g)⁻¹ ∈ A := ⟨IsLocalization.Away.invSelf g,
    mul_left_cancel₀ hgL (by
      have h0 := congr_arg
        (IsLocalization.Away.lift (S := Localization.Away g) g (Ne.isUnit hgL))
        (IsLocalization.Away.mul_invSelf (S := Localization.Away g) g)
      rw [map_mul, map_one,
        IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hgL) g] at h0
      exact h0.trans (mul_inv_cancel₀ hgL).symm)⟩
  have hc1inv : (algebraMap R L c₁)⁻¹ ∈ A := by
    have hc1L := (map_ne_zero_iff _ hinjR).mpr hc₁nz
    rw [show (algebraMap R L c₁)⁻¹ = algebraMap R L c₂ * (algebraMap R L g)⁻¹ from
      mul_left_cancel₀ hc1L (by
        rw [mul_inv_cancel₀ hc1L, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hgL])]
    exact A.mul_mem (hR_in_A c₂) hginv_in_A
  have hc2inv : (algebraMap R L c₂)⁻¹ ∈ A := by
    have hc2L := (map_ne_zero_iff _ hinjR).mpr hc₂nz
    rw [show (algebraMap R L c₂)⁻¹ = algebraMap R L c₁ * (algebraMap R L g)⁻¹ from
      mul_left_cancel₀ hc2L (by
        rw [mul_inv_cancel₀ hc2L, ← mul_assoc, ← map_mul, mul_comm c₂ c₁, mul_inv_cancel₀ hgL])]
    exact A.mul_mem (hR_in_A c₁) hginv_in_A
  let C : Subalgebra ℂ L := Algebra.adjoin ℂ ((A : Set L) ∪ {z₁, z₂})
  have hAC : A ≤ C := fun a ha => Algebra.subset_adjoin (Set.mem_union_left _ ha)
  have hintC : ∀ z : C, IsIntegral A z.1 := fun z =>
    Algebra.adjoin_induction
      (fun y hy => hy.elim
        (fun hyA => by
          change IsIntegral A (algebraMap A L ⟨y, hyA⟩); exact isIntegral_algebraMap)
        (fun hy2 => by
          rcases hy2 with rfl | hy2
          · exact hc₁int A hR_in_A hc1inv
          · rw [Set.mem_singleton_iff.mp hy2]; exact hc₂int A hR_in_A hc2inv))
      (fun c => by
        change IsIntegral A (algebraMap A L (algebraMap ℂ A c)); exact isIntegral_algebraMap)
      (fun _ _ _ _ => IsIntegral.add) (fun _ _ _ _ => IsIntegral.mul) z.2
  let eA : Localization.Away g ≃ₐ[ℂ] A := AlgEquiv.ofBijective locMap.rangeRestrict
    ⟨fun u v h => hloc_inj (congr_arg Subtype.val h),
      fun y => by obtain ⟨u, hu⟩ := y.2; exact ⟨u, Subtype.ext hu⟩⟩
  let χloc : Localization.Away g →ₐ[ℂ] ℂ :=
    mkAlgHomC (IsLocalization.Away.lift g (Ne.isUnit hχ)) (fun c => by
      change IsLocalization.Away.lift g (Ne.isUnit hχ)
        (algebraMap R (Localization.Away g) (algebraMap ℂ R c)) = c
      rw [IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hχ)]
      exact χ.commutes c)
  obtain ⟨χC, hχC⟩ := lift_algHom_integral_subalgebra hAC hintC (χloc.comp eA.symm.toAlgHom)
  refine ⟨C, χC, Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert _ _)),
    Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)),
    fun r => ⟨hAC (hR_in_A r), (hχC ⟨iRL r, hR_in_A r⟩).trans ?_⟩⟩
  have he : eA.symm ⟨iRL r, hR_in_A r⟩ = algebraMap R (Localization.Away g) r :=
    eA.injective ((eA.apply_symm_apply _).trans (Subtype.ext
      (IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hgL) r).symm))
  change χloc (eA.symm ⟨iRL r, hR_in_A r⟩) = χ r
  rw [he]
  exact IsLocalization.Away.lift_eq (S := Localization.Away g) g (Ne.isUnit hχ) r

/-- Chevalley-style generic point-lifting for a finitely generated domain extension over `ℂ`. -/
lemma exists_lift_point_of_adjoin {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D] :
    ∀ (s : Finset D) (B : Subalgebra ℂ D),
      Algebra.adjoin B (s : Set D) = ⊤ →
      ∃ g : B, g ≠ 0 ∧ ∀ χ : B →ₐ[ℂ] ℂ, χ g ≠ 0 →
        ∃ χ' : D →ₐ[ℂ] ℂ, ∀ b : B, χ' b.1 = χ b := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B hB
    refine ⟨1, one_ne_zero, fun χ _ => ?_⟩
    have htop : ∀ d : D, d ∈ B := fun d => by
      have : d ∈ (⊤ : Subalgebra B D) := Algebra.mem_top
      rw [← hB, Finset.coe_empty, Algebra.adjoin_empty] at this
      obtain ⟨b, hb⟩ := Algebra.mem_bot.mp this
      exact hb ▸ b.2
    refine ⟨{ toFun := fun d => χ ⟨d, htop d⟩
              map_one' := map_one χ
              map_mul' := fun a b => map_mul χ ⟨a, htop a⟩ ⟨b, htop b⟩
              map_zero' := map_zero χ
              map_add' := fun a b => map_add χ ⟨a, htop a⟩ ⟨b, htop b⟩
              commutes' := fun c => χ.commutes c }, fun _ => rfl⟩
  | @insert x s hxs ih =>
    intro B hB
    let B₁ : Subalgebra ℂ D :=
      Algebra.adjoin ℂ ((B : Set D) ∪ {x})
    have hBB₁ : B ≤ B₁ := fun b hb => Algebra.subset_adjoin (Set.mem_union_left _ hb)
    have hxB₁ : x ∈ B₁ := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    have hsB₁ : Algebra.adjoin B₁ (s : Set D) = ⊤ := by
      rw [eq_top_iff]
      intro d _
      have hd : d ∈ Algebra.adjoin B ((insert x s : Finset D) : Set D) := by rw [hB]; trivial
      refine Algebra.adjoin_induction (fun y hy => ?_)
        (fun b => by
          let b₁ : B₁ := ⟨b.1, hBB₁ b.2⟩
          exact Subalgebra.algebraMap_mem (Algebra.adjoin B₁ (s : Set D)) b₁)
        (fun _ _ _ _ => Subalgebra.add_mem _) (fun _ _ _ _ => Subalgebra.mul_mem _) hd
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
      rcases hy with hyx | hys
      · rw [hyx]; exact Subalgebra.algebraMap_mem (Algebra.adjoin B₁ (s : Set D)) (⟨x, hxB₁⟩ : B₁)
      · exact Algebra.subset_adjoin hys
    obtain ⟨g₁, hg₁nz, hlift₁⟩ := ih B₁ hsB₁
    let ev : Polynomial B →ₐ[ℂ] B₁ :=
      (mkAlgHomC (Polynomial.eval₂RingHom (Subalgebra.inclusion hBB₁).toRingHom ⟨x, hxB₁⟩) (fun c => by simp))
    have hev_surj : Function.Surjective ev := by
      intro z
      have hz : z.1 ∈ Algebra.adjoin ℂ ((B : Set D) ∪ {x}) := z.2
      have hmem : z ∈ ev.range := by
        suffices ∀ w ∈ Algebra.adjoin ℂ ((B : Set D) ∪ {x}),
            ∃ p : Polynomial B, (ev p).1 = w by
          obtain ⟨p, hp⟩ := this z.1 hz
          exact ⟨p, Subtype.ext hp⟩
        intro w hw
        refine Algebra.adjoin_induction (fun y hy => ?_)
          (fun c => ⟨Polynomial.C (algebraMap ℂ B c), by
            simp [ev, mkAlgHomC]⟩)
          (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add]; exact congr_arg₂ (· + ·) hp hq⟩)
          (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [map_mul]; exact congr_arg₂ (· * ·) hp hq⟩) hw
        rcases hy with hyB | hyx
        · exact ⟨Polynomial.C ⟨y, hyB⟩, by simp [ev, mkAlgHomC]⟩
        · rw [Set.mem_singleton_iff.mp hyx]
          exact ⟨Polynomial.X, by simp [ev, mkAlgHomC]⟩
      exact hmem
    obtain ⟨G, hG⟩ := hev_surj g₁
    have hGnz : G ≠ 0 := fun h => hg₁nz (by rw [← hG, h, map_zero])
    by_cases hker : RingHom.ker ev.toRingHom = ⊥
    · -- Transcendental step: `ev : Polynomial B ≃ₐ[ℂ] B₁`.
      have hev_inj : Function.Injective ev :=
        (RingHom.injective_iff_ker_eq_bot ev.toRingHom).mpr hker
      let eB : Polynomial B ≃ₐ[ℂ] B₁ := AlgEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩
      obtain ⟨k, hk⟩ := exists_coeff_ne_zero_helper hGnz
      refine ⟨G.coeff k, hk, fun χ hχ => ?_⟩
      let Gc : Polynomial ℂ := G.map χ.toRingHom
      have hGcnz : Gc ≠ 0 := fun h => hχ (by simpa [Gc] using congr_arg (fun p => p.coeff k) h)
      obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset Gc.roots.toFinset
      have hαnz : Gc.eval α ≠ 0 := fun h0 =>
        hα (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGcnz).mpr h0))
      let ψ : Polynomial B →ₐ[ℂ] ℂ :=
        (mkAlgHomC (Polynomial.eval₂RingHom χ.toRingHom α) (fun c => by simp [χ.commutes]))
      let χ₁ : B₁ →ₐ[ℂ] ℂ := ψ.comp eB.symm.toAlgHom
      have hχ₁g : χ₁ g₁ ≠ 0 := by
        have : eB.symm g₁ = G := eB.injective ((eB.apply_symm_apply g₁).trans hG.symm)
        change ψ (eB.symm g₁) ≠ 0
        rw [this]
        have hψG : ψ G = Gc.eval α := by
          simp [ψ, mkAlgHomC, Gc, Polynomial.eval_map]
        exact hψG.symm ▸ hαnz
      obtain ⟨χ', hχ'⟩ := hlift₁ χ₁ hχ₁g
      refine ⟨χ', fun b => ?_⟩
      have hb : eB.symm ⟨b.1, hBB₁ b.2⟩ = Polynomial.C b :=
        eB.injective ((eB.apply_symm_apply _).trans (by
          apply Subtype.ext; simp [eB, ev, mkAlgHomC]))
      rw [hχ' ⟨b.1, hBB₁ b.2⟩]
      change ψ (eB.symm ⟨b.1, hBB₁ b.2⟩) = χ b
      rw [hb]; simp [ψ, mkAlgHomC]
    · -- Algebraic step: both `x` and `g₁⁻¹` are algebraic over `B` inside `FractionRing D`.
      let L : Type _ := FractionRing D
      have hinjD : Function.Injective (algebraMap D L) := IsFractionRing.injective D L
      let iBL : B →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ D L).comp B.val
      let _ : Algebra B L := iBL.toRingHom.toAlgebra
      have hinjB : Function.Injective (algebraMap B L) := fun a b h =>
        Subtype.ext (hinjD h)
      obtain ⟨P, hPker, hPnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hx_alg : IsAlgebraic B (algebraMap D L x) := by
        refine ⟨P, hPnz, ?_⟩
        have hP0 : (ev P).1 = 0 := congr_arg Subtype.val hPker
        have : Polynomial.aeval (algebraMap D L x) P = algebraMap D L (ev P).1 := by
          rw [Polynomial.aeval_def]
          have hcomp : algebraMap B L = (algebraMap D L).comp B.val.toRingHom := rfl
          rw [hcomp, ← Polynomial.hom_eval₂]
          congr 1
          exact (Polynomial.hom_eval₂ P (Subalgebra.inclusion hBB₁).toRingHom
            B₁.val.toRingHom ⟨x, hxB₁⟩).symm
        rw [this, hP0, map_zero]
      have hg1L_nz : algebraMap D L g₁.1 ≠ 0 := fun h =>
        hg₁nz (Subtype.ext (hinjD (h.trans (map_zero _).symm)))
      have hg1_alg : IsAlgebraic B (algebraMap D L g₁.1)⁻¹ :=
        isAlgebraic_inv_eval₂ hinjB hx_alg G (by
          rw [← hG]
          have hcomp : algebraMap B L = (algebraMap D L).comp B.val.toRingHom := rfl
          rw [hcomp, ← Polynomial.hom_eval₂]; congr 1
          exact Polynomial.hom_eval₂ G (Subalgebra.inclusion hBB₁).toRingHom
            B₁.val.toRingHom ⟨x, hxB₁⟩) hg1L_nz
      obtain ⟨g, hgnz, hstep⟩ := lift_algHom_two_algebraic iBL hinjB hx_alg hg1_alg
      refine ⟨g, hgnz, fun χ hχ => ?_⟩
      obtain ⟨C, χC, hxC, hginvC, hBC⟩ := hstep χ hχ
      have hB1_in_C : ∀ z : B₁, algebraMap D L z.1 ∈ C := fun z =>
        Algebra.adjoin_induction
          (fun y hy => hy.elim (fun hyB => (hBC ⟨y, hyB⟩).1)
            (fun h => (Set.mem_singleton_iff.mp h).symm ▸ hxC))
          (fun c => by rw [← IsScalarTower.algebraMap_apply ℂ D L]; exact C.algebraMap_mem c)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact C.add_mem ha hb)
          (fun _ _ _ _ ha hb => by rw [map_mul]; exact C.mul_mem ha hb) z.2
      let iB1C : B₁ →ₐ[ℂ] C :=
        { toFun := fun z => ⟨algebraMap D L z.1, hB1_in_C z⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ _ _)
          commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply ℂ D L c) }
      have hχ₁g : (χC.comp iB1C) g₁ ≠ 0 := left_ne_zero_of_mul_eq_one <| by
        have := congr_arg χC
          (show iB1C g₁ * ⟨(algebraMap D L g₁.1)⁻¹, hginvC⟩ = 1 from
            Subtype.ext (mul_inv_cancel₀ hg1L_nz))
        rwa [map_mul, map_one] at this
      obtain ⟨χ', hχ'⟩ := hlift₁ (χC.comp iB1C) hχ₁g
      exact ⟨χ', fun b => (hχ' ⟨b.1, hBB₁ b.2⟩).trans (hBC b).2⟩

/-- Common denominator clearing for a polynomial over `K2 = FractionRing P2`. -/
lemma clear_denom_poly (f : Polynomial K2) :
    ∃ (s : P2) (hs : s ≠ 0), ∀ n : ℕ, ∃ a : P2, f.coeff n =
      IsLocalization.mk' K2 a ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩ := by
  classical
  have hcoeff : ∀ n : ℕ, ∃ (a : P2) (s : nonZeroDivisors P2),
      IsLocalization.mk' K2 a s = f.coeff n := fun n => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P2) (f.coeff n)
    exact ⟨a, s, h⟩
  choose a s hs using hcoeff
  let S : nonZeroDivisors P2 := ∏ n ∈ f.support, s n
  have hSnz : S.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp S.2
  refine ⟨S.1, hSnz, fun n => ?_⟩
  by_cases hn : n ∈ f.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun k => (s k).1) hn
    refine ⟨a n * t, ?_⟩
    rw [← hs n, IsLocalization.mk'_eq_iff_eq]
    have hSt : S.1 = (s n).1 * t := by
      have : S.1 = ∏ k ∈ f.support, (s k).1 :=
        map_prod (nonZeroDivisors P2).subtype s f.support
      exact this.trans ht
    congr 1; change S.1 * a n = (s n).1 * (a n * t)
    rw [hSt, mul_comm (a n) t, mul_assoc]
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact ⟨0, (IsLocalization.mk'_zero _).symm⟩

lemma lift_poly_to_away {s : P2} (hsnz : s ≠ 0) (f : Polynomial K2)
    (hf : ∀ n : ℕ, ∃ a : P2,
      f.coeff n = IsLocalization.mk' K2 a ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hsnz⟩) :
    ∃ F : Polynomial (Localization.Away s),
      F.map (IsLocalization.Away.lift s
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr hsnz)).isUnit) = f := by
  classical
  choose a ha using hf
  let j : Localization.Away s →+* K2 := IsLocalization.Away.lift s
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hsnz)).isUnit
  let spow : Submonoid.powers s := ⟨s, ⟨1, pow_one s⟩⟩
  let F : Polynomial (Localization.Away s) :=
    ∑ n ∈ f.support, Polynomial.monomial n
      (IsLocalization.mk' (Localization.Away s) (a n) spow)
  refine ⟨F, Polynomial.ext fun n => ?_⟩
  have hj : ∀ b : P2, j (IsLocalization.mk' (Localization.Away s) b spow) =
      IsLocalization.mk' K2 b ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hsnz⟩ := by
    intro b
    have hsnzK : algebraMap P2 K2 s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr hsnz)
    apply mul_right_cancel₀ hsnzK
    rw [IsLocalization.mk'_spec]
    have : j (IsLocalization.mk' (Localization.Away s) b spow) * algebraMap P2 K2 s =
        j (IsLocalization.mk' (Localization.Away s) b spow *
          algebraMap P2 (Localization.Away s) s) := by
      rw [map_mul]; congr 1; exact (IsLocalization.Away.lift_eq s _ s).symm
    have hsp : IsLocalization.mk' (Localization.Away s) b spow *
        algebraMap P2 (Localization.Away s) s = algebraMap P2 (Localization.Away s) b :=
      IsLocalization.mk'_spec (Localization.Away s) b spow
    rw [this, hsp]; exact IsLocalization.Away.lift_eq s _ b
  simp only [F, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl,
      hj, ← ha n]
  · rw [Finset.sum_eq_zero fun m hm => if_neg (fun h => hn (by subst h; exact hm)), map_zero,
      Polynomial.notMem_support_iff.mp hn]

/-- A monic polynomial over `ℂ` of degree `≥ 2` coprime to its derivative has two distinct roots. -/
lemma exists_two_simple_roots (f₀ : Polynomial ℂ) (hf₀ : f₀.Monic) (hd : 2 ≤ f₀.natDegree)
    (A B : Polynomial ℂ) (hbez : A * f₀ + B * Polynomial.derivative f₀ = 1) :
    ∃ c₁ c₂ : ℂ, f₀.IsRoot c₁ ∧ f₀.IsRoot c₂ ∧ c₁ ≠ c₂ := by
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_root f₀
    (by rw [Polynomial.degree_eq_natDegree hf₀.ne_zero]
        exact_mod_cast (show 0 < f₀.natDegree by omega).ne')
  obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hc₁
  have hq₀nz : q₀ ≠ 0 := fun h => hf₀.ne_zero (by simp [hq₀, h])
  have hq₀deg : 0 < q₀.natDegree := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c₁) hq₀nz
    rw [← hq₀, Polynomial.natDegree_X_sub_C] at this
    omega
  obtain ⟨c₂, hc₂q⟩ := IsAlgClosed.exists_root q₀
    (by rw [Polynomial.degree_eq_natDegree hq₀nz]; exact_mod_cast hq₀deg.ne')
  have hc₂ : f₀.IsRoot c₂ := by
    change f₀.eval c₂ = 0
    rw [hq₀, Polynomial.eval_mul, show q₀.eval c₂ = 0 from hc₂q, mul_zero]
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  rintro rfl
  obtain ⟨r₀, hr₀⟩ := Polynomial.dvd_iff_isRoot.mpr hc₂q
  have hderiv : (Polynomial.derivative f₀).eval c₁ = 0 := by
    rw [show f₀ = (Polynomial.X - Polynomial.C c₁) * (Polynomial.X - Polynomial.C c₁) * r₀ by
      rw [hq₀, hr₀, ← mul_assoc]]
    simp [Polynomial.derivative_mul]
  have h1 := congr_arg (Polynomial.eval c₁) hbez
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
    show f₀.eval c₁ = 0 from hc₁, hderiv, mul_zero, mul_zero, add_zero] at h1
  exact zero_ne_one h1

lemma localize_away_to_K2_inj (s : P2) (hsnz : s ≠ 0) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away s) s
      ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit) := by
  let jL : Localization.Away s →+* K2 := IsLocalization.Away.lift s
    ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit
  intro x y hxy
  obtain ⟨⟨a, sm⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  obtain ⟨⟨b, sn⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  dsimp only at hxy ⊢
  refine IsLocalization.mk'_eq_of_eq (by
    have heq : b * sm.1 = a * sn.1 := IsFractionRing.injective P2 K2 (by
      have hu : jL (IsLocalization.mk' (Localization.Away s) a sm) *
          algebraMap P2 K2 sm.1 = algebraMap P2 K2 a := by
        rw [show algebraMap P2 K2 sm.1 = jL (algebraMap P2 (Localization.Away s) sm.1) from
            (IsLocalization.Away.lift_eq s _ sm.1).symm,
          ← map_mul, IsLocalization.mk'_spec]; exact IsLocalization.Away.lift_eq s _ a
      have hv : jL (IsLocalization.mk' (Localization.Away s) b sn) *
          algebraMap P2 K2 sn.1 = algebraMap P2 K2 b := by
        rw [show algebraMap P2 K2 sn.1 = jL (algebraMap P2 (Localization.Away s) sn.1) from
            (IsLocalization.Away.lift_eq s _ sn.1).symm,
          ← map_mul, IsLocalization.mk'_spec]; exact IsLocalization.Away.lift_eq s _ b
      have hxy' : jL (IsLocalization.mk' (Localization.Away s) a sm) =
          jL (IsLocalization.mk' (Localization.Away s) b sn) := hxy
      rw [map_mul, map_mul, ← hu, ← hv, hxy', mul_assoc,
        mul_comm (algebraMap P2 K2 sn.1), ← mul_assoc])
    change sm.1 * b = sn.1 * a; rw [mul_comm, heq, mul_comm])

/-- Lift `f ∈ K2[T]` and the two Bézout relations to `Localization.Away s` for a single `s ≠ 0`. -/
lemma lift_bezout_to_away (f : Polynomial K2) (G : Polynomial P2)
    (hfmon : f.Monic) (hcop₁ : IsCoprime f (Polynomial.derivative f))
    (hcop₂ : IsCoprime f (G.map (algebraMap P2 K2))) :
    ∃ (s : P2) (hsnz : s ≠ 0) (F A₁ B₁ A₂ B₂ : Polynomial (Localization.Away s)),
      F.Monic ∧ F.natDegree = f.natDegree ∧
      F.map (IsLocalization.Away.lift (S := Localization.Away s) s
        ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit) = f ∧
      A₁ * F + B₁ * Polynomial.derivative F = 1 ∧
      A₂ * F + B₂ * G.map (algebraMap P2 (Localization.Away s)) = 1 := by
  obtain ⟨a₁, b₁, hbez₁⟩ := hcop₁
  obtain ⟨a₂, b₂, hbez₂⟩ := hcop₂
  obtain ⟨sf, hsf, hcf⟩ := clear_denom_poly f
  obtain ⟨sa₁, hsa₁, hca₁⟩ := clear_denom_poly a₁
  obtain ⟨sb₁, hsb₁, hcb₁⟩ := clear_denom_poly b₁
  obtain ⟨sa₂, hsa₂, hca₂⟩ := clear_denom_poly a₂
  obtain ⟨sb₂, hsb₂, hcb₂⟩ := clear_denom_poly b₂
  let s : P2 := sf * sa₁ * sb₁ * sa₂ * sb₂
  have hsnz : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsf hsa₁) hsb₁) hsa₂) hsb₂
  have hwiden : ∀ {s₀ : P2} (hs₀ : s₀ ≠ 0) (hdvd : s₀ ∣ s) {q : Polynomial K2},
      (∀ n, ∃ a, q.coeff n = IsLocalization.mk' K2 a
        ⟨s₀, mem_nonZeroDivisors_iff_ne_zero.mpr hs₀⟩) →
      ∀ n, ∃ a, q.coeff n = IsLocalization.mk' K2 a
        ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hsnz⟩ := by
    intro s₀ hs₀ ⟨r, hr⟩ q hq n
    obtain ⟨a, ha⟩ := hq n
    exact ⟨a * r, ha.trans (IsLocalization.mk'_eq_of_eq
      (by dsimp only; linear_combination a * hr.symm))⟩
  obtain ⟨F, hF⟩ := lift_poly_to_away hsnz f
    (hwiden hsf ⟨sa₁ * sb₁ * sa₂ * sb₂, by dsimp only [s]; ring⟩ hcf)
  obtain ⟨A₁, hA₁⟩ := lift_poly_to_away hsnz a₁
    (hwiden hsa₁ ⟨sf * sb₁ * sa₂ * sb₂, by dsimp only [s]; ring⟩ hca₁)
  obtain ⟨B₁, hB₁⟩ := lift_poly_to_away hsnz b₁
    (hwiden hsb₁ ⟨sf * sa₁ * sa₂ * sb₂, by dsimp only [s]; ring⟩ hcb₁)
  obtain ⟨A₂, hA₂⟩ := lift_poly_to_away hsnz a₂
    (hwiden hsa₂ ⟨sf * sa₁ * sb₁ * sb₂, by dsimp only [s]; ring⟩ hca₂)
  obtain ⟨B₂, hB₂⟩ := lift_poly_to_away hsnz b₂
    (hwiden hsb₂ ⟨sf * sa₁ * sb₁ * sa₂, by dsimp only [s]; ring⟩ hcb₂)
  have hsu : IsUnit (algebraMap P2 K2 s) :=
    ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit
  have hjL_inj : Function.Injective (IsLocalization.Away.lift (S := Localization.Away s) s hsu) :=
    localize_away_to_K2_inj s hsnz
  have hmap_inj : Function.Injective
      (Polynomial.map (IsLocalization.Away.lift (S := Localization.Away s) s hsu)) :=
    Polynomial.map_injective _ hjL_inj
  have hFdeg : F.natDegree = f.natDegree := by
    rw [← hF]; exact (Polynomial.natDegree_map_eq_of_injective hjL_inj F).symm
  have hFmon : F.Monic := hjL_inj (by
    rw [Polynomial.leadingCoeff, hFdeg, ← Polynomial.coeff_map, hF]
    exact hfmon.trans (map_one _).symm)
  refine ⟨s, hsnz, F, A₁, B₁, A₂, B₂, hFmon, hFdeg, hF, hmap_inj ?_, hmap_inj ?_⟩
  · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_one, hA₁, hF, hB₁]
    exact hbez₁
  · have hGL : (G.map (algebraMap P2 (Localization.Away s))).map
        (IsLocalization.Away.lift (S := Localization.Away s) s hsu) =
        G.map (algebraMap P2 K2) := by
      rw [Polynomial.map_map, show (IsLocalization.Away.lift (S := Localization.Away s) s hsu).comp
        (algebraMap P2 (Localization.Away s)) = algebraMap P2 K2 from
        RingHom.ext fun p => IsLocalization.Away.lift_eq (S := Localization.Away s) s hsu p]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, hA₂, hF, hB₂, hGL]
    exact hbez₂

lemma away_dvd_of_K2_dvd {s : P2} (hsnz : s ≠ 0) {f : Polynomial K2} (hfmon : f.Monic)
    {F : Polynomial (Localization.Away s)} (hFmon : F.Monic)
    (hF : F.map (IsLocalization.Away.lift (S := Localization.Away s) s
      ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit) = f)
    {H : Polynomial P2} (hdvd : f ∣ H.map (algebraMap P2 K2)) :
    F ∣ H.map (algebraMap P2 (Localization.Away s)) := by
  let hsu : IsUnit (algebraMap P2 K2 s) :=
    ((map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hsnz).isUnit
  have hmap_inj := Polynomial.map_injective
    (IsLocalization.Away.lift (S := Localization.Away s) s hsu) (localize_away_to_K2_inj s hsnz)
  refine (Polynomial.modByMonic_eq_zero_iff_dvd hFmon).mp (hmap_inj ?_)
  have hHL : (H.map (algebraMap P2 (Localization.Away s))).map
      (IsLocalization.Away.lift (S := Localization.Away s) s hsu) = H.map (algebraMap P2 K2) := by
    rw [Polynomial.map_map]
    exact congr_arg (fun r => H.map r)
      (RingHom.ext fun p => IsLocalization.Away.lift_eq (S := Localization.Away s) s hsu p)
  rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hFmon, hF, hHL]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hfmon).mpr hdvd

/-- Specialize a separable degree-`≥ 2` monic `f ∈ K2[T]` coprime to `G ∈ P2[T]` at some
`(u₀, v₀) ∈ (ℂˣ)²` to produce two distinct roots `c₁ ≠ c₂` outside `G = 0`. -/
lemma exists_two_fiber_roots (f : Polynomial K2) (G : Polynomial P2)
    (hfmon : f.Monic) (hfdeg : 2 ≤ f.natDegree)
    (hcop₁ : IsCoprime f (Polynomial.derivative f))
    (hcop₂ : IsCoprime f (G.map (algebraMap P2 K2))) :
    ∃ u₀ v₀ c₁ c₂ : ℂ, u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ c₁ ≠ c₂ ∧
      (∀ c, (c = c₁ ∨ c = c₂) →
        Polynomial.eval₂ (MvPolynomial.aeval ![u₀, v₀] : P2 →ₐ[ℂ] ℂ).toRingHom c G ≠ 0) ∧
      (∀ c, (c = c₁ ∨ c = c₂) → ∀ H : Polynomial P2, f ∣ H.map (algebraMap P2 K2) →
        Polynomial.eval₂ (MvPolynomial.aeval ![u₀, v₀] : P2 →ₐ[ℂ] ℂ).toRingHom c H = 0) := by
  obtain ⟨s, hsnz, F, A₁, B₁, A₂, B₂, hFmon, hFdeg, hF, hBez₁, hBez₂⟩ :=
    lift_bezout_to_away f G hfmon hcop₁ hcop₂
  obtain ⟨u₀, v₀, huv⟩ := exists_eval_ne_zero
    (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hsnz)
  simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at huv
  have hu₀ : u₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul huv)
  have hv₀ : v₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul huv)
  let evuv : P2 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![u₀, v₀]
  have hsuv : evuv s ≠ 0 := right_ne_zero_of_mul huv
  let loc : Localization.Away s →+* ℂ := IsLocalization.Away.lift s hsuv.isUnit
  have hBez₁' : A₁.map loc * F.map loc + B₁.map loc * Polynomial.derivative (F.map loc) = 1 := by
    have h1 := congr_arg (Polynomial.map loc) hBez₁
    rwa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_one] at h1
  obtain ⟨c₁, c₂, hc₁, hc₂, hc12⟩ := exists_two_simple_roots (F.map loc) (hFmon.map loc)
    (by rw [(hFmon.natDegree_map loc).trans hFdeg]; exact hfdeg) (A₁.map loc) (B₁.map loc) hBez₁'
  have hroot : ∀ c, c = c₁ ∨ c = c₂ → (F.map loc).IsRoot c := by
    rintro c (rfl | rfl); exacts [hc₁, hc₂]
  have hevL : ∀ (c : ℂ) (H : Polynomial P2),
      ((H.map (algebraMap P2 (Localization.Away s))).map loc).eval c =
        Polynomial.eval₂ evuv.toRingHom c H := fun c H => by
    have hcomp : loc.comp (algebraMap P2 (Localization.Away s)) = evuv.toRingHom :=
      RingHom.ext fun p => IsLocalization.Away.lift_eq (S := Localization.Away s) s hsuv.isUnit p
    rw [Polynomial.map_map, show H.map (loc.comp (algebraMap P2 (Localization.Away s))) =
      H.map evuv.toRingHom from congr_arg (fun r => H.map r) hcomp, Polynomial.eval_map]
  refine ⟨u₀, v₀, c₁, c₂, hu₀, hv₀, hc12, fun c hc h0 => ?_, fun c hc H hdvd => ?_⟩
  · have h1 := congr_arg (Polynomial.eval c) (congr_arg (Polynomial.map loc) hBez₂)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
      show (F.map loc).eval c = 0 from hroot c hc,
      show ((G.map (algebraMap P2 (Localization.Away s))).map loc).eval c = 0 from
        (hevL c G).trans h0, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨QL, hQL⟩ := away_dvd_of_K2_dvd hsnz hfmon hFmon hF hdvd
    rw [← hevL c H, hQL, Polynomial.map_mul, Polynomial.eval_mul,
      show (F.map loc).eval c = 0 from hroot c hc, zero_mul]

/-- If `D` is a finite-type `ℂ`-algebra domain and `φ : ℂ[u, v] →ₐ[ℂ] D` is injective with at most
one `ℂ`-point of `D` above every `(u₀, v₀) ∈ (ℂˣ)²`, then every `t ∈ D` lies in `Frac(ℂ[u, v])`. -/
lemma birational_of_injective_fibers {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    [Algebra.FiniteType ℂ D] (φ : P2 →ₐ[ℂ] D) (hφ : Function.Injective φ)
    (hinj : ∀ χ₁ χ₂ : D →ₐ[ℂ] ℂ,
      χ₁ (φ (MvPolynomial.X 0)) ≠ 0 → χ₁ (φ (MvPolynomial.X 1)) ≠ 0 →
      χ₁ (φ (MvPolynomial.X 0)) = χ₂ (φ (MvPolynomial.X 0)) →
      χ₁ (φ (MvPolynomial.X 1)) = χ₂ (φ (MvPolynomial.X 1)) → χ₁ = χ₂)
    (t : D) :
    ∃ p q : P2, q ≠ 0 ∧ φ q * t = φ p := by
  classical
  obtain ⟨sgen, hsgen⟩ := Algebra.FiniteType.out (R := ℂ) (A := D)
  let B : Subalgebra ℂ D := Algebra.adjoin ℂ ((φ.range : Set D) ∪ {t})
  have hsB : Algebra.adjoin B (sgen : Set D) = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have hd : d ∈ Algebra.adjoin ℂ (sgen : Set D) := by rw [hsgen]; trivial
    exact Algebra.adjoin_induction (fun y hy => Algebra.subset_adjoin hy)
      (fun c => Subalgebra.algebraMap_mem _ (algebraMap ℂ B c))
      (fun _ _ _ _ => Subalgebra.add_mem _) (fun _ _ _ _ => Subalgebra.mul_mem _) hd
  obtain ⟨g, hgnz, hlift⟩ := exists_lift_point_of_adjoin sgen B hsB
  have hφB : ∀ p : P2, φ p ∈ B := fun p => Algebra.subset_adjoin (Set.mem_union_left _ ⟨p, rfl⟩)
  have htB : t ∈ B := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  let φB : P2 →ₐ[ℂ] B :=
    { toFun := fun p => ⟨φ p, hφB p⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b)
      commutes' := fun c => Subtype.ext (φ.commutes c) }
  let ev : Polynomial P2 →ₐ[ℂ] B :=
    mkAlgHomC (Polynomial.eval₂RingHom φB.toRingHom ⟨t, htB⟩) (fun c => by simp)
  have hev_surj : Function.Surjective ev := by
    intro z
    suffices ∀ w ∈ Algebra.adjoin ℂ ((φ.range : Set D) ∪ {t}),
        ∃ p : Polynomial P2, (ev p).1 = w by
      obtain ⟨p, hp⟩ := this z.1 z.2
      exact ⟨p, Subtype.ext hp⟩
    intro w hw
    refine Algebra.adjoin_induction (fun y hy => ?_)
      (fun c => ⟨Polynomial.C (MvPolynomial.C c), by
        simp [ev, mkAlgHomC, φB]⟩)
      (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add]; exact congr_arg₂ (· + ·) hp hq⟩)
      (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [map_mul]; exact congr_arg₂ (· * ·) hp hq⟩) hw
    rcases hy with ⟨p, rfl⟩ | hyx
    · exact ⟨Polynomial.C p, by simp [ev, mkAlgHomC, φB]⟩
    · rw [Set.mem_singleton_iff.mp hyx]
      exact ⟨Polynomial.X, by simp [ev, mkAlgHomC]⟩
  obtain ⟨G, hG⟩ := hev_surj g
  have hGnz : G ≠ 0 := fun h => hgnz (by rw [← hG, h, map_zero])
  by_cases hker : RingHom.ker ev.toRingHom = ⊥
  · -- Transcendental `t`: two distinct values of `t` above the same `(u₀, v₀) ∈ (ℂˣ)²`.
    exfalso
    let eB : Polynomial P2 ≃ₐ[ℂ] B :=
      AlgEquiv.ofBijective ev ⟨(RingHom.injective_iff_ker_eq_bot ev.toRingHom).mpr hker, hev_surj⟩
    obtain ⟨k, hk⟩ := exists_coeff_ne_zero_helper hGnz
    have hprod : MvPolynomial.X 0 * MvPolynomial.X 1 * G.coeff k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hk
    obtain ⟨u₀, v₀, huv⟩ := exists_eval_ne_zero hprod
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at huv
    have hu₀ : u₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul huv)
    have hv₀ : v₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul huv)
    have hGk : MvPolynomial.eval ![u₀, v₀] (G.coeff k) ≠ 0 := right_ne_zero_of_mul huv
    let evuv : P2 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![u₀, v₀]
    let G0 : Polynomial ℂ := G.map evuv.toRingHom
    have hG0nz : G0 ≠ 0 := fun h => hGk (by simpa [G0, evuv] using congr_arg (fun p => p.coeff k) h)
    obtain ⟨c₁, hc₁⟩ := Infinite.exists_notMem_finset G0.roots.toFinset
    obtain ⟨c₂, hc₂⟩ := Infinite.exists_notMem_finset (insert c₁ G0.roots.toFinset)
    have hc12 : c₁ ≠ c₂ := fun h => hc₂ (Finset.mem_insert_self c₁ _ |> fun hm => h ▸ hm)
    have hG0_1 : G0.eval c₁ ≠ 0 := fun h0 =>
      hc₁ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG0nz).mpr h0))
    have hG0_2 : G0.eval c₂ ≠ 0 := fun h0 =>
      hc₂ (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG0nz).mpr h0)))
    let mkPt : ℂ → B →ₐ[ℂ] ℂ := fun c =>
      (mkAlgHomC (Polynomial.eval₂RingHom evuv.toRingHom c)
        (fun w => by simp [evuv])).comp eB.symm.toAlgHom
    have hmkG : ∀ c : ℂ, mkPt c g = G0.eval c := fun c => by
      have : eB.symm g = G := eB.injective ((eB.apply_symm_apply g).trans hG.symm)
      simp [mkPt, mkAlgHomC, this, G0, Polynomial.eval_map]
    obtain ⟨χ₁, hχ₁⟩ := hlift (mkPt c₁) (hmkG c₁ ▸ hG0_1)
    obtain ⟨χ₂, hχ₂⟩ := hlift (mkPt c₂) (hmkG c₂ ▸ hG0_2)
    have hmkφ : ∀ (c : ℂ) (p : P2), mkPt c (φB p) = evuv p := fun c p => by
      have : eB.symm (φB p) = Polynomial.C p :=
        eB.injective ((eB.apply_symm_apply _).trans (by simp [eB, ev, mkAlgHomC]))
      simp [mkPt, mkAlgHomC, this]
    have hmkt : ∀ c : ℂ, mkPt c ⟨t, htB⟩ = c := fun c => by
      have : eB.symm ⟨t, htB⟩ = Polynomial.X :=
        eB.injective ((eB.apply_symm_apply _).trans (by simp [eB, ev, mkAlgHomC]))
      simp [mkPt, mkAlgHomC, this]
    have h1u : χ₁ (φ (MvPolynomial.X 0)) = u₀ := by
      simpa [evuv, φB] using (hχ₁ (φB (MvPolynomial.X 0))).trans (hmkφ c₁ _)
    have h2u : χ₂ (φ (MvPolynomial.X 0)) = u₀ := by
      simpa [evuv, φB] using (hχ₂ (φB (MvPolynomial.X 0))).trans (hmkφ c₂ _)
    have h1v : χ₁ (φ (MvPolynomial.X 1)) = v₀ := by
      simpa [evuv, φB] using (hχ₁ (φB (MvPolynomial.X 1))).trans (hmkφ c₁ _)
    have h2v : χ₂ (φ (MvPolynomial.X 1)) = v₀ := by
      simpa [evuv, φB] using (hχ₂ (φB (MvPolynomial.X 1))).trans (hmkφ c₂ _)
    have heq := hinj χ₁ χ₂ (h1u ▸ hu₀) (h1v ▸ hv₀) (h1u.trans h2u.symm) (h1v.trans h2v.symm)
    have ht1 : χ₁ t = c₁ := (hχ₁ ⟨t, htB⟩).trans (hmkt c₁)
    have ht2 : χ₂ t = c₂ := (hχ₂ ⟨t, htB⟩).trans (hmkt c₂)
    exact hc12 (ht1.symm.trans ((congr_arg (fun χ : D →ₐ[ℂ] ℂ => χ t) heq).trans ht2))
  · -- Algebraic `t`: `minpoly K2 t` must have degree `1` by separability + Bézout.
    let LD : Type _ := FractionRing D
    have hinjD : Function.Injective (algebraMap D LD) := IsFractionRing.injective D LD
    let gP2 : P2 →+* LD := (algebraMap D LD).comp φ.toRingHom
    have hinjP2 : Function.Injective gP2 := hinjD.comp hφ
    let jK : K2 →+* LD := IsFractionRing.lift (g := gP2) hinjP2
    let _ : Algebra K2 LD := jK.toAlgebra
    have hjK_eq : ∀ p : P2, algebraMap K2 LD (algebraMap P2 K2 p) = algebraMap D LD (φ p) :=
      fun p => IsFractionRing.lift_algebraMap (K := K2) (g := gP2) hinjP2 p
    let tL : LD := algebraMap D LD t
    have heval_eq : ∀ H : Polynomial P2,
        Polynomial.aeval tL (H.map (algebraMap P2 K2)) = algebraMap D LD (ev H).1 := by
      intro H
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap K2 LD).comp (algebraMap P2 K2) =
          (algebraMap D LD).comp φ.toRingHom := RingHom.ext hjK_eq
      rw [hcomp, ← Polynomial.hom_eval₂]
      congr 1
      change Polynomial.eval₂ φ.toRingHom t H =
        B.val.toRingHom (Polynomial.eval₂ φB.toRingHom ⟨t, htB⟩ H)
      rw [Polynomial.hom_eval₂]
      have : B.val.toRingHom.comp φB.toRingHom = φ.toRingHom := RingHom.ext fun _ => rfl
      rw [this]; rfl
    obtain ⟨P, hPker, hPnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hPKnz : P.map (algebraMap P2 K2) ≠ 0 :=
      Polynomial.map_ne_zero_iff (IsFractionRing.injective P2 K2) |>.mpr hPnz
    have ht_int : IsIntegral K2 tL := by
      let PK : Polynomial K2 := P.map (algebraMap P2 K2)
      refine ⟨Polynomial.C PK.leadingCoeff⁻¹ * PK, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPKnz)), Polynomial.coeff_C_mul]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPKnz)
      · rw [Polynomial.eval₂_mul, show Polynomial.eval₂ (algebraMap K2 LD) tL PK = 0 by
          rw [← Polynomial.aeval_def, heval_eq,
            show (ev P).1 = 0 from congr_arg Subtype.val hPker, map_zero], mul_zero]
    let f : Polynomial K2 := minpoly K2 tL
    have hfmon : f.Monic := minpoly.monic ht_int
    have hfirr : Irreducible f := minpoly.irreducible ht_int
    have hfpos : 0 < f.natDegree := minpoly.natDegree_pos ht_int
    by_cases hdeg1 : f.natDegree = 1
    · -- `f = X + c₀`, so `tL = -c₀ ∈ K2`.
      have hfX : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le]
        have : f.coeff 1 = 1 := by rw [← hdeg1]; exact hfmon
        simp [this]
      have h0 : tL + algebraMap K2 LD (f.coeff 0) = 0 := by
        have := minpoly.aeval K2 tL
        change Polynomial.aeval tL f = 0 at this
        rw [hfX, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at this
        exact this
      obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P2) (-f.coeff 0)
      have hqnz : q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
      refine ⟨p, q.1, hqnz, hinjD ?_⟩
      have htL : tL = algebraMap K2 LD (-f.coeff 0) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0
      have hspec : (-f.coeff 0) * algebraMap P2 K2 q.1 = algebraMap P2 K2 p := by
        rw [← hq, IsLocalization.mk'_spec]
      rw [map_mul, ← hjK_eq, ← hjK_eq]
      change algebraMap K2 LD (algebraMap P2 K2 q.1) * tL = algebraMap K2 LD (algebraMap P2 K2 p)
      rw [htL, ← map_mul, mul_comm, hspec]
    · -- `f.natDegree ≥ 2`: produces two distinct roots above a general `(u₀, v₀) ∈ (ℂˣ)²`.
      exfalso
      have hdeg2 : 2 ≤ f.natDegree := by omega
      have : CharZero K2 := ⟨fun m n h => by
        have h1 : (m : P2) = (n : P2) := IsFractionRing.injective P2 K2 (by
          rw [map_natCast, map_natCast]; exact h)
        have h2 : (m : ℂ) = (n : ℂ) := MvPolynomial.C_injective (Fin 2) ℂ (by
          rw [map_natCast, map_natCast]; exact h1)
        exact Nat.cast_injective h2⟩
      have hfsep : f.Separable := hfirr.separable
      let GK : Polynomial K2 := G.map (algebraMap P2 K2)
      have hndvd : ¬ (f ∣ GK) := by
        rintro ⟨Q, hQ⟩
        have := heval_eq G
        rw [show G.map (algebraMap P2 K2) = GK from rfl, hQ, map_mul,
          show Polynomial.aeval tL f = 0 from minpoly.aeval K2 tL, zero_mul, hG] at this
        exact hgnz (Subtype.ext (hinjD (this.symm.trans (map_zero (algebraMap D LD)).symm)))
      have hcop₂ : IsCoprime f GK := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left f GK
        have hdu : IsUnit (EuclideanDomain.gcd f GK) :=
          (hfirr.isUnit_or_isUnit hq).resolve_right fun hqu =>
            hndvd ((show f ∣ EuclideanDomain.gcd f GK from ⟨(hqu.unit⁻¹ : (Polynomial K2)ˣ), by
              conv_rhs => rw [hq]; rw [mul_assoc]; simp⟩).trans
              (EuclideanDomain.gcd_dvd_right f GK))
        obtain ⟨u, hu⟩ := hdu
        refine ⟨(u⁻¹ : (Polynomial K2)ˣ) * EuclideanDomain.gcdA f GK,
          (u⁻¹ : (Polynomial K2)ˣ) * EuclideanDomain.gcdB f GK, ?_⟩
        have hgab : (u : Polynomial K2) =
            f * EuclideanDomain.gcdA f GK + GK * EuclideanDomain.gcdB f GK :=
          hu.trans (EuclideanDomain.gcd_eq_gcd_ab f GK)
        calc ((u⁻¹ : (Polynomial K2)ˣ) * EuclideanDomain.gcdA f GK) * f +
              ((u⁻¹ : (Polynomial K2)ˣ) * EuclideanDomain.gcdB f GK) * GK
            = (u⁻¹ : (Polynomial K2)ˣ) *
                (f * EuclideanDomain.gcdA f GK + GK * EuclideanDomain.gcdB f GK) := by ring
          _ = (u⁻¹ : (Polynomial K2)ˣ) * (u : Polynomial K2) := by rw [← hgab]
          _ = 1 := Units.inv_mul u
      obtain ⟨u₀, v₀, c₁, c₂, hu₀, hv₀, hc12, hGnz_c, hvan_c⟩ :=
        exists_two_fiber_roots f G hfmon hdeg2 hfsep hcop₂
      let evuv : P2 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![u₀, v₀]
      have hpt_of_root : ∀ (c : ℂ), (c = c₁ ∨ c = c₂) →
          ∃ χ : D →ₐ[ℂ] ℂ, χ (φ (MvPolynomial.X 0)) = u₀ ∧
            χ (φ (MvPolynomial.X 1)) = v₀ ∧ χ t = c := by
        intro c hc
        let ψ : Polynomial P2 →ₐ[ℂ] ℂ :=
          mkAlgHomC (Polynomial.eval₂RingHom evuv.toRingHom c) (fun w => by simp [evuv])
        have hwd : ∀ p q : Polynomial P2, ev p = ev q → ψ p = ψ q := fun p q hpq =>
          sub_eq_zero.mp <| by
            rw [← map_sub]
            refine hvan_c c hc (p - q) (minpoly.dvd K2 tL ?_)
            rw [heval_eq, map_sub, hpq, sub_self]; simp
        let sec : B → Polynomial P2 := fun z => Classical.choose (hev_surj z)
        have hsec : ∀ z : B, ev (sec z) = z := fun z => Classical.choose_spec (hev_surj z)
        let χB : B →ₐ[ℂ] ℂ :=
          { toFun := fun z => ψ (sec z)
            map_one' := (hwd _ 1 (by rw [hsec, map_one])).trans (map_one ψ)
            map_mul' := fun x y =>
              (hwd _ (sec x * sec y) (by rw [hsec, map_mul, hsec, hsec])).trans (map_mul ψ _ _)
            map_zero' := (hwd _ 0 (by rw [hsec, map_zero])).trans (map_zero ψ)
            map_add' := fun x y =>
              (hwd _ (sec x + sec y) (by rw [hsec, map_add, hsec, hsec])).trans (map_add ψ _ _)
            commutes' := fun w =>
              (hwd _ (algebraMap ℂ _ w) (by rw [hsec, AlgHom.commutes])).trans (ψ.commutes w) }
        have hχBg : χB g ≠ 0 := by
          change ψ (sec g) ≠ 0
          rw [hwd (sec g) G (by rw [hsec, hG])]; exact hGnz_c c hc
        obtain ⟨χ, hχ⟩ := hlift χB hχBg
        have hχφ : ∀ p : P2, χ (φ p) = evuv p := fun p =>
          (hχ (φB p)).trans ((hwd _ (Polynomial.C p)
            (by rw [hsec]; simp [ev, mkAlgHomC])).trans (by simp [ψ, mkAlgHomC]))
        have hχt : χ t = c :=
          (hχ ⟨t, htB⟩).trans ((hwd _ Polynomial.X
            (by rw [hsec]; simp [ev, mkAlgHomC])).trans (by simp [ψ, mkAlgHomC]))
        exact ⟨χ, by simpa [evuv] using hχφ (MvPolynomial.X 0),
          by simpa [evuv] using hχφ (MvPolynomial.X 1), hχt⟩
      obtain ⟨χ₁, h1u, h1v, h1t⟩ := hpt_of_root c₁ (Or.inl rfl)
      obtain ⟨χ₂, h2u, h2v, h2t⟩ := hpt_of_root c₂ (Or.inr rfl)
      have heq := hinj χ₁ χ₂ (h1u ▸ hu₀) (h1v ▸ hv₀) (h1u.trans h2u.symm) (h1v.trans h2v.symm)
      exact hc12 (h1t.symm.trans ((congr_arg (fun χ : D →ₐ[ℂ] ℂ => χ t) heq).trans h2t))

/-! ## Section 4. Assembly of the disproof -/

noncomputable def normB {R : Type*} [CommRing R]
    (A : Q3.Arrow → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  (Polynomial.X : Polynomial R) •
    ((A 0).adjugate.map (Polynomial.C : R →+* Polynomial R) *
      (A 1).map (Polynomial.C : R →+* Polynomial R))

noncomputable def normC {R : Type*} [CommRing R]
    (A : Q3.Arrow → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  (Polynomial.X : Polynomial R) •
    ((A 0).adjugate.map (Polynomial.C : R →+* Polynomial R) *
      (A 2).map (Polynomial.C : R →+* Polynomial R))

noncomputable def sliceIdeal {R : Type*} [CommRing R]
    (A : Q3.Arrow → Matrix (Fin 2) (Fin 2) R) : Ideal (Polynomial R) :=
  Ideal.span
    { Polynomial.X * Polynomial.C (A 0).det - 1,
      (normB A).trace,
      (normC A).trace,
      (normB A * normC A).trace }

noncomputable abbrev SliceAlg (F : AffineRepFamily ℂ Q3 alpha2) : Type :=
  Polynomial F.Coord ⧸ sliceIdeal F.mat

lemma map_matrix_adjugate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : M.adjugate.map f = (M.map f).adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

lemma map_matrix_trace {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : f M.trace = (M.map f).trace := by
  simp only [Matrix.trace_fin_two, map_add, Matrix.map_apply]

lemma map_matrix_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : f M.det = (M.map f).det := by
  simp only [Matrix.det_fin_two, map_sub, map_mul, Matrix.map_apply]

lemma map_matrix_mul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (M N : Matrix (Fin 2) (Fin 2) R) : (M * N).map f = M.map f * N.map f := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

lemma no_birational_quat_slice {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    [Algebra.FiniteType ℂ D] (BD CD : Matrix (Fin 2) (Fin 2) D)
    (hBDtr : BD.trace = 0) (hCDtr : CD.trace = 0) (hBCDtr : (BD * CD).trace = 0)
    (φ : P2 →ₐ[ℂ] D) (hφ0 : φ (MvPolynomial.X 0) = BD.det) (hφ1 : φ (MvPolynomial.X 1) = CD.det)
    (hφ_inj : Function.Injective φ)
    (hfib : ∀ χ₁ χ₂ : D →ₐ[ℂ] ℂ,
      χ₁ (φ (MvPolynomial.X 0)) ≠ 0 → χ₁ (φ (MvPolynomial.X 1)) ≠ 0 →
      χ₁ (φ (MvPolynomial.X 0)) = χ₂ (φ (MvPolynomial.X 0)) →
      χ₁ (φ (MvPolynomial.X 1)) = χ₂ (φ (MvPolynomial.X 1)) → χ₁ = χ₂) : False := by
  let g : P2 →+* FractionRing D := (algebraMap D (FractionRing D)).comp φ.toRingHom
  have hg_inj : Function.Injective g :=
    (IsFractionRing.injective D (FractionRing D)).comp hφ_inj
  let jK : K2 →+* FractionRing D := IsFractionRing.lift (g := g) hg_inj
  have hlift_eq : ∀ q : P2, jK (algebraMap P2 K2 q) = algebraMap D (FractionRing D) (φ q) :=
    fun q => IsFractionRing.lift_algebraMap (K := K2) (g := g) hg_inj q
  have hpull : ∀ d : D, ∃ w : K2, jK w = algebraMap D (FractionRing D) d := by
    intro d
    obtain ⟨p, r, hrnz, hr⟩ := birational_of_injective_fibers φ hφ_inj hfib d
    refine ⟨IsLocalization.mk' K2 p ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hrnz⟩, ?_⟩
    have hrnzL : algebraMap D (FractionRing D) (φ r) ≠ 0 := fun h =>
      hrnz (hg_inj (h.trans (map_zero g).symm))
    apply mul_left_cancel₀ hrnzL
    have hlhs : algebraMap D (FractionRing D) (φ r) *
        jK (IsLocalization.mk' K2 p ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hrnz⟩) =
        algebraMap D (FractionRing D) (φ p) := by
      have hmk : algebraMap P2 K2 r *
          IsLocalization.mk' K2 p ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hrnz⟩ =
          algebraMap P2 K2 p :=
        IsLocalization.mk'_spec' K2 p ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hrnz⟩
      rw [← hlift_eq r, ← map_mul, hmk, hlift_eq p]
    rw [hlhs, ← map_mul, hr]
  have hjK_inj : Function.Injective jK := RingHom.injective jK
  choose liftK hliftK using hpull
  let BK : Matrix (Fin 2) (Fin 2) K2 := fun r s => liftK (BD r s)
  let CK : Matrix (Fin 2) (Fin 2) K2 := fun r s => liftK (CD r s)
  have hBK : BK.map jK = BD.map (algebraMap D (FractionRing D)) :=
    Matrix.ext fun r s => hliftK (BD r s)
  have hCK : CK.map jK = CD.map (algebraMap D (FractionRing D)) :=
    Matrix.ext fun r s => hliftK (CD r s)
  refine no_quat_matrices_K2 ⟨BK, CK, ?_, ?_, ?_, ?_, ?_⟩
  · apply hjK_inj
    rw [map_matrix_trace, hBK, ← map_matrix_trace, hBDtr, map_zero, map_zero]
  · apply hjK_inj
    rw [map_matrix_det, hBK, ← map_matrix_det]
    exact ((hlift_eq (MvPolynomial.X 0)).trans
      (congr_arg (algebraMap D (FractionRing D)) hφ0)).symm
  · apply hjK_inj
    rw [map_matrix_trace, hCK, ← map_matrix_trace, hCDtr, map_zero, map_zero]
  · apply hjK_inj
    rw [map_matrix_det, hCK, ← map_matrix_det]
    exact ((hlift_eq (MvPolynomial.X 1)).trans
      (congr_arg (algebraMap D (FractionRing D)) hφ1)).symm
  · apply hjK_inj
    rw [map_matrix_trace, map_matrix_mul, hBK, hCK, ← map_matrix_mul, ← map_matrix_trace,
      hBCDtr, map_zero, map_zero]

lemma slice_fibers_injective {n : ℕ} (F : Fin n → AffineRepFamily ℂ Q3 alpha2)
    (hinj : ∀ p q : Σ i : Fin n, AffinePoint (F i),
      QuiverRepIso ((F p.1).eval p.2) ((F q.1).eval q.2) → p = q)
    (i : Fin n) {D : Type*} [CommRing D] [Algebra ℂ D]
    (q : Polynomial (F i).Coord →ₐ[ℂ] D) (hq_surj : Function.Surjective q)
    (hunit : q Polynomial.X * q (Polynomial.C ((F i).mat 0).det) = 1) :
    let BD : Matrix (Fin 2) (Fin 2) D := (normB (F i).mat).map q.toRingHom
    let CD : Matrix (Fin 2) (Fin 2) D := (normC (F i).mat).map q.toRingHom
    BD.trace = 0 → CD.trace = 0 → (BD * CD).trace = 0 →
    ∀ χ₁ χ₂ : D →ₐ[ℂ] ℂ,
      χ₁ BD.det ≠ 0 → χ₁ CD.det ≠ 0 →
      χ₁ BD.det = χ₂ BD.det → χ₁ CD.det = χ₂ CD.det → χ₁ = χ₂ := by
  intro BD CD hBDtr hCDtr hBCDtr χ₁ χ₂ hu₀ hv₀ hu hv
  let u₀ : ℂ := χ₁ BD.det
  let v₀ : ℂ := χ₁ CD.det
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_eq_mul_self (-u₀)
  have ha₀nz : a₀ ≠ 0 := fun h => hu₀ (neg_eq_zero.mp (by rw [ha₀, h, mul_zero]))
  have ha₀u : -(a₀ * a₀) = u₀ := by rw [← ha₀, neg_neg]
  let ptOf : (D →ₐ[ℂ] ℂ) → AffinePoint (F i) := fun χ =>
    (χ.comp q).comp (IsScalarTower.toAlgHom ℂ (F i).Coord (Polynomial (F i).Coord))
  have hiso : ∀ χ : D →ₐ[ℂ] ℂ,
      χ BD.det = u₀ → χ CD.det = v₀ →
      QuiverRepIso ((F i).eval (ptOf χ)) (repAV a₀ v₀) := by
    intro χ hχu hχv
    rw [quiverRepIso_repAV_iff ha₀nz hv₀]
    let zc : ℂ := χ (q Polynomial.X)
    have hzdet : zc * ((F i).eval (ptOf χ) 0).det = 1 := by
      have := congr_arg χ hunit
      rw [map_mul, map_one] at this
      convert this using 2
      exact (map_matrix_det (ptOf χ).toRingHom ((F i).mat 0)).symm
    have hdetz : ((F i).eval (ptOf χ) 0).det * zc = 1 := (mul_comm _ _).trans hzdet
    have hdetnz : ((F i).eval (ptOf χ) 0).det ≠ 0 := right_ne_zero_of_mul_eq_one hzdet
    let Bc : Matrix (Fin 2) (Fin 2) ℂ := BD.map χ.toRingHom
    let Cc : Matrix (Fin 2) (Fin 2) ℂ := CD.map χ.toRingHom
    have hmulA0 : ∀ f : Q3.Arrow,
        ((F i).eval (ptOf χ) 0) *
          (zc • (((F i).eval (ptOf χ) 0).adjugate * (F i).eval (ptOf χ) f)) =
        (F i).eval (ptOf χ) f := fun f => by
      rw [Matrix.mul_smul, ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, smul_smul,
        mul_comm zc, hdetz, one_smul, one_mul]
    have hBc_eq : Bc = zc • (((F i).eval (ptOf χ) 0).adjugate * (F i).eval (ptOf χ) 1) := by
      have hadj : ((F i).mat 0).adjugate.map (ptOf χ).toRingHom =
          ((F i).eval (ptOf χ) 0).adjugate :=
        map_matrix_adjugate (ptOf χ).toRingHom ((F i).mat 0)
      ext r s; rw [← hadj]
      simp [Bc, BD, normB, zc, ptOf, AffineRepFamily.eval, Matrix.mul_apply, Fin.sum_univ_two]
    have hCc_eq : Cc = zc • (((F i).eval (ptOf χ) 0).adjugate * (F i).eval (ptOf χ) 2) := by
      have hadj : ((F i).mat 0).adjugate.map (ptOf χ).toRingHom =
          ((F i).eval (ptOf χ) 0).adjugate :=
        map_matrix_adjugate (ptOf χ).toRingHom ((F i).mat 0)
      ext r s; rw [← hadj]
      simp [Cc, CD, normC, zc, ptOf, AffineRepFamily.eval, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨hdetnz, Bc, Cc, (hBc_eq ▸ hmulA0 1).symm, (hCc_eq ▸ hmulA0 2).symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_matrix_trace χ.toRingHom, hBDtr, map_zero]
    · exact ((map_matrix_det χ.toRingHom BD).symm.trans hχu).trans ha₀u.symm
    · rw [← map_matrix_trace χ.toRingHom, hCDtr, map_zero]
    · exact (map_matrix_det χ.toRingHom CD).symm.trans hχv
    · rw [← map_matrix_mul χ.toRingHom, ← map_matrix_trace χ.toRingHom, hBCDtr, map_zero]
  obtain ⟨g1, hg1⟩ := hiso χ₁ rfl rfl
  obtain ⟨g2, hg2⟩ := hiso χ₂ hu.symm hv.symm
  have h12 : QuiverRepIso ((F i).eval (ptOf χ₁)) ((F i).eval (ptOf χ₂)) := by
    refine ⟨fun v => (g2 v)⁻¹ * g1 v, fun f => ?_⟩
    change (g2 1).inv * (g1 1).val * _ = _ * ((g2 0).inv * (g1 0).val)
    rw [mul_assoc, hg1 f, ← mul_assoc _ _ (g1 0).val]
    have : (g2 1).inv * repAV a₀ v₀ f = (F i).eval (ptOf χ₂) f * (g2 0).inv := by
      calc (g2 1).inv * repAV a₀ v₀ f
          = (g2 1).inv * (repAV a₀ v₀ f * (g2 0).val) * (g2 0).inv := by
            rw [mul_assoc, mul_assoc, (g2 0).val_inv, mul_one]
        _ = (F i).eval (ptOf χ₂) f * (g2 0).inv := by
            rw [← hg2 f, ← mul_assoc, (g2 1).inv_val, one_mul]
    rw [this, mul_assoc]
  have hpt : ptOf χ₁ = ptOf χ₂ := eq_of_heq (Sigma.mk.inj (hinj ⟨i, ptOf χ₁⟩ ⟨i, ptOf χ₂⟩ h12)).2
  have hX : χ₁ (q Polynomial.X) = χ₂ (q Polynomial.X) := by
    have hu1 := congr_arg χ₁ hunit
    have hu2 := congr_arg χ₂ hunit
    rw [map_mul, map_one] at hu1 hu2
    have hCeq : χ₁ (q (Polynomial.C ((F i).mat 0).det)) =
        χ₂ (q (Polynomial.C ((F i).mat 0).det)) :=
      AlgHom.congr_fun hpt ((F i).mat 0).det
    rw [← hCeq] at hu2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hu1) (hu1.trans hu2.symm)
  have hpoly : χ₁.comp q = χ₂.comp q := Polynomial.algHom_ext' hpt hX
  ext z
  obtain ⟨p, rfl⟩ := hq_surj z
  exact AlgHom.congr_fun hpoly p

lemma slice_not_injective_of_quot {n : ℕ} (F : Fin n → AffineRepFamily ℂ Q3 alpha2)
    (hinj : ∀ p q : Σ i : Fin n, AffinePoint (F i),
      QuiverRepIso ((F p.1).eval p.2) ((F q.1).eval q.2) → p = q)
    (i : Fin n) {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]
    (q : Polynomial (F i).Coord →ₐ[ℂ] D) (hq_surj : Function.Surjective q)
    (hq_zero : ∀ r ∈ ({ Polynomial.X * Polynomial.C ((F i).mat 0).det - 1,
      (normB (F i).mat).trace, (normC (F i).mat).trace,
      (normB (F i).mat * normC (F i).mat).trace } : Set (Polynomial (F i).Coord)), q r = 0) :
    ∃ h : P2, h ≠ 0 ∧
      q (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] h) = 0 := by
  let BD : Matrix (Fin 2) (Fin 2) D := (normB (F i).mat).map q.toRingHom
  let CD : Matrix (Fin 2) (Fin 2) D := (normC (F i).mat).map q.toRingHom
  have hunit : q Polynomial.X * q (Polynomial.C ((F i).mat 0).det) = 1 := by
    have h0 := hq_zero _ (Set.mem_insert _ _)
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h0
  have hBDtr : BD.trace = 0 :=
    (map_matrix_trace q.toRingHom _).symm.trans (hq_zero _ (by simp))
  have hCDtr : CD.trace = 0 :=
    (map_matrix_trace q.toRingHom _).symm.trans (hq_zero _ (by simp))
  have hBCDtr : (BD * CD).trace = 0 := by
    have h0 : q (normB (F i).mat * normC (F i).mat).trace = 0 := hq_zero _ (by simp)
    have h1 : q.toRingHom (normB (F i).mat * normC (F i).mat).trace = (BD * CD).trace := by
      rw [map_matrix_trace q.toRingHom, map_matrix_mul q.toRingHom]
    exact h1.symm.trans h0
  let φ : P2 →ₐ[ℂ] D := MvPolynomial.aeval ![BD.det, CD.det]
  have hφ_eq : ∀ h : P2, φ h =
      q (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] h) := by
    have hext : φ = q.comp
        (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det]) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      let g : P2 →ₐ[ℂ] Polynomial (F i).Coord :=
        MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det]
      fin_cases j
      · have h1 : φ (MvPolynomial.X 0) = BD.det := by simp [φ]
        have h2 : (q.comp g) (MvPolynomial.X 0) = q (normB (F i).mat).det := by simp [g]
        change φ (MvPolynomial.X 0) = (q.comp g) (MvPolynomial.X 0)
        rw [h1, h2]; exact (map_matrix_det q.toRingHom (normB (F i).mat)).symm
      · have h1 : φ (MvPolynomial.X 1) = CD.det := by simp [φ]
        have h2 : (q.comp g) (MvPolynomial.X 1) = q (normC (F i).mat).det := by simp [g]
        change φ (MvPolynomial.X 1) = (q.comp g) (MvPolynomial.X 1)
        rw [h1, h2]; exact (map_matrix_det q.toRingHom (normC (F i).mat)).symm
    exact fun h => AlgHom.congr_fun hext h
  by_contra hall
  push Not at hall
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    by_contra hnz
    have hqh : q (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] h) = 0 :=
      (hφ_eq h).symm.trans hh
    exact hall h hnz hqh
  have hfib0 := slice_fibers_injective F hinj i q hq_surj hunit hBDtr hCDtr hBCDtr
  have hφ0 : φ (MvPolynomial.X 0) = BD.det := by simp [φ]
  have hφ1 : φ (MvPolynomial.X 1) = CD.det := by simp [φ]
  exact no_birational_quat_slice BD CD hBDtr hCDtr hBCDtr φ hφ0 hφ1 hφ_inj
    (fun χ₁ χ₂ hu₀ hv₀ hu hv =>
      hfib0 χ₁ χ₂ (hφ0 ▸ hu₀) (hφ1 ▸ hv₀) (hφ0 ▸ hu) (hφ1 ▸ hv))

lemma slice_not_injective {n : ℕ} (F : Fin n → AffineRepFamily ℂ Q3 alpha2)
    (hinj : ∀ p q : Σ i : Fin n, AffinePoint (F i),
      QuiverRepIso ((F p.1).eval p.2) ((F q.1).eval q.2) → p = q)
    (i : Fin n) (𝔭 : Ideal (SliceAlg (F i))) (h𝔭 : 𝔭.IsPrime) :
    ∃ h : P2, h ≠ 0 ∧
      Ideal.Quotient.mk 𝔭
        (Ideal.Quotient.mk (sliceIdeal (F i).mat)
          (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] h)) = 0 := by
  have : 𝔭.IsPrime := h𝔭
  have : Algebra.FiniteType ℂ (SliceAlg (F i)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (sliceIdeal (F i).mat))
      Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (SliceAlg (F i) ⧸ 𝔭) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔭)
      Ideal.Quotient.mk_surjective
  let q : Polynomial (F i).Coord →ₐ[ℂ] SliceAlg (F i) ⧸ 𝔭 :=
    (Ideal.Quotient.mkₐ ℂ 𝔭).comp (Ideal.Quotient.mkₐ ℂ (sliceIdeal (F i).mat))
  have hsurj : Function.Surjective q := fun z => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨p, rfl⟩
  refine @slice_not_injective_of_quot n F hinj i (SliceAlg (F i) ⧸ 𝔭) _ _ _ _ q hsurj fun r hr => ?_
  have h0 : Ideal.Quotient.mk (sliceIdeal (F i).mat) r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)
  show Ideal.Quotient.mk 𝔭 (Ideal.Quotient.mk (sliceIdeal (F i).mat) r) = 0
  rw [h0, map_zero]

end MO481999Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481999.main) := by
  classical
  open MO481999Proof in
  intro hmain
  obtain ⟨n, F, _, hsurj, hinj⟩ := hmain ℂ Q3 hasNoOrientedCycles_Q3 alpha2
  have hnoeth : ∀ i : Fin n, IsNoetherianRing (SliceAlg (F i)) := fun i => by
    have : Algebra.FiniteType ℂ (SliceAlg (F i)) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (sliceIdeal (F i).mat))
        Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.isNoetherianRing ℂ (SliceAlg (F i))
  have hfin : ∀ i : Fin n, (minimalPrimes (SliceAlg (F i))).Finite := fun i => by
    have := hnoeth i
    exact minimalPrimes.finite_of_isNoetherianRing (SliceAlg (F i))
  have hex : ∀ (i : Fin n) (𝔭 : (hfin i).toFinset),
      ∃ h : P2, h ≠ 0 ∧
        Ideal.Quotient.mk 𝔭.1
          (Ideal.Quotient.mk (sliceIdeal (F i).mat)
            (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] h)) = 0 := by
    intro i 𝔭
    have hmem : 𝔭.1 ∈ minimalPrimes (SliceAlg (F i)) := (hfin i).mem_toFinset.mp 𝔭.2
    exact slice_not_injective F hinj i 𝔭.1 hmem.1.1
  choose hpoly hpnz hpzero using hex
  let H : P2 := MvPolynomial.X 0 * MvPolynomial.X 1 *
    ∏ i : Fin n, ∏ 𝔭 : (hfin i).toFinset, hpoly i 𝔭
  have hHnz : H ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun 𝔭 _ => hpnz i 𝔭
  obtain ⟨u₀, v₀, hHuv⟩ := exists_eval_ne_zero hHnz
  simp only [H, map_mul, map_prod, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hHuv
  have hu₀ : u₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hHuv)
  have hv₀ : v₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hHuv)
  have hprod_nz := right_ne_zero_of_mul hHuv
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_eq_mul_self (-u₀)
  have ha₀nz : a₀ ≠ 0 := fun h => hu₀ (neg_eq_zero.mp (by rw [ha₀, h, mul_zero]))
  have ha₀u : -(a₀ * a₀) = u₀ := by rw [← ha₀, neg_neg]
  obtain ⟨i, x, hiso⟩ := hsurj (repAV a₀ v₀) (isIndecomposableRep_repAV ha₀nz)
  rw [quiverRepIso_repAV_iff ha₀nz hv₀, ha₀u] at hiso
  obtain ⟨hdet0, B, C, hN1, hN2, hBtr, hBdet, hCtr, hCdet, hBCtr⟩ := hiso
  let d₀ : ℂ := ((F i).eval x 0).det
  let evp : Polynomial (F i).Coord →ₐ[ℂ] ℂ :=
    mkAlgHomC (Polynomial.eval₂RingHom x.toRingHom d₀⁻¹) (fun c => by simp [x.commutes])
  have hBeval : (normB (F i).mat).map evp.toRingHom = B := by
    have h1 : (normB (F i).mat).map evp.toRingHom =
        d₀⁻¹ • (((F i).eval x 0).adjugate * (F i).eval x 1) := by
      have hadj : ((F i).mat 0).adjugate.map x.toRingHom = ((F i).eval x 0).adjugate :=
        map_matrix_adjugate x.toRingHom ((F i).mat 0)
      ext r s
      rw [← hadj]
      simp [normB, evp, mkAlgHomC, OMA.S_mo_481999.AffineRepFamily.eval, Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [h1, hN1, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hdet0, one_smul, one_mul]
  have hCeval : (normC (F i).mat).map evp.toRingHom = C := by
    have h1 : (normC (F i).mat).map evp.toRingHom =
        d₀⁻¹ • (((F i).eval x 0).adjugate * (F i).eval x 2) := by
      have hadj : ((F i).mat 0).adjugate.map x.toRingHom = ((F i).eval x 0).adjugate :=
        map_matrix_adjugate x.toRingHom ((F i).mat 0)
      ext r s
      rw [← hadj]
      simp [normC, evp, mkAlgHomC, OMA.S_mo_481999.AffineRepFamily.eval, Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [h1, hN2, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hdet0, one_smul, one_mul]
  have hslice_le : sliceIdeal (F i).mat ≤ RingHom.ker evp.toRingHom := by
    rw [sliceIdeal, Ideal.span_le]
    rintro r (rfl | rfl | rfl | rfl)
    · show evp.toRingHom (Polynomial.X * Polynomial.C ((F i).mat 0).det - 1) = 0
      rw [map_sub, map_mul, map_one]
      have hxX : evp.toRingHom Polynomial.X = d₀⁻¹ := by simp [evp, mkAlgHomC]
      have hxC : evp.toRingHom (Polynomial.C ((F i).mat 0).det) = d₀ := by
        have h1 : evp.toRingHom (Polynomial.C ((F i).mat 0).det) =
            x.toRingHom ((F i).mat 0).det := by simp [evp, mkAlgHomC]
        exact h1.trans (map_matrix_det x.toRingHom ((F i).mat 0))
      rw [hxX, hxC, inv_mul_cancel₀ hdet0, sub_self]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_matrix_trace, hBeval, hBtr]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_matrix_trace, hCeval, hCtr]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_matrix_trace, map_matrix_mul,
        hBeval, hCeval, hBCtr]
  let σ : SliceAlg (F i) →+* ℂ := Ideal.Quotient.lift (sliceIdeal (F i).mat) evp.toRingHom hslice_le
  have : (RingHom.ker σ).IsPrime := RingHom.ker_isPrime σ
  obtain ⟨𝔭, h𝔭min, h𝔭le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ RingHom.ker σ)
  let 𝔭f : (hfin i).toFinset := ⟨𝔭, (hfin i).mem_toFinset.mpr h𝔭min⟩
  let τ : SliceAlg (F i) ⧸ 𝔭 →+* ℂ := Ideal.Quotient.lift 𝔭 σ h𝔭le
  have hvan : MvPolynomial.eval ![u₀, v₀] (hpoly i 𝔭f) = 0 := by
    have heq : MvPolynomial.eval ![u₀, v₀] (hpoly i 𝔭f) =
        evp (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det] (hpoly i 𝔭f)) := by
      let f1 : P2 →+* ℂ := MvPolynomial.eval ![u₀, v₀]
      let f2 : P2 →+* ℂ := evp.toRingHom.comp
        (MvPolynomial.aeval ![(normB (F i).mat).det, (normC (F i).mat).det]).toRingHom
      change f1 (hpoly i 𝔭f) = f2 (hpoly i 𝔭f)
      refine RingHom.congr_fun ?_ (hpoly i 𝔭f)
      apply MvPolynomial.ringHom_ext
      · intro c; simp [f1, f2]
      · intro j
        fin_cases j
        · have h1 : f1 (MvPolynomial.X 0) = u₀ := by simp [f1]
          have h2 : f2 (MvPolynomial.X 0) = evp.toRingHom (normB (F i).mat).det := by simp [f2]
          change f1 (MvPolynomial.X 0) = f2 (MvPolynomial.X 0)
          rw [h1, h2, map_matrix_det evp.toRingHom, hBeval, hBdet]
        · have h1 : f1 (MvPolynomial.X 1) = v₀ := by simp [f1]
          have h2 : f2 (MvPolynomial.X 1) = evp.toRingHom (normC (F i).mat).det := by simp [f2]
          change f1 (MvPolynomial.X 1) = f2 (MvPolynomial.X 1)
          rw [h1, h2, map_matrix_det evp.toRingHom, hCeval, hCdet]
    rw [heq]
    change τ (Ideal.Quotient.mk 𝔭 (Ideal.Quotient.mk (sliceIdeal (F i).mat) _)) = 0
    rw [hpzero i 𝔭f, map_zero]
  have hinz : (∏ 𝔭' : (hfin i).toFinset, MvPolynomial.eval ![u₀, v₀] (hpoly i 𝔭')) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_nz) i (Finset.mem_univ i)
  exact (Finset.prod_ne_zero_iff.mp hinz) 𝔭f (Finset.mem_univ 𝔭f) hvan
