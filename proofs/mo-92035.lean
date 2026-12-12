import OMAStatements.S_mo_92035
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Disproof of MathOverflow 92035: Generators of local homology groups of an isolated critical point

We refute the claim in dimension `n = 4` and degree `d = 3` using the smooth homogeneous quartic
polynomial `f : ℝ⁴ → ℝ` (universe-lifted to `ULift.{u} ℝ⁴`) given by
`f(y₀, y₁, y₂, y₃) = (y₀² + y₁² - y₂² - y₃²)² - (1/2)(y₀² + y₁² + y₂² + y₃²)²`,
for which `0` is the unique critical point on all of `ℝ⁴` with `f(0) = 0`.

On `{f < 0}`, both `r₁ = √(y₀² + y₁²)` and `r₂ = √(y₂² + y₃²)` are strictly positive, yielding a
continuous retraction `ρ : {f < 0} → S¹ × S¹` splitting the Clifford torus inclusion
`ι : S¹ × S¹ → {f < 0}`. Pulling back the real Alexander-Whitney cup-product 2-cocycle `α₁ ⌣ α₂` on
`S¹ × S¹` (constructed via explicit covering lifts to `ℝ`) along the connecting boundary operator
induces an additive homomorphism `Ψ : C₃(f, 0) →+ ℝ`. Coning the fundamental 2-cycle of `ι(S¹ × S¹)`
toward `0` gives a class `u₀ ∈ C₃(f, 0)` with `Ψ(u₀) = 1` (so `C₃(f, 0)` is non-trivial), whereas
for every singular 3-simplex `σ : Δ³ → {f < 0} ∪ {0}` with `σ(∂Δ³) ⊆ {f < 0}`, the boundary map
`ρ ∘ σ|_{∂Δ³} : ∂Δ³ → S¹ × S¹` lifts globally to `ℝ²` and hence satisfies `Ψ([σ]) = 0`. Thus `𝒢'`
lies in `ker Ψ` and does not generate `C₃(f, 0)`.
-/

open scoped Manifold BigOperators

namespace MO92035

open OMA.S_mo_92035

/-! ### Part 1: Simplicial identities and `∂² = 0` -/

lemma singularBoundary_single {X : Type*} [TopologicalSpace X] {d : ℕ}
    (σ : C(TopSimplex (d + 1), X)) :
    singularBoundary (d + 1) (Finsupp.single σ 1) =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap i)) 1 := by
  change (Finsupp.linearCombination ℤ _) (Finsupp.single σ (1 : ℤ)) = _
  rw [Finsupp.linearCombination_single, one_smul]

lemma faceMap_apply_succAbove {d : ℕ} (i : Fin (d + 2)) (w : TopSimplex d) (k : Fin (d + 1)) :
    faceMap i w (i.succAbove k) = w k := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w) (i.succAbove k) = w k
  rw [FunOnFinite.linearMap_apply_apply]
  have hflt : Finset.univ.filter (fun m : Fin (d + 1) => i.succAbove m = i.succAbove k) = {k} := by
    ext m; simp
  rw [hflt, Finset.sum_singleton]

lemma faceMap_apply_self {d : ℕ} (i : Fin (d + 2)) (w : TopSimplex d) :
    faceMap i w i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have hflt : Finset.univ.filter (fun m : Fin (d + 1) => i.succAbove m = i) = ∅ := by
    ext m; simp [Fin.succAbove_ne]
  rw [hflt, Finset.sum_empty]

lemma faceMap_comp_faceMap {d : ℕ} (i : Fin (d + 3)) (j : Fin (d + 2)) (h : j.castSucc < i) :
    (faceMap i).comp (faceMap j) =
      (faceMap j.castSucc).comp (faceMap (i.pred (by intro hi; subst hi; simp at h))) := by
  set ip : Fin (d + 2) := i.pred (by intro hi; subst hi; simp at h)
  have hfn : i.succAbove ∘ j.succAbove = j.castSucc.succAbove ∘ ip.succAbove := by
    funext m
    have hlt : j.1 < i.1 := h
    have hip : ip.1 = i.1 - 1 := rfl
    apply Fin.ext
    by_cases hm1 : m.1 < j.1
    · have a1 : m.castSucc < j := hm1
      have a2 : (j.succAbove m).castSucc < i := by
        rw [Fin.succAbove_of_castSucc_lt j m a1]; change m.1 < i.1; omega
      have b1 : m.castSucc < ip := by change m.1 < ip.1; omega
      have b2 : (ip.succAbove m).castSucc < j.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt ip m b1]; exact hm1
      rw [Function.comp_apply, Function.comp_apply,
        Fin.succAbove_of_castSucc_lt i _ a2, Fin.succAbove_of_castSucc_lt j m a1,
        Fin.succAbove_of_castSucc_lt j.castSucc _ b2, Fin.succAbove_of_castSucc_lt ip m b1]
    · by_cases hm2 : m.1 < i.1 - 1
      · have a1 : j ≤ m.castSucc := by change j.1 ≤ m.1; omega
        have a2 : (j.succAbove m).castSucc < i := by
          rw [Fin.succAbove_of_le_castSucc j m a1]; change m.1 + 1 < i.1; omega
        have b1 : m.castSucc < ip := by change m.1 < ip.1; omega
        have b2 : j.castSucc ≤ (ip.succAbove m).castSucc := by
          rw [Fin.succAbove_of_castSucc_lt ip m b1]; change j.1 ≤ m.1; omega
        rw [Function.comp_apply, Function.comp_apply,
          Fin.succAbove_of_castSucc_lt i _ a2, Fin.succAbove_of_le_castSucc j m a1,
          Fin.succAbove_of_le_castSucc j.castSucc _ b2, Fin.succAbove_of_castSucc_lt ip m b1]
        rfl
      · have a1 : j ≤ m.castSucc := by change j.1 ≤ m.1; omega
        have a2 : i ≤ (j.succAbove m).castSucc := by
          rw [Fin.succAbove_of_le_castSucc j m a1]; change i.1 ≤ m.1 + 1; omega
        have b1 : ip ≤ m.castSucc := by change ip.1 ≤ m.1; omega
        have b2 : j.castSucc ≤ (ip.succAbove m).castSucc := by
          rw [Fin.succAbove_of_le_castSucc ip m b1]; change j.1 ≤ m.1 + 1; omega
        rw [Function.comp_apply, Function.comp_apply,
          Fin.succAbove_of_le_castSucc i _ a2, Fin.succAbove_of_le_castSucc j m a1,
          Fin.succAbove_of_le_castSucc j.castSucc _ b2, Fin.succAbove_of_le_castSucc ip m b1]
  ext w k
  have hc1 := stdSimplex.map_comp_apply j.succAbove i.succAbove w
  have hc2 := stdSimplex.map_comp_apply ip.succAbove j.castSucc.succAbove w
  change stdSimplex.map i.succAbove (stdSimplex.map j.succAbove w) k =
    stdSimplex.map j.castSucc.succAbove (stdSimplex.map ip.succAbove w) k
  rw [hc1, hc2, hfn]

lemma singularBoundary_comp_zero {X : Type*} [TopologicalSpace X] (d : ℕ)
    (c : SingularChain X (d + 2)) :
    singularBoundary (d + 1) (singularBoundary (d + 2) c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) fun σ n => ?_
  have h1 : singularBoundary (d + 1) (singularBoundary (d + 2) (Finsupp.single σ 1)) = 0 := by
    rw [singularBoundary_single, map_sum]
    simp_rw [map_zsmul, singularBoundary_single, ContinuousMap.comp_assoc,
      Finset.smul_sum, smul_smul]
    let term : Fin (d + 3) × Fin (d + 2) → SingularChain X d := fun p =>
      ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
        Finsupp.single (σ.comp ((faceMap p.1).comp (faceMap p.2))) 1
    have hsum : (∑ x : Fin (d + 3), ∑ y : Fin (d + 2),
        ((-1 : ℤ) ^ (x : ℕ) * (-1 : ℤ) ^ (y : ℕ)) •
          Finsupp.single (σ.comp ((faceMap x).comp (faceMap y))) 1) =
        ∑ p : Fin (d + 3) × Fin (d + 2), term p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [term, pow_add]
    rw [hsum]
    let inv : Fin (d + 3) × Fin (d + 2) → Fin (d + 3) × Fin (d + 2) := fun p =>
      if h : p.2.castSucc < p.1 then
        (p.2.castSucc, p.1.pred (fun hi => Fin.not_lt_zero _ (hi ▸ h)))
      else
        (p.2.succ, ⟨p.1.1, by
          have hle : p.1.1 ≤ p.2.1 := Nat.not_lt.mp (fun hlt => h (Fin.lt_def.mpr hlt))
          exact lt_of_le_of_lt hle p.2.2⟩)
    have hinv : ∀ p, inv (inv p) = p := fun ⟨i, j⟩ => by
      dsimp only [inv]
      by_cases h : j.castSucc < i
      · have hlt : j.1 < i.1 := h
        rw [dif_pos h]
        have hnot : ¬ (i.pred (fun hi => Fin.not_lt_zero _ (hi ▸ h))).castSucc < j.castSucc := by
          change ¬ (i.1 - 1 < j.1); omega
        rw [dif_neg hnot]
        exact Prod.ext (Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)) rfl
      · have hle : i.1 ≤ j.1 := Nat.not_lt.mp (fun hlt => h (Fin.lt_def.mpr hlt))
        rw [dif_neg h]
        have hlt : (⟨i.1, lt_of_le_of_lt hle j.2⟩ : Fin (d + 2)).castSucc < j.succ :=
          Fin.lt_def.mpr (Nat.lt_succ_of_le hle)
        rw [dif_pos hlt]
        exact Prod.ext rfl (Fin.ext (by change (j.1 + 1) - 1 = j.1; omega))
    have hcancel : ∀ p, term p + term (inv p) = 0 := fun ⟨i, j⟩ => by
      by_cases h : j.castSucc < i
      · have hlt : j.1 < i.1 := h
        have hip : inv (i, j) = (j.castSucc, i.pred (fun hi => Fin.not_lt_zero _ (hi ▸ h))) :=
          dif_pos h
        rw [hip]
        dsimp only [term]
        rw [faceMap_comp_faceMap i j h]
        have hexp : (i : ℕ) + (j : ℕ) = ((j.castSucc : ℕ) + (i.1 - 1)) + 1 := by
          change i.1 + j.1 = (j.1 + (i.1 - 1)) + 1; omega
        change (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • _ +
          (-1 : ℤ) ^ ((j.castSucc : ℕ) + (i.1 - 1)) • _ = 0
        rw [hexp, pow_succ, ← add_smul]
        have hz : (-1 : ℤ) ^ ((j.castSucc : ℕ) + (i.1 - 1)) * -1 +
            (-1 : ℤ) ^ ((j.castSucc : ℕ) + (i.1 - 1)) = 0 := by ring
        rw [hz, zero_smul]
      · have hle : i.1 ≤ j.1 := Nat.not_lt.mp (fun hlt => h (Fin.lt_def.mpr hlt))
        let i' : Fin (d + 2) := ⟨i.1, lt_of_le_of_lt hle j.2⟩
        have hip : inv (i, j) = (j.succ, i') := dif_neg h
        have hq : i'.castSucc < j.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le hle)
        have hfc := faceMap_comp_faceMap j.succ i' hq
        have he1 : i'.castSucc = i := Fin.ext rfl
        have he2 : j.succ.pred (fun hi => Fin.not_lt_zero _ (hi ▸ hq)) = j := Fin.ext rfl
        rw [hip]
        dsimp only [term]
        rw [hfc, he2, he1]
        have hexp : (j.succ : ℕ) + (i' : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 := by
          change (j.1 + 1) + i.1 = (i.1 + j.1) + 1; omega
        rw [hexp, pow_succ, ← add_smul]
        have hz : (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) +
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * -1 = 0 := by ring
        rw [hz, zero_smul]
    have h2 : (2 : ℤ) • (∑ p, term p) = 0 := by
      let perm : Equiv.Perm (Fin (d + 3) × Fin (d + 2)) := Function.Involutive.toPerm inv hinv
      rw [two_smul]
      have hperm : (∑ p, term p) = ∑ p, term (inv p) :=
        (Equiv.sum_comp perm term).symm
      conv_lhs => arg 2; rw [hperm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ => hcancel p
    ext τ
    have h2τ : (2 : ℤ) * ((∑ p, term p) τ) = 0 := congrArg (fun f : SingularChain X d => f τ) h2
    exact (mul_eq_zero.mp h2τ).resolve_left (by omega)
  have hns : Finsupp.single σ n = n • Finsupp.single σ (1 : ℤ) := by simp
  rw [hns, map_zsmul, map_zsmul, h1, smul_zero]

/-- Standard vertices `v_k` of `Δ^d`. -/
def simplexVertex {d : ℕ} (k : Fin (d + 1)) : TopSimplex d :=
  ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩

lemma faceMap_vertex {d : ℕ} (i : Fin (d + 2)) (k : Fin (d + 1)) :
    faceMap i (simplexVertex k) = simplexVertex (i.succAbove k) := by
  ext j
  by_cases hj : j = i.succAbove k
  · subst hj
    rw [faceMap_apply_succAbove]
    simp [simplexVertex]
  · have h0 : simplexVertex (d := d + 1) (i.succAbove k) j = 0 :=
      Pi.single_eq_of_ne (M := fun _ => ℝ) hj 1
    rw [h0]
    by_cases hji : j = i
    · subst hji; exact faceMap_apply_self j _
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [faceMap_apply_succAbove]
      have hmk : m ≠ k := fun h => hj (by rw [h])
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) hmk 1

/-! ### Part 2: Explicit covering lifts to `ℝ` and the cup-product 2-cocycle on `S¹ × S¹` -/

noncomputable def exp1 (t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma norm_exp1 (t : ℝ) : ‖exp1 t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma exp1_zero : exp1 0 = 1 := by simp [exp1]

lemma exp1_add (s t : ℝ) : exp1 (s + t) = exp1 s * exp1 t := by
  unfold exp1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp1_add_one (t : ℝ) : exp1 (t + 1) = exp1 t := by
  rw [exp1_add, show exp1 1 = 1 by
    unfold exp1; simp [Complex.exp_two_pi_mul_I], mul_one]

lemma exp1_eq_iff_int (s t : ℝ) : exp1 s = exp1 t ↔ ∃ n : ℤ, s - t = n := by
  unfold exp1
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have heq : (↑(2 * Real.pi * s) : ℂ) * Complex.I =
        (↑(2 * Real.pi * t + (n : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have hmul := mul_right_cancel₀ Complex.I_ne_zero heq
    have hre : 2 * Real.pi * s = 2 * Real.pi * t + (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective hmul
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    exact mul_left_cancel₀ (ne_of_gt hpi) (by linarith)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hs : s = t + (n : ℝ) := by linarith
    rw [hs]
    push_cast
    ring

lemma continuous_exp1 : Continuous exp1 := by
  unfold exp1; fun_prop

lemma lift_diff_const {W : Type*} [TopologicalSpace W] (hW : IsPreconnected (Set.univ : Set W))
    (φ ψ : C(W, ℝ)) (heq : ∀ w, exp1 (φ w) = exp1 (ψ w)) :
    ∀ w₁ w₂ : W, φ w₁ - ψ w₁ = φ w₂ - ψ w₂ := by
  have hint : ∀ w, ∃ n : ℤ, φ w - ψ w = n := fun w => (exp1_eq_iff_int _ _).mp (heq w)
  have hlc : IsLocallyConstant (fun w => φ w - ψ w) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w₀
    have hcont : Continuous (fun w => φ w - ψ w) := φ.continuous.sub ψ.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ w₀ - ψ w₀) one_pos)] with w hw
    obtain ⟨n, hn⟩ := hint w
    obtain ⟨n₀, hn₀⟩ := hint w₀
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hn, hn₀, ← Int.cast_sub,
      ← Int.cast_abs] at hw
    have habs : |n - n₀| < (1 : ℤ) := by exact_mod_cast hw
    have hnn : n = n₀ := by cases abs_cases (n - n₀) <;> omega
    rw [hn, hn₀, hnn]
  have : PreconnectedSpace W := ⟨hW⟩
  exact fun w₁ w₂ => hlc.apply_eq_of_preconnectedSpace w₁ w₂

/-- Explicit covering lift of a homotopy on a compact metric space starting at `exp1 θ₀`. -/
lemma lift_unit_homotopy {Z : Type} [MetricSpace Z] [CompactSpace Z]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × Z, ℂ)) (hnorm : ∀ p, ‖H p‖ = 1)
    (θ₀ : ℝ) (h0 : ∀ z, H (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, z) = exp1 θ₀) :
    ∃ φ : C(Z, ℝ),
      (∀ z, exp1 (φ z) = H (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, z)) ∧
      (∀ z, (∀ t, H (t, z) = exp1 θ₀) → φ z = θ₀) := by
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hclose⟩ := huc 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let tm : ℕ → Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨min 1 ((m : ℝ) / M),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg m) hMpos.le), min_le_left 1 _⟩⟩
  have htm_le : ∀ m ≤ M, (tm m : ℝ) = (m : ℝ) / M := fun m hm => by
    change min 1 ((m : ℝ) / M) = (m : ℝ) / M
    exact min_eq_right ((div_le_one hMpos).mpr (by exact_mod_cast hm))
  have hstep : ∀ m < M, ∀ z : Z, ‖H (tm (m + 1), z) - H (tm m, z)‖ < 1 := by
    intro m hm z
    rw [← dist_eq_norm]
    refine hclose ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change |(tm (m + 1) : ℝ) - (tm m : ℝ)| < δ
    rw [htm_le (m + 1) (Nat.succ_le_of_lt hm), htm_le m (Nat.le_of_lt hm)]
    have hdiff : ((m + 1 : ℕ) : ℝ) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / ((N : ℝ) + 1) := by
      have hM : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
      rw [hM]; push_cast; ring_nf
    rw [hdiff, abs_of_pos (by positivity)]
    exact hN
  have hq : ∀ m < M, ∀ z : Z,
      H (tm (m + 1), z) * star (H (tm m, z)) ∈ Complex.slitPlane ∧
      H (tm (m + 1), z) * star (H (tm m, z)) * H (tm m, z) = H (tm (m + 1), z) ∧
      Complex.exp (↑(Complex.arg (H (tm (m + 1), z) * star (H (tm m, z)))) * Complex.I) =
        H (tm (m + 1), z) * star (H (tm m, z)) := by
    intro m hm z
    have hu := hnorm (tm m, z)
    have hv := hnorm (tm (m + 1), z)
    have hd := hstep m hm z
    have hu2 : (H (tm m, z)).re ^ 2 + (H (tm m, z)).im ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hu
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h1; linarith
    have hv2 : (H (tm (m + 1), z)).re ^ 2 + (H (tm (m + 1), z)).im ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hv
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h1; linarith
    have hd2 : ((H (tm (m + 1), z)).re - (H (tm m, z)).re) ^ 2 +
        ((H (tm (m + 1), z)).im - (H (tm m, z)).im) ^ 2 < 1 := by
      have h1 : ‖H (tm (m + 1), z) - H (tm m, z)‖ ^ 2 < 1 ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (H (tm (m + 1), z) - H (tm m, z))]) hd
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h1
      simp only [Complex.sub_re, Complex.sub_im] at h1
      linarith
    set q := H (tm (m + 1), z) * star (H (tm m, z))
    have hre : 0 < q.re := by
      simp only [q, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith
    have hns : Complex.normSq (H (tm m, z)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hu, one_pow]
    have hmul : q * H (tm m, z) = H (tm (m + 1), z) := by
      dsimp only [q]
      rw [mul_assoc, mul_comm (star (H (tm m, z))) (H (tm m, z)), Complex.star_def,
        Complex.mul_conj, hns, Complex.ofReal_one, mul_one]
    have hqn : ‖q‖ = 1 := by rw [norm_mul, norm_star, hv, hu, mul_one]
    have hexp : Complex.exp (↑(Complex.arg q) * Complex.I) = q := by
      have h := Complex.norm_mul_exp_arg_mul_I q
      rwa [hqn, Complex.ofReal_one, one_mul] at h
    exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre), hmul, hexp⟩
  let fn : Z → ℝ := fun z =>
    θ₀ + (1 / (2 * Real.pi)) *
      ∑ m ∈ Finset.range M, Complex.arg (H (tm (m + 1), z) * star (H (tm m, z)))
  have hcont : Continuous fn := by
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun m hm => ?_))
    have hmM : m < M := Finset.mem_range.mp hm
    have hqm : Continuous (fun z : Z => H (tm (m + 1), z) * star (H (tm m, z))) :=
      (H.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_star.comp (H.continuous.comp (continuous_const.prodMk continuous_id)))
    exact continuous_iff_continuousAt.mpr fun z =>
      ContinuousAt.comp (f := fun z : Z => H (tm (m + 1), z) * star (H (tm m, z)))
        (Complex.continuousAt_arg (hq m hmM z).1) hqm.continuousAt
  refine ⟨⟨fn, hcont⟩, fun z => ?_, fun z hz => ?_⟩
  · have hind : ∀ k ≤ M,
        exp1 (θ₀ + (1 / (2 * Real.pi)) *
          ∑ m ∈ Finset.range k, Complex.arg (H (tm (m + 1), z) * star (H (tm m, z)))) =
          H (tm k, z) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        have ht0 : tm 0 = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
          ext; rw [htm_le 0 (Nat.zero_le M)]; simp
        rw [ht0, h0 z]
      | succ k ih =>
        have hkM : k < M := Nat.lt_of_succ_le hk
        rw [Finset.sum_range_succ, mul_add, ← add_assoc, exp1_add, ih (Nat.le_of_lt hkM)]
        have harg : exp1 (1 / (2 * Real.pi) *
            Complex.arg (H (tm (k + 1), z) * star (H (tm k, z)))) =
            H (tm (k + 1), z) * star (H (tm k, z)) := by
          unfold exp1
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          have hc : 2 * Real.pi * (1 / (2 * Real.pi) *
              Complex.arg (H (tm (k + 1), z) * star (H (tm k, z)))) =
              Complex.arg (H (tm (k + 1), z) * star (H (tm k, z))) := by
            field_simp [hpi]
          rw [hc]
          exact (hq k hkM z).2.2
        rw [harg, mul_comm, (hq k hkM z).2.1]
    have hM := hind M le_rfl
    have htM : tm M = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := by
      ext; rw [htm_le M le_rfl, div_self (ne_of_gt hMpos)]
    exact htM ▸ hM
  · change fn z = θ₀
    have hns0 : Complex.normSq (exp1 θ₀) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_exp1, one_pow]
    have hsum0 : (∑ m ∈ Finset.range M,
        Complex.arg (H (tm (m + 1), z) * star (H (tm m, z)))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hz (tm (m + 1)), hz (tm m), Complex.star_def, Complex.mul_conj, hns0,
        Complex.ofReal_one, Complex.arg_one]
    dsimp only [fn]
    rw [hsum0, mul_zero, add_zero]

lemma exists_exp1_eq {w : ℂ} (hw : ‖w‖ = 1) : ∃ θ : ℝ, exp1 θ = w := by
  refine ⟨Complex.arg w / (2 * Real.pi), ?_⟩
  unfold exp1
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hcancel : 2 * Real.pi * (Complex.arg w / (2 * Real.pi)) = Complex.arg w :=
    mul_div_cancel₀ _ hpi
  rw [hcancel]
  have h := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at h

/-- Linear interpolation on `Δ^d` preserves `Δ^d`. -/
def simplexSeg {d : ℕ} (t : Set.Icc (0 : ℝ) 1) (x y : TopSimplex d) : TopSimplex d :=
  ⟨fun i => (1 - (t : ℝ)) * x i + (t : ℝ) * y i,
    ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i))
        (mul_nonneg t.2.1 (y.2.1 i)),
     by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          stdSimplex.sum_eq_one, stdSimplex.sum_eq_one]; ring⟩⟩

lemma simplexSeg_zero {d : ℕ} (x y : TopSimplex d) :
    simplexSeg ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ x y = x := by
  ext i; change (1 - 0) * x i + 0 * y i = x i; ring

lemma simplexSeg_one {d : ℕ} (x y : TopSimplex d) :
    simplexSeg ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ x y = y := by
  ext i; change (1 - 1) * x i + 1 * y i = y i; ring

lemma continuous_simplexSeg {d : ℕ} (x : TopSimplex d) :
    Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × TopSimplex d => simplexSeg p.1 x p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hc1 : Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × TopSimplex d => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × TopSimplex d => p.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_const.sub hc1).mul continuous_const).add (hc1.mul hc2)

lemma isPreconnected_topSimplex (d : ℕ) : IsPreconnected (Set.univ : Set (TopSimplex d)) := by
  have : PreconnectedSpace (TopSimplex d) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (d + 1))).isPreconnected
  exact isPreconnected_univ

/-- The unit circle `S¹ = {w ∈ ℂ | ‖w‖ = 1}` and 2-torus `T² = S¹ × S¹`. -/
abbrev S1 : Type := {w : ℂ // ‖w‖ = 1}
abbrev T2 : Type := S1 × S1

noncomputable def exp1S1 (t : ℝ) : S1 := ⟨exp1 t, norm_exp1 t⟩

lemma lift_simplex_S1 {d : ℕ} (g : C(TopSimplex d, S1)) :
    ∃ φ : C(TopSimplex d, ℝ), ∀ z, exp1S1 (φ z) = g z := by
  obtain ⟨θ₀, hθ₀⟩ := exists_exp1_eq (g (simplexVertex 0)).2
  let H : C(↥(Set.Icc (0 : ℝ) 1) × TopSimplex d, ℂ) :=
    ⟨fun p => (g (simplexSeg p.1 (simplexVertex 0) p.2)).1,
      continuous_subtype_val.comp (g.continuous.comp (continuous_simplexSeg (simplexVertex 0)))⟩
  obtain ⟨φ, hφ, _⟩ := lift_unit_homotopy H (fun _ => (g _).2) θ₀ fun z => by
    change (g (simplexSeg ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (simplexVertex 0) z)).1 = exp1 θ₀
    rw [simplexSeg_zero, hθ₀]
  refine ⟨φ, fun z => Subtype.ext ?_⟩
  exact (hφ z).trans (congrArg (fun u => (g u).1) (simplexSeg_one (simplexVertex 0) z))

/-- The real winding 1-cochain on `S¹`. -/
noncomputable def wind1 (γ : C(TopSimplex 1, S1)) : ℝ :=
  let φ := Classical.choose (lift_simplex_S1 γ)
  φ (simplexVertex 1) - φ (simplexVertex 0)

lemma wind1_eq_of_lift (γ : C(TopSimplex 1, S1)) (ψ : C(TopSimplex 1, ℝ))
    (hψ : ∀ z, exp1S1 (ψ z) = γ z) :
    wind1 γ = ψ (simplexVertex 1) - ψ (simplexVertex 0) := by
  unfold wind1
  set φ := Classical.choose (lift_simplex_S1 γ)
  have hφ : ∀ z, exp1S1 (φ z) = γ z := Classical.choose_spec (lift_simplex_S1 γ)
  have hd := lift_diff_const (isPreconnected_topSimplex 1) φ ψ
    (fun z => congrArg Subtype.val ((hφ z).trans (hψ z).symm))
    (simplexVertex 1) (simplexVertex 0)
  linarith

lemma wind1_cocycle (τ : C(TopSimplex 2, S1)) :
    wind1 (τ.comp (faceMap 0)) - wind1 (τ.comp (faceMap 1)) + wind1 (τ.comp (faceMap 2)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := lift_simplex_S1 τ
  have hf : ∀ i : Fin 3, wind1 (τ.comp (faceMap i)) =
      Φ (simplexVertex (i.succAbove 1)) - Φ (simplexVertex (i.succAbove 0)) := fun i => by
    rw [wind1_eq_of_lift (τ.comp (faceMap i)) (Φ.comp (faceMap i)) (fun z => hΦ (faceMap i z))]
    simp only [ContinuousMap.comp_apply, faceMap_vertex]
  rw [hf 0, hf 1, hf 2]
  have e01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have e00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have e11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have e10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have e21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have e20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  rw [e01, e00, e11, e10, e21, e20]
  ring

def fstT2 : C(T2, S1) := ⟨Prod.fst, continuous_fst⟩
def sndT2 : C(T2, S1) := ⟨Prod.snd, continuous_snd⟩

/-- The Alexander-Whitney cup-product 2-cocycle `α₁ ⌣ α₂` on `T² = S¹ × S¹`. -/
noncomputable def cup2 (τ : C(TopSimplex 2, T2)) : ℝ :=
  wind1 (fstT2.comp (τ.comp (faceMap 2))) * wind1 (sndT2.comp (τ.comp (faceMap 0)))

lemma cup2_cocycle (η : C(TopSimplex 3, T2)) :
    ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) : ℝ) * cup2 (η.comp (faceMap k)) = 0 := by
  have fc02 : (faceMap (0 : Fin 4)).comp (faceMap (2 : Fin 3)) =
      (faceMap (3 : Fin 4)).comp (faceMap (0 : Fin 3)) :=
    (faceMap_comp_faceMap 3 0 (Fin.lt_def.mpr (by norm_num))).symm
  have fc12 : (faceMap (1 : Fin 4)).comp (faceMap (2 : Fin 3)) =
      (faceMap (3 : Fin 4)).comp (faceMap (1 : Fin 3)) :=
    (faceMap_comp_faceMap 3 1 (Fin.lt_def.mpr (by norm_num))).symm
  have fc22 : (faceMap (2 : Fin 4)).comp (faceMap (2 : Fin 3)) =
      (faceMap (3 : Fin 4)).comp (faceMap (2 : Fin 3)) :=
    (faceMap_comp_faceMap 3 2 (Fin.lt_def.mpr (by norm_num))).symm
  have fc10 : (faceMap (1 : Fin 4)).comp (faceMap (0 : Fin 3)) =
      (faceMap (0 : Fin 4)).comp (faceMap (0 : Fin 3)) :=
    faceMap_comp_faceMap 1 0 (Fin.lt_def.mpr (by norm_num))
  have fc20 : (faceMap (2 : Fin 4)).comp (faceMap (0 : Fin 3)) =
      (faceMap (0 : Fin 4)).comp (faceMap (1 : Fin 3)) :=
    faceMap_comp_faceMap 2 0 (Fin.lt_def.mpr (by norm_num))
  have fc30 : (faceMap (3 : Fin 4)).comp (faceMap (0 : Fin 3)) =
      (faceMap (0 : Fin 4)).comp (faceMap (2 : Fin 3)) :=
    faceMap_comp_faceMap 3 0 (Fin.lt_def.mpr (by norm_num))
  have ha := wind1_cocycle (fstT2.comp (η.comp (faceMap 3)))
  have hb := wind1_cocycle (sndT2.comp (η.comp (faceMap 0)))
  simp only [ContinuousMap.comp_assoc] at ha hb
  rw [Fin.sum_univ_four]
  simp only [cup2, ContinuousMap.comp_assoc]
  rw [fc12, fc22, fc10, fc20, fc30]
  rw [← fc02] at ha
  have p0 : ((-1 : ℤ) ^ ((0 : Fin 4) : ℕ) : ℝ) = 1 := by norm_num
  have p1 : ((-1 : ℤ) ^ ((1 : Fin 4) : ℕ) : ℝ) = -1 := by norm_num
  have p2 : ((-1 : ℤ) ^ ((2 : Fin 4) : ℕ) : ℝ) = 1 := by norm_num
  have p3 : ((-1 : ℤ) ^ ((3 : Fin 4) : ℕ) : ℝ) = -1 := by norm_num
  rw [p0, p1, p2, p3]
  linear_combination wind1 (sndT2.comp (η.comp ((faceMap 0).comp (faceMap 0)))) * ha -
    wind1 (fstT2.comp (η.comp ((faceMap 3).comp (faceMap 2)))) * hb

lemma mem_simplexBoundary3 {z : TopSimplex 3} (hz : ∃ i : Fin 4, z i = 0) :
    z ∈ simplexBoundary 3 := by
  change z ∈ if (3 : ℕ) = 0 then ∅ else {z : TopSimplex 3 | ∃ i : Fin 4, z i = 0}
  rw [if_neg (by omega : (3 : ℕ) ≠ 0)]
  exact hz

/-- Vanishing of `cup2` on the boundary of `Δ³` for any continuous map `g : ∂Δ³ → T²`, proved by
lifting `g` on the union `K₃` of three faces sharing vertex `0` and on the opposite face `K₀`, and
matching the two lifts along the connected triangle `K₃ ∩ K₀`. -/
lemma cup2_boundary_sphere_zero (g : C(↥(simplexBoundary 3), T2)) :
    let bdryFace : Fin 4 → C(TopSimplex 2, ↥(simplexBoundary 3)) := fun k =>
      ⟨fun w => ⟨faceMap k w, mem_simplexBoundary3 ⟨k, faceMap_apply_self k w⟩⟩,
        (faceMap k).continuous.subtype_mk _⟩
    ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) : ℝ) * cup2 (g.comp (bdryFace k)) = 0 := by
  intro bdryFace
  let K3 : Set (TopSimplex 3) := {z | z 1 = 0 ∨ z 2 = 0 ∨ z 3 = 0}
  have hK3_closed : IsClosed K3 :=
    (isClosed_eq ((continuous_apply 1).comp continuous_subtype_val) continuous_const).union
      ((isClosed_eq ((continuous_apply 2).comp continuous_subtype_val) continuous_const).union
        (isClosed_eq ((continuous_apply 3).comp continuous_subtype_val) continuous_const))
  have : CompactSpace ↥K3 := isCompact_iff_compactSpace.mp hK3_closed.isCompact
  have hK3_sub : ∀ z : K3, z.1 ∈ simplexBoundary 3 := fun z =>
    mem_simplexBoundary3
      (z.2.elim (fun h => ⟨1, h⟩) (fun h => h.elim (fun h => ⟨2, h⟩) (fun h => ⟨3, h⟩)))
  let incK3 : C(↥K3, ↥(simplexBoundary 3)) :=
    ⟨fun z => ⟨z.1, hK3_sub z⟩, continuous_subtype_val.subtype_mk _⟩
  have hv0_ne : ∀ {i : Fin 4}, i ≠ 0 → simplexVertex (d := 3) 0 i = 0 :=
    fun hi => Pi.single_eq_of_ne (M := fun _ => ℝ) hi 1
  have hv_ne : ∀ {a b : Fin 4}, a ≠ b → simplexVertex (d := 3) b a = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) h 1
  have hvK3 : ∀ k : Fin 4, simplexVertex k ∈ K3 := fun k =>
    match k with
    | 0 => Or.inl (hv_ne (Fin.ne_of_val_ne (by norm_num)))
    | 1 => Or.inr (Or.inl (hv_ne (Fin.ne_of_val_ne (by norm_num))))
    | 2 => Or.inr (Or.inr (hv_ne (Fin.ne_of_val_ne (by norm_num))))
    | 3 => Or.inl (hv_ne (Fin.ne_of_val_ne (by norm_num)))
  have hsegK3 : ∀ (t : Set.Icc (0 : ℝ) 1) (z : K3),
      simplexSeg t (simplexVertex 0) z.1 ∈ K3 := by
    intro t z
    have hmul : ∀ (i : Fin 4), i ≠ 0 → z.1 i = 0 →
        simplexSeg t (simplexVertex 0) z.1 i = 0 := fun i hi hz => by
      change (1 - (t : ℝ)) * simplexVertex 0 i + (t : ℝ) * z.1 i = 0
      rw [hv0_ne hi, hz]; ring
    rcases z.2 with h | h | h
    · exact Or.inl (hmul 1 (Fin.ne_of_val_ne (by omega)) h)
    · exact Or.inr (Or.inl (hmul 2 (Fin.ne_of_val_ne (by omega)) h))
    · exact Or.inr (Or.inr (hmul 3 (Fin.ne_of_val_ne (by omega)) h))
  have liftOnK3 : ∀ p : C(↥(simplexBoundary 3), S1),
      ∃ φ : C(↥K3, ℝ), ∀ z : K3, exp1S1 (φ z) = p (incK3 z) := fun p => by
    let v0 : K3 := ⟨simplexVertex 0, hvK3 0⟩
    obtain ⟨θ₀, hθ₀⟩ := exists_exp1_eq (p (incK3 v0)).2
    let seg : C(↥(Set.Icc (0 : ℝ) 1) × ↥K3, ↥K3) :=
      ⟨fun q => ⟨simplexSeg q.1 (simplexVertex 0) q.2.1, hsegK3 q.1 q.2⟩,
        ((continuous_simplexSeg (simplexVertex 0)).comp
          (continuous_id.prodMap continuous_subtype_val)).subtype_mk _⟩
    let H : C(↥(Set.Icc (0 : ℝ) 1) × ↥K3, ℂ) :=
      ⟨fun q => (p (incK3 (seg q))).1,
        continuous_subtype_val.comp (p.continuous.comp (incK3.continuous.comp seg.continuous))⟩
    obtain ⟨φ, hφ, _⟩ := lift_unit_homotopy H (fun _ => (p _).2) θ₀ fun z => by
      have hs : seg (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, z) = v0 :=
        Subtype.ext (simplexSeg_zero (simplexVertex 0) z.1)
      change (p (incK3 (seg (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, z)))).1 = exp1 θ₀
      rw [hs, hθ₀]
    refine ⟨φ, fun z => Subtype.ext ?_⟩
    have hs : seg (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, z) = z :=
      Subtype.ext (simplexSeg_one (simplexVertex 0) z.1)
    exact (hφ z).trans (congrArg (fun u => (p (incK3 u)).1) hs)
  have liftFace0 : ∀ (p : C(↥(simplexBoundary 3), S1)) (φ : C(↥K3, ℝ)),
      (∀ z : K3, exp1S1 (φ z) = p (incK3 z)) →
      ∃ ψ : C(TopSimplex 2, ℝ),
        (∀ w, exp1S1 (ψ w) = p (bdryFace 0 w)) ∧
        ∀ m : Fin 3, ψ (simplexVertex m) =
          φ ⟨simplexVertex ((0 : Fin 4).succAbove m), hvK3 _⟩ := by
    intro p φ hφ
    obtain ⟨ψ₀, hψ₀⟩ := lift_simplex_S1 (p.comp (bdryFace 0))
    let c : ℝ := φ ⟨simplexVertex 1, hvK3 1⟩ - ψ₀ (simplexVertex 0)
    let ψ : C(TopSimplex 2, ℝ) := ⟨fun w => ψ₀ w + c, ψ₀.continuous.add continuous_const⟩
    have hψ : ∀ w, exp1S1 (ψ w) = p (bdryFace 0 w) := fun w => by
      apply Subtype.ext
      have he1 : exp1 (φ ⟨simplexVertex 1, hvK3 1⟩) = exp1 (ψ₀ (simplexVertex 0)) := by
        have a1 := congrArg Subtype.val (hφ ⟨simplexVertex 1, hvK3 1⟩)
        have a2 := congrArg Subtype.val (hψ₀ (simplexVertex 0))
        have heq : incK3 ⟨simplexVertex 1, hvK3 1⟩ = bdryFace 0 (simplexVertex 0) := by
          apply Subtype.ext; exact (faceMap_vertex 0 0).symm
        rw [heq] at a1; exact a1.trans a2.symm
      obtain ⟨n, hn⟩ := (exp1_eq_iff_int _ _).mp he1
      change exp1 (ψ₀ w + c) = (p (bdryFace 0 w)).1
      have hc : c = n := hn
      rw [exp1_add, hc, show exp1 (n : ℝ) = 1 by
        exact (exp1_eq_iff_int (n : ℝ) 0).mpr ⟨n, by ring⟩ |>.trans exp1_zero, mul_one]
      exact congrArg Subtype.val (hψ₀ w)
    have hψ0 : ψ (simplexVertex 0) = φ ⟨simplexVertex 1, hvK3 1⟩ := by
      change ψ₀ (simplexVertex 0) + c = _; dsimp only [c]; ring
    have edgeEq : ∀ (i : Fin 3) (a b : Fin 3),
        i.succAbove 0 = a → i.succAbove 1 = b →
        ψ (simplexVertex a) = φ ⟨simplexVertex ((0 : Fin 4).succAbove a), hvK3 _⟩ →
        ψ (simplexVertex b) = φ ⟨simplexVertex ((0 : Fin 4).succAbove b), hvK3 _⟩ := by
      intro i a b ha hb hstart
      have hinK3 : ∀ u : TopSimplex 1, faceMap (0 : Fin 4) (faceMap i u) ∈ K3 := fun u => by
        have hz : faceMap (0 : Fin 4) (faceMap i u) ((0 : Fin 4).succAbove i) = 0 := by
          rw [faceMap_apply_succAbove, faceMap_apply_self]
        fin_cases i
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr hz)
      let eK3 : C(TopSimplex 1, ↥K3) :=
        ⟨fun u => ⟨faceMap 0 (faceMap i u), hinK3 u⟩,
          ((faceMap 0).continuous.comp (faceMap i).continuous).subtype_mk _⟩
      let f1 : C(TopSimplex 1, ℝ) := ψ.comp (faceMap i)
      let f2 : C(TopSimplex 1, ℝ) := φ.comp eK3
      have hd := lift_diff_const (isPreconnected_topSimplex 1) f1 f2
        (fun u => congrArg Subtype.val ((hψ (faceMap i u)).trans (hφ (eK3 u)).symm))
        (simplexVertex 1) (simplexVertex 0)
      have hf10 : f1 (simplexVertex 0) = ψ (simplexVertex a) := by
        change ψ (faceMap i (simplexVertex 0)) = _; rw [faceMap_vertex, ha]
      have hf11 : f1 (simplexVertex 1) = ψ (simplexVertex b) := by
        change ψ (faceMap i (simplexVertex 1)) = _; rw [faceMap_vertex, hb]
      have hf20 : f2 (simplexVertex 0) =
          φ ⟨simplexVertex ((0 : Fin 4).succAbove a), hvK3 _⟩ :=
        congrArg φ (Subtype.ext (by
          change faceMap 0 (faceMap i (simplexVertex 0)) = _
          rw [faceMap_vertex, ha, faceMap_vertex]))
      have hf21 : f2 (simplexVertex 1) =
          φ ⟨simplexVertex ((0 : Fin 4).succAbove b), hvK3 _⟩ :=
        congrArg φ (Subtype.ext (by
          change faceMap 0 (faceMap i (simplexVertex 1)) = _
          rw [faceMap_vertex, hb, faceMap_vertex]))
      rw [hf10, hf11, hf20, hf21, hstart] at hd
      linarith
    have hψ1 : ψ (simplexVertex 1) = φ ⟨simplexVertex 2, hvK3 2⟩ :=
      edgeEq 2 0 1 rfl rfl hψ0
    have hψ2 : ψ (simplexVertex 2) = φ ⟨simplexVertex 3, hvK3 3⟩ :=
      edgeEq 1 0 2 rfl rfl hψ0
    refine ⟨ψ, hψ, fun m => ?_⟩
    fin_cases m
    · exact hψ0
    · exact hψ1
    · exact hψ2
  obtain ⟨φ1, hφ1⟩ := liftOnK3 (fstT2.comp g)
  obtain ⟨φ2, hφ2⟩ := liftOnK3 (sndT2.comp g)
  obtain ⟨ψ1, hψ1, hψ1v⟩ := liftFace0 (fstT2.comp g) φ1 hφ1
  obtain ⟨ψ2, hψ2, hψ2v⟩ := liftFace0 (sndT2.comp g) φ2 hφ2
  let a : Fin 4 → ℝ := fun k => φ1 ⟨simplexVertex k, hvK3 k⟩
  let b : Fin 4 → ℝ := fun k => φ2 ⟨simplexVertex k, hvK3 k⟩
  have hcup0 : cup2 (g.comp (bdryFace 0)) = (a 2 - a 1) * (b 3 - b 2) := by
    unfold cup2
    have w1 : wind1 (fstT2.comp ((g.comp (bdryFace 0)).comp (faceMap 2))) = a 2 - a 1 := by
      rw [wind1_eq_of_lift _ (ψ1.comp (faceMap 2)) (fun u => by exact hψ1 (faceMap 2 u))]
      change ψ1 (faceMap 2 (simplexVertex 1)) - ψ1 (faceMap 2 (simplexVertex 0)) = a 2 - a 1
      rw [faceMap_vertex, faceMap_vertex,
        show (2 : Fin 3).succAbove 1 = 1 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
        hψ1v 1, hψ1v 0]
      rfl
    have w2 : wind1 (sndT2.comp ((g.comp (bdryFace 0)).comp (faceMap 0))) = b 3 - b 2 := by
      rw [wind1_eq_of_lift _ (ψ2.comp (faceMap 0)) (fun u => by exact hψ2 (faceMap 0 u))]
      change ψ2 (faceMap 0 (simplexVertex 1)) - ψ2 (faceMap 0 (simplexVertex 0)) = b 3 - b 2
      rw [faceMap_vertex, faceMap_vertex,
        show (0 : Fin 3).succAbove 1 = 2 from rfl, show (0 : Fin 3).succAbove 0 = 1 from rfl,
        hψ2v 2, hψ2v 1]
      rfl
    rw [w1, w2]
  have hcupK : ∀ (k : Fin 4) (hk : ∀ w : TopSimplex 2, faceMap k w ∈ K3),
      cup2 (g.comp (bdryFace k)) =
        (a (k.succAbove 1) - a (k.succAbove 0)) *
          (b (k.succAbove 2) - b (k.succAbove 1)) := by
    intro k hk
    let fk : C(TopSimplex 2, ↥K3) := ⟨fun w => ⟨faceMap k w, hk w⟩,
      (faceMap k).continuous.subtype_mk _⟩
    unfold cup2
    have w1 : wind1 (fstT2.comp ((g.comp (bdryFace k)).comp (faceMap 2))) =
        a (k.succAbove 1) - a (k.succAbove 0) := by
      rw [wind1_eq_of_lift _ (φ1.comp (fk.comp (faceMap 2))) (fun _ => hφ1 _)]
      simp only [ContinuousMap.comp_apply, faceMap_vertex, a]
      congr 2 <;> apply Subtype.ext <;> exact faceMap_vertex k _
    have w2 : wind1 (sndT2.comp ((g.comp (bdryFace k)).comp (faceMap 0))) =
        b (k.succAbove 2) - b (k.succAbove 1) := by
      rw [wind1_eq_of_lift _ (φ2.comp (fk.comp (faceMap 0))) (fun _ => hφ2 _)]
      simp only [ContinuousMap.comp_apply, faceMap_vertex, b]
      congr 2 <;> apply Subtype.ext <;> exact faceMap_vertex k _
    rw [w1, w2]
  rw [Fin.sum_univ_four, hcup0,
    hcupK 1 (fun w => Or.inl (faceMap_apply_self 1 w)),
    hcupK 2 (fun w => Or.inr (Or.inl (faceMap_apply_self 2 w))),
    hcupK 3 (fun w => Or.inr (Or.inr (faceMap_apply_self 3 w)))]
  have s10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have s11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have s12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have s20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have s30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have s31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have s32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [s10, s11, s12, s20, s21, s22, s30, s31, s32]
  norm_num
  ring

/-! ### Part 3: Evaluation of `cup2` on the fundamental 2-cycle of `T²` -/

noncomputable def tauPlus : C(TopSimplex 2, T2) :=
  ⟨fun w => (exp1S1 (w 1 + w 2), exp1S1 (w 2)), by
    unfold exp1S1
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_exp1.comp
        (((continuous_apply 1).comp continuous_subtype_val).add
          ((continuous_apply 2).comp continuous_subtype_val))
    · exact continuous_exp1.comp ((continuous_apply 2).comp continuous_subtype_val)⟩

noncomputable def tauMinus : C(TopSimplex 2, T2) :=
  ⟨fun w => (exp1S1 (w 2), exp1S1 (w 1 + w 2)), by
    unfold exp1S1
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_exp1.comp ((continuous_apply 2).comp continuous_subtype_val)
    · exact continuous_exp1.comp
        (((continuous_apply 1).comp continuous_subtype_val).add
          ((continuous_apply 2).comp continuous_subtype_val))⟩

lemma cont_face_coord (i j : Fin 3) : Continuous (fun u : TopSimplex 1 => faceMap i u j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp (faceMap i).continuous)

lemma cup2_tauPlus : cup2 tauPlus = 1 := by
  unfold cup2
  have w1 : wind1 (fstT2.comp (tauPlus.comp (faceMap 2))) = 1 := by
    let ψ : C(TopSimplex 1, ℝ) :=
      ⟨fun u => faceMap 2 u 1 + faceMap 2 u 2, (cont_face_coord 2 1).add (cont_face_coord 2 2)⟩
    rw [wind1_eq_of_lift _ ψ (fun _ => rfl)]
    simp only [ψ, ContinuousMap.coe_mk, faceMap_vertex]
    change (simplexVertex (1 : Fin 3) 1 + simplexVertex (1 : Fin 3) 2) -
      (simplexVertex (0 : Fin 3) 1 + simplexVertex (0 : Fin 3) 2) = 1
    simp [simplexVertex]
  have w2 : wind1 (sndT2.comp (tauPlus.comp (faceMap 0))) = 1 := by
    let ψ : C(TopSimplex 1, ℝ) := ⟨fun u => faceMap 0 u 2, cont_face_coord 0 2⟩
    rw [wind1_eq_of_lift _ ψ (fun _ => rfl)]
    simp only [ψ, ContinuousMap.coe_mk, faceMap_vertex]
    change simplexVertex (2 : Fin 3) 2 - simplexVertex (1 : Fin 3) 2 = 1
    simp [simplexVertex]
  rw [w1, w2, mul_one]

lemma cup2_tauMinus : cup2 tauMinus = 0 := by
  unfold cup2
  have w1 : wind1 (fstT2.comp (tauMinus.comp (faceMap 2))) = 0 := by
    let ψ : C(TopSimplex 1, ℝ) := ⟨fun u => faceMap 2 u 2, cont_face_coord 2 2⟩
    rw [wind1_eq_of_lift _ ψ (fun _ => rfl)]
    simp only [ψ, ContinuousMap.coe_mk, faceMap_vertex]
    change simplexVertex (1 : Fin 3) 2 - simplexVertex (0 : Fin 3) 2 = 0
    simp [simplexVertex]
  rw [w1, zero_mul]

lemma exp1_one : exp1 1 = 1 := by
  rw [← zero_add (1 : ℝ), exp1_add_one, exp1_zero]

lemma tauPlus_face_eq :
    tauPlus.comp (faceMap 0) = tauMinus.comp (faceMap 2) ∧
    tauPlus.comp (faceMap 1) = tauMinus.comp (faceMap 1) ∧
    tauPlus.comp (faceMap 2) = tauMinus.comp (faceMap 0) := by
  have hsum1 : ∀ u : TopSimplex 1, u 0 + u 1 = 1 := stdSimplex.add_eq_one
  refine ⟨?_, ?_, ?_⟩ <;> ext u : 1
  · have f01 : faceMap (0 : Fin 3) u 1 = u 0 := faceMap_apply_succAbove 0 u 0
    have f02 : faceMap (0 : Fin 3) u 2 = u 1 := faceMap_apply_succAbove 0 u 1
    have f21 : faceMap (2 : Fin 3) u 1 = u 1 := faceMap_apply_succAbove 2 u 1
    have f22 : faceMap (2 : Fin 3) u 2 = 0 := faceMap_apply_self 2 u
    change (exp1S1 (faceMap 0 u 1 + faceMap 0 u 2), exp1S1 (faceMap 0 u 2)) =
      (exp1S1 (faceMap 2 u 2), exp1S1 (faceMap 2 u 1 + faceMap 2 u 2))
    rw [f01, f02, f21, f22, hsum1 u, add_zero]
    exact Prod.ext (Subtype.ext (exp1_one.trans exp1_zero.symm)) rfl
  · have f11 : faceMap (1 : Fin 3) u 1 = 0 := faceMap_apply_self 1 u
    have f12 : faceMap (1 : Fin 3) u 2 = u 1 := faceMap_apply_succAbove 1 u 1
    change (exp1S1 (faceMap 1 u 1 + faceMap 1 u 2), exp1S1 (faceMap 1 u 2)) =
      (exp1S1 (faceMap 1 u 2), exp1S1 (faceMap 1 u 1 + faceMap 1 u 2))
    rw [f11, f12, zero_add]
  · have f21 : faceMap (2 : Fin 3) u 1 = u 1 := faceMap_apply_succAbove 2 u 1
    have f22 : faceMap (2 : Fin 3) u 2 = 0 := faceMap_apply_self 2 u
    have f01 : faceMap (0 : Fin 3) u 1 = u 0 := faceMap_apply_succAbove 0 u 0
    have f02 : faceMap (0 : Fin 3) u 2 = u 1 := faceMap_apply_succAbove 0 u 1
    change (exp1S1 (faceMap 2 u 1 + faceMap 2 u 2), exp1S1 (faceMap 2 u 2)) =
      (exp1S1 (faceMap 0 u 2), exp1S1 (faceMap 0 u 1 + faceMap 0 u 2))
    rw [f21, f22, f01, f02, hsum1 u, add_zero]
    exact Prod.ext rfl (Subtype.ext (exp1_zero.trans exp1_one.symm))

/-! ### Part 4: The smooth polynomial `f : ℝ⁴ → ℝ` with isolated critical point at `0` -/

abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

noncomputable def fPoly (y : E4) : ℝ :=
  (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) ^ 2 -
    (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 2

lemma fPoly_zero : fPoly 0 = 0 := by simp [fPoly]

lemma fPoly_smul (t : ℝ) (y : E4) : fPoly (t • y) = t ^ 4 * fPoly y := by
  simp only [fPoly, PiLp.smul_apply, smul_eq_mul]
  ring

lemma contDiff_fPoly : ContDiff ℝ (⊤ : WithTop ℕ∞) fPoly := by
  have hc : ∀ i : Fin 4, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y : E4 => y i) :=
    fun i => (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  have hsq : ∀ i : Fin 4, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y : E4 => y i ^ 2) :=
    fun i => (hc i).pow 2
  have hu : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun y : E4 => y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) :=
    (((hsq 0).add (hsq 1)).sub (hsq 2)).sub (hsq 3)
  have hs : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun y : E4 => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) :=
    (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  exact (hu.pow 2).sub (contDiff_const.mul (hs.pow 2))

lemma hasFDerivAt_sq_fun {g : E4 → ℝ} {dg : E4 →L[ℝ] ℝ} {y : E4} (hg : HasFDerivAt g dg y) :
    HasFDerivAt (fun z => g z ^ 2) ((2 * g y) • dg) y := by
  have hm : HasFDerivAt (fun z => g z * g z) (g y • dg + g y • dg) y := hg.mul hg
  have hfn : (fun z => g z ^ 2) = fun z => g z * g z := funext fun z => sq (g z)
  have hlin : g y • dg + g y • dg = (2 * g y) • dg := by
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hfn, ← hlin]
  exact hm

lemma hasFDerivAt_fPoly (y : E4) :
    let p : Fin 4 → E4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
    let r1 : ℝ := y 0 ^ 2 + y 1 ^ 2
    let r2 : ℝ := y 2 ^ 2 + y 3 ^ 2
    let c1 : ℝ := 2 * (r1 - 3 * r2)
    let c2 : ℝ := 2 * (r2 - 3 * r1)
    HasFDerivAt fPoly
      ((c1 * y 0) • p 0 + (c1 * y 1) • p 1 + (c2 * y 2) • p 2 + (c2 * y 3) • p 3) y := by
  intro p r1 r2 c1 c2
  have hp : ∀ i : Fin 4, HasFDerivAt (fun z : E4 => z i ^ 2) ((2 * y i) • p i) y :=
    fun i => hasFDerivAt_sq_fun ((p i).hasFDerivAt (x := y))
  have hu := (((hp 0).add (hp 1)).sub (hp 2)).sub (hp 3)
  have hs := (((hp 0).add (hp 1)).add (hp 2)).add (hp 3)
  have hf := (hasFDerivAt_sq_fun hu).sub ((hasFDerivAt_sq_fun hs).const_mul (1 / 2 : ℝ))
  have hlin : (2 * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2)) •
        ((2 * y 0) • p 0 + (2 * y 1) • p 1 - (2 * y 2) • p 2 - (2 * y 3) • p 3) -
      (1 / 2 : ℝ) • ((2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) •
        ((2 * y 0) • p 0 + (2 * y 1) • p 1 + (2 * y 2) • p 2 + (2 * y 3) • p 3)) =
      (c1 * y 0) • p 0 + (c1 * y 1) • p 1 + (c2 * y 2) • p 2 + (c2 * y 3) • p 3 := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, r1, r2, c1, c2]
    ring
  rw [← hlin]
  exact hf

lemma fPoly_mfderiv_zero : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fPoly 0 = 0 := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_fPoly 0).fderiv]
  ext v
  have z0 : (0 : E4) 0 = 0 := rfl
  have z1 : (0 : E4) 1 = 0 := rfl
  have z2 : (0 : E4) 2 = 0 := rfl
  have z3 : (0 : E4) 3 = 0 := rfl
  simp only [add_apply, smul_apply, z0, z1, z2, z3, mul_zero, smul_eq_mul, zero_mul, add_zero]
  rfl

lemma four_sq_eq_zero {a0 a1 a2 a3 : ℝ}
    (hc1 : 2 * (a0 ^ 2 + a1 ^ 2 - 3 * (a2 ^ 2 + a3 ^ 2)) * (a0 ^ 2 + a1 ^ 2) = 0)
    (hc2 : 2 * (a2 ^ 2 + a3 ^ 2 - 3 * (a0 ^ 2 + a1 ^ 2)) * (a2 ^ 2 + a3 ^ 2) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hs : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hc1 with h1 | h1 <;> rcases mul_eq_zero.mp hc2 with h2 | h2 <;>
      nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
  refine ⟨sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_⟩ <;>
    nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]

lemma fPoly_mfderiv_ne_zero {y : E4} (hy : y ≠ 0) : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fPoly y ≠ 0 := by
  intro h0
  rw [mfderiv_eq_fderiv, (hasFDerivAt_fPoly y).fderiv] at h0
  let c1 : ℝ := 2 * (y 0 ^ 2 + y 1 ^ 2 - 3 * (y 2 ^ 2 + y 3 ^ 2))
  let c2 : ℝ := 2 * (y 2 ^ 2 + y 3 ^ 2 - 3 * (y 0 ^ 2 + y 1 ^ 2))
  let p : Fin 4 → E4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hL : (c1 * y 0) • p 0 + (c1 * y 1) • p 1 + (c2 * y 2) • p 2 + (c2 * y 3) • p 3 = 0 := h0
  let bv : Fin 4 → E4 := fun j => WithLp.toLp 2 (fun i : Fin 4 => if i = j then (1 : ℝ) else 0)
  have pr_ev : ∀ i j : Fin 4, p i (bv j) = if i = j then 1 else 0 := fun _ _ => rfl
  have ev : ∀ j : Fin 4,
      c1 * y 0 * p 0 (bv j) + c1 * y 1 * p 1 (bv j) +
      c2 * y 2 * p 2 (bv j) + c2 * y 3 * p 3 (bv j) = 0 := fun j => by
    have := congrArg (fun L : E4 →L[ℝ] ℝ => L (bv j)) hL
    simpa only [add_apply, smul_apply, smul_eq_mul, zero_apply] using this
  have e0 : c1 * y 0 = 0 := by simpa [pr_ev] using ev 0
  have e1 : c1 * y 1 = 0 := by simpa [pr_ev] using ev 1
  have e2 : c2 * y 2 = 0 := by simpa [pr_ev] using ev 2
  have e3 : c2 * y 3 = 0 := by simpa [pr_ev] using ev 3
  have hr1 : c1 * (y 0 ^ 2 + y 1 ^ 2) = 0 := by linear_combination y 0 * e0 + y 1 * e1
  have hr2 : c2 * (y 2 ^ 2 + y 3 ^ 2) = 0 := by linear_combination y 2 * e2 + y 3 * e3
  obtain ⟨y0, y1, y2, y3⟩ := four_sq_eq_zero hr1 hr2
  exact hy (by
    ext i
    match i with | 0 => exact y0 | 1 => exact y1 | 2 => exact y2 | 3 => exact y3)

lemma radii_pos_of_fPoly_neg {y : E4} (hy : fPoly y < 0) :
    0 < y 0 ^ 2 + y 1 ^ 2 ∧ 0 < y 2 ^ 2 + y 3 ^ 2 := by
  unfold fPoly at hy
  have h1 : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  have h2 : 0 ≤ y 2 ^ 2 + y 3 ^ 2 := by positivity
  constructor <;> by_contra h
  · have hr1 : y 0 ^ 2 + y 1 ^ 2 = 0 := by linarith
    nlinarith [sq_nonneg (y 2 ^ 2 + y 3 ^ 2)]
  · have hr2 : y 2 ^ 2 + y 3 ^ 2 = 0 := by linarith
    nlinarith [sq_nonneg (y 0 ^ 2 + y 1 ^ 2)]

/-! Universe-lifted copy `Mu = ULift.{u} ℝ⁴` with its induced smooth 4-manifold structure. -/

section InUniverse

universe u

abbrev Mu : Type u := ULift.{u} E4

def muHomeo : Mu.{u} ≃ₜ E4 := Homeomorph.ulift

noncomputable instance : ChartedSpace E4 Mu.{u} :=
  muHomeo.{u}.isOpenEmbedding.singletonChartedSpace

noncomputable instance : IsManifold (𝓡 4) (⊤ : WithTop ℕ∞) Mu.{u} :=
  muHomeo.{u}.isOpenEmbedding.isManifold_singleton

noncomputable def fMu (y : Mu.{u}) : ℝ := fPoly y.down

def zeroMu : Mu.{u} := ULift.up 0

lemma contMDiff_muHomeo : ContMDiff (𝓡 4) (𝓡 4) (⊤ : WithTop ℕ∞) (muHomeo.{u} : Mu.{u} → E4) := by
  refine contMDiff_iff.mpr ⟨muHomeo.continuous, fun _ _ => contDiffOn_id.congr fun z hz => ?_⟩
  have h1 : muHomeo.{u} ((muHomeo.{u}.isOpenEmbedding.toOpenPartialHomeomorph muHomeo.{u}).symm z) =
      z :=
    (muHomeo.{u}.isOpenEmbedding.toOpenPartialHomeomorph muHomeo.{u}).right_inv (by simp)
  simpa [extChartAt, chartAt_self_eq] using h1

lemma contMDiff_muHomeo_symm :
    ContMDiff (𝓡 4) (𝓡 4) (⊤ : WithTop ℕ∞) (muHomeo.{u}.symm : E4 → Mu.{u}) := by
  refine contMDiff_iff.mpr ⟨muHomeo.symm.continuous, fun _ _ => contDiffOn_id.congr fun z _ => ?_⟩
  simp [extChartAt, chartAt_self_eq]

lemma contMDiff_fMu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) (⊤ : WithTop ℕ∞) fMu.{u} :=
  contDiff_fPoly.contMDiff.comp contMDiff_muHomeo.{u}

lemma fMu_isolatedCrit : IsIsolatedCriticalPoint 4 fMu.{u} zeroMu.{u} := by
  have hcomp : ∀ z : E4,
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fPoly z =
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fMu.{u} (muHomeo.{u}.symm z)).comp
          (mfderiv (𝓡 4) (𝓡 4) muHomeo.{u}.symm z) := fun z =>
    mfderiv_comp z (contMDiff_fMu.{u}.mdifferentiableAt (by simp))
      (contMDiff_muHomeo_symm.{u}.mdifferentiableAt (by simp))
  have hcomp' : ∀ y : Mu.{u},
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fMu.{u} y =
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) fPoly y.down).comp
          (mfderiv (𝓡 4) (𝓡 4) (muHomeo.{u} : Mu.{u} → E4) y) := fun y =>
    mfderiv_comp y (contDiff_fPoly.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_muHomeo.{u}.mdifferentiableAt (by simp))
  refine ⟨?_, Set.univ, isOpen_univ, Set.mem_univ _, fun y _ hy hmy => ?_⟩
  · rw [hcomp' zeroMu.{u}, show zeroMu.{u}.down = 0 from rfl, fPoly_mfderiv_zero]
    ext v; rfl
  · have hyd : y.down ≠ 0 := fun h => hy (ULift.ext _ _ h)
    refine fPoly_mfderiv_ne_zero hyd ?_
    rw [hcomp y.down, show muHomeo.{u}.symm y.down = y from rfl, hmy]
    ext v; rfl

abbrev Xu : Type u := ↥(localSublevel fMu.{u} zeroMu.{u})
abbrev Au : Set Xu.{u} := strictSublevelIn fMu.{u} zeroMu.{u}

lemma fPoly_neg_of_mem_Au (p : ↥Au.{u}) : fPoly p.1.1.down < 0 := by
  have hp : fMu.{u} p.1.1 < fMu.{u} zeroMu.{u} := p.2
  change fPoly p.1.1.down < fPoly 0 at hp
  rwa [fPoly_zero] at hp

lemma unit_norm_div_sqrt {a b : ℝ} (hp : 0 < a ^ 2 + b ^ 2) :
    ‖(⟨a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)⟩ : ℂ)‖ = 1 := by
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hs : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hp.le
  set z : ℂ := ⟨a / r, b / r⟩
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z]
    field_simp [ne_of_gt hr]
    nlinarith [hs]
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- Continuous retraction `ρ : {f < 0} → S¹ × S¹`. -/
noncomputable def retractT2 : C(↥Au.{u}, T2) :=
  ⟨fun p =>
    let y : E4 := p.1.1.down
    let r1 : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
    let r2 : ℝ := Real.sqrt (y 2 ^ 2 + y 3 ^ 2)
    (⟨⟨y 0 / r1, y 1 / r1⟩,
        unit_norm_div_sqrt (radii_pos_of_fPoly_neg (fPoly_neg_of_mem_Au.{u} p)).1⟩,
     ⟨⟨y 2 / r2, y 3 / r2⟩,
        unit_norm_div_sqrt (radii_pos_of_fPoly_neg (fPoly_neg_of_mem_Au.{u} p)).2⟩), by
    have cy : ∀ i : Fin 4, Continuous (fun p : ↥Au.{u} => p.1.1.down i) := fun i =>
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp
        (continuous_uliftDown.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hne1 : ∀ p : ↥Au.{u},
        Real.sqrt (p.1.1.down 0 ^ 2 + p.1.1.down 1 ^ 2) ≠ 0 := fun p =>
      ne_of_gt (Real.sqrt_pos.mpr (radii_pos_of_fPoly_neg (fPoly_neg_of_mem_Au.{u} p)).1)
    have hne2 : ∀ p : ↥Au.{u},
        Real.sqrt (p.1.1.down 2 ^ 2 + p.1.1.down 3 ^ 2) ≠ 0 := fun p =>
      ne_of_gt (Real.sqrt_pos.mpr (radii_pos_of_fPoly_neg (fPoly_neg_of_mem_Au.{u} p)).2)
    have cr1 : Continuous (fun p : ↥Au.{u} =>
        Real.sqrt (p.1.1.down 0 ^ 2 + p.1.1.down 1 ^ 2)) :=
      Real.continuous_sqrt.comp (((cy 0).pow 2).add ((cy 1).pow 2))
    have cr2 : Continuous (fun p : ↥Au.{u} =>
        Real.sqrt (p.1.1.down 2 ^ 2 + p.1.1.down 3 ^ 2)) :=
      Real.continuous_sqrt.comp (((cy 2).pow 2).add ((cy 3).pow 2))
    have mkC : ∀ {a b : ↥Au.{u} → ℝ}, Continuous a → Continuous b →
        Continuous (fun p : ↥Au.{u} => (⟨a p, b p⟩ : ℂ)) := by
      intro a b ha hb
      have : (fun p : ↥Au.{u} => (⟨a p, b p⟩ : ℂ)) =
          fun p => (a p : ℂ) + (b p : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [this]; fun_prop
    exact Continuous.prodMk
      ((mkC ((cy 0).div cr1 hne1) ((cy 1).div cr1 hne1)).subtype_mk _)
      ((mkC ((cy 2).div cr2 hne2) ((cy 3).div cr2 hne2)).subtype_mk _)⟩

/-- Continuous section `ι : S¹ × S¹ → {f < 0} ⊆ X` (Clifford torus of radii `(1, 1)`). -/
noncomputable def inclT2 : C(T2, Xu.{u}) :=
  ⟨fun q =>
    let y : E4 := WithLp.toLp 2 ![q.1.1.re, q.1.1.im, q.2.1.re, q.2.1.im]
    ⟨ULift.up y, Or.inl (by
      have h1 : q.1.1.re ^ 2 + q.1.1.im ^ 2 = 1 := by
        have h := congrArg (· ^ 2) q.1.2
        rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
      have h2 : q.2.1.re ^ 2 + q.2.1.im ^ 2 = 1 := by
        have h := congrArg (· ^ 2) q.2.2
        rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
      show fPoly y < fPoly 0
      rw [fPoly_zero]
      unfold fPoly
      have y0 : y 0 = q.1.1.re := rfl
      have y1 : y 1 = q.1.1.im := rfl
      have y2 : y 2 = q.2.1.re := rfl
      have y3 : y 3 = q.2.1.im := rfl
      rw [y0, y1, y2, y3]; nlinarith)⟩, by
    refine Continuous.subtype_mk (continuous_uliftUp.comp ?_) _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)⟩

lemma inclT2_mem_Au (q : T2) : inclT2.{u} q ∈ Au.{u} := by
  rcases (inclT2.{u} q).2 with h | h
  · exact h
  · exfalso
    have h0 : (inclT2.{u} q).1.down = 0 := congrArg ULift.down h
    have hre : q.1.1.re = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 0
    have him : q.1.1.im = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 1
    have hq0 : q.1.1 = 0 := Complex.ext hre him
    have hn := q.1.2; rw [hq0, norm_zero] at hn; norm_num at hn

lemma retractT2_inclT2 (q : T2) : retractT2.{u} ⟨inclT2.{u} q, inclT2_mem_Au.{u} q⟩ = q := by
  have h1 : q.1.1.re ^ 2 + q.1.1.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) q.1.2
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have h2 : q.2.1.re ^ 2 + q.2.1.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) q.2.2
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
  apply Prod.ext <;> apply Subtype.ext <;> apply Complex.ext
  · change q.1.1.re / Real.sqrt (q.1.1.re ^ 2 + q.1.1.im ^ 2) = q.1.1.re; simp [h1]
  · change q.1.1.im / Real.sqrt (q.1.1.re ^ 2 + q.1.1.im ^ 2) = q.1.1.im; simp [h1]
  · change q.2.1.re / Real.sqrt (q.2.1.re ^ 2 + q.2.1.im ^ 2) = q.2.1.re; simp [h2]
  · change q.2.1.im / Real.sqrt (q.2.1.re ^ 2 + q.2.1.im ^ 2) = q.2.1.im; simp [h2]

/-- Tail projection `(Δ^{d+1} \ {v₀}) → Δ^d` used in the cone construction. -/
noncomputable def coneTail {d : ℕ} (w : TopSimplex (d + 1)) (hw : w 0 ≠ 1) : TopSimplex d :=
  ⟨fun j : Fin (d + 1) => w j.succ / (1 - w 0), by
    have hpos : 0 < 1 - w 0 := lt_of_le_of_ne (sub_nonneg.mpr (stdSimplex.le_one w 0))
      (fun h => hw (by linarith))
    refine ⟨fun j => div_nonneg (w.2.1 j.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt hpos)]
    have hs : ∑ i : Fin (d + 2), w i = 1 := w.2.2
    rw [Fin.sum_univ_succ] at hs
    linarith⟩

noncomputable def conePoint {d : ℕ} (τ : C(TopSimplex d, Xu.{u})) (w : TopSimplex (d + 1)) : E4 :=
  if hw : w 0 = 1 then 0 else (1 - w 0) • (τ (coneTail w hw)).1.down

/-- Cone `C(Δ^d, X) → C(Δ^{d+1}, X)` toward the isolated critical point `0 ∈ X`. -/
noncomputable def coneSimplex {d : ℕ} (τ : C(TopSimplex d, Xu.{u})) :
    C(TopSimplex (d + 1), Xu.{u}) :=
  ⟨fun w =>
    ⟨ULift.up (conePoint.{u} τ w), by
      unfold conePoint
      split_ifs with hw
      · exact Or.inr rfl
      · have hpos : 0 < 1 - w 0 := lt_of_le_of_ne (sub_nonneg.mpr (stdSimplex.le_one w 0))
          (fun h => hw (by linarith))
        set p := τ (coneTail w hw)
        rcases p.2 with hp | hp
        · left
          change fPoly ((1 - w 0) • p.1.down) < fPoly 0
          rw [fPoly_smul, fPoly_zero]
          have hpn : fPoly p.1.down < 0 := by
            change fPoly p.1.down < fPoly 0 at hp; rwa [fPoly_zero] at hp
          exact mul_neg_of_pos_of_neg (pow_pos hpos 4) hpn
        · right
          have hp0 : p.1.down = 0 := congrArg ULift.down hp
          rw [hp0, smul_zero]; rfl⟩, by
    refine Continuous.subtype_mk (continuous_uliftUp.comp ?_) _
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw₀ : w₀ 0 = 1
    · obtain ⟨B, hB⟩ := (isCompact_range (continuous_uliftDown.comp
        (continuous_subtype_val.comp τ.continuous))).isBounded.exists_norm_le
      have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcw0 : ContinuousAt (fun w : TopSimplex (d + 1) => w 0) w₀ :=
        ((continuous_apply 0).comp continuous_subtype_val).continuousAt
      obtain ⟨δ, hδ, hδw⟩ := Metric.continuousAt_iff.mp hcw0 (ε / max B 1) (div_pos hε hB')
      refine ⟨δ, hδ, fun w hw => ?_⟩
      unfold conePoint
      rw [dif_pos hw₀, dist_zero_right]
      split_ifs with hw1
      · simpa using hε
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (stdSimplex.le_one w 0))]
        have hlt : 1 - w 0 < ε / max B 1 := by
          have := hδw hw; rw [hw₀, Real.dist_eq] at this
          exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm])
        have hle : ‖(τ (coneTail w hw1)).1.down‖ ≤ max B 1 :=
          (hB _ ⟨_, rfl⟩).trans (le_max_left B 1)
        calc (1 - w 0) * ‖(τ (coneTail w hw1)).1.down‖
            ≤ (1 - w 0) * max B 1 := mul_le_mul_of_nonneg_left hle
              (sub_nonneg.mpr (stdSimplex.le_one w 0))
          _ < (ε / max B 1) * max B 1 := mul_lt_mul_of_pos_right hlt hB'
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hB')
    · let U : Set (TopSimplex (d + 1)) := {w | w 0 ≠ 1}
      have hU : IsOpen U := isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have c0 : Continuous (fun w : ↥U => 1 - w.1 0) :=
        continuous_const.sub (((continuous_apply 0).comp continuous_subtype_val).comp
          continuous_subtype_val)
      have hne : ∀ w : ↥U, 1 - w.1 0 ≠ 0 := fun w h => w.2 (by linarith)
      have ctail : Continuous (fun w : ↥U => coneTail w.1 w.2) :=
        Continuous.subtype_mk (continuous_pi fun j : Fin (d + 1) =>
          (((continuous_apply j.succ).comp continuous_subtype_val).comp
            continuous_subtype_val).div c0 hne) _
      have hcg : Continuous (fun w : ↥U => (1 - w.1 0) • (τ (coneTail w.1 w.2)).1.down) :=
        c0.smul (continuous_uliftDown.comp
          (continuous_subtype_val.comp (τ.continuous.comp ctail)))
      have hcon : ContinuousOn (conePoint.{u} τ) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcg.congr fun w => ?_
        change (1 - w.1 0) • (τ (coneTail w.1 w.2)).1.down = conePoint.{u} τ w.1
        unfold conePoint
        rw [dif_neg w.2]
      exact hcon.continuousAt (hU.mem_nhds hw₀)⟩

lemma coneSimplex_face0 {d : ℕ} (τ : C(TopSimplex d, Xu.{u})) :
    (coneSimplex.{u} τ).comp (faceMap 0) = τ := by
  ext w : 1
  apply Subtype.ext; apply ULift.ext
  change conePoint.{u} τ (faceMap 0 w) = (τ w).1.down
  unfold conePoint
  have h0 : faceMap (0 : Fin (d + 2)) w 0 = 0 := faceMap_apply_self 0 w
  have hne : faceMap (0 : Fin (d + 2)) w 0 ≠ 1 := by rw [h0]; norm_num
  rw [dif_neg hne]
  have harg : coneTail (faceMap (0 : Fin (d + 2)) w) hne = w := by
    ext j
    change faceMap (0 : Fin (d + 2)) w j.succ / (1 - faceMap (0 : Fin (d + 2)) w 0) = w j
    rw [h0, sub_zero, div_one]
    exact faceMap_apply_succAbove 0 w j
  rw [harg, h0, sub_zero, one_smul]

lemma coneSimplex_faceSucc {d : ℕ} (τ : C(TopSimplex (d + 1), Xu.{u})) (i : Fin (d + 2)) :
    (coneSimplex.{u} τ).comp (faceMap i.succ) =
      coneSimplex.{u} (τ.comp (faceMap i)) := by
  have hi0 : i.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)
  have his : ∀ j : Fin (d + 1), i.succ.succAbove j.succ = (i.succAbove j).succ :=
    fun j => Fin.succ_succAbove_succ i j
  ext u : 1
  apply Subtype.ext; apply ULift.ext
  change conePoint.{u} τ (faceMap i.succ u) = conePoint.{u} (τ.comp (faceMap i)) u
  unfold conePoint
  have h0 : faceMap i.succ u 0 = u 0 := by
    conv_lhs => rw [← hi0]
    exact faceMap_apply_succAbove i.succ u 0
  by_cases hu : u 0 = 1
  · rw [dif_pos (h0.trans hu), dif_pos hu]
  · have hu' : faceMap i.succ u 0 ≠ 1 := fun h => hu (h0.symm.trans h)
    rw [dif_neg hu', dif_neg hu, h0]
    have harg : coneTail (faceMap i.succ u) hu' = faceMap i (coneTail u hu) := by
      ext j
      change faceMap i.succ u j.succ / (1 - faceMap i.succ u 0) = faceMap i (coneTail u hu) j
      rw [h0]
      by_cases hj : j = i
      · subst hj
        rw [faceMap_apply_self j.succ u, zero_div, faceMap_apply_self]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [faceMap_apply_succAbove, ← his m, faceMap_apply_succAbove]; rfl
    rw [harg]; rfl

/-! ### Part 5: Homomorphism `Ψ : C₃(f, 0) →+ ℝ` distinguishing `[z_T]` from `⟨𝒢'⟩` -/

noncomputable def simplexPairing (τ : C(TopSimplex 2, Xu.{u})) : ℝ := by
  classical
  exact if h : Set.range τ ⊆ Au.{u} then
    cup2 (retractT2.{u}.comp ⟨fun w => ⟨τ w, h ⟨w, rfl⟩⟩, τ.continuous.subtype_mk _⟩)
  else 0

noncomputable def chainPairing : SingularChain Xu.{u} 2 →+ ℝ :=
  (Finsupp.linearCombination ℤ simplexPairing.{u}).toAddMonoidHom

lemma chainPairing_single_of_sub (τ : C(TopSimplex 2, Xu.{u})) (h : Set.range τ ⊆ Au.{u}) :
    chainPairing.{u} (Finsupp.single τ 1) =
      cup2 (retractT2.{u}.comp ⟨fun w => ⟨τ w, h ⟨w, rfl⟩⟩, τ.continuous.subtype_mk _⟩) := by
  classical
  change (Finsupp.linearCombination ℤ simplexPairing.{u}) (Finsupp.single τ (1 : ℤ)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  unfold simplexPairing
  rw [dif_pos h]

lemma chainPairing_boundary_subChain (c : SingularChain Xu.{u} 3)
    (hc : c ∈ subChainSubgroup Au.{u} 3) :
    chainPairing.{u} (singularBoundary 3 c) = 0 := by
  refine AddSubgroup.closure_induction
    (p := fun c _ => chainPairing.{u} (singularBoundary 3 c) = 0)
    (fun c hc => ?_) (by simp)
    (fun a b _ _ ha hb => by simp [ha, hb])
    (fun a _ ha => by simp [ha]) hc
  rcases hc with ⟨η, hη, rfl⟩
  rw [singularBoundary_single, map_sum]
  simp_rw [map_zsmul, zsmul_eq_mul]
  let ηA : C(TopSimplex 3, ↥Au.{u}) :=
    ⟨fun w => ⟨η w, hη ⟨w, rfl⟩⟩, η.continuous.subtype_mk _⟩
  have hterm : ∀ k : Fin 4,
      chainPairing.{u} (Finsupp.single (η.comp (faceMap k)) 1) =
        cup2 ((retractT2.{u}.comp ηA).comp (faceMap k)) := fun k => by
    have hk : Set.range (η.comp (faceMap k)) ⊆ Au.{u} := by
      rintro _ ⟨w, rfl⟩; exact hη ⟨faceMap k w, rfl⟩
    rw [chainPairing_single_of_sub _ hk]; rfl
  simp_rw [hterm, Int.cast_pow]
  exact cup2_cocycle (retractT2.{u}.comp ηA)

noncomputable def localHomPairing : LocalHomology fMu.{u} zeroMu.{u} 3 →+ ℝ :=
  QuotientAddGroup.lift
    ((relativeBoundaries Au.{u} 3).comap (relativeCycles Au.{u} 3).subtype)
    (chainPairing.{u}.comp ((singularBoundary 3).comp (relativeCycles Au.{u} 3).subtype))
    (by
      rintro ⟨c, _⟩ hc
      change c ∈ subChainSubgroup Au.{u} 3 ⊔ AddMonoidHom.range (singularBoundary 4) at hc
      rw [AddSubgroup.mem_sup] at hc
      rcases hc with ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩
      change chainPairing.{u} (singularBoundary 3 (a + singularBoundary 4 b)) = 0
      rw [map_add, map_add, chainPairing_boundary_subChain.{u} a ha,
        singularBoundary_comp_zero 2 b, map_zero, add_zero])

lemma localHomPairing_vanishes_on_generators (u : LocalHomology fMu.{u} zeroMu.{u} 3)
    (hu : u ∈ localSimplexClasses fMu.{u} zeroMu.{u} 3) :
    localHomPairing.{u} u = 0 := by
  rcases hu with ⟨σ, _, hbdry, rfl⟩
  change chainPairing.{u} (singularBoundary 3 (Finsupp.single σ 1)) = 0
  rw [singularBoundary_single, map_sum]
  simp_rw [map_zsmul, zsmul_eq_mul]
  let g : C(↥(simplexBoundary 3), T2) :=
    retractT2.{u}.comp ⟨fun z => ⟨σ z.1, hbdry z.1 z.2⟩,
      (σ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let bdryFace : Fin 4 → C(TopSimplex 2, ↥(simplexBoundary 3)) := fun k =>
    ⟨fun w => ⟨faceMap k w, mem_simplexBoundary3 ⟨k, faceMap_apply_self k w⟩⟩,
      (faceMap k).continuous.subtype_mk _⟩
  have hterm : ∀ k : Fin 4,
      chainPairing.{u} (Finsupp.single (σ.comp (faceMap k)) 1) =
        cup2 (g.comp (bdryFace k)) := fun k => by
    have hk : Set.range (σ.comp (faceMap k)) ⊆ Au.{u} := by
      rintro _ ⟨w, rfl⟩; exact hbdry (faceMap k w) (bdryFace k w).2
    rw [chainPairing_single_of_sub _ hk]; rfl
  simp_rw [hterm, Int.cast_pow]
  exact cup2_boundary_sphere_zero g

lemma exists_localHomPairing_one :
    ∃ u₀ : LocalHomology fMu.{u} zeroMu.{u} 3, localHomPairing.{u} u₀ = 1 := by
  let σp : C(TopSimplex 2, Xu.{u}) := inclT2.{u}.comp tauPlus
  let σm : C(TopSimplex 2, Xu.{u}) := inclT2.{u}.comp tauMinus
  let z : SingularChain Xu.{u} 3 :=
    Finsupp.single (coneSimplex.{u} σp) 1 - Finsupp.single (coneSimplex.{u} σm) 1
  obtain ⟨ef0, ef1, ef2⟩ := tauPlus_face_eq
  have hsp : ∀ i : Fin 3,
      (coneSimplex.{u} σp).comp (faceMap i.succ) =
        coneSimplex.{u} (inclT2.{u}.comp (tauPlus.comp (faceMap i))) :=
    fun i => coneSimplex_faceSucc σp i
  have hsm : ∀ i : Fin 3,
      (coneSimplex.{u} σm).comp (faceMap i.succ) =
        coneSimplex.{u} (inclT2.{u}.comp (tauMinus.comp (faceMap i))) :=
    fun i => coneSimplex_faceSucc σm i
  have hbd : singularBoundary 3 z = Finsupp.single σp 1 - Finsupp.single σm 1 := by
    dsimp only [z]
    rw [map_sub, singularBoundary_single, singularBoundary_single, Fin.sum_univ_four,
      Fin.sum_univ_four, coneSimplex_face0, coneSimplex_face0,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      hsp 0, hsp 1, hsp 2, hsm 0, hsm 1, hsm 2, ef0, ef1, ef2]
    have s0 : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) = 1 := rfl
    have s1 : (-1 : ℤ) ^ ((0 : Fin 3).succ : ℕ) = -1 := rfl
    have s2 : (-1 : ℤ) ^ ((1 : Fin 3).succ : ℕ) = 1 := rfl
    have s3 : (-1 : ℤ) ^ ((2 : Fin 3).succ : ℕ) = -1 := rfl
    rw [s0, s1, s2, s3]
    abel
  have hsubp : Set.range σp ⊆ Au.{u} := by rintro _ ⟨_, rfl⟩; exact inclT2_mem_Au.{u} _
  have hsubm : Set.range σm ⊆ Au.{u} := by rintro _ ⟨_, rfl⟩; exact inclT2_mem_Au.{u} _
  have hz : z ∈ relativeCycles Au.{u} 3 := by
    simp only [relativeCycles, if_neg (by omega : (3 : ℕ) ≠ 0), AddSubgroup.mem_comap]
    change singularBoundary 3 z ∈ subChainSubgroup Au.{u} 2
    rw [hbd]
    exact sub_mem (AddSubgroup.subset_closure ⟨σp, hsubp, rfl⟩)
      (AddSubgroup.subset_closure ⟨σm, hsubm, rfl⟩)
  refine ⟨QuotientAddGroup.mk ⟨z, hz⟩, ?_⟩
  change chainPairing.{u} (singularBoundary 3 z) = 1
  rw [hbd, map_sub, chainPairing_single_of_sub σp hsubp, chainPairing_single_of_sub σm hsubm]
  have hp : retractT2.{u}.comp ⟨fun w => ⟨σp w, hsubp ⟨w, rfl⟩⟩, σp.continuous.subtype_mk _⟩ =
      tauPlus := by ext w : 1; exact retractT2_inclT2.{u} (tauPlus w)
  have hm : retractT2.{u}.comp ⟨fun w => ⟨σm w, hsubm ⟨w, rfl⟩⟩, σm.continuous.subtype_mk _⟩ =
      tauMinus := by ext w : 1; exact retractT2_inclT2.{u} (tauMinus w)
  rw [hp, hm, cup2_tauPlus, cup2_tauMinus, sub_zero]

theorem disproof_main : ¬ (type_of% @OMA.S_mo_92035.main.{u}) := by
  intro hmain
  obtain ⟨u₀, hu₀⟩ := exists_localHomPairing_one.{u}
  have hnt : Nontrivial (LocalHomology fMu.{u} zeroMu.{u} 3) :=
    ⟨u₀, 0, fun h => by rw [h, map_zero] at hu₀; norm_num at hu₀⟩
  have hgen := hmain 4 Mu.{u} fMu.{u} zeroMu.{u} contMDiff_fMu.{u} fMu_isolatedCrit.{u}
    3 (by omega) hnt
  have hmem : u₀ ∈ AddSubgroup.closure (localSimplexClasses fMu.{u} zeroMu.{u} 3) := by
    rw [hgen]; trivial
  have hle : AddSubgroup.closure (localSimplexClasses fMu.{u} zeroMu.{u} 3) ≤
      localHomPairing.{u}.ker :=
    (AddSubgroup.closure_le localHomPairing.{u}.ker).mpr
      fun u hu => localHomPairing_vanishes_on_generators.{u} u hu
  have hz : localHomPairing.{u} u₀ = 0 := hle hmem
  linarith

end InUniverse

end MO92035

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92035.main) := MO92035.disproof_main
