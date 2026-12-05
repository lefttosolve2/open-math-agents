import OMAStatements.S_mo_24352
import Mathlib

/-!
# Reduction of `mo-24352` (Nandakumar-Ramana Rao conjecture)

Following Akopyan-Avvakumov-Karasev (Adv. Math. 493, 2026; arXiv:1804.03057), we reduce
`OMA.S_mo_24352.main` to three self-contained hypotheses:

- `H1`: AAK Claim 5.3 + Blagojevic-Ziegler (2014) 1-parameter equivariant separation theorem
  on a compact `S_p`-invariant subset `P` of the configuration space `F_p(R^2)` for prime `p`.
- `H2`: Semi-discrete optimal transport / equal-area power diagrams (Aurenhammer-Hoffmann-Aronov
  1998, AAK Claim 5.1): existence, equivariance, and Hausdorff-metric continuity of convex
  equal-area `p`-partitions parametrized by `F_p(R^2)`.
- `H3`: Geometric measure theory regularity of `circumference = muH[1] o frontier`: finiteness,
  uniform upper bound on sub-bodies of a compact convex `K0`, and continuity in the Hausdorff
  metric on convex bodies of area at least `A > 0`.

Inside `mo-24352.R1`, we prove:
1. Reduction from arbitrary bounded convex `C` with nonempty interior to compact convex
   `K0 = closure C` with exact boundary equality `frontier (K i ∩ C) = frontier (K i)` and
   `volume (K i ∩ C) = volume (K i)`.
2. Elementary local path-connectedness of the Hausdorff-metric space of convex sub-bodies of
   `K0` with area at least `A > 0` (via `C -> conv(C ∪ C') -> C'`, without Brunn-Minkowski or
   Blaschke selection).
3. AAK Lemma 4.2 (multivalued nice-function induction step for any prime `p`) via closedness of
   the zero-set projection, path separation from `H1`, and signed distance to the zero set.
4. Strong induction on `n >= 1` via `Nat.minFac`, Intermediate Value Theorem, and
   `finProdFinEquiv` unpacking.
-/

namespace OMA.R_mo_24352_R1

open MeasureTheory Metric TopologicalSpace OMA.S_mo_24352
open scoped Classical

/-- H1 (AAK Claim 5.3 + Blagojevic-Ziegler 2014): For every prime `p`, there exists a nonempty
compact `S_p`-invariant subset `P` of the configuration space `F_p(R^2)` such that for every
continuous `S_p`-equivariant `T : P x [-1, 1] x [0, 1] -> R^p` with `T(x, -1, s) < 0` and
`T(x, 1, s) > 0` coordinatewise, and every continuous `y : [0, 1] -> [-1, 1]` with `y(0) = -1`
and `y(1) = 1`, there exist `x in P` and `s in [0, 1]` with `T(x, y(s), s) = 0`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∃ P : Set (Fin p → Plane),
      IsCompact P ∧ P.Nonempty ∧
      (∀ x ∈ P, Function.Injective x) ∧
      (∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → Plane), x ∈ P → (x ∘ σ) ∈ P) ∧
      ∀ (T : (Fin p → Plane) → ℝ → ℝ → Fin p → ℝ),
        ContinuousOn (fun q : (Fin p → Plane) × ℝ × ℝ => T q.1 q.2.1 q.2.2)
          (P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
        (∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → Plane) (y s : ℝ) (i : Fin p),
          x ∈ P → y ∈ Set.Icc (-1 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
          T (x ∘ σ) y s i = T x y s (σ i)) →
        (∀ x ∈ P, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, T x (-1) s i < 0) →
        (∀ x ∈ P, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < T x 1 s i) →
        ∀ (y : ℝ → ℝ), ContinuousOn y (Set.Icc (0 : ℝ) 1) →
          (∀ s ∈ Set.Icc (0 : ℝ) 1, y s ∈ Set.Icc (-1 : ℝ) 1) →
          y 0 = -1 → y 1 = 1 →
          ∃ x ∈ P, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, T x (y s) s i = 0

/-- H2 (Semi-discrete optimal transport / equal-area power diagrams): For every `p >= 2`, every
compact convex `K0` in `Plane`, and every `A > 0`, there is an `S_p`-equivariant family of
compact convex equal-area `p`-partitions of every compact convex `C subseteq K0` with
`A <= (volume C).toReal` parametrized continuously in the Hausdorff metric by injective site
tuples `x : Fin p -> Plane`. -/
def H2 : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ (K₀ : Set Plane) (A : ℝ),
    IsCompact K₀ → Convex ℝ K₀ → 0 < A →
    ∃ cells : Set Plane → (Fin p → Plane) → Fin p → Set Plane,
      (∀ (C : Set Plane) (x : Fin p → Plane),
        C ⊆ K₀ → IsCompact C → Convex ℝ C → A ≤ (volume C).toReal → Function.Injective x →
        (∀ i, cells C x i ⊆ C ∧ IsCompact (cells C x i) ∧ Convex ℝ (cells C x i)) ∧
        (∀ i j, i ≠ j → Disjoint (interior (cells C x i)) (interior (cells C x j))) ∧
        (⋃ i, cells C x i) = C ∧
        (∀ i, volume (cells C x i) = volume C / (p : ENNReal)) ∧
        (∀ (σ : Equiv.Perm (Fin p)) (i : Fin p), cells C (x ∘ σ) i = cells C x (σ i))) ∧
      (∀ (C : Set Plane) (x : Fin p → Plane),
        C ⊆ K₀ → IsCompact C → Convex ℝ C → A ≤ (volume C).toReal → Function.Injective x →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (C' : Set Plane) (x' : Fin p → Plane),
            C' ⊆ K₀ → IsCompact C' → Convex ℝ C' → A ≤ (volume C').toReal →
            Function.Injective x' →
            Metric.hausdorffDist C' C < δ → dist x' x < δ →
            ∀ i, Metric.hausdorffDist (cells C' x' i) (cells C x i) < ε)

/-- H3 (GMT regularity of circumference): On compact convex sub-bodies of a compact convex `K0`,
`circumference` is uniformly bounded and finite, and continuous in the Hausdorff metric on
convex sub-bodies of area at least `A > 0`. -/
def H3 : Prop :=
  ∀ (K₀ : Set Plane) (A : ℝ), IsCompact K₀ → Convex ℝ K₀ → 0 < A →
    (∃ L : ℝ, 0 < L ∧ ∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
      circumference C ≠ ⊤ ∧ (circumference C).toReal < L) ∧
    (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C → A ≤ (volume C).toReal →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ C' : Set Plane, C' ⊆ K₀ → IsCompact C' → Convex ℝ C' → A ≤ (volume C').toReal →
          Metric.hausdorffDist C' C < δ →
          |(circumference C').toReal - (circumference C).toReal| < ε)

-- ============================================================================
-- Block 1: Convex geometry and reduction from bounded convex C to closure C
-- ============================================================================

lemma convex_interior_closure_eq_interior {C : Set Plane} (hC : Convex ℝ C)
    (hint : (interior C).Nonempty) :
    interior (closure C) = interior C := by
  apply Set.Subset.antisymm _ (interior_mono subset_closure)
  intro x hx
  rcases hint with ⟨p, hp⟩
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr_pos, hball_p⟩
  have hball_pC : Metric.ball p r ⊆ C := hball_p.trans interior_subset
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ρ, hρ_pos, hball_x⟩
  have hball_xCl : Metric.ball x ρ ⊆ closure C := hball_x.trans interior_subset
  let t : ℝ := ρ / (2 * (‖x - p‖ + 1))
  have ht_pos : 0 < t := by positivity
  let y : Plane := x + t • (x - p)
  have hy_mem : y ∈ closure C := by
    apply hball_xCl
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = t • (x - p) := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : ‖x - p‖ ≤ ‖x - p‖ + 1 := by linarith
    have hden : (0 : ℝ) < 2 * (‖x - p‖ + 1) := by positivity
    calc t * ‖x - p‖ = ρ / (2 * (‖x - p‖ + 1)) * ‖x - p‖ := rfl
      _ ≤ ρ / (2 * (‖x - p‖ + 1)) * (‖x - p‖ + 1) := by
          gcongr
      _ = ρ / 2 := by field_simp [hden.ne']
      _ < ρ := by linarith
  have hy_tr : 0 < t * r := mul_pos ht_pos hr_pos
  rcases Metric.mem_closure_iff.mp hy_mem (t * r) hy_tr with ⟨z, hzC, hyz⟩
  have h1t : (0 : ℝ) < 1 + t := by linarith
  let c₀ : Plane := (t / (1 + t)) • p + (1 / (1 + t)) • z
  let r₀ : ℝ := (t / (1 + t)) * r
  have hr₀_pos : 0 < r₀ := by positivity
  have hx_ball : x ∈ Metric.ball c₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : x - c₀ = (1 / (1 + t)) • (y - z) := by
      have h1 : (1 + t) • x - (t • p + z) = y - z := by
        simp only [y]
        rw [add_smul, one_smul, smul_sub]
        abel
      have h2 : (1 + t) • (x - c₀) = (1 + t) • x - (t • p + z) := by
        simp only [c₀]
        rw [smul_sub, smul_add, smul_smul, smul_smul]
        have h1' : (1 + t) * (t / (1 + t)) = t := by field_simp [h1t.ne']
        have h2' : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [h1t.ne']
        rw [h1', h2', one_smul]
      have h3 : (1 + t) • (x - c₀) = y - z := h2.trans h1
      calc x - c₀ = (1 / (1 + t)) • ((1 + t) • (x - c₀)) := by
            rw [smul_smul, one_div, inv_mul_cancel₀ h1t.ne', one_smul]
        _ = (1 / (1 + t)) • (y - z) := by rw [h3]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm_yz : ‖y - z‖ < t * r := by rwa [← dist_eq_norm]
    calc (1 / (1 + t)) * ‖y - z‖ < (1 / (1 + t)) * (t * r) := by gcongr
      _ = r₀ := by simp only [r₀]; ring
  have hsub_C : Metric.ball c₀ r₀ ⊆ C := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    let w : Plane := p + ((1 + t) / t) • (v - c₀)
    have hw_ball : w ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - p = ((1 + t) / t) • (v - c₀) := by simp [w]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((1 + t) / t) * ‖v - c₀‖ < ((1 + t) / t) * r₀ := by gcongr
        _ = r := by simp only [r₀]; field_simp [ht_pos.ne', h1t.ne']
    have hv_eq : (t / (1 + t)) • w + (1 / (1 + t)) • z = v := by
      simp only [w, c₀]
      rw [smul_add, smul_smul]
      have h1' : (t / (1 + t)) * ((1 + t) / t) = 1 := by field_simp [ht_pos.ne', h1t.ne']
      rw [h1', one_smul]
      abel
    rw [← hv_eq]
    exact hC (hball_pC hw_ball) hzC (by positivity) (by positivity) (by field_simp [h1t.ne']; ring)
  exact mem_interior.mpr ⟨Metric.ball c₀ r₀, hsub_C, Metric.isOpen_ball, hx_ball⟩

lemma convex_closure_interior_eq_self {K : Set Plane} (hK_cl : IsClosed K) (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) :
    closure (interior K) = K := by
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans hK_cl.closure_eq.subset
  · intro x hx
    rcases hint with ⟨p, hp⟩
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr_pos, hball_p⟩
    have hball_pK : Metric.ball p r ⊆ K := hball_p.trans interior_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖p - x‖ + 1)))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let c₀ : Plane := δ • p + (1 - δ) • x
    have hc₀_int : c₀ ∈ interior K := by
      refine mem_interior.mpr ⟨Metric.ball c₀ (δ * r), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos hδ_pos hr_pos)⟩
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      let w : Plane := p + δ⁻¹ • (v - c₀)
      have hw_ball : w ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - p = δ⁻¹ • (v - c₀) := by simp [w]
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        calc δ⁻¹ * ‖v - c₀‖ < δ⁻¹ * (δ * r) := by gcongr
          _ = r := by field_simp [hδ_pos.ne']
      have hv_eq : δ • w + (1 - δ) • x = v := by
        simp only [w, c₀]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        abel
      rw [← hv_eq]
      exact hK (hball_pK hw_ball) hx hδ_pos.le (by linarith) (by ring)
    refine ⟨c₀, hc₀_int, ?_⟩
    rw [dist_eq_norm]
    have hsub : x - c₀ = δ • (x - p) := by
      simp only [c₀]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_sub_rev]
    have hden : (0 : ℝ) < 2 * (‖p - x‖ + 1) := by positivity
    have hδ_le : δ ≤ ε / (2 * (‖p - x‖ + 1)) := min_le_right _ _
    calc δ * ‖p - x‖ ≤ (ε / (2 * (‖p - x‖ + 1))) * (‖p - x‖ + 1) := by
          gcongr; linarith
      _ = ε / 2 := by field_simp [hden.ne']
      _ < ε := by linarith

lemma convex_nonempty_interior_of_volume_pos {K : Set Plane} (hK : Convex ℝ K)
    (hvol : volume K ≠ 0) :
    (interior K).Nonempty := by
  rw [hK.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  exact hvol (measure_mono_null (subset_affineSpan ℝ K)
    (Measure.addHaar_affineSubspace volume (affineSpan ℝ K) hne))

lemma convex_volume_pos_of_nonempty_interior {K : Set Plane} (hint : (interior K).Nonempty) :
    0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)

-- ============================================================================
-- Block 2: Convex hull of two compact convex sets & local path-connectedness
-- ============================================================================

lemma convex_join_isCompact_convex {K₀ C C' : Set Plane}
    (hK₀_conv : Convex ℝ K₀)
    (hC_sub : C ⊆ K₀) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (hC'_sub : C' ⊆ K₀) (hC'_comp : IsCompact C') (hC'_conv : Convex ℝ C') (hC'_ne : C'.Nonempty) :
    ∃ H : Set Plane,
      H ⊆ K₀ ∧ IsCompact H ∧ Convex ℝ H ∧ C ⊆ H ∧ C' ⊆ H ∧
      Metric.hausdorffDist H C ≤ Metric.hausdorffDist C' C ∧
      Metric.hausdorffDist H C' ≤ Metric.hausdorffDist C' C := by
  let S : Set ((Plane × Plane) × ℝ) := (C ×ˢ C') ×ˢ Set.Icc (0 : ℝ) 1
  let f : (Plane × Plane) × ℝ → Plane := fun q => (1 - q.2) • q.1.1 + q.2 • q.1.2
  let H : Set Plane := f '' S
  have hS_comp : IsCompact S := (hC_comp.prod hC'_comp).prod isCompact_Icc
  have hf_cont : Continuous f := by fun_prop
  have hH_comp : IsCompact H := hS_comp.image hf_cont
  have hH_sub : H ⊆ K₀ := by
    rintro _ ⟨⟨⟨a, b⟩, s⟩, ⟨⟨ha, hb⟩, hs0, hs1⟩, rfl⟩
    exact hK₀_conv (hC_sub ha) (hC'_sub hb) (by linarith) hs0 (by ring)
  have hC_H : C ⊆ H := by
    intro a ha
    rcases hC'_ne with ⟨b, hb⟩
    refine ⟨((a, b), 0), ⟨⟨ha, hb⟩, le_rfl, zero_le_one⟩, ?_⟩
    simp [f]
  have hC'_H : C' ⊆ H := by
    intro b hb
    rcases hC_ne with ⟨a, ha⟩
    refine ⟨((a, b), 1), ⟨⟨ha, hb⟩, zero_le_one, le_rfl⟩, ?_⟩
    simp [f]
  have hH_conv : Convex ℝ H := by
    rintro _ ⟨⟨⟨a₁, b₁⟩, s₁⟩, ⟨⟨ha₁, hb₁⟩, hs₁0, hs₁1⟩, rfl⟩
      _ ⟨⟨⟨a₂, b₂⟩, s₂⟩, ⟨⟨ha₂, hb₂⟩, hs₂0, hs₂1⟩, rfl⟩
      u v hu hv huv
    let α : ℝ := u * (1 - s₁) + v * (1 - s₂)
    let β : ℝ := u * s₁ + v * s₂
    have hα_nn : 0 ≤ α := by positivity
    have hβ_nn : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by simp only [α, β]; linarith
    by_cases hα0 : α = 0
    · have hβ1 : β = 1 := by linarith
      have hu1 : u * (1 - s₁) = 0 := by
        have h1 : 0 ≤ u * (1 - s₁) := by positivity
        have h2 : 0 ≤ v * (1 - s₂) := by positivity
        linarith
      have hv1 : v * (1 - s₂) = 0 := by
        have h1 : 0 ≤ u * (1 - s₁) := by positivity
        have h2 : 0 ≤ v * (1 - s₂) := by positivity
        linarith
      have heq : u • f ((a₁, b₁), s₁) + v • f ((a₂, b₂), s₂) = u • b₁ + v • b₂ := by
        simp only [f]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hu1, hv1,
          zero_smul, zero_smul, zero_add, zero_add]
        have hus : u * s₁ = u := by linarith
        have hvs : v * s₂ = v := by linarith
        rw [hus, hvs]
      rw [heq]
      exact hC'_H (hC'_conv hb₁ hb₂ hu hv huv)
    · by_cases hβ0 : β = 0
      · have hu1 : u * s₁ = 0 := by
          have h1 : 0 ≤ u * s₁ := by positivity
          have h2 : 0 ≤ v * s₂ := by positivity
          linarith
        have hv1 : v * s₂ = 0 := by
          have h1 : 0 ≤ u * s₁ := by positivity
          have h2 : 0 ≤ v * s₂ := by positivity
          linarith
        have heq : u • f ((a₁, b₁), s₁) + v • f ((a₂, b₂), s₂) = u • a₁ + v • a₂ := by
          simp only [f]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hu1, hv1,
            zero_smul, zero_smul, add_zero, add_zero]
          have hus : u * (1 - s₁) = u := by linarith
          have hvs : v * (1 - s₂) = v := by linarith
          rw [hus, hvs]
        rw [heq]
        exact hC_H (hC_conv ha₁ ha₂ hu hv huv)
      · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
        have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
        let a : Plane := (u * (1 - s₁) / α) • a₁ + (v * (1 - s₂) / α) • a₂
        let b : Plane := (u * s₁ / β) • b₁ + (v * s₂ / β) • b₂
        have ha : a ∈ C := hC_conv ha₁ ha₂ (by positivity) (by positivity) (by
          rw [← add_div, div_self hα_pos.ne'])
        have hb : b ∈ C' := hC'_conv hb₁ hb₂ (by positivity) (by positivity) (by
          rw [← add_div, div_self hβ_pos.ne'])
        refine ⟨((a, b), β), ⟨⟨ha, hb⟩, hβ_nn, by linarith⟩, ?_⟩
        have h1β : 1 - β = α := by linarith
        simp only [f, a, b, h1β]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : α * (u * (1 - s₁) / α) = u * (1 - s₁) := mul_div_cancel₀ _ hα_pos.ne'
        have h2 : α * (v * (1 - s₂) / α) = v * (1 - s₂) := mul_div_cancel₀ _ hα_pos.ne'
        have h3 : β * (u * s₁ / β) = u * s₁ := mul_div_cancel₀ _ hβ_pos.ne'
        have h4 : β * (v * s₂ / β) = v * s₂ := mul_div_cancel₀ _ hβ_pos.ne'
        rw [h1, h2, h3, h4]
        abel
  have hED_ne : Metric.hausdorffEDist C' C ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hC'_ne hC_ne
      hC'_comp.isBounded hC_comp.isBounded
  have hED_ne' : Metric.hausdorffEDist C C' ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  have hd_H_C : Metric.hausdorffDist H C ≤ Metric.hausdorffDist C' C := by
    refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
    · rintro _ ⟨⟨⟨a, b⟩, s⟩, ⟨⟨ha, hb⟩, hs0, hs1⟩, rfl⟩
      rcases hC_comp.exists_infDist_eq_dist hC_ne b with ⟨a', ha', hdist⟩
      refine ⟨(1 - s) • a + s • a', hC_conv ha ha' (by linarith) hs0 (by ring), ?_⟩
      rw [dist_eq_norm]
      have hsub : f ((a, b), s) - ((1 - s) • a + s • a') = s • (b - a') := by
        simp only [f]; rw [smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm, ← hdist]
      calc s * Metric.infDist b C ≤ 1 * Metric.infDist b C :=
            mul_le_mul_of_nonneg_right hs1 Metric.infDist_nonneg
        _ = Metric.infDist b C := one_mul _
        _ ≤ Metric.hausdorffDist C' C := Metric.infDist_le_hausdorffDist_of_mem hb hED_ne
    · intro a ha
      exact ⟨a, hC_H ha, by simp [Metric.hausdorffDist_nonneg]⟩
  have hd_H_C' : Metric.hausdorffDist H C' ≤ Metric.hausdorffDist C' C := by
    refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
    · rintro _ ⟨⟨⟨a, b⟩, s⟩, ⟨⟨ha, hb⟩, hs0, hs1⟩, rfl⟩
      rcases hC'_comp.exists_infDist_eq_dist hC'_ne a with ⟨b', hb', hdist⟩
      refine ⟨(1 - s) • b' + s • b, hC'_conv hb' hb (by linarith) hs0 (by ring), ?_⟩
      rw [dist_eq_norm]
      have hsub : f ((a, b), s) - ((1 - s) • b' + s • b) = (1 - s) • (a - b') := by
        simp only [f]; rw [smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, ← hdist]
      calc (1 - s) * Metric.infDist a C' ≤ 1 * Metric.infDist a C' :=
            mul_le_mul_of_nonneg_right (by linarith) Metric.infDist_nonneg
        _ = Metric.infDist a C' := one_mul _
        _ ≤ Metric.hausdorffDist C C' := Metric.infDist_le_hausdorffDist_of_mem ha hED_ne'
        _ = Metric.hausdorffDist C' C := Metric.hausdorffDist_comm
    · intro b hb
      exact ⟨b, hC'_H hb, by simp [Metric.hausdorffDist_nonneg]⟩
  exact ⟨H, hH_sub, hH_comp, hH_conv, hC_H, hC'_H, hd_H_C, hd_H_C'⟩

lemma minkowski_path_convex {K₀ C H : Set Plane}
    (hK₀_conv : Convex ℝ K₀) (hK₀_comp : IsCompact K₀)
    (hC_sub : C ⊆ K₀) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (hH_sub : H ⊆ K₀) (hH_comp : IsCompact H) (hH_conv : Convex ℝ H) (hC_H : C ⊆ H) :
    ∃ γ : ℝ → NonemptyCompacts Plane,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      (γ 0 : Set Plane) = C ∧ (γ 1 : Set Plane) = H ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (γ t : Set Plane) ⊆ K₀ ∧ Convex ℝ (γ t : Set Plane) ∧ C ⊆ (γ t : Set Plane) ∧
        Metric.hausdorffDist (γ t : Set Plane) C ≤ Metric.hausdorffDist H C) := by
  let D : ℝ → Set Plane := fun t => Set.image2 (fun a b : Plane => (1 - t) • a + t • b) C H
  have hD_comp : ∀ t : ℝ, IsCompact (D t) := fun t => by
    have heq : D t = (fun p : Plane × Plane => (1 - t) • p.1 + t • p.2) '' (C ×ˢ H) := by
      ext z
      simp only [D, Set.mem_image2, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [heq]
    exact (hC_comp.prod hH_comp).image (by fun_prop)
  have hD_ne : ∀ t : ℝ, (D t).Nonempty := fun t => by
    rcases hC_ne with ⟨a, ha⟩
    exact ⟨(1 - t) • a + t • a, a, ha, a, hC_H ha, rfl⟩
  let γ : ℝ → NonemptyCompacts Plane := fun t => ⟨⟨D t, hD_comp t⟩, hD_ne t⟩
  have hγ0 : (γ 0 : Set Plane) = C := by
    ext z
    simp only [γ, D, NonemptyCompacts.coe_mk, Compacts.coe_mk, Set.mem_image2]
    constructor
    · rintro ⟨a, ha, b, _, rfl⟩; simpa using ha
    · intro hz
      rcases hC_ne with ⟨a, ha⟩
      exact ⟨z, hz, a, hC_H ha, by simp⟩
  have hγ1 : (γ 1 : Set Plane) = H := by
    ext z
    simp only [γ, D, NonemptyCompacts.coe_mk, Compacts.coe_mk, Set.mem_image2]
    constructor
    · rintro ⟨_, _, b, hb, rfl⟩; simpa using hb
    · intro hz
      rcases hC_ne with ⟨a, ha⟩
      exact ⟨a, ha, z, hz, by simp⟩
  have hD_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (γ t : Set Plane) ⊆ K₀ ∧ Convex ℝ (γ t : Set Plane) ∧ C ⊆ (γ t : Set Plane) ∧
      Metric.hausdorffDist (γ t : Set Plane) C ≤ Metric.hausdorffDist H C := by
    intro t ⟨ht0, ht1⟩
    have hsubK : D t ⊆ K₀ := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hK₀_conv (hC_sub ha) (hH_sub hb) (by linarith) ht0 (by ring)
    have hconv : Convex ℝ (D t) := by
      rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ u v hu hv huv
      refine ⟨u • a₁ + v • a₂, hC_conv ha₁ ha₂ hu hv huv,
        u • b₁ + v • b₂, hH_conv hb₁ hb₂ hu hv huv, ?_⟩
      dsimp only
      module
    have hCsub : C ⊆ D t := by
      intro a ha
      refine ⟨a, ha, a, hC_H ha, ?_⟩
      dsimp only
      module
    have hED_ne : Metric.hausdorffEDist H C ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hC_ne.mono hC_H) hC_ne
        hH_comp.isBounded hC_comp.isBounded
    have hdist : Metric.hausdorffDist (D t) C ≤ Metric.hausdorffDist H C := by
      refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rcases hC_comp.exists_infDist_eq_dist hC_ne b with ⟨a', ha', hinf⟩
        refine ⟨(1 - t) • a + t • a', hC_conv ha ha' (by linarith) ht0 (by ring), ?_⟩
        rw [dist_eq_norm]
        have hsub : ((1 - t) • a + t • b) - ((1 - t) • a + t • a') = t • (b - a') := by
          rw [smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, ← hinf]
        calc t * Metric.infDist b C ≤ 1 * Metric.infDist b C :=
              mul_le_mul_of_nonneg_right ht1 Metric.infDist_nonneg
          _ = Metric.infDist b C := one_mul _
          _ ≤ Metric.hausdorffDist H C := Metric.infDist_le_hausdorffDist_of_mem hb hED_ne
      · intro a ha
        exact ⟨a, hCsub ha, by simp [Metric.hausdorffDist_nonneg]⟩
    exact ⟨hsubK, hconv, hCsub, hdist⟩
  have hK₀_bdd : Bornology.IsBounded K₀ := hK₀_comp.isBounded
  rcases hK₀_bdd.subset_closedBall 0 with ⟨R, hK₀_R⟩
  have hR_nn : 0 ≤ R := by
    rcases hC_ne with ⟨a, ha⟩
    have := hK₀_R (hC_sub ha)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans (norm_nonneg a) this
  have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t _ ε hε
    let L : ℝ := 2 * R + 1
    have hL_pos : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun s _ hst => ?_⟩
    rw [NonemptyCompacts.dist_eq]
    have hle : Metric.hausdorffDist (D s) (D t) ≤ |s - t| * (2 * R) := by
      refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) (by positivity)) ?_ ?_
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨(1 - t) • a + t • b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub : ((1 - s) • a + s • b) - ((1 - t) • a + t • b) = (s - t) • (b - a) := by
          module
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have haR : ‖a‖ ≤ R := by
          have := hK₀_R (hC_sub ha); rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hbR : ‖b‖ ≤ R := by
          have := hK₀_R (hH_sub hb); rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hba : ‖b - a‖ ≤ 2 * R := by
          calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
            _ ≤ R + R := add_le_add hbR haR
            _ = 2 * R := by ring
        exact mul_le_mul_of_nonneg_left hba (abs_nonneg _)
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨(1 - s) • a + s • b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub : ((1 - t) • a + t • b) - ((1 - s) • a + s • b) = (t - s) • (b - a) := by
          module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
        have haR : ‖a‖ ≤ R := by
          have := hK₀_R (hC_sub ha); rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hbR : ‖b‖ ≤ R := by
          have := hK₀_R (hH_sub hb); rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hba : ‖b - a‖ ≤ 2 * R := by
          calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
            _ ≤ R + R := add_le_add hbR haR
            _ = 2 * R := by ring
        exact mul_le_mul_of_nonneg_left hba (abs_nonneg _)
    have hst' : |s - t| < ε / L := by rwa [Real.dist_eq] at hst
    calc Metric.hausdorffDist (D s) (D t) ≤ |s - t| * (2 * R) := hle
      _ ≤ |s - t| * L := mul_le_mul_of_nonneg_left (by simp only [L]; linarith) (abs_nonneg _)
      _ < (ε / L) * L := mul_lt_mul_of_pos_right hst' hL_pos
      _ = ε := div_mul_cancel₀ ε hL_pos.ne'
  exact ⟨γ, hcont, hγ0, hγ1, hD_props⟩

lemma local_path_convex_bodies {K₀ : Set Plane} {A : ℝ}
    (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    (C C' : { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
      A ≤ (volume (K : Set Plane)).toReal })
    {r : ℝ} (hdist : dist C' C < r / 2) :
    ∃ γ : ℝ → { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
      A ≤ (volume (K : Set Plane)).toReal },
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = C ∧ γ 1 = C' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) C < r := by
  have hr_pos : 0 < r := by
    have : (0 : ℝ) ≤ dist C' C := dist_nonneg
    linarith
  have hvol_K0 : volume K₀ ≠ ⊤ := hK₀_comp.measure_lt_top.ne
  rcases convex_join_isCompact_convex hK₀_conv C.2.1 C.1.isCompact C.2.2.1 C.1.nonempty
      C'.2.1 C'.1.isCompact C'.2.2.1 C'.1.nonempty with
    ⟨H, hH_sub, hH_comp, hH_conv, hC_H, hC'_H, hd_HC, hd_HC'⟩
  rcases minkowski_path_convex hK₀_conv hK₀_comp C.2.1 C.1.isCompact C.2.2.1 C.1.nonempty
      hH_sub hH_comp hH_conv hC_H with ⟨γ₁, hγ₁_cont, hγ₁0, hγ₁1, hγ₁_prop⟩
  rcases minkowski_path_convex hK₀_conv hK₀_comp C'.2.1 C'.1.isCompact C'.2.2.1 C'.1.nonempty
      hH_sub hH_comp hH_conv hC'_H with ⟨γ₂, hγ₂_cont, hγ₂0, hγ₂1, hγ₂_prop⟩
  let g₁ : ℝ → NonemptyCompacts Plane := fun t => γ₁ (2 * t)
  let g₂ : ℝ → NonemptyCompacts Plane := fun t => γ₂ (2 - 2 * t)
  let g : ℝ → NonemptyCompacts Plane := fun t => if t ≤ 1 / 2 then g₁ t else g₂ t
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (g t : Set Plane) ⊆ K₀ ∧ Convex ℝ (g t : Set Plane) ∧
      A ≤ (volume (g t : Set Plane)).toReal := by
    intro t ⟨ht0, ht1⟩
    by_cases ht : t ≤ 1 / 2
    · simp only [g, if_pos ht, g₁]
      have h2t : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases hγ₁_prop (2 * t) h2t with ⟨hsub, hconv, hCsub, _⟩
      have hvol_le : (volume (C.1 : Set Plane)).toReal ≤ (volume (γ₁ (2 * t) : Set Plane)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top hvol_K0 (measure_mono hsub)) (measure_mono hCsub)
      exact ⟨hsub, hconv, le_trans C.2.2.2 hvol_le⟩
    · simp only [g, if_neg ht, g₂]
      have h2t : 2 - 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases hγ₂_prop (2 - 2 * t) h2t with ⟨hsub, hconv, hC'sub, _⟩
      have hvol_le : (volume (C'.1 : Set Plane)).toReal ≤
          (volume (γ₂ (2 - 2 * t) : Set Plane)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top hvol_K0 (measure_mono hsub)) (measure_mono hC'sub)
      exact ⟨hsub, hconv, le_trans C'.2.2.2 hvol_le⟩
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor <;> intro h
      · rcases le_total t (1 / 2) with hle | hge
        · left; exact ⟨h.1, hle⟩
        · right; exact ⟨hge, h.2⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hunion]
    have hcont1 : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      have h1 : ContinuousOn g₁ (Set.Icc (0 : ℝ) (1 / 2)) :=
        hγ₁_cont.comp (by fun_prop) (fun t ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩)
      refine h1.congr (fun t ⟨_, h1⟩ => ?_)
      simp only [g, if_pos h1]
    have hcont2 : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
      have h2 : ContinuousOn g₂ (Set.Icc (1 / 2 : ℝ) 1) :=
        hγ₂_cont.comp (by fun_prop) (fun t ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩)
      refine h2.congr (fun t ⟨h0, _⟩ => ?_)
      by_cases ht : t ≤ 1 / 2
      · have hteq : t = 1 / 2 := le_antisymm ht h0
        subst hteq
        simp only [g, le_refl, ↓reduceIte, g₁, g₂]
        ext z
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h2' : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h1, h2', hγ₁1, hγ₂1]
      · simp only [g, if_neg ht]
    exact ContinuousOn.union_of_isClosed hcont1 hcont2 isClosed_Icc isClosed_Icc
  let γ : ℝ → { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
      A ≤ (volume (K : Set Plane)).toReal } :=
    fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨g t, hg_mem t ht⟩ else C
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc (0 : ℝ) 1).domRestrict γ =
        fun x : Set.Icc (0 : ℝ) 1 => ⟨g x.1, hg_mem x.1 x.2⟩ := by
      funext x
      simp only [Set.domRestrict_apply, γ, dif_pos x.2]
    rw [hfun]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hg_cont) _
  have hγ0 : γ 0 = C := by
    apply Subtype.ext
    ext z
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [γ, dif_pos h0, g, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, g₁, mul_zero]
    rw [hγ₁0]
  have hγ1 : γ 1 = C' := by
    apply Subtype.ext
    ext z
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    simp only [γ, dif_pos h1, g, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, g₂]
    have h2 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    rw [h2, hγ₂0]
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) C < r := by
    intro t ht
    have hdist_eq : Metric.hausdorffDist (C'.1 : Set Plane) (C.1 : Set Plane) < r / 2 := by
      simpa [Subtype.dist_eq, NonemptyCompacts.dist_eq] using hdist
    simp only [γ, dif_pos ht, Subtype.dist_eq, NonemptyCompacts.dist_eq]
    by_cases hle : t ≤ 1 / 2
    · simp only [g, if_pos hle, g₁]
      have h2t : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have h1 := (hγ₁_prop (2 * t) h2t).2.2.2
      linarith
    · simp only [g, if_neg hle, g₂]
      have h2t : 2 - 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
      have h1 := (hγ₂_prop (2 - 2 * t) h2t).2.2.2
      have htri : Metric.hausdorffDist (γ₂ (2 - 2 * t) : Set Plane) (C.1 : Set Plane) ≤
          Metric.hausdorffDist (γ₂ (2 - 2 * t) : Set Plane) (C'.1 : Set Plane) +
          Metric.hausdorffDist (C'.1 : Set Plane) (C.1 : Set Plane) := by
        have hED : Metric.hausdorffEDist (γ₂ (2 - 2 * t) : Set Plane) (C'.1 : Set Plane) ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (γ₂ (2 - 2 * t)).nonempty
            C'.1.nonempty (γ₂ (2 - 2 * t)).isCompact.isBounded C'.1.isCompact.isBounded
        exact Metric.hausdorffDist_triangle hED
      linarith
  exact ⟨γ, hγ_cont, hγ0, hγ1, hγ_ball⟩

-- ============================================================================
-- Block 3: AAK Lemma 4.2 (prime multivalued-function lifting step)
-- ============================================================================

lemma aak_prime_step
    (hH1 : H1) (hH2 : H2)
    {p : ℕ} (hp : Nat.Prime p)
    {K₀ : Set Plane} (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {A : ℝ} (hA_pos : 0 < A)
    {ϕ : Set Plane → ℝ → ℝ}
    (hϕ_cont : Continuous (fun q : { K : NonemptyCompacts Plane //
        (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
        A / (p : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
      ϕ (q.1.1 : Set Plane) q.2.1))
    (hϕ_neg : ∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
      A / (p : ℝ) ≤ (volume C).toReal → ϕ C (-1) < 0)
    (hϕ_pos : ∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
      A / (p : ℝ) ≤ (volume C).toReal → 0 < ϕ C 1) :
    ∃ ψ : Set Plane → ℝ → ℝ,
      Continuous (fun q : { K : NonemptyCompacts Plane //
          (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
          A ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
        ψ (q.1.1 : Set Plane) q.2.1) ∧
      (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
        A ≤ (volume C).toReal → ψ C (-1) < 0) ∧
      (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
        A ≤ (volume C).toReal → 0 < ψ C 1) ∧
      (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
        A ≤ (volume C).toReal → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ψ C y = 0 →
        ∃ Q : Fin p → Set Plane,
          (∀ i, Q i ⊆ C ∧ IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
          (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
          (⋃ i, Q i) = C ∧
          (∀ i, volume (Q i) = volume C / (p : ENNReal)) ∧
          (∀ i, ϕ (Q i) y = 0)) := by
  let SA := { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
    A ≤ (volume (K : Set Plane)).toReal }
  let SAp := { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
    A / (p : ℝ) ≤ (volume (K : Set Plane)).toReal }
  let Y := SA × Set.Icc (-1 : ℝ) 1
  by_cases hSA_ne : Nonempty SA
  · rcases hH1 p hp with ⟨P, hP_comp, hP_ne, hP_inj, hP_inv, hP_sep⟩
    rcases hH2 p hp.two_le K₀ A hK₀_comp hK₀_conv hA_pos with ⟨cells, hcells_prop, hcells_cont⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcell_mem : ∀ (C : SA) (x : { x : Fin p → Plane // x ∈ P }) (i : Fin p),
        (cells (C.1 : Set Plane) x.1 i) ⊆ K₀ ∧
        IsCompact (cells (C.1 : Set Plane) x.1 i) ∧
        Convex ℝ (cells (C.1 : Set Plane) x.1 i) ∧
        A / (p : ℝ) ≤ (volume (cells (C.1 : Set Plane) x.1 i)).toReal ∧
        (cells (C.1 : Set Plane) x.1 i).Nonempty := by
      intro C x i
      have hprop := hcells_prop (C.1 : Set Plane) x.1 C.2.1 C.1.isCompact C.2.2.1 C.2.2.2
        (hP_inj x.1 x.2)
      rcases hprop.1 i with ⟨hsubC, hcomp, hconv⟩
      have hvol : volume (cells (C.1 : Set Plane) x.1 i) = volume (C.1 : Set Plane) / (p : ENNReal) :=
        hprop.2.2.2.1 i
      have hvol_real : (volume (cells (C.1 : Set Plane) x.1 i)).toReal =
          (volume (C.1 : Set Plane)).toReal / (p : ℝ) := by
        rw [hvol, ENNReal.toReal_div, ENNReal.toReal_natCast]
      have hvol_ge : A / (p : ℝ) ≤ (volume (cells (C.1 : Set Plane) x.1 i)).toReal := by
        rw [hvol_real]
        exact div_le_div_of_nonneg_right C.2.2.2 hp_pos.le
      have hne : (cells (C.1 : Set Plane) x.1 i).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty, ENNReal.toReal_zero] at hvol_ge
        have : 0 < A / (p : ℝ) := div_pos hA_pos hp_pos
        linarith
      exact ⟨hsubC.trans C.2.1, hcomp, hconv, hvol_ge, hne⟩
    let cellMap : SA × { x : Fin p → Plane // x ∈ P } → Fin p → SAp := fun q i =>
      ⟨⟨⟨cells (q.1.1 : Set Plane) q.2.1 i, (hcell_mem q.1 q.2 i).2.1⟩,
        (hcell_mem q.1 q.2 i).2.2.2.2⟩,
       (hcell_mem q.1 q.2 i).1, (hcell_mem q.1 q.2 i).2.2.1, (hcell_mem q.1 q.2 i).2.2.2.1⟩
    have hcellMap_cont : ∀ i : Fin p, Continuous (fun q : SA × { x : Fin p → Plane // x ∈ P } =>
        cellMap q i) := by
      intro i
      rw [Metric.continuous_iff]
      intro q ε hε
      rcases hcells_cont (q.1.1 : Set Plane) q.2.1 q.1.2.1 q.1.1.isCompact q.1.2.2.1 q.1.2.2.2
          (hP_inj q.2.1 q.2.2) ε hε with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun q' hqq' => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hqq'
      have hC' : Metric.hausdorffDist (q'.1.1 : Set Plane) (q.1.1 : Set Plane) < δ := by
        rw [Subtype.dist_eq, NonemptyCompacts.dist_eq] at hqq'
        exact hqq'.1
      have hx' : dist q'.2.1 q.2.1 < δ := by
        simpa [Subtype.dist_eq] using hqq'.2
      have hres := hδ (q'.1.1 : Set Plane) q'.2.1 q'.1.2.1 q'.1.1.isCompact q'.1.2.2.1 q'.1.2.2.2
        (hP_inj q'.2.1 q'.2.2) hC' hx' i
      rw [Subtype.dist_eq, NonemptyCompacts.dist_eq]
      exact hres
    let Φ : { x : Fin p → Plane // x ∈ P } × Y → (Fin p → ℝ) := fun q i =>
      ϕ ((cellMap (q.2.1, q.1) i).1 : Set Plane) q.2.2.1
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun i => ?_
      have h1 : Continuous (fun q : { x : Fin p → Plane // x ∈ P } × Y =>
          (cellMap (q.2.1, q.1) i, q.2.2)) :=
        ((hcellMap_cont i).comp (continuous_snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd
      exact hϕ_cont.comp h1
    let S_zero : Set ({ x : Fin p → Plane // x ∈ P } × Y) := { q | Φ q = 0 }
    have hS_closed : IsClosed S_zero := isClosed_eq hΦ_cont continuous_const
    let Z : Set Y := Prod.snd '' S_zero
    have : CompactSpace { x : Fin p → Plane // x ∈ P } := isCompact_iff_compactSpace.mp hP_comp
    have hZ_closed : IsClosed Z := isClosedMap_snd_of_compactSpace S_zero hS_closed
    have hZ_iff : ∀ u : Y, u ∈ Z ↔ ∃ x ∈ P, ∀ i : Fin p, ϕ (cells (u.1.1 : Set Plane) x i) u.2.1 = 0 := by
      intro u
      constructor
      · rintro ⟨⟨⟨x, hx⟩, u'⟩, hΦ0, rfl⟩
        exact ⟨x, hx, fun i => congrFun hΦ0 i⟩
      · rintro ⟨x, hx, h0⟩
        exact ⟨(⟨x, hx⟩, u), funext h0, rfl⟩
    have hZ_not_bot : ∀ (C : SA), (C, ⟨-1, by norm_num⟩) ∉ Z := by
      intro C hmem
      rcases (hZ_iff _).mp hmem with ⟨x, hx, h0⟩
      have hi : Fin p := ⟨0, hp.pos⟩
      have hcm := hcell_mem C ⟨x, hx⟩ hi
      have hneg := hϕ_neg _ hcm.1 hcm.2.1 hcm.2.2.1 hcm.2.2.2.1
      linarith [h0 hi]
    have hZ_not_top : ∀ (C : SA), (C, ⟨1, by norm_num⟩) ∉ Z := by
      intro C hmem
      rcases (hZ_iff _).mp hmem with ⟨x, hx, h0⟩
      have hi : Fin p := ⟨0, hp.pos⟩
      have hcm := hcell_mem C ⟨x, hx⟩ hi
      have hpos := hϕ_pos _ hcm.1 hcm.2.1 hcm.2.2.1 hcm.2.2.2.1
      linarith [h0 hi]
    -- Any continuous path in Y from y = -1 to y = 1 must hit Z (by H1)
    have hpath_hits_Z : ∀ (γ : ℝ → Y), ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (γ 0).2.1 = -1 → (γ 1).2.1 = 1 → ∃ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Z := by
      intro γ hγ_cont hγ0 hγ1
      let T : (Fin p → Plane) → ℝ → ℝ → Fin p → ℝ := fun x y s i =>
        ϕ (cells ((γ s).1.1 : Set Plane) x i) y
      have hT_cont : ContinuousOn (fun q : (Fin p → Plane) × ℝ × ℝ => T q.1 q.2.1 q.2.2)
          (P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_pi fun i => ?_
        change Continuous (fun q : ↑(P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
            Φ (⟨q.1.1, q.2.1⟩, ((γ q.1.2.2).1, ⟨q.1.2.1, q.2.2.1⟩)) i)
        have h1 : Continuous (fun q : ↑(P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
            (⟨q.1.1, q.2.1⟩ : { x : Fin p → Plane // x ∈ P })) :=
          Continuous.subtype_mk (continuous_subtype_val.fst) _
        have h2 : Continuous (fun q : ↑(P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
            (γ q.1.2.2).1) :=
          continuous_fst.comp ((continuousOn_iff_continuous_domRestrict.mp hγ_cont).comp
            (Continuous.subtype_mk (continuous_subtype_val.snd.snd) fun q => q.2.2.2))
        have h3 : Continuous (fun q : ↑(P ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
            (⟨q.1.2.1, q.2.2.1⟩ : Set.Icc (-1 : ℝ) 1)) :=
          Continuous.subtype_mk (continuous_subtype_val.snd.fst) _
        exact (continuous_apply i).comp (hΦ_cont.comp (h1.prodMk (h2.prodMk h3)))
      have hT_equiv : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → Plane) (y s : ℝ) (i : Fin p),
          x ∈ P → y ∈ Set.Icc (-1 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
          T (x ∘ σ) y s i = T x y s (σ i) := by
        intro σ x y s i hx _ _
        simp only [T]
        have hprop := hcells_prop ((γ s).1.1 : Set Plane) x (γ s).1.2.1 (γ s).1.1.isCompact
          (γ s).1.2.2.1 (γ s).1.2.2.2 (hP_inj x hx)
        rw [hprop.2.2.2.2 σ i]
      have hT_neg : ∀ x ∈ P, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, T x (-1) s i < 0 := by
        intro x hx s _ i
        have hcm := hcell_mem (γ s).1 ⟨x, hx⟩ i
        exact hϕ_neg _ hcm.1 hcm.2.1 hcm.2.2.1 hcm.2.2.2.1
      have hT_pos : ∀ x ∈ P, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < T x 1 s i := by
        intro x hx s _ i
        have hcm := hcell_mem (γ s).1 ⟨x, hx⟩ i
        exact hϕ_pos _ hcm.1 hcm.2.1 hcm.2.2.1 hcm.2.2.2.1
      have hy_cont : ContinuousOn (fun s => (γ s).2.1) (Set.Icc (0 : ℝ) 1) :=
        (continuous_subtype_val.comp continuous_snd).comp_continuousOn hγ_cont
      rcases hP_sep T hT_cont hT_equiv hT_neg hT_pos (fun s => (γ s).2.1) hy_cont
        (fun s _ => (γ s).2.2) hγ0 hγ1 with ⟨x, hxP, s, hs, h0⟩
      exact ⟨s, hs, (hZ_iff (γ s)).mpr ⟨x, hxP, h0⟩⟩
    have hZ_ne : Z.Nonempty := by
      rcases hSA_ne with ⟨C₀⟩
      let γ : ℝ → Y := fun s =>
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then (C₀, ⟨2 * s - 1, by constructor <;> linarith [hs.1, hs.2]⟩)
        else (C₀, ⟨-1, by norm_num⟩)
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hfun : (Set.Icc (0 : ℝ) 1).domRestrict γ =
            fun s : Set.Icc (0 : ℝ) 1 =>
              (C₀, ⟨2 * s.1 - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩) := by
          funext s
          simp only [Set.domRestrict_apply, γ, dif_pos s.2]
        rw [hfun]
        exact continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)
      have hγ0 : (γ 0).2.1 = -1 := by
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        simp only [γ, dif_pos h0]
        norm_num
      have hγ1 : (γ 1).2.1 = 1 := by
        have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        simp only [γ, dif_pos h1]
        norm_num
      rcases hpath_hits_Z γ hγ_cont hγ0 hγ1 with ⟨s, _, hsZ⟩
      exact ⟨γ s, hsZ⟩
    -- Define bottom path-component B in U = Zᶜ
    let U : Set Y := Zᶜ
    have hU_open : IsOpen U := hZ_closed.isOpen_compl
    let B : Set Y := { u | u ∈ U ∧ ∃ γ : ℝ → Y, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ U) ∧ (γ 0).2.1 = -1 ∧ γ 1 = u }
    have hB_bot : ∀ (C : SA), (C, ⟨-1, by norm_num⟩) ∈ B := by
      intro C
      refine ⟨hZ_not_bot C, fun _ => (C, ⟨-1, by norm_num⟩), continuousOn_const,
        fun _ _ => hZ_not_bot C, rfl, rfl⟩
    have hB_not_top : ∀ (C : SA), (C, ⟨1, by norm_num⟩) ∉ B := by
      rintro C ⟨_, γ, hγ_cont, hγU, hγ0, hγ1⟩
      rcases hpath_hits_Z γ hγ_cont hγ0 (by rw [hγ1]) with ⟨s, hs, hsZ⟩
      exact hγU s hs hsZ
    -- Helper: local path inside any ball in Y
    have hlocal_path : ∀ (u v : Y) (r : ℝ), dist v u < r / 2 →
        ∃ η : ℝ → Y, ContinuousOn η (Set.Icc (0 : ℝ) 1) ∧ η 0 = u ∧ η 1 = v ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (η s) u < r := by
      intro u v r hvu
      rw [Prod.dist_eq, max_lt_iff] at hvu
      rcases local_path_convex_bodies hK₀_comp hK₀_conv u.1 v.1 hvu.1 with
        ⟨γC, hγC_cont, hγC0, hγC1, hγC_ball⟩
      have hr_pos : 0 < r := by have : (0 : ℝ) ≤ dist v.1 u.1 := dist_nonneg; linarith [hvu.1]
      let γy : ℝ → Set.Icc (-1 : ℝ) 1 := fun s =>
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then
          ⟨(1 - s) * u.2.1 + s * v.2.1, by
            have hu1 := u.2.2.1; have hu2 := u.2.2.2
            have hv1 := v.2.2.1; have hv2 := v.2.2.2
            constructor <;> nlinarith [hs.1, hs.2]⟩
        else u.2
      have hγy_cont : ContinuousOn γy (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hfun : (Set.Icc (0 : ℝ) 1).domRestrict γy =
            fun s : Set.Icc (0 : ℝ) 1 =>
              ⟨(1 - s.1) * u.2.1 + s.1 * v.2.1, by
                have hu1 := u.2.2.1; have hu2 := u.2.2.2
                have hv1 := v.2.2.1; have hv2 := v.2.2.2
                constructor <;> nlinarith [s.2.1, s.2.2]⟩ := by
          funext s
          simp only [Set.domRestrict_apply, γy, dif_pos s.2]
        rw [hfun]
        exact Continuous.subtype_mk (by fun_prop) _
      refine ⟨fun s => (γC s, γy s), hγC_cont.prodMk hγy_cont, ?_, ?_, ?_⟩
      · apply Prod.ext hγC0
        apply Subtype.ext
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        simp only [γy, dif_pos h0]
        ring
      · apply Prod.ext hγC1
        apply Subtype.ext
        have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        simp only [γy, dif_pos h1]
        ring
      · intro s hs
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hγC_ball s hs, ?_⟩
        simp only [γy, dif_pos hs, Subtype.dist_eq, Real.dist_eq]
        have hsub : (1 - s) * u.2.1 + s * v.2.1 - u.2.1 = s * (v.2.1 - u.2.1) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hs.1]
        have hvy : |v.2.1 - u.2.1| < r / 2 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hvu.2
        calc s * |v.2.1 - u.2.1| ≤ 1 * |v.2.1 - u.2.1| :=
              mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
          _ = |v.2.1 - u.2.1| := one_mul _
          _ < r / 2 := hvy
          _ < r := by linarith
    -- Helper: concatenate two continuous paths on [0, 1]
    have hconcat : ∀ (γ₁ γ₂ : ℝ → Y),
        ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) → ContinuousOn γ₂ (Set.Icc (0 : ℝ) 1) →
        γ₁ 1 = γ₂ 0 →
        ∃ γ : ℝ → Y, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            (∃ t ∈ Set.Icc (0 : ℝ) 1, γ s = γ₁ t) ∨ (∃ t ∈ Set.Icc (0 : ℝ) 1, γ s = γ₂ t)) := by
      intro γ₁ γ₂ h1 h2 hjoin
      let γ : ℝ → Y := fun s => if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)
      have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
          ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor <;> intro h
          · rcases le_total t (1 / 2) with hle | hge
            · left; exact ⟨h.1, hle⟩
            · right; exact ⟨hge, h.2⟩
          · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
        rw [hunion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · refine (h1.comp (by fun_prop : ContinuousOn (fun s : ℝ => 2 * s) (Set.Icc (0 : ℝ) (1 / 2)))
              (fun s ⟨h0, h1'⟩ => ⟨by linarith, by linarith⟩)).congr ?_
          intro s ⟨_, h1'⟩; simp only [γ, if_pos h1']; rfl
        · refine (h2.comp (by fun_prop : ContinuousOn (fun s : ℝ => 2 * s - 1) (Set.Icc (1 / 2 : ℝ) 1))
              (fun s ⟨h0, h1'⟩ => ⟨by linarith, by linarith⟩)).congr ?_
          intro s ⟨h0, _⟩
          by_cases hs : s ≤ 1 / 2
          · have hseq : s = 1 / 2 := le_antisymm hs h0
            subst hseq
            simp only [γ, le_refl, ↓reduceIte, Function.comp_apply]
            have ha : (2 : ℝ) * (1 / 2) = 1 := by norm_num
            rw [ha, sub_self, hjoin]
          · simp only [γ, if_neg hs]; rfl
      refine ⟨γ, hcont, ?_, ?_, ?_⟩
      · simp only [γ, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero]
      · simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
        have : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        rw [this]
      · intro s ⟨hs0, hs1⟩
        by_cases hs : s ≤ 1 / 2
        · left; exact ⟨2 * s, ⟨by linarith, by linarith⟩, by simp only [γ, if_pos hs]⟩
        · right; exact ⟨2 * s - 1, ⟨by linarith, by linarith⟩, by simp only [γ, if_neg hs]⟩
    have hB_open : IsOpen B := by
      rw [Metric.isOpen_iff]
      rintro u ⟨huU, γ, hγ_cont, hγU, hγ0, hγ1⟩
      rcases Metric.isOpen_iff.mp hU_open u huU with ⟨r, hr_pos, hball_U⟩
      refine ⟨r / 2, half_pos hr_pos, fun v hv => ?_⟩
      have hv_dist : dist v u < r / 2 := by simpa [Metric.mem_ball] using hv
      rcases hlocal_path u v r hv_dist with ⟨η, hη_cont, hη0, hη1, hη_ball⟩
      rcases hconcat γ η hγ_cont hη_cont (hγ1.trans hη0.symm) with
        ⟨γ', hγ'_cont, hγ'0, hγ'1, hγ'_img⟩
      refine ⟨hball_U (Metric.mem_ball.mpr (lt_trans hv_dist (half_lt_self hr_pos))),
        γ', hγ'_cont, ?_, ?_, hγ'1.trans hη1⟩
      · intro s hs
        rcases hγ'_img s hs with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
        · rw [heq]; exact hγU t ht
        · rw [heq]; exact hball_U (Metric.mem_ball.mpr (hη_ball t ht))
      · rw [hγ'0, hγ0]
    have hUB_open : IsOpen (U \ B) := by
      rw [Metric.isOpen_iff]
      rintro u ⟨huU, huB⟩
      rcases Metric.isOpen_iff.mp hU_open u huU with ⟨r, hr_pos, hball_U⟩
      refine ⟨r / 2, half_pos hr_pos, fun v hv => ?_⟩
      have hv_dist : dist v u < r / 2 := by simpa [Metric.mem_ball] using hv
      have hvU : v ∈ U := hball_U (Metric.mem_ball.mpr (lt_trans hv_dist (half_lt_self hr_pos)))
      refine ⟨hvU, ?_⟩
      rintro ⟨_, γ, hγ_cont, hγU, hγ0, hγ1⟩
      rcases hlocal_path u v r hv_dist with ⟨η, hη_cont, hη0, hη1, hη_ball⟩
      let ηrev : ℝ → Y := fun s => η (1 - s)
      have hηrev_cont : ContinuousOn ηrev (Set.Icc (0 : ℝ) 1) :=
        hη_cont.comp (by fun_prop) (fun s ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩)
      have hηrev0 : ηrev 0 = v := by simp [ηrev, hη1]
      have hηrev1 : ηrev 1 = u := by simp [ηrev, hη0]
      rcases hconcat γ ηrev hγ_cont hηrev_cont (hγ1.trans hηrev0.symm) with
        ⟨γ', hγ'_cont, hγ'0, hγ'1, hγ'_img⟩
      apply huB
      refine ⟨huU, γ', hγ'_cont, ?_, by rw [hγ'0, hγ0], hγ'1.trans hηrev1⟩
      intro s hs
      rcases hγ'_img s hs with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact hγU t ht
      · rw [heq]; exact hball_U (Metric.mem_ball.mpr (hη_ball (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    -- Signed distance function on Y
    let ψ_sub : Y → ℝ := fun u => if u ∈ B then -Metric.infDist u Z else Metric.infDist u Z
    have hψ_sub_cont : Continuous ψ_sub := by
      rw [continuous_iff_continuousAt]
      intro u
      by_cases huB : u ∈ B
      · have heq : ψ_sub =ᶠ[nhds u] fun v => -Metric.infDist v Z := by
          filter_upwards [hB_open.mem_nhds huB] with v hv
          simp [ψ_sub, hv]
        exact (Metric.continuous_infDist_pt Z).neg.continuousAt.congr heq.symm
      · by_cases huZ : u ∈ Z
        · rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨ε, hε, fun v hvu => ?_⟩
          have hu0 : ψ_sub u = 0 := by
            have hinf0 : Metric.infDist u Z = 0 := (hZ_closed.mem_iff_infDist_zero hZ_ne).mp huZ
            simp [ψ_sub, huB, hinf0]
          rw [hu0, Real.dist_eq, sub_zero]
          have habs : |ψ_sub v| = Metric.infDist v Z := by
            by_cases hvB : v ∈ B
            · simp [ψ_sub, hvB, abs_of_nonneg Metric.infDist_nonneg]
            · simp [ψ_sub, hvB, abs_of_nonneg Metric.infDist_nonneg]
          rw [habs]
          exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem huZ) hvu
        · have huUB : u ∈ U \ B := ⟨huZ, huB⟩
          have heq : ψ_sub =ᶠ[nhds u] fun v => Metric.infDist v Z := by
            filter_upwards [hUB_open.mem_nhds huUB] with v hv
            simp [ψ_sub, hv.2]
          exact (Metric.continuous_infDist_pt Z).continuousAt.congr heq.symm
    -- Extend ψ_sub to Set Plane → ℝ → ℝ
    let ψ : Set Plane → ℝ → ℝ := fun C y =>
      if h : (C ⊆ K₀ ∧ IsCompact C ∧ Convex ℝ C ∧ A ≤ (volume C).toReal ∧ C.Nonempty) ∧
          y ∈ Set.Icc (-1 : ℝ) 1 then
        ψ_sub (⟨⟨⟨C, h.1.2.1⟩, h.1.2.2.2.2⟩, h.1.1, h.1.2.2.1, h.1.2.2.2.1⟩, ⟨y, h.2⟩)
      else 0
    have hψ_eq : ∀ q : Y, ψ (q.1.1 : Set Plane) q.2.1 = ψ_sub q := by
      intro q
      have h : ((q.1.1 : Set Plane) ⊆ K₀ ∧ IsCompact (q.1.1 : Set Plane) ∧
          Convex ℝ (q.1.1 : Set Plane) ∧ A ≤ (volume (q.1.1 : Set Plane)).toReal ∧
          (q.1.1 : Set Plane).Nonempty) ∧ q.2.1 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨q.1.2.1, q.1.1.isCompact, q.1.2.2.1, q.1.2.2.2, q.1.1.nonempty⟩, q.2.2⟩
      simp only [ψ, dif_pos h]
      rfl
    have hC_ne_of_vol : ∀ C : Set Plane, A ≤ (volume C).toReal → C.Nonempty := by
      intro C hvol
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty, ENNReal.toReal_zero] at hvol
      linarith
    refine ⟨ψ, ?_, ?_, ?_, ?_⟩
    · have hfun : (fun q : Y => ψ (q.1.1 : Set Plane) q.2.1) = ψ_sub := funext hψ_eq
      rw [hfun]
      exact hψ_sub_cont
    · intro C hsub hcomp hconv hvol
      let Cs : SA := ⟨⟨⟨C, hcomp⟩, hC_ne_of_vol C hvol⟩, hsub, hconv, hvol⟩
      have h1 : ψ C (-1) = ψ_sub (Cs, ⟨-1, by norm_num⟩) := hψ_eq (Cs, ⟨-1, by norm_num⟩)
      rw [h1]
      simp only [ψ_sub, if_pos (hB_bot Cs)]
      have hpos : 0 < Metric.infDist (Cs, ⟨-1, by norm_num⟩) Z := by
        rw [← Metric.infDist_pos_iff_notMem_closure hZ_ne, hZ_closed.closure_eq]
        exact hZ_not_bot Cs
      linarith
    · intro C hsub hcomp hconv hvol
      let Cs : SA := ⟨⟨⟨C, hcomp⟩, hC_ne_of_vol C hvol⟩, hsub, hconv, hvol⟩
      have h1 : ψ C 1 = ψ_sub (Cs, ⟨1, by norm_num⟩) := hψ_eq (Cs, ⟨1, by norm_num⟩)
      rw [h1]
      simp only [ψ_sub, if_neg (hB_not_top Cs)]
      rw [← Metric.infDist_pos_iff_notMem_closure hZ_ne, hZ_closed.closure_eq]
      exact hZ_not_top Cs
    · intro C hsub hcomp hconv hvol y hy hψ0
      let Cs : SA := ⟨⟨⟨C, hcomp⟩, hC_ne_of_vol C hvol⟩, hsub, hconv, hvol⟩
      have h1 : ψ C y = ψ_sub (Cs, ⟨y, hy⟩) := hψ_eq (Cs, ⟨y, hy⟩)
      rw [h1] at hψ0
      have hinf0 : Metric.infDist (Cs, ⟨y, hy⟩) Z = 0 := by
        by_cases hB : (Cs, ⟨y, hy⟩) ∈ B
        · simp only [ψ_sub, if_pos hB, neg_eq_zero] at hψ0; exact hψ0
        · simp only [ψ_sub, if_neg hB] at hψ0; exact hψ0
      have hmemZ : (Cs, ⟨y, hy⟩) ∈ Z := (hZ_closed.mem_iff_infDist_zero hZ_ne).mpr hinf0
      rcases (hZ_iff _).mp hmemZ with ⟨x, hxP, h0⟩
      have hprop := hcells_prop C x hsub hcomp hconv hvol (hP_inj x hxP)
      exact ⟨cells C x, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, h0⟩
  · -- Vacuous case: SA is empty
    refine ⟨fun _ y => y, ?_, ?_, ?_, ?_⟩
    · exact continuous_subtype_val.comp continuous_snd
    · intro C hsub hcomp hconv hvol
      exfalso
      apply hSA_ne
      have hne : C.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty, ENNReal.toReal_zero] at hvol
        linarith
      exact ⟨⟨⟨⟨C, hcomp⟩, hne⟩, hsub, hconv, hvol⟩⟩
    · intro C hsub hcomp hconv hvol
      exfalso
      apply hSA_ne
      have hne : C.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty, ENNReal.toReal_zero] at hvol
        linarith
      exact ⟨⟨⟨⟨C, hcomp⟩, hne⟩, hsub, hconv, hvol⟩⟩
    · intro C hsub hcomp hconv hvol
      exfalso
      apply hSA_ne
      have hne : C.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty, ENNReal.toReal_zero] at hvol
        linarith
      exact ⟨⟨⟨⟨C, hcomp⟩, hne⟩, hsub, hconv, hvol⟩⟩

-- ============================================================================
-- Block 4: Strong induction on n >= 1 via prime factorization (Nat.minFac)
-- ============================================================================

lemma aak_induction
    (hH1 : H1) (hH2 : H2)
    {K₀ : Set Plane} (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀) :
    ∀ n : ℕ, 1 ≤ n →
    ∀ (A : ℝ), 0 < A →
    ∀ (ϕ : Set Plane → ℝ → ℝ),
      Continuous (fun q : { K : NonemptyCompacts Plane //
          (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
          A / (n : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
        ϕ (q.1.1 : Set Plane) q.2.1) →
      (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
        A / (n : ℝ) ≤ (volume C).toReal → ϕ C (-1) < 0) →
      (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
        A / (n : ℝ) ≤ (volume C).toReal → 0 < ϕ C 1) →
      ∃ ψ : Set Plane → ℝ → ℝ,
        Continuous (fun q : { K : NonemptyCompacts Plane //
            (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
            A ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
          ψ (q.1.1 : Set Plane) q.2.1) ∧
        (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
          A ≤ (volume C).toReal → ψ C (-1) < 0) ∧
        (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
          A ≤ (volume C).toReal → 0 < ψ C 1) ∧
        (∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
          A ≤ (volume C).toReal → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ψ C y = 0 →
          ∃ Q : Fin n → Set Plane,
            (∀ i, Q i ⊆ C ∧ IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
            (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
            (⋃ i, Q i) = C ∧
            (∀ i, volume (Q i) = volume C / (n : ENNReal)) ∧
            (∀ i, ϕ (Q i) y = 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 A hA_pos ϕ hϕ_cont hϕ_neg hϕ_pos
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have hdiv1 : A / ((1 : ℕ) : ℝ) = A := by norm_num
      rw [hdiv1] at hϕ_cont hϕ_neg hϕ_pos
      refine ⟨ϕ, hϕ_cont, hϕ_neg, hϕ_pos, fun C hsub hcomp hconv hvol y _ hϕ0 => ?_⟩
      refine ⟨fun _ => C, fun _ => ⟨Set.Subset.rfl, hcomp, hconv⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij,
        Set.iUnion_const C, fun _ => by simp, fun _ => hϕ0⟩
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime hn_eq1
      let p : ℕ := n.minFac
      let k : ℕ := n / p
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hpk : p * k = n := Nat.mul_div_cancel' hdvd
      have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hk_lt : k < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hAp_pos : 0 < A / (p : ℝ) := div_pos hA_pos (by exact_mod_cast hp.pos)
      have hdiv_eq : (A / (p : ℝ)) / (k : ℝ) = A / (n : ℝ) := by
        rw [div_div, ← Nat.cast_mul, hpk]
      have hϕ_cont' : Continuous (fun q : { K : NonemptyCompacts Plane //
          (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
          (A / (p : ℝ)) / (k : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
          ϕ (q.1.1 : Set Plane) q.2.1) := by
        have hcast : Continuous (fun q : { K : NonemptyCompacts Plane //
            (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
            (A / (p : ℝ)) / (k : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
            ((⟨q.1.1, q.1.2.1, q.1.2.2.1, by rw [← hdiv_eq]; exact q.1.2.2.2⟩ :
              { K : NonemptyCompacts Plane //
                (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
                A / (n : ℝ) ≤ (volume (K : Set Plane)).toReal }), q.2)) :=
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
        exact hϕ_cont.comp hcast
      have hϕ_neg' : ∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
          (A / (p : ℝ)) / (k : ℝ) ≤ (volume C).toReal → ϕ C (-1) < 0 := by
        simpa [hdiv_eq] using hϕ_neg
      have hϕ_pos' : ∀ C : Set Plane, C ⊆ K₀ → IsCompact C → Convex ℝ C →
          (A / (p : ℝ)) / (k : ℝ) ≤ (volume C).toReal → 0 < ϕ C 1 := by
        simpa [hdiv_eq] using hϕ_pos
      rcases ih k hk_lt hk_pos (A / (p : ℝ)) hAp_pos ϕ hϕ_cont' hϕ_neg' hϕ_pos' with
        ⟨ψ₁, hψ₁_cont, hψ₁_neg, hψ₁_pos, hψ₁_part⟩
      rcases aak_prime_step hH1 hH2 hp hK₀_comp hK₀_conv hA_pos hψ₁_cont hψ₁_neg hψ₁_pos with
        ⟨ψ, hψ_cont, hψ_neg, hψ_pos, hψ_part⟩
      refine ⟨ψ, hψ_cont, hψ_neg, hψ_pos, fun C hsub hcomp hconv hvol y hy hψ0 => ?_⟩
      rcases hψ_part C hsub hcomp hconv hvol y hy hψ0 with
        ⟨P_cells, hP_props, hP_disj, hP_union, hP_vol, hP_ψ₁⟩
      have hsub_part : ∀ i : Fin p, ∃ D : Fin k → Set Plane,
          (∀ j, D j ⊆ P_cells i ∧ IsCompact (D j) ∧ Convex ℝ (D j)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (interior (D j₁)) (interior (D j₂))) ∧
          (⋃ j, D j) = P_cells i ∧
          (∀ j, volume (D j) = volume (P_cells i) / (k : ENNReal)) ∧
          (∀ j, ϕ (D j) y = 0) := by
        intro i
        rcases hP_props i with ⟨hi_sub, hi_comp, hi_conv⟩
        have hi_vol : A / (p : ℝ) ≤ (volume (P_cells i)).toReal := by
          rw [hP_vol i, ENNReal.toReal_div, ENNReal.toReal_natCast]
          exact div_le_div_of_nonneg_right hvol (by exact_mod_cast hp.pos.le)
        exact hψ₁_part (P_cells i) (hi_sub.trans hsub) hi_comp hi_conv hi_vol y hy (hP_ψ₁ i)
      choose D hD_props hD_disj hD_union hD_vol hD_ϕ using hsub_part
      let e : Fin n ≃ Fin p × Fin k :=
        (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hpk))).symm
      let Q : Fin n → Set Plane := fun idx => D (e idx).1 (e idx).2
      refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
      · intro idx
        rcases hD_props (e idx).1 (e idx).2 with ⟨hsubP, hcompD, hconvD⟩
        exact ⟨hsubP.trans (hP_props (e idx).1).1, hcompD, hconvD⟩
      · intro idx₁ idx₂ hne
        have he_ne : e idx₁ ≠ e idx₂ := fun h => hne (e.injective h)
        by_cases h1 : (e idx₁).1 = (e idx₂).1
        · have h2 : (e idx₁).2 ≠ (e idx₂).2 := fun h2 => he_ne (Prod.ext h1 h2)
          simp only [Q]
          rw [← h1]
          exact hD_disj (e idx₁).1 (e idx₁).2 (e idx₂).2 h2
        · have hdisjP := hP_disj (e idx₁).1 (e idx₂).1 h1
          exact hdisjP.mono (interior_mono (hD_props (e idx₁).1 (e idx₁).2).1)
            (interior_mono (hD_props (e idx₂).1 (e idx₂).2).1)
      · ext z
        simp only [Set.mem_iUnion, Q]
        constructor
        · rintro ⟨idx, hz⟩
          exact (hP_props (e idx).1).1 ((hD_props (e idx).1 (e idx).2).1 hz)
        · intro hz
          rw [← hP_union, Set.mem_iUnion] at hz
          rcases hz with ⟨i, hzi⟩
          rw [← hD_union i, Set.mem_iUnion] at hzi
          rcases hzi with ⟨j, hzij⟩
          refine ⟨e.symm (i, j), ?_⟩
          simpa using hzij
      · intro idx
        simp only [Q]
        rw [hD_vol (e idx).1 (e idx).2, hP_vol (e idx).1, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm ((k : ENNReal)⁻¹),
          ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
            (Or.inl (ENNReal.natCast_ne_top p)),
          ← Nat.cast_mul, hpk, ENNReal.div_eq_inv_mul]
      · intro idx
        exact hD_ϕ (e idx).1 (e idx).2

-- ============================================================================
-- Block 5: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_24352.main := by
  intro hH1 hH2 hH3 C hC_conv hC_bdd hC_int n hn1
  let K₀ : Set Plane := closure C
  have hK₀_comp : IsCompact K₀ := hC_bdd.isCompact_closure
  have hK₀_conv : Convex ℝ K₀ := hC_conv.closure
  have hK₀_int : (interior K₀).Nonempty := hC_int.mono (interior_mono subset_closure)
  have hK₀_vol_pos : 0 < volume K₀ := convex_volume_pos_of_nonempty_interior hK₀_int
  have hK₀_vol_fin : volume K₀ ≠ ⊤ := hK₀_comp.measure_lt_top.ne
  let A : ℝ := (volume K₀).toReal
  have hA_pos : 0 < A := ENNReal.toReal_pos hK₀_vol_pos.ne' hK₀_vol_fin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hAn_pos : 0 < A / (n : ℝ) := div_pos hA_pos hn_pos
  rcases hH3 K₀ (A / (n : ℝ)) hK₀_comp hK₀_conv hAn_pos with ⟨⟨L, hL_pos, hL_bd⟩, hcirc_cont⟩
  let ϕ₀ : Set Plane → ℝ → ℝ := fun D y => y - (circumference D).toReal / L
  have hϕ₀_cont : Continuous (fun q : { K : NonemptyCompacts Plane //
      (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
      A / (n : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
      ϕ₀ (q.1.1 : Set Plane) q.2.1) := by
    have h1 : Continuous (fun q : { K : NonemptyCompacts Plane //
        (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
        A / (n : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 => q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous (fun q : { K : NonemptyCompacts Plane //
        (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
        A / (n : ℝ) ≤ (volume (K : Set Plane)).toReal } × Set.Icc (-1 : ℝ) 1 =>
        (circumference (q.1.1 : Set Plane)).toReal) := by
      rw [Metric.continuous_iff]
      intro q ε hε
      rcases hcirc_cont (q.1.1 : Set Plane) q.1.2.1 q.1.1.isCompact q.1.2.2.1 q.1.2.2.2 ε hε with
        ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun q' hqq' => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hqq'
      have hC' : Metric.hausdorffDist (q'.1.1 : Set Plane) (q.1.1 : Set Plane) < δ := by
        simpa [Subtype.dist_eq, NonemptyCompacts.dist_eq] using hqq'.1
      rw [Real.dist_eq]
      exact hδ (q'.1.1 : Set Plane) q'.1.2.1 q'.1.1.isCompact q'.1.2.2.1 q'.1.2.2.2 hC'
    exact h1.sub (h2.div_const L)
  have hϕ₀_neg : ∀ D : Set Plane, D ⊆ K₀ → IsCompact D → Convex ℝ D →
      A / (n : ℝ) ≤ (volume D).toReal → ϕ₀ D (-1) < 0 := by
    intro D _ _ _ _
    simp only [ϕ₀]
    have hnn : 0 ≤ (circumference D).toReal / L := div_nonneg ENNReal.toReal_nonneg hL_pos.le
    linarith
  have hϕ₀_pos : ∀ D : Set Plane, D ⊆ K₀ → IsCompact D → Convex ℝ D →
      A / (n : ℝ) ≤ (volume D).toReal → 0 < ϕ₀ D 1 := by
    intro D hsub hcomp hconv _
    simp only [ϕ₀]
    have hlt : (circumference D).toReal / L < 1 := by
      rw [div_lt_one hL_pos]
      exact (hL_bd D hsub hcomp hconv).2
    linarith
  rcases aak_induction hH1 hH2 hK₀_comp hK₀_conv n hn1 A hA_pos ϕ₀ hϕ₀_cont hϕ₀_neg hϕ₀_pos with
    ⟨ψ, hψ_cont, hψ_neg, hψ_pos, hψ_part⟩
  have hK₀_ne : K₀.Nonempty := hK₀_int.mono interior_subset
  let K₀_sub : { K : NonemptyCompacts Plane // (K : Set Plane) ⊆ K₀ ∧ Convex ℝ (K : Set Plane) ∧
      A ≤ (volume (K : Set Plane)).toReal } :=
    ⟨⟨⟨K₀, hK₀_comp⟩, hK₀_ne⟩, Set.Subset.rfl, hK₀_conv, le_rfl⟩
  have hψK₀_cont : ContinuousOn (fun y : ℝ => ψ K₀ y) (Set.Icc (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hψ_cont.comp ((continuous_const (y := K₀_sub)).prodMk continuous_id)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (ψ K₀ (-1)) (ψ K₀ 1) :=
    ⟨(hψ_neg K₀ Set.Subset.rfl hK₀_comp hK₀_conv le_rfl).le,
     (hψ_pos K₀ Set.Subset.rfl hK₀_comp hK₀_conv le_rfl).le⟩
  rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hψK₀_cont h0_mem with
    ⟨y, hy, hψ0⟩
  rcases hψ_part K₀ Set.Subset.rfl hK₀_comp hK₀_conv le_rfl y hy hψ0 with
    ⟨K, hK_props, hK_disj, hK_union, hK_vol, hK_ϕ⟩
  -- Intersect the compact convex partition of K₀ = closure C with C
  let Q : Fin n → Set Plane := fun i => K i ∩ C
  have hint_K₀_eq : interior K₀ = interior C := convex_interior_closure_eq_interior hC_conv hC_int
  have hK_int_sub_Q : ∀ i : Fin n, interior (K i) ⊆ Q i := fun i =>
    Set.subset_inter interior_subset
      ((interior_mono (hK_props i).1).trans (hint_K₀_eq.subset.trans interior_subset))
  have hK_int_ne : ∀ i : Fin n, (interior (K i)).Nonempty := by
    intro i
    refine convex_nonempty_interior_of_volume_pos (hK_props i).2.2 ?_
    rw [hK_vol i]
    exact (ENNReal.div_pos hK₀_vol_pos.ne' (ENNReal.natCast_ne_top n)).ne'
  have hQ_frontier : ∀ i : Fin n, frontier (Q i) = frontier (K i) := by
    intro i
    have hcl : closure (Q i) = K i := by
      apply Set.Subset.antisymm
      · exact (closure_mono Set.inter_subset_left).trans (hK_props i).2.1.isClosed.closure_eq.subset
      · rw [← convex_closure_interior_eq_self (hK_props i).2.1.isClosed (hK_props i).2.2 (hK_int_ne i)]
        exact closure_mono (hK_int_sub_Q i)
    have hint : interior (Q i) = interior (K i) := by
      apply Set.Subset.antisymm
      · exact interior_mono Set.inter_subset_left
      · exact interior_maximal (hK_int_sub_Q i) isOpen_interior
    rw [frontier, frontier, hcl, hint, (hK_props i).2.1.isClosed.closure_eq]
  have hQ_vol : ∀ i : Fin n, volume (Q i) = volume (K i) := by
    intro i
    have hdiff_zero : volume (K i \ Q i) = 0 := by
      refine measure_mono_null ?_ (Convex.addHaar_frontier volume (hK_props i).2.2)
      intro z ⟨hzK, hzQ⟩
      exact ⟨subset_closure hzK, fun hzint => hzQ (hK_int_sub_Q i hzint)⟩
    have hunion : Q i ∪ (K i \ Q i) = K i := Set.union_sdiff_cancel Set.inter_subset_left
    have hle1 : volume (Q i) ≤ volume (K i) := measure_mono Set.inter_subset_left
    have hle2 : volume (K i) ≤ volume (Q i) := by
      calc volume (K i) = volume (Q i ∪ (K i \ Q i)) := by rw [hunion]
        _ ≤ volume (Q i) + volume (K i \ Q i) := measure_union_le _ _
        _ = volume (Q i) := by rw [hdiff_zero, add_zero]
    exact le_antisymm hle1 hle2
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hK_props i).2.2.inter hC_conv
  · intro i j hij
    exact (hK_disj i j hij).mono (interior_mono Set.inter_subset_left)
      (interior_mono Set.inter_subset_left)
  · calc (⋃ i, Q i) = (⋃ i, K i) ∩ C := (Set.iUnion_inter _ _).symm
      _ = K₀ ∩ C := by rw [hK_union]
      _ = C := Set.inter_eq_right.mpr subset_closure
  · intro i j
    rw [hQ_vol i, hQ_vol j, hK_vol i, hK_vol j]
  · intro i j
    simp only [circumference, hQ_frontier i, hQ_frontier j]
    have hfin_i : circumference (K i) ≠ ⊤ :=
      (hL_bd (K i) (hK_props i).1 (hK_props i).2.1 (hK_props i).2.2).1
    have hfin_j : circumference (K j) ≠ ⊤ :=
      (hL_bd (K j) (hK_props j).1 (hK_props j).2.1 (hK_props j).2.2).1
    have heq_real : (circumference (K i)).toReal = (circumference (K j)).toReal := by
      have hi : y - (circumference (K i)).toReal / L = 0 := hK_ϕ i
      have hj : y - (circumference (K j)).toReal / L = 0 := hK_ϕ j
      have hdiv : (circumference (K i)).toReal / L = (circumference (K j)).toReal / L := by linarith
      exact (div_left_inj' hL_pos.ne').mp hdiv
    exact (ENNReal.toReal_eq_toReal_iff' hfin_i hfin_j).mp heq_real

end OMA.R_mo_24352_R1
