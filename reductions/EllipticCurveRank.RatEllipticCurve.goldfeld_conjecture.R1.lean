import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib.Analysis.Meromorphic.Order

/-! Transfer the analytic densities to the Mordell–Weil rank densities. -/

open EllipticCurveRank Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1

/-- Analytic rank densities in the signed-integer ordering. This is the integer count
obtained in the proof of Theorem 1.2 of Goldfeld's analytic density conjecture and the
2-converse for elliptic curves, before restricting to squarefree parameters. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (r : ℕ), (r = 0 ∨ r = 1) →
    Tendsto (fun H : ℕ ↦
      ({d ∈ RatEllipticCurve.twistIndexLE H | ∃ L : ℂ → ℂ,
        Meromorphic L ∧ (∀ z : ℂ, 3 / 2 < z.re → L z = (E.quadraticTwist d).LSeries z) ∧
          meromorphicOrderAt L 1 = r}.ncard : ℝ) /
        (RatEllipticCurve.twistIndexLE H).ncard) atTop (𝓝 (1 / 2))

/-- Gross–Zagier and Kolyvagin: analytic rank zero or one determines the
Mordell–Weil rank. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    (r = 0 ∨ r = 1) → Meromorphic L → (∀ z : ℂ, 3 / 2 < z.re → L z = E.LSeries z) →
    meromorphicOrderAt L 1 = r → Module.finrank ℤ E.Point = r

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture := by
  intro hdensity hbridge E r hr
  let U := RatEllipticCurve.twistIndexLE
  let A (r : ℕ) (H : ℕ) : Set ℤ :=
    {d ∈ U H | ∃ L : ℂ → ℂ,
      Meromorphic L ∧ (∀ z : ℂ, 3 / 2 < z.re → L z = (E.quadraticTwist d).LSeries z) ∧
      meromorphicOrderAt L 1 = r}
  let M (r : ℕ) (H : ℕ) : Set ℤ := {d ∈ U H | E.twistRank d = r}
  let s := 1 - r
  have hs : s = 0 ∨ s = 1 := by rcases hr with h | h <;> simp [s, h]
  have hrs : r ≠ s := by rcases hr with h | h <;> simp [s, h]
  have hfinite (H : ℕ) : (U H).Finite := by
    apply (Set.finite_Icc (a := -(H : ℤ)) (b := H)).subset
    intro d hd
    exact abs_le.mp hd.2
  have hsub (j : ℕ) (hj : j = 0 ∨ j = 1) (H : ℕ) : A j H ⊆ M j H := by
    rintro d ⟨hd, L, hL, hagree, horder⟩
    let := E.isElliptic_quadraticTwist hd.1
    exact ⟨hd, hbridge _ L j hj hL hagree horder⟩
  have hlow (H : ℕ) : ((A r H).ncard : ℝ) / (U H).ncard ≤
      ((M r H).ncard : ℝ) / (U H).ncard := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (hsub r hr H) ((hfinite H).subset fun _ hd ↦ hd.1)
  have hhigh : ∀ᶠ H : ℕ in atTop, ((M r H).ncard : ℝ) / (U H).ncard ≤
      1 - ((A s H).ncard : ℝ) / (U H).ncard := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
    have hdis : Disjoint (M r H) (A s H) := by
      refine Set.disjoint_left.mpr ?_
      intro d hM hA
      exact hrs (hM.2.symm.trans (hsub s hs H hA).2)
    have hM : (M r H).Finite := (hfinite H).subset fun _ hd ↦ hd.1
    have hA : (A s H).Finite := (hfinite H).subset fun _ hd ↦ hd.1
    have hcard : (M r H).ncard + (A s H).ncard ≤ (U H).ncard := by
      rw [← Set.ncard_union_eq hdis hM hA]
      exact Set.ncard_le_ncard (Set.union_subset (fun _ hd ↦ hd.1) (fun _ hd ↦ hd.1)) (hfinite H)
    have hcast : ((M r H).ncard : ℝ) + (A s H).ncard ≤ (U H).ncard := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < (U H).ncard := by
      rw [RatEllipticCurve.ncard_twistIndexLE]
      positivity
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hpos, one_mul]
    exact hcast
  have htop : Tendsto (fun H : ℕ ↦ 1 - ((A s H).ncard : ℝ) / (U H).ncard)
      atTop (𝓝 (1 / 2)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub (hdensity E s hs) using 1
    norm_num [A, U]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdensity E r hr) htop
    (Eventually.of_forall hlow) hhigh

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1
