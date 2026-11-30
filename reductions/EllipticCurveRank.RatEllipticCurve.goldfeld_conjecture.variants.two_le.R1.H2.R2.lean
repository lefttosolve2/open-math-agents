import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1
import Mathlib

open EllipticCurveRank Filter WeierstrassCurve
open scoped Topology Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R2

-- goldfeld:Theorem 1.2, proof using Smith's signed corank counts and Lemma 2.1.
def H1 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | let W := E.quadraticTwist d
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 0}.ncard : ℝ) / H)
    atTop (𝓝 1)

-- goldfeld:Theorem 1.2, proof using Smith's signed corank counts and Lemma 2.1.
def H2 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | let W := E.quadraticTwist d
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 1}.ncard : ℝ) / H)
    atTop (𝓝 1)
    
theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1.H2 := by
  intro h0 h1 E
  let c (d : ℤ) := let W := E.quadraticTwist d
    Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
      (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})
  let U := RatEllipticCurve.twistIndexLE
  let A (r H : ℕ) := {d ∈ U H | c d = r}
  let N (H : ℕ) := {d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}
  have hc (d : ℤ) : E.twistRank d ≤ c d := Nat.le_add_right _ _
  have hf (H : ℕ) : (U H).Finite :=
    (Set.finite_Icc (-(H:ℤ)) H).subset fun _ h ↦ abs_le.mp h.2
  have hU (H : ℕ) : N H ⊆ U H := by
    intro d hd
    exact ⟨ne_of_lt hd.2.1, abs_le.mpr ⟨hd.1, by linarith [hd.2.1, Nat.cast_nonneg (α := ℤ) H]⟩⟩
  have hcount (H : ℕ) : (N H).ncard + ((A 0 H).ncard + (A 1 H).ncard) ≤ 2 * H := by
    have a (r : ℕ) : A r H ⊆ U H := fun _ h ↦ h.1
    have hdis : Disjoint (A 0 H) (A 1 H) := Set.disjoint_left.mpr fun _ x y ↦ Nat.zero_ne_one (x.2.symm.trans y.2)
    have hd : Disjoint (N H) (A 0 H ∪ A 1 H) := by
      refine Set.disjoint_left.mpr ?_
      intro d hn ha
      have low := hn.2.2.trans (hc d)
      rcases ha with z | o
      · rw [z.2] at low
        omega
      · rw [o.2] at low
        omega
    rw [← Set.ncard_union_eq hdis ((hf H).subset (a 0)) ((hf H).subset (a 1)),
      ← Set.ncard_union_eq hd ((hf H).subset (hU H)) ((hf H).subset (Set.union_subset (a 0) (a 1))),
      ← RatEllipticCurve.ncard_twistIndexLE]
    exact Set.ncard_le_ncard (Set.union_subset (hU H) (Set.union_subset (a 0) (a 1))) (hf H)
  have hz : Tendsto (fun H : ℕ ↦ ((A 0 H).ncard : ℝ) / H) atTop (𝓝 1) := h0 E
  have ho : Tendsto (fun H : ℕ ↦ ((A 1 H).ncard : ℝ) / H) atTop (𝓝 1) := h1 E
  have hu := (tendsto_const_nhds (x := (2 : ℝ))).sub (hz.add ho)
  have upper : Tendsto (fun H : ℕ ↦ 2 - (((A 0 H).ncard : ℝ) / H + (A 1 H).ncard / H))
      atTop (𝓝 0) := by convert hu using 1 <;> norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
    change ((N H).ncard : ℝ) / H ≤ _
    have hp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ hp]
    exact_mod_cast hcount H

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R2
