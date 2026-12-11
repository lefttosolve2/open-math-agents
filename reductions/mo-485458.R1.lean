import OMAStatements.S_mo_485458
import Mathlib

/-!
Generic universal rigidity is preserved by adding edges. A stochastic comparison
for increasing graph events then transfers the limits at two endpoints of a
transition window to arbitrary sequences a fixed relative distance from the
midpoint. Only the construction of the window depends on rigidity geometry.
-/

namespace OMA.R_mo_485458_R1

open OMA.S_mo_485458 Filter Set MeasureTheory
open scoped ENNReal Topology

private theorem rigidity_upper (n d : ℕ) :
    IsUpperSet {G : SimpleGraph (Fin n) | GenericallyUniversallyRigid G d} := by
  intro G H hGH hG x hx D hD y hy
  exact hG x hx D hD y (fun u v huv => hy u v (SimpleGraph.le_iff_adj.mp hGH u v huv))

private theorem rigidity_probability_le_one (n d : ℕ) (p : Icc (0 : ℝ) 1) :
    rigidityProbability n d p ≤ 1 := by
  unfold rigidityProbability
  exact measure_mono (subset_univ _) |>.trans (measure_univ.le)

/-- Increasing events are stochastically ordered in the edge parameter. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Set (SimpleGraph (Fin n))), IsUpperSet A →
    ∀ (p q : Icc (0 : ℝ) 1), p ≤ q →
      SimpleGraph.binomialRandom (Fin n) p A ≤ SimpleGraph.binomialRandom (Fin n) q A

/-- Locate two parameter sequences with relative gap tending to zero and
rigidity probabilities tending to zero and one at the respective endpoints. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ l u : ℕ → Icc (0 : ℝ) 1,
    (∀ n, (l n : ℝ) ∈ Ioo 0 1 ∧ l n ≤ u n) ∧
    Tendsto (fun n => ((u n : ℝ) - (l n : ℝ)) / (l n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => rigidityProbability n d (l n)) atTop (𝓝 0) ∧
    Tendsto (fun n => rigidityProbability n d (u n)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_485458.main := by
  intro horder hwindow d hd
  obtain ⟨l, u, hbounds, hgap, hlo, hhi⟩ := hwindow d hd
  let pc (n : ℕ) := ((l n : ℝ) + (u n : ℝ)) / 2
  have hl (n : ℕ) : (l n : ℝ) ≤ (u n : ℝ) := (hbounds n).2
  have hpcLower (n : ℕ) : (l n : ℝ) ≤ pc n := by
    dsimp [pc]
    linarith [hl n]
  have hpcUpper (n : ℕ) : pc n ≤ (u n : ℝ) := by
    dsimp [pc]
    linarith [hl n]
  have hmono (n : ℕ) {p q : Icc (0 : ℝ) 1} (hpq : p ≤ q) :
      rigidityProbability n d p ≤ rigidityProbability n d q :=
    horder n _ (rigidity_upper n d) p q hpq
  refine ⟨pc, fun n => ⟨(hbounds n).1.1.trans_le (hpcLower n), ?_⟩, ?_⟩
  · dsimp [pc]
    linarith [(hbounds n).1.2, (u n).property.2]
  · intro ε hε p
    have hclose : ∀ᶠ n in atTop, (u n : ℝ) - (l n : ℝ) ≤ ε * pc n := by
      filter_upwards [hgap.eventually (gt_mem_nhds hε)] with n hn
      have hmul := (div_lt_iff₀ (hbounds n).1.1).mp hn
      exact hmul.le.trans (mul_le_mul_of_nonneg_left (hpcLower n) hε.le)
    constructor
    · intro hlarge
      refine hhi.squeeze' tendsto_const_nhds ?_
        (Eventually.of_forall fun n => rigidity_probability_le_one n d (p n))
      filter_upwards [hlarge, hclose] with n hn hw
      have hstep : (u n : ℝ) ≤ (p n : ℝ) := by
        linarith [hpcLower n]
      exact hmono n hstep
    · intro hsmall
      refine tendsto_const_nhds.squeeze' hlo (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [hsmall, hclose] with n hn hw
      have hstep : (p n : ℝ) ≤ (l n : ℝ) := by
        linarith [hpcUpper n]
      exact hmono n hstep

end OMA.R_mo_485458_R1
