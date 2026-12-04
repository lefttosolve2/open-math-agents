import OMAStatements.S_mo_98869
import Mathlib

-- mo-98869: the uniform average is linear, positive, normalised and invariant; an invariant
-- normalised linear functional takes the same value on every point mass; against a uniform
-- opponent every strategy earns exactly |W| / |G|.

namespace OMA.P_mo_98869

open OMA.S_mo_98869

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

lemma row (W : Finset G) (x : G) : ∑ y, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [show (∑ y, (if x * y ∈ W then (1 : ℝ) else 0)) = ∑ z, (if z ∈ W then (1 : ℝ) else 0) from
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => rfl)]
  simp [Finset.sum_boole]

lemma col (W : Finset G) (y : G) : ∑ x, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [show (∑ x, (if x * y ∈ W then (1 : ℝ) else 0)) = ∑ z, (if z ∈ W then (1 : ℝ) else 0) from
    Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun x => rfl)]
  simp [Finset.sum_boole]

lemma payA (W : Finset G) (μ : G → ℝ) (hμ : ∑ x, μ x = 1) :
    payoff W μ (fun _ => 1 / Fintype.card G) = W.card / Fintype.card G := by
  unfold payoff
  have : ∀ x, ∑ y, μ x * (1 / (Fintype.card G : ℝ)) * (if x * y ∈ W then 1 else 0) =
      μ x * (W.card / Fintype.card G) := by
    intro x
    rw [← Finset.mul_sum, row]; ring
  simp only [this]
  rw [← Finset.sum_mul, hμ, one_mul]

lemma payB (W : Finset G) (ν : G → ℝ) (hν : ∑ y, ν y = 1) :
    payoff W (fun _ => 1 / Fintype.card G) ν = W.card / Fintype.card G := by
  unfold payoff
  rw [Finset.sum_comm]
  have : ∀ y, ∑ x, (1 / (Fintype.card G : ℝ)) * ν y * (if x * y ∈ W then 1 else 0) =
      ν y * (W.card / Fintype.card G) := by
    intro y
    rw [← Finset.mul_sum, col]; ring
  simp only [this]
  rw [← Finset.sum_mul, hν, one_mul]

lemma sum_unif : ∑ _x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
  have : (Fintype.card G : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := G); positivity
  simp [Finset.card_univ]

end OMA.P_mo_98869

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (Fintype.card G : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := G); positivity
  refine ⟨?_, ?_, ?_⟩
  · let m : (G → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => (∑ x, f x) / Fintype.card G
        map_add' := by
          intro f g
          simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
        map_smul' := by
          intro c f
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
            mul_div_assoc] }
    refine ⟨m, fun f => rfl, ?_, ?_, ?_⟩
    · show (∑ _x : G, (1 : ℝ)) / Fintype.card G = 1
      simp [Finset.card_univ, hn]
    · intro f hf
      show 0 ≤ (∑ x, f x) / Fintype.card G
      exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)
    · intro g f
      show (∑ x, f (g * x)) / Fintype.card G = (∑ x, f x) / Fintype.card G
      rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun x => rfl)]
  · intro m h1 hinv f
    have hδ : ∀ x : G, m (Pi.single x 1) = m (Pi.single 1 1) := by
      intro x
      have e : (fun y => (Pi.single x (1 : ℝ) : G → ℝ) (x * y)) = Pi.single 1 1 := by
        funext y
        simp only [Pi.single_apply, mul_eq_left]
      rw [← e]
      exact (hinv x (Pi.single x 1)).symm
    have hsum : (fun _ : G => (1 : ℝ)) = ∑ x : G, Pi.single x 1 := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    have hc : (Fintype.card G : ℝ) * m (Pi.single 1 1) = 1 := by
      have e := congrArg m hsum
      rw [map_sum] at e
      simp only [hδ] at e
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
      exact e.symm.trans h1
    have hf : f = ∑ x : G, f x • Pi.single x 1 := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf, map_sum]
    simp only [map_smul, hδ, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, eq_div_iff hn, mul_assoc, mul_comm (m _) _, hc, mul_one]
  · intro W μ ν _ hμ _ hν
    rw [OMA.P_mo_98869.payA W μ hμ, OMA.P_mo_98869.payA W _ OMA.P_mo_98869.sum_unif,
      OMA.P_mo_98869.payB W ν hν]
    exact ⟨le_rfl, le_rfl⟩
