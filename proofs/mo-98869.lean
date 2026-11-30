import OMAStatements.S_mo_98869
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

-- Uniqueness: invariance makes m (δ_h) the same for all h, and ∑ δ_h = 1. Nash: every row and
-- column of the game has |W| winning entries, so against a uniform opponent every strategy
-- gives the same payoff |W|/|G|.

namespace OMA.P98869

open OMA.S_mo_98869

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem row (W : Finset G) (x : G) :
    ∑ y, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  refine (Equiv.sum_comp (Equiv.mulLeft x) (fun z => if z ∈ W then (1 : ℝ) else 0)).trans ?_
  simp

theorem col (W : Finset G) (y : G) :
    ∑ x, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  refine (Equiv.sum_comp (Equiv.mulRight y) (fun z => if z ∈ W then (1 : ℝ) else 0)).trans ?_
  simp

theorem payoff_right (W : Finset G) (μ : G → ℝ) (c : ℝ) :
    payoff W μ (fun _ => c) = c * W.card * ∑ x, μ x := by
  unfold payoff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, row]
  ring

theorem payoff_left (W : Finset G) (ν : G → ℝ) (c : ℝ) :
    payoff W (fun _ => c) ν = c * W.card * ∑ y, ν y := by
  unfold payoff
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, col]
  ring

theorem single_shift (g h : G) :
    (fun x => (Pi.single h (1 : ℝ) : G → ℝ) (g * x)) = Pi.single (g⁻¹ * h) 1 := by
  funext x
  simp only [Pi.single_apply, eq_inv_mul_iff_mul_eq]

theorem single_eq (h : G) (a : ℝ) : (Pi.single h a : G → ℝ) = a • Pi.single h 1 := by
  funext x
  by_cases hx : x = h <;> simp [Pi.single_apply, hx]

/-- The uniform mean. -/
noncomputable def unif : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x, f x) / Fintype.card G
  map_add' f g := by simp [Finset.sum_add_distrib, add_div]
  map_smul' c f := by simp [← Finset.mul_sum, mul_div_assoc]

end OMA.P98869

open OMA.S_mo_98869 OMA.P98869 in
theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨unif, fun f => rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (∑ _x : G, (1 : ℝ)) / Fintype.card G = 1
    simp [hn.ne']
  · intro f hf
    exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) hn.le
  · intro g f
    show (∑ x, f (g * x)) / Fintype.card G = (∑ x, f x) / Fintype.card G
    rw [show (∑ x, f (g * x)) = ∑ x, f x from Equiv.sum_comp (Equiv.mulLeft g) f]
  · intro m h1 hinv f
    have hc : ∀ h : G, m (Pi.single h 1) = m (Pi.single 1 1) := by
      intro h
      have := hinv h (Pi.single h 1)
      rw [single_shift, inv_mul_cancel] at this
      exact this.symm
    have hone : (fun _ : G => (1 : ℝ)) = ∑ h, (Pi.single h 1 : G → ℝ) :=
      (Finset.univ_sum_single (fun _ : G => (1 : ℝ))).symm
    have hsum : (Fintype.card G : ℝ) * m (Pi.single 1 1) = 1 := by
      have e : ∑ h, m (Pi.single h (1 : ℝ)) = 1 := by rw [← map_sum, ← hone, h1]
      simpa [hc] using e
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    simp_rw [single_eq _ (f _), map_smul, hc, smul_eq_mul]
    rw [← Finset.sum_mul]
    field_simp
    linear_combination (∑ i, f i) * hsum
  · intro W μ ν _ hμ _ hν
    rw [payoff_right, payoff_right, payoff_left, hμ, hν]
    simp
