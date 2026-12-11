-- Upstream: statements/mo-203436.lean (declaration OMA.S_mo_203436.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_203436
import Mathlib

open OMA.S_mo_203436 PowerSeries

namespace SB203436

lemma finSum_eq {R : Type*} [AddCommMonoid R] (g : Nat → R) (n : Nat) :
    finSum g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, Finset.sum_range_succ]

variable {R : Type*} [CommRing R]

lemma mul_eq (f g : Fps R) : fpsMul f g = fun n => coeff n (mk f * mk g) := by
  funext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [fpsMul, finSum_eq, coeff_mk]

lemma mk_inj {f g : Fps R} (h : mk f = mk g) : f = g := by
  funext n
  have := congrArg (coeff n) h
  simpa using this

lemma one_eq : (fpsOne : Fps R) = fun n => coeff n (1 : R⟦X⟧) := by
  funext n
  rw [coeff_one]
  cases n <;> rfl

lemma mul_one_iff (f g : Fps R) : fpsMul f g = fpsOne ↔ mk f * mk g = 1 := by
  rw [mul_eq, one_eq]
  constructor
  · intro h
    ext n
    exact congrFun h n
  · intro h
    rw [h]

lemma part1 : Part1 := by
  intro R _ u hu
  have hU : IsUnit (mk u) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hu]
    exact isUnit_one
  obtain ⟨U, hU⟩ := hU
  have hmk : mk (fun n => coeff n (↑U⁻¹ : R⟦X⟧)) = ↑U⁻¹ := by
    ext n; rw [coeff_mk]
  refine ⟨fun n => coeff n (↑U⁻¹ : R⟦X⟧), ?_, ?_, ?_, ?_⟩
  · have h1 : (↑U⁻¹ : R⟦X⟧) * mk u = 1 := by rw [← hU]; exact U.inv_mul
    have h2 := congrArg (coeff 0) h1
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply (mk u), coeff_mk, hu, mul_one, map_one] at h2
    show coeff 0 (↑U⁻¹ : R⟦X⟧) = 1
    rw [coeff_zero_eq_constantCoeff_apply]
    exact h2
  · rw [mul_one_iff, hmk, ← hU]; exact U.mul_inv
  · rw [mul_one_iff, hmk, ← hU]; exact U.inv_mul
  · intro w hw
    rw [mul_one_iff] at hw
    apply mk_inj
    rw [hmk]
    calc mk w = (↑U⁻¹ * ↑U) * mk w := by rw [U.inv_mul, one_mul]
      _ = ↑U⁻¹ * (mk u * mk w) := by rw [hU, mul_assoc]
      _ = ↑U⁻¹ := by rw [hw, mul_one]

lemma push_zero {AX AY : Type*} [CommRing AX] [CommRing AY] (D : PushPullData AX AY) :
    D.push 0 = 0 := by
  have := D.proj_formula 0 0
  rw [zero_mul, mul_zero] at this
  exact this

lemma part2 : Part2 := by
  intro AX AY _ _ D TdX tdf TdY hT
  have fwd : ∀ (a : AX) (b : AY), GRR2 D tdf a b → GRR1 D TdX TdY a b := by
    intro a b h
    unfold GRR1 GRR2 at *
    rw [h, ← D.proj_formula, ← hT, mul_assoc]
  refine ⟨fwd, ?_, ?_⟩
  · rintro ⟨Ti, hTi⟩ a b
    refine ⟨fun h => ?_, fwd a b⟩
    unfold GRR1 GRR2 at *
    have h2 : b * TdY = D.push (a * tdf) * TdY := by
      rw [h, ← D.proj_formula, ← hT, mul_assoc]
    calc b = b * TdY * Ti := by rw [mul_assoc, hTi, mul_one]
      _ = D.push (a * tdf) * TdY * Ti := by rw [h2]
      _ = D.push (a * tdf) := by rw [mul_assoc, hTi, mul_one]
  · constructor
    · intro h z hz
      have := h 0 z (by unfold GRR1; rw [hz, zero_mul, push_zero])
      unfold GRR2 at this
      rw [this, zero_mul, push_zero]
    · intro h a b h1
      unfold GRR1 GRR2 at *
      have h2 : D.push (a * TdX) = D.push (a * tdf) * TdY := by
        rw [← D.proj_formula, ← hT, mul_assoc]
      have := h (b - D.push (a * tdf)) (by rw [sub_mul, h1, h2, sub_self])
      exact sub_eq_zero.mp this

lemma part3 : Part3 := by
  refine ⟨?_, ?_⟩
  · intro AX AY AZ _ _ _ D₁ D₂ tdf tdg a bY bZ h1 h2
    unfold GRR2 at *
    show bZ = D₂.push (D₁.push (a * (tdf * D₁.pull tdg)))
    rw [h2, h1, ← mul_assoc, D₁.proj_formula]
  · intro A _ a
    show a = a * 1
    rw [mul_one]

lemma part4 : Part4 := by
  refine ⟨ZMod 4, inferInstance, PushPullData.id (ZMod 4), 2, 1, 0, 2, 2, by decide, by decide,
    show (2 : ZMod 4) * 2 = 0 * 2 by decide, show ¬ ((2 : ZMod 4) = 0 * 1) by decide⟩

end SB203436

theorem OMA.solution : type_of% @OMA.S_mo_203436.main :=
  ⟨SB203436.part1, SB203436.part2, SB203436.part3, SB203436.part4⟩
