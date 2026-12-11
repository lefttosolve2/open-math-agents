import OMAStatements.S_mo_203436
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum

open OMA.S_mo_203436
open scoped BigOperators

namespace OMA.P_mo_203436

lemma finSum_eq {R : Type*} [AddCommMonoid R] (g : Nat → R) (n : Nat) :
    finSum g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Finset.sum_range_succ, ih]

lemma coeff_prod {R : Type*} [CommRing R] (f g : Fps R) (n : Nat) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) = fpsMul f g n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [fpsMul, finSum_eq]

lemma coeff_identity {R : Type*} [CommRing R] (n : Nat) :
    PowerSeries.coeff n (1 : PowerSeries R) = (fpsOne : Fps R) n := by
  cases n <;> simp [PowerSeries.coeff_one, fpsOne]

theorem part1 : Part1 := by
  intro R _ u hu
  let p := PowerSeries.mk u
  let q := PowerSeries.invOfUnit p (1 : Rˣ)
  let v : Fps R := fun n => PowerSeries.coeff n q
  have hq : PowerSeries.mk v = q :=
    PowerSeries.ext (fun n => PowerSeries.coeff_mk n v)
  have hp : PowerSeries.constantCoeff p = (↑(1 : Rˣ) : R) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [p] using hu
  have hmul : p * q = 1 := PowerSeries.mul_invOfUnit p 1 hp
  have hrev : q * p = 1 := PowerSeries.invOfUnit_mul p 1 hp
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · change PowerSeries.coeff 0 q = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [q]
  · funext n
    rw [← coeff_prod, hq, show PowerSeries.mk u = p from rfl, hmul, coeff_identity]
  · funext n
    rw [← coeff_prod, hq, show PowerSeries.mk u = p from rfl, hrev, coeff_identity]
  · intro w hw
    have hw' : p * PowerSeries.mk w = 1 := by
      apply PowerSeries.ext
      intro n
      rw [show p = PowerSeries.mk u from rfl, coeff_prod, hw, coeff_identity]
    have he : PowerSeries.mk w = q := calc
      _ = (q * p) * PowerSeries.mk w := by rw [hrev, one_mul]
      _ = q := by rw [mul_assoc, hw', mul_one]
    funext n
    rw [← PowerSeries.coeff_mk n w, he]

theorem part2 : Part2 := by
  intro AX AY _ _ D TdX tdf TdY htd
  have eqn (a : AX) (b : AY) :
      GRR1 D TdX TdY a b ↔ b * TdY = D.push (a * tdf) * TdY := by
    unfold GRR1
    rw [← htd, ← mul_assoc, D.proj_formula]
  have forward (a : AX) (b : AY) (h : GRR2 D tdf a b) :
      GRR1 D TdX TdY a b := by
    unfold GRR2 at h
    exact (eqn a b).2 (congrArg (fun x => x * TdY) h)
  refine ⟨forward, ?_, ?_⟩
  · rintro ⟨inv, hi⟩ a b
    refine ⟨?_, forward a b⟩
    intro h
    have hh := congrArg (fun x => x * inv) ((eqn a b).1 h)
    simpa [GRR2, mul_assoc, hi] using hh
  · constructor
    · intro H z hz
      have h := H 0 (D.push (0 * tdf) + z) ((eqn _ _).2 (by
        rw [add_mul, hz, add_zero]))
      unfold GRR2 at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    · intro H a b h
      have hz : (b - D.push (a * tdf)) * TdY = 0 := by
        rw [sub_mul, (eqn a b).1 h, sub_self]
      exact sub_eq_zero.mp (H _ hz)

theorem part3 : Part3 := by
  constructor
  · intro AX AY AZ _ _ _ D₁ D₂ tdf tdg a bY bZ h₁ h₂
    unfold GRR2 at h₁ h₂ ⊢
    change bZ = D₂.push (D₁.push (a * (tdf * D₁.pull tdg)))
    rw [← mul_assoc, D₁.proj_formula, ← h₁, ← h₂]
  · intro A _ a
    simp [GRR2, PushPullData.id]

theorem part4 : Part4 := by
  refine ⟨ℤ × ℤ, inferInstance, PushPullData.id _, (1, 0), 1, 0, (0, 1), (1, 0), ?_⟩
  norm_num [GRR1, GRR2, PushPullData.id, Prod.ext_iff]

end OMA.P_mo_203436

theorem OMA.solution : type_of% @OMA.S_mo_203436.main :=
  ⟨OMA.P_mo_203436.part1, OMA.P_mo_203436.part2,
    OMA.P_mo_203436.part3, OMA.P_mo_203436.part4⟩
