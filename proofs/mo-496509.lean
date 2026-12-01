import OMAStatements.S_mo_496509
import Mathlib

open OMA.S_mo_496509
open scoped BigOperators
private def s (a : ZMod 2) : ℤ := if a = 0 then 1 else -1
private theorem sa (a b : ZMod 2) : s (a+b) = s a * s b := by revert a b; decide
private theorem bit (a b : ZMod 2) : 1 - 2 * (if a+b=0 then 0 else 1 : ℤ) = s b * s a := by revert a b; decide
variable {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
private theorem orth (f g : V →ₗ[ZMod 2] ZMod 2) : (∑ x, s (f x) * s (g x)) = (if f=g then (Fintype.card V : ℤ) else 0) := by
  classical
  split_ifs with h
  · subst g
    simp [show ∀ a : ZMod 2, s a * s a = 1 by decide]
  · obtain ⟨y, hy⟩ : ∃ y, f y ≠ g y := by by_contra! hn; exact h (LinearMap.ext hn)
    have hh : s (f y) * s (g y) = -1 := (by decide : ∀ a b : ZMod 2, a ≠ b → s a * s b = -1) _ _ hy
    have e := Equiv.sum_comp (Equiv.addRight y) (fun x => s (f x) * s (g x))
    change (∑ x, s (f (x+y)) * s (g (x+y))) = _ at e
    simp only [map_add, sa] at e
    have e' : ∀ x, s (f x) * s (f y) * (s (g x) * s (g y)) = -(s (f x) * s (g x)) := by
      intro x
      calc
        _ = (s (f x) * s (g x)) * (s (f y) * s (g y)) := by ring
        _ = _ := by rw [hh]; ring
    simp only [e', Finset.sum_neg_distrib] at e
    omega

variable {m : ℕ}
private theorem transform (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) : (m : ℤ) - 2 * weight l b x = ∑ i, s (b i) * s (l i x) := by
  simp only [← bit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, weight]
private theorem coeff (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (f : V →ₗ[ZMod 2] ZMod 2) : (∑ x, (∑ i, s (b i) * s (l i x)) * s (f x)) = signedMultiplicity l b f * Fintype.card V := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  unfold signedMultiplicity
  rw [Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : l i = f <;> simp [h,s]
private theorem recon (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) [Fintype (V →ₗ[ZMod 2] ZMod 2)] : (∑ f, signedMultiplicity l b f * s (f x)) = ∑ i, s (b i) * s (l i x) := by
  classical
  simp only [signedMultiplicity, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, s, ite_mul]
theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l k b c
  constructor
  · intro h f
    have eqn : ∀ x, (∑ i, s (b i) * s (l i x)) = ∑ i, s (c i) * s (k i x) := by intro x; rw [← transform, ← transform, h]
    have he := coeff l b f
    simp_rw [eqn] at he
    rw [coeff] at he
    have hp := Fintype.card_pos (α := V)
    nlinarith
  · intro h x
    letI : Finite (V →ₗ[ZMod 2] ZMod 2) := Finite.of_injective (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2)) (fun _ _ he => LinearMap.ext (congrFun he))
    letI := Fintype.ofFinite (V →ₗ[ZMod 2] ZMod 2)
    have he := recon l b x
    simp_rw [h] at he
    rw [recon, ← transform, ← transform] at he
    omega
