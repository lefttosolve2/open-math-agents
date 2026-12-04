import OMAStatements.S_mo_351785
import Mathlib

namespace Mo351785Proof

open OMA.S_mo_351785

lemma sign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sign (σ * τ) = sign σ * sign τ := by
  unfold sign
  rw [map_mul, Units.val_mul, Int.cast_mul]

lemma sign_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sign σ⁻¹ = sign σ := by
  unfold sign
  rw [map_inv]
  have h : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> decide
  rw [h]

lemma sign_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sign σ * sign σ = 1 := by
  unfold sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

lemma cayley_transform (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (τ : Fin r → Equiv.Perm (Fin n)) :
    cayley n r (fun x => T (fun j => τ j (x j))) =
      (∏ j, sign (τ j)) * cayley n r T := by
  unfold cayley
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
    Equiv.piCongrRight fun j => Equiv.mulLeft (τ j)
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have h1 : ∏ j : Fin r, sign (τ j * σ j) = (∏ j : Fin r, sign (τ j)) * ∏ j : Fin r, sign (σ j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => sign_mul (τ j) (σ j)
  have h2 : (∏ i : Fin n, T (fun j => τ j (σ j i))) =
      ∏ i : Fin n, T (fun j => (e σ j) i) := rfl
  have h3 : (∏ j : Fin r, sign (σ j)) = (∏ j : Fin r, sign (τ j)) * ∏ j : Fin r, sign (e σ j) := by
    change (∏ j : Fin r, sign (σ j)) = (∏ j : Fin r, sign (τ j)) * ∏ j : Fin r, sign (τ j * σ j)
    rw [h1, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hsq : (∏ j : Fin r, sign (τ j) * sign (τ j)) = 1 := by
      simp [sign_sq]
    rw [hsq, one_mul]
  rw [h2, h3]
  ring

lemma cayley_odd_eq_zero (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (hn : 2 ≤ n) (hr : Odd r) :
    cayley n r T = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, i1] at this
  let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have hsw_sign : sign sw = -1 := by
    unfold sign
    rw [Equiv.Perm.sign_swap hne]
    simp
  let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
    Equiv.piCongrRight fun _ => Equiv.mulRight sw
  have hneg : cayley n r T = -cayley n r T := by
    unfold cayley
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    have hprod_T : (∏ i : Fin n, T (fun j => (e σ j) i)) =
        ∏ i : Fin n, T (fun j => σ j i) := by
      refine Fintype.prod_equiv sw _ _ fun i => ?_
      rfl
    have hprod_sign : (∏ j : Fin r, sign (e σ j)) = -(∏ j : Fin r, sign (σ j)) := by
      change (∏ j : Fin r, sign (σ j * sw)) = -(∏ j : Fin r, sign (σ j))
      have hsplit : (∏ j : Fin r, sign (σ j * sw)) =
          (∏ j : Fin r, sign (σ j)) * ∏ _j : Fin r, sign sw := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => sign_mul (σ j) sw
      rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsw_sign,
          Odd.neg_one_pow hr]
      ring
    rw [hprod_T, hprod_sign]
    ring
  linarith

end Mo351785Proof

theorem OMA.solution : type_of% @OMA.S_mo_351785.main :=
  ⟨Mo351785Proof.cayley_transform, Mo351785Proof.cayley_odd_eq_zero⟩
