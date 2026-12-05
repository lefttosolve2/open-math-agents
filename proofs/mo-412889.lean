import OMAStatements.S_mo_412889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  open OMA.S_mo_412889 Finset in
  classical
  intro G _ _ X h
  let N : ℂ := Fintype.card G
  let c : ℂ := 1/N
  let w (χ : AddChar G ℂ) := Complex.exp (∑ s, χ s * X s)
  have hN : N ≠ 0 := by exact Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := G))
  have ortho (χ ψ : AddChar G ℂ) :
      (∑ g, χ (-g) * ψ g) = if χ=ψ then N else 0 := by
    calc
      (∑ g, χ (-g) * ψ g) = ∑ g, (ψ - χ) g := by
        apply sum_congr rfl
        intro g _
        rw [AddChar.sub_apply,mul_comm]
      _ = _ := by simp [AddChar.sum_eq_ite,sub_eq_zero,eq_comm,N]
  have hw (χ : AddChar G ℂ) : Complex.exp (∑ s, χ s * (2 * X s)) = w χ * w χ := by
    have he : (∑ s, χ s * (2 * X s)) = (∑ s, χ s * X s) + ∑ s, χ s * X s := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      ring
    rw [he,Complex.exp_add]
  have rearrange (χ ψ : AddChar G ℂ) :
      (∑ g, (χ (-g) * w χ) * (ψ (-(h-g)) * w ψ)) =
        (ψ (-h) * w χ * w ψ) * (if χ=ψ then N else 0) := by
    rw [← ortho,mul_sum]
    apply sum_congr rfl
    intro g _
    rw [show -(h-g) = -h+g by abel,AddChar.map_add_eq_mul]
    ring
  calc
    (∑ g, tau g X * tau (h-g) X) =
        c^2 * ∑ g, ∑ χ, ∑ ψ, (χ (-g) * w χ) * (ψ (-(h-g)) * w ψ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      change (c * ∑ χ, χ (-g) * w χ) * (c * ∑ ψ, ψ (-(h-g)) * w ψ) = _
      rw [show ∑ χ, ∑ ψ, (χ (-g) * w χ) * (ψ (-(h-g)) * w ψ) =
        (∑ χ, χ (-g) * w χ) * (∑ ψ, ψ (-(h-g)) * w ψ) by
          rw [sum_mul]
          exact sum_congr rfl (fun χ _ => (mul_sum _ _ _).symm)]
      ring
    _ = c^2 * ∑ χ, ∑ ψ, (ψ (-h) * w χ * w ψ) * (if χ=ψ then N else 0) := by
      rw [sum_comm]
      apply congrArg (fun z : ℂ => c^2*z)
      apply sum_congr rfl
      intro χ _
      rw [sum_comm]
      exact sum_congr rfl (fun ψ _ => rearrange χ ψ)
    _ = tau h (fun s => 2 * X s) := by
      simp only [tau, hw]
      change c^2 * (∑ χ, ∑ ψ, (ψ (-h) * w χ * w ψ) * (if χ=ψ then N else 0)) =
        c * ∑ χ, χ (-h) * (w χ * w χ)
      have hd (χ : AddChar G ℂ) :
          (∑ ψ, (ψ (-h) * w χ * w ψ) * (if χ=ψ then N else 0)) =
            N * (χ (-h) * (w χ * w χ)) := by
        rw [sum_eq_single χ]
        · rw [if_pos rfl]
          ring
        · intro ψ _ hne
          rw [if_neg (Ne.symm hne),mul_zero]
        · simp
      simp_rw [hd]
      rw [← mul_sum,← mul_assoc,show c^2 * N = c by dsimp [c]; field_simp]
