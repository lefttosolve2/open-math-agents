import OMAStatements.S_mo_253627
import Mathlib

namespace OMA.W253627

theorem sum_fin_succ (n : ℕ) : ∑ v : Fin n, (((v : ℕ) : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)) n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem E_step (r S S' : ℝ) (hr : 1 ≤ r) (hS : S ≤ (r + 1) + (r + 1) * r * (n + 2) / 2)
    (h : (r + 1) * S' ≤ (r - 1) * S + (r + 1)) :
    S' ≤ r + r * (r - 1) * (n + 2) / 2 := by
  have h1 : (r - 1) * S ≤ (r - 1) * ((r + 1) + (r + 1) * r * (n + 2) / 2) :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have h2 : (r + 1) * S' ≤ (r + 1) * (r + r * (r - 1) * (n + 2) / 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 (by linarith)

theorem key (n : ℕ) (B : Fin n → Fin n → ℝ) (hdiag : ∀ k, B k k = 1)
    (hrow : ∀ i, ∑ j, B i j = (n : ℝ) * ((n : ℝ) + 1) / 2) :
    ∀ k : ℕ, k + 1 ≤ n → ∃ R : Finset (Fin n), R.card = n - k ∧
      ∑ i ∈ R, ∑ j ∈ R, B i j ≤ ((n - k : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * ((n : ℝ) + 2) / 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Finset.univ, by simp, ?_⟩
    simp only [Nat.sub_zero]
    rw [Finset.sum_congr rfl (fun i _ => hrow i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rfl
  | succ k ih =>
    intro hk
    obtain ⟨R, hRc, hRS⟩ := ih (by omega)
    set r : ℕ := n - (k + 1) with hr
    have hr1 : 1 ≤ r := by omega
    have hRc' : R.card = r + 1 := by omega
    have hcast : ((n - k : ℕ) : ℝ) = (r : ℝ) + 1 := by
      rw [show n - k = r + 1 by omega]; push_cast; ring
    rw [hcast] at hRS
    obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i ∈ R, ∑ j ∈ R, B i j := ⟨_, rfl⟩
    rw [← hSdef, add_sub_cancel_right] at hRS
    have hc : ∑ k ∈ R, ∑ i ∈ R, B i k = S := by rw [hSdef]; exact Finset.sum_comm
    let v : Fin n → ℝ := fun k => (∑ j ∈ R, B k j) + (∑ i ∈ R, B i k) - B k k
    have hsumv : ∑ k ∈ R, v k = 2 * S - ((r : ℝ) + 1) := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, Finset.sum_const,
        nsmul_eq_mul, mul_one, hRc']
      rw [hc, ← hSdef]
      push_cast
      ring
    have hne : R.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨k0, hk0, hv⟩ := Finset.exists_le_of_sum_le hne
      (f := fun _ => (2 * S - ((r : ℝ) + 1)) / ((r : ℝ) + 1)) (g := v) (by
        rw [hsumv, Finset.sum_const, hRc', nsmul_eq_mul]
        push_cast
        field_simp
        rfl)
    refine ⟨R.erase k0, by rw [Finset.card_erase_of_mem hk0, hRc']; omega, ?_⟩
    have hsplit : S = v k0 + ∑ i ∈ R.erase k0, ∑ j ∈ R.erase k0, B i j := by
      have a1 : ∀ i, ∑ j ∈ R, B i j = B i k0 + ∑ j ∈ R.erase k0, B i j := fun i =>
        (Finset.add_sum_erase R (B i) hk0).symm
      have a2 := (Finset.add_sum_erase R (fun i => ∑ j ∈ R.erase k0, B i j) hk0).symm
      have a3 := (Finset.add_sum_erase R (fun j => B k0 j) hk0).symm
      simp only [hSdef, v]
      clear hc hRS hSdef
      rw [Finset.sum_congr rfl (fun i _ => a1 i), Finset.sum_add_distrib, a2, a3]
      ring
    have hvk : (2 * S - ((r : ℝ) + 1)) ≤ ((r : ℝ) + 1) * v k0 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)).mp hv
      linarith
    apply E_step (r : ℝ) S _ (by exact_mod_cast hr1) hRS
    nlinarith

end OMA.W253627

theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  intro n m hm hmn A hrow hcol
  let σ : Fin n → Fin n := fun i => (Equiv.ofBijective (A i) (hrow i)).symm ⟨0, by omega⟩
  have hσ : ∀ i, A i (σ i) = ⟨0, by omega⟩ := fun i =>
    (Equiv.ofBijective (A i) (hrow i)).apply_symm_apply _
  have σinj : Function.Injective σ := by
    intro i i' h
    apply (hcol (σ i)).1
    simp only
    rw [hσ i, h, hσ i']
  let B : Fin n → Fin n → ℝ := fun i i' => ((A i (σ i')).val : ℝ) + 1
  have hdiag : ∀ k, B k k = 1 := fun k => by simp [B, hσ k]
  have hrowB : ∀ i, ∑ j, B i j = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro i
    have e1 : ∑ j, B i j = ∑ j, (((A i j).val : ℝ) + 1) :=
      Equiv.sum_comp (Equiv.ofBijective σ σinj.bijective_of_finite) (fun j => ((A i j).val : ℝ) + 1)
    rw [e1]
    have e2 := Equiv.sum_comp (Equiv.ofBijective (A i) (hrow i)) (fun v : Fin n => ((v.val : ℝ) + 1))
    simp only [Equiv.ofBijective_apply] at e2
    rw [e2]
    exact OMA.W253627.sum_fin_succ n
  obtain ⟨R, hRc, hRS⟩ := OMA.W253627.key n B hdiag hrowB (n - m) (by omega)
  rw [show n - (n - m) = m by omega] at hRc hRS
  refine ⟨R, R.image σ, hRc, by rw [Finset.card_image_of_injective _ σinj, hRc], ?_⟩
  have hsum : ∑ i ∈ R, ∑ j ∈ R.image σ, (((A i j).val : ℝ) + 1) = ∑ i ∈ R, ∑ j ∈ R, B i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (fun x _ y _ h => σinj h)]
  rw [hsum]
  refine le_trans hRS ?_
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
  have hd : (m : ℝ) ^ 2 * ((n : ℝ) + 1) / 2 - (m : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 / (2 * ((n : ℝ) - 1))
      - ((m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 2) / 2)
      = (m : ℝ) * ((n : ℝ) - (m : ℝ)) * ((m : ℝ) - 1) / (2 * ((n : ℝ) - 1)) := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hnn : 0 ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) * ((m : ℝ) - 1) / (2 * ((n : ℝ) - 1)) := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · linarith
  linarith

