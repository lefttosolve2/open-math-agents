import OMAStatements.S_mo_248921
import Mathlib

theorem OMA.aux_l2_zero (n : ℕ) : OMA.S_mo_248921.l2 (0 : Fin n → ℝ) = 0 := by
  simp [OMA.S_mo_248921.l2]

theorem OMA.aux_cs (n : ℕ) (v : Fin n → ℝ) :
    OMA.S_mo_248921.l1 v ≤ Real.sqrt n * OMA.S_mo_248921.l2 v := by
  unfold OMA.S_mo_248921.l1 OMA.S_mo_248921.l2
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => |v i|)
  simpa [sq_abs] using h

theorem OMA.aux_l1_sub_const (n : ℕ) (a : Fin n → ℝ) (δ : ℝ)
    (hpos : ∀ i, 0 < a i) (hδa : ∀ i, δ ≤ a i) :
    OMA.S_mo_248921.l1 (a - fun _ => δ) = OMA.S_mo_248921.l1 a - n * δ := by
  unfold OMA.S_mo_248921.l1
  have h : ∀ i : Fin n, |(a - fun _ : Fin n => δ) i| = |a i| - δ := by
    intro i
    rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.2 (hδa i)), abs_of_pos (hpos i)]
  simp only [h]
  rw [Finset.sum_sub_distrib]
  simp

theorem OMA.aux_l2_const (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    OMA.S_mo_248921.l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
  unfold OMA.S_mo_248921.l2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t hanti hpos ht hopt
  obtain ⟨huv, hmin⟩ := hopt
  have hy : 0 ≤ OMA.S_mo_248921.l2 v := Real.sqrt_nonneg _
  have hA : OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v ≤ OMA.S_mo_248921.l1 a := by
    have h := hmin 0
    rw [OMA.aux_l2_zero, sub_zero] at h
    linarith
  have hB : OMA.S_mo_248921.l1 a
      ≤ OMA.S_mo_248921.l1 u + Real.sqrt n * OMA.S_mo_248921.l2 v := by
    have h1 : OMA.S_mo_248921.l1 a ≤ OMA.S_mo_248921.l1 u + OMA.S_mo_248921.l1 v := by
      rw [← huv]
      unfold OMA.S_mo_248921.l1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact abs_add_le _ _
    have h2 := OMA.aux_cs n v
    linarith
  have hA' : 0 ≤ OMA.S_mo_248921.l1 a
      - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v) := by linarith
  have hB' : OMA.S_mo_248921.l1 a - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v)
      ≤ (Real.sqrt n - t) * OMA.S_mo_248921.l2 v := by
    rw [sub_mul]
    linarith
  have hC : ∀ δ : ℝ, 0 ≤ δ → (∀ i, δ ≤ a i) →
      (Real.sqrt n - t) * (Real.sqrt n * δ)
        ≤ OMA.S_mo_248921.l1 a - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v) := by
    intro δ hδ hδa
    have h := hmin (fun _ => δ)
    rw [OMA.aux_l1_sub_const n a δ hpos hδa, OMA.aux_l2_const n δ hδ] at h
    have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hs2 : Real.sqrt n * (Real.sqrt n * δ) = n * δ := by rw [← mul_assoc, hs]
    rw [sub_mul, hs2]
    linarith
  have hD : Real.sqrt n < t →
      OMA.S_mo_248921.l1 u = OMA.S_mo_248921.l1 a ∧ OMA.S_mo_248921.l2 v = 0 := by
    intro hlt
    have hy0 : OMA.S_mo_248921.l2 v = 0 := by
      by_contra hne
      have hpos' : 0 < OMA.S_mo_248921.l2 v := lt_of_le_of_ne hy (Ne.symm hne)
      have hneg : (Real.sqrt n - t) * OMA.S_mo_248921.l2 v < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hpos'
      linarith
    refine ⟨?_, hy0⟩
    rw [hy0] at hA hB
    linarith
  intro x y η
  exact ⟨⟨hA', hB'⟩, hC, hD⟩
