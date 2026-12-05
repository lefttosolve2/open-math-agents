import OMAStatements.S_mo_126508
import Mathlib

/-!
The trace of the Jacobi matrix is the quadratic form of the Ricci tensor (reorder the sums).
The Ricci tensor is symmetric, so the quadratic form vanishes identically iff Ric = 0
(polarise with e_i + e_j). The scalar curvature is a sum of a symmetric array with zero
diagonal, hence twice its strictly upper part.
-/

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  intro n _ R h1 h2 h3 _
  have htr : ∀ v, Matrix.trace (OMA.S_mo_126508.Jac R v) =
      ∑ i, ∑ j, v i * v j * OMA.S_mo_126508.Ric R i j := by
    intro v
    simp only [Matrix.trace, Matrix.diag_apply, OMA.S_mo_126508.Jac, OMA.S_mo_126508.Ric,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hsym : ∀ i j, OMA.S_mo_126508.Ric R i j = OMA.S_mo_126508.Ric R j i := fun i j =>
    Finset.sum_congr rfl fun a _ => h3 a i a j
  have hB : ∀ i j, ∑ k, ∑ l, (Pi.single i (1 : ℝ) : Fin n → ℝ) k *
      (Pi.single j (1 : ℝ) : Fin n → ℝ) l * OMA.S_mo_126508.Ric R k l =
      OMA.S_mo_126508.Ric R i j := by
    intro i j
    rw [Fintype.sum_eq_single i (fun k hk => by rw [Pi.single_eq_of_ne hk]; simp)]
    rw [Fintype.sum_eq_single j (fun l hl => by rw [Pi.single_eq_of_ne hl, mul_zero, zero_mul])]
    rw [Pi.single_eq_same, Pi.single_eq_same, one_mul, one_mul]
  have hexp : ∀ v w : Fin n → ℝ,
      ∑ k, ∑ l, (v + w) k * (v + w) l * OMA.S_mo_126508.Ric R k l =
      ∑ k, ∑ l, v k * v l * OMA.S_mo_126508.Ric R k l +
        ∑ k, ∑ l, v k * w l * OMA.S_mo_126508.Ric R k l +
        (∑ k, ∑ l, w k * v l * OMA.S_mo_126508.Ric R k l +
          ∑ k, ∑ l, w k * w l * OMA.S_mo_126508.Ric R k l) := by
    intro v w
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.add_apply, Pi.add_apply]
    ring
  have hT0 : ∀ i, R i i i i = 0 := fun i => by linarith [h1 i i i i]
  have hTs : ∀ i a, R a i a i = R i a i a := by
    intro i a
    rw [h1 a i a i, h2 i a a i, neg_neg]
  have split : ∀ i a, R a i a i =
      (if i < a then R i a i a else 0) + (if a < i then R a i a i else 0) := by
    intro i a
    rcases lt_trichotomy i a with h | rfl | h
    · rw [if_pos h, if_neg (lt_asymm h), add_zero, hTs]
    · rw [if_neg (lt_irrefl _), add_zero, hT0]
    · rw [if_neg (lt_asymm h), if_pos h, zero_add]
  refine ⟨⟨fun h v => ?_, fun h i j => ?_⟩, htr, fun _ => rfl, ?_⟩
  · rw [htr]
    simp [h]
  · have hQ : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * v j * OMA.S_mo_126508.Ric R i j = 0 :=
      fun v => (htr v).symm.trans (h v)
    have h0 := hQ ((Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j 1)
    rw [hexp, hB, hB, hB, hB] at h0
    have hi := hQ (Pi.single i (1 : ℝ))
    rw [hB] at hi
    have hj := hQ (Pi.single j (1 : ℝ))
    rw [hB] at hj
    linarith [hsym i j]
  · calc ∑ i, OMA.S_mo_126508.Ric R i i
        = ∑ i, ∑ a, ((if i < a then R i a i a else 0) + (if a < i then R a i a i else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => split i a
      _ = ∑ i, ∑ a, (if i < a then R i a i a else 0) +
          ∑ i, ∑ a, (if a < i then R a i a i else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ i, ∑ a, (if i < a then R i a i a else 0) +
          ∑ i, ∑ a, (if i < a then R i a i a else 0) := by
          congr 1
          exact Finset.sum_comm
      _ = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j i j := by
          rw [two_mul]
          simp only [Finset.sum_filter]
