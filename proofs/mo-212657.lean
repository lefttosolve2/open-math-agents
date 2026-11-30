import OMAStatements.S_mo_212657
import Mathlib

/-!
# MO 212657: resistance distances determine the weights of a complete bipartite graph

AI-assisted (Claude). Credit @timlantin. Statement by @FarzanAhmedHossain.
Source: MathOverflow question 212657.

Proof: if a side is empty the weight matrices are empty. Otherwise
`M = L + J/n` is invertible: `M x = 0` forces `∑ x = 0` (column sums of `L`
vanish), hence `L x = 0`, hence `xᵀ L x = ∑ S i j (x i - y j)² = 0`, so `x`
is constant and therefore zero. Since `M 1 = 1`, the rows of
`L† = M⁻¹ - J/n` sum to zero. For `D = L†(S) - L†(S')` the hypothesis says
`D u u + D v v - 2 D u v = 0`; summing over `v` and then over `u` gives
`tr D = 0`, then `D u u = 0`, then `D = 0`. So `M⁻¹ = M'⁻¹`, `M = M'`,
`L = L'`, and the off-diagonal block gives `S = S'`.
-/

namespace OMA.P212657

open OMA.S_mo_212657 Matrix

variable {n1 n2 : ℕ}

theorem lap_mulVec_inl (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ)
    (i : Fin n1) :
    (lap S *ᵥ v) (Sum.inl i) = ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
    Finset.sum_mul]
  try ring

theorem lap_mulVec_inr (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ)
    (j : Fin n2) :
    (lap S *ᵥ v) (Sum.inr j) = ∑ i, S i j * (v (Sum.inr j) - v (Sum.inl i)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
    Finset.sum_mul]
  try ring

theorem J_mulVec (v : Fin n1 ⊕ Fin n2 → ℝ) (u : Fin n1 ⊕ Fin n2) :
    (J n1 n2 *ᵥ v) u = ∑ w, v w := by
  simp [OMA.S_mo_212657.J, Matrix.mulVec, dotProduct]

theorem M_mulVec (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ)
    (u : Fin n1 ⊕ Fin n2) :
    ((lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2) *ᵥ v) u
      = (lap S *ᵥ v) u + (1 / (n1 + n2 : ℝ)) * ∑ w, v w := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, J_mulVec]

theorem sum_lap_mulVec (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, (lap S *ᵥ v) u = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_mulVec_inl, lap_mulVec_inr]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n2)))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  ring

theorem quad_form (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, v u * (lap S *ᵥ v) u
      = ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_mulVec_inl, lap_mulVec_inr, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n2)))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem card_real : ((Fintype.card (Fin n1 ⊕ Fin n2) : ℕ) : ℝ) = (n1 + n2 : ℝ) := by
  simp

theorem det_ne_zero (h1 : 0 < n1) (h2 : 0 < n2) (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) :
    (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnpos : (0 : ℝ) < (n1 + n2 : ℝ) := by
    have : (0 : ℝ) < n1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ n2 := by positivity
    linarith
  have key : ∀ u, (lap S *ᵥ v) u + (1 / (n1 + n2 : ℝ)) * ∑ w, v w = 0 := by
    intro u
    rw [← M_mulVec, hMv]
    rfl
  have hsum : ∑ w, v w = 0 := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n1 ⊕ Fin n2)) = Finset.univ)
      (fun u _ => key u)
    rw [Finset.sum_add_distrib, sum_lap_mulVec, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_real, Finset.sum_const_zero, zero_add] at h
    have h' : (n1 + n2 : ℝ) * (1 / (n1 + n2 : ℝ)) = 1 := by
      field_simp
    rw [← mul_assoc, h', one_mul] at h
    exact h
  have hL : ∀ u, (lap S *ᵥ v) u = 0 := by
    intro u
    have := key u
    rw [hsum, mul_zero, add_zero] at this
    exact this
  have hq : ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by
    rw [← quad_form]
    apply Finset.sum_eq_zero
    intro u _
    rw [hL u, mul_zero]
  have hnn : ∀ i j, 0 ≤ S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 := fun i j =>
    mul_nonneg (hS i j).le (sq_nonneg _)
  have heq : ∀ i j, v (Sum.inl i) = v (Sum.inr j) := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))).mp hq i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp hi j
      (Finset.mem_univ j)
    have hsq : (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hj with h | h
      · exact absurd h (hS i j).ne'
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
    linarith
  let i0 : Fin n1 := ⟨0, h1⟩
  let j0 : Fin n2 := ⟨0, h2⟩
  have hconst : ∀ u, v u = v (Sum.inr j0) := by
    intro u
    rcases u with i | j
    · exact heq i j0
    · rw [← heq i0 j, heq i0 j0]
  have hc : v (Sum.inr j0) = 0 := by
    have h := hsum
    rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_real] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hnpos.ne'
    · exact h
  apply hv
  funext u
  rw [hconst u, hc]
  rfl

theorem rowsum (h1 : 0 < n1) (h2 : 0 < n2) (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) (u : Fin n1 ⊕ Fin n2) :
    ∑ w, Ldag S u w = 0 := by
  have hnpos : (0 : ℝ) < (n1 + n2 : ℝ) := by
    have : (0 : ℝ) < n1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ n2 := by positivity
    linarith
  have hdet := det_ne_zero h1 h2 S hS
  set M := lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 with hM
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hM1 : M *ᵥ (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
    funext w
    rw [hM, M_mulVec]
    have h0 : (lap S *ᵥ fun _ => (1 : ℝ)) w = 0 := by
      rcases w with i | j
      · rw [lap_mulVec_inl]; simp
      · rw [lap_mulVec_inr]; simp
    rw [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_real, mul_one, zero_add]
    field_simp
  have hinv1 : M⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
    conv_lhs => rw [← hM1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  have hrow : ∑ w, M⁻¹ u w = 1 := by
    have := congrFun hinv1 u
    simpa [Matrix.mulVec, dotProduct] using this
  have hL : ∀ w, Ldag S u w = M⁻¹ u w - 1 / (n1 + n2 : ℝ) := by
    intro w
    simp [Ldag, hM, OMA.S_mo_212657.J]
  rw [Finset.sum_congr rfl (fun w _ => hL w), Finset.sum_sub_distrib, hrow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_real]
  field_simp
  ring

end OMA.P212657

open OMA.S_mo_212657 OMA.P212657 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hR
  rcases Nat.eq_zero_or_pos n1 with rfl | h1
  · ext i j
    exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with rfl | h2
  · ext i j
    exact j.elim0
  have hnpos : (0 : ℝ) < (n1 + n2 : ℝ) := by
    have : (0 : ℝ) < n1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ n2 := by positivity
    linarith
  have hD : ∀ u v, (Ldag S u u - Ldag S' u u) + (Ldag S v v - Ldag S' v v)
      - 2 * (Ldag S u v - Ldag S' u v) = 0 := by
    intro u v
    have := hR u v
    unfold resist at this
    linarith
  have hrow : ∀ u, ∑ w, (Ldag S u w - Ldag S' u w) = 0 := by
    intro u
    rw [Finset.sum_sub_distrib, rowsum h1 h2 S hS, rowsum h1 h2 S' hS', sub_zero]
  set T : ℝ := ∑ w, (Ldag S w w - Ldag S' w w) with hT
  have hsum1 : ∀ u, (n1 + n2 : ℝ) * (Ldag S u u - Ldag S' u u) + T = 0 := by
    intro u
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n1 ⊕ Fin n2)) = Finset.univ)
      (fun v _ => hD u v)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow u,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_real, Finset.sum_const_zero] at h
    linarith
  have hT0 : T = 0 := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n1 ⊕ Fin n2)) = Finset.univ)
      (fun u _ => hsum1 u)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hT, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_real, Finset.sum_const_zero] at h
    have h2T : (n1 + n2 : ℝ) * (2 * T) = 0 := by linarith
    rcases mul_eq_zero.mp h2T with h | h
    · exact absurd h hnpos.ne'
    · linarith
  have hdiag : ∀ u, Ldag S u u - Ldag S' u u = 0 := by
    intro u
    have h := hsum1 u
    rw [hT0, add_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hnpos.ne'
    · exact h
  have hLdag : Ldag S = Ldag S' := by
    ext u v
    have h := hD u v
    rw [hdiag u, hdiag v] at h
    linarith
  have hinv : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹
      = (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ := by
    unfold Ldag at hLdag
    exact sub_left_injective hLdag
  have hu : IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero h1 h2 S hS)
  have hu' : IsUnit (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2).det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero h1 h2 S' hS')
  have hMM : lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 = lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2 := by
    rw [← Matrix.nonsing_inv_nonsing_inv _ hu, hinv, Matrix.nonsing_inv_nonsing_inv _ hu']
  have hlap : lap S = lap S' := add_right_cancel hMM
  ext i j
  have h := congrFun (congrFun hlap (Sum.inl i)) (Sum.inr j)
  simpa [lap] using h
