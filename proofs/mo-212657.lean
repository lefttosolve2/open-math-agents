import OMAStatements.S_mo_212657

namespace OMA.X_mo_212657
open Matrix OMA.S_mo_212657

theorem lap_inl {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (i : Fin n1) : (lap S *ᵥ x) (Sum.inl i) =
      (∑ j, S i j) * x (Sum.inl i) - ∑ j, S i j * x (Sum.inr j) := by
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal,
    sub_eq_add_neg, Finset.sum_neg_distrib]

theorem lap_inr {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (j : Fin n2) : (lap S *ᵥ x) (Sum.inr j) =
      (∑ i, S i j) * x (Sum.inr j) - ∑ i, S i j * x (Sum.inl i) := by
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal,
    sub_eq_add_neg, Finset.sum_neg_distrib, add_comm]

theorem quad {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) :
    x ⬝ᵥ (lap S *ᵥ x) = ∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [lap_inl, lap_inr]
  simp only [mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n2)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n2))) (t := (Finset.univ : Finset (Fin n1)))
    (f := fun y x_1 => x (Sum.inr y) * (S x_1 y * x (Sum.inl x_1)))]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem J_mulVec {n1 n2 : ℕ} (x : Fin n1 ⊕ Fin n2 → ℝ) (u : Fin n1 ⊕ Fin n2) :
    (OMA.S_mo_212657.J n1 n2 *ᵥ x) u = ∑ v, x v := by
  simp [OMA.S_mo_212657.J, Matrix.mulVec, dotProduct]

theorem centered {N : Type*} [Fintype N] [Nonempty N] (D : Matrix N N ℝ)
    (hrow : ∀ u, ∑ v, D u v = 0) (hr : ∀ u v, D u u + D v v - 2 * D u v = 0) : D = 0 := by
  have hc : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ u, (Fintype.card N : ℝ) * D u u + ∑ v, D v v = 0 := by
    intro u
    have := Finset.sum_eq_zero (s := Finset.univ) (fun v _ => hr u v)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow u] at this
    simpa using this
  have ht : ∑ v, D v v = 0 := by
    have := Finset.sum_eq_zero (s := Finset.univ) (fun u _ => h1 u)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  have hd : ∀ u, D u u = 0 := by
    intro u; have := h1 u; rw [ht] at this
    rcases mul_eq_zero.1 (by linarith : (Fintype.card N : ℝ) * D u u = 0) with h | h
    · linarith
    · exact h
  ext u v
  have := hr u v; rw [hd u, hd v] at this
  simp; linarith

theorem key {n1 n2 : ℕ} (h1 : 0 < n1) (h2 : 0 < n2) (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) :
    IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2).det ∧
      ∀ u, ∑ v, Ldag S u v = 0 := by
  have hn : (0 : ℝ) < n1 + n2 := by positivity
  set A := lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 with hA
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    have hq : v ⬝ᵥ (A *ᵥ v) = 0 := by rw [hv]; simp
    rw [hA, Matrix.add_mulVec, dotProduct_add, quad, Matrix.smul_mulVec, dotProduct_smul] at hq
    have hJ : v ⬝ᵥ (OMA.S_mo_212657.J n1 n2 *ᵥ v) = (∑ u, v u) ^ 2 := by
      simp only [dotProduct, J_mulVec, ← Finset.sum_mul]; ring
    rw [hJ, smul_eq_mul] at hq
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n1)), 0 ≤ ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hS i j).le (sq_nonneg _)
    have hs1 : 0 ≤ ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 := Finset.sum_nonneg hnn
    have hs2 : 0 ≤ 1 / (n1 + n2 : ℝ) * (∑ u, v u) ^ 2 := by positivity
    have e1 : ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by linarith
    have e2 : (∑ u, v u) = 0 := by
      have : 1 / (n1 + n2 : ℝ) * (∑ u, v u) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have eq : ∀ i j, v (Sum.inl i) = v (Sum.inr j) := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 e1 i (Finset.mem_univ _)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hS i j).le (sq_nonneg _))).1 hi j (Finset.mem_univ _)
      rcases mul_eq_zero.1 hij with h | h
      · exact absurd h (hS i j).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linarith
    set c := v (Sum.inr ⟨0, h2⟩)
    have hc : ∀ u, v u = c := by
      rintro (i | j)
      · exact eq i _
      · rw [← eq ⟨0, h1⟩ j, eq ⟨0, h1⟩ ⟨0, h2⟩]
    have : (∑ u, v u) = (n1 + n2 : ℝ) * c := by
      simp [hc, Fintype.card_sum]
    rw [this] at e2
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · linarith
      · exact h
    exact hv0 (funext fun u => by rw [hc u, hc0]; rfl)
  refine ⟨hdet, ?_⟩
  have hA1 : A *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext u
    rw [hA, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, J_mulVec]
    rcases u with i | j
    · rw [lap_inl]; simp [Fintype.card_sum]; field_simp
    · rw [lap_inr]; simp [Fintype.card_sum]; field_simp
  have hinv : A⁻¹ *ᵥ (fun _ => 1) = fun _ => 1 := by
    conv_lhs => rw [← hA1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  intro u
  have : (Ldag S *ᵥ (fun _ => 1)) u = 0 := by
    rw [Ldag, ← hA, Matrix.sub_mulVec, Pi.sub_apply, hinv, Matrix.smul_mulVec, Pi.smul_apply,
      J_mulVec]
    simp [Fintype.card_sum]; field_simp; ring
  simpa [Matrix.mulVec, dotProduct] using this

end OMA.X_mo_212657

open OMA.X_mo_212657 in
theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hr
  rcases Nat.eq_zero_or_pos n1 with h1 | h1
  · subst h1; ext i; exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with h2 | h2
  · subst h2; ext i j; exact j.elim0
  obtain ⟨hu, hc⟩ := key h1 h2 S hS
  obtain ⟨hu', hc'⟩ := key h1 h2 S' hS'
  haveI : Nonempty (Fin n1 ⊕ Fin n2) := ⟨Sum.inl ⟨0, h1⟩⟩
  have hD := centered (OMA.S_mo_212657.Ldag S - OMA.S_mo_212657.Ldag S')
    (fun u => by simp [Matrix.sub_apply, Finset.sum_sub_distrib, hc u, hc' u])
    (fun u v => by
      have := hr u v
      simp only [OMA.S_mo_212657.resist] at this
      simp only [Matrix.sub_apply]; linarith)
  have hL : OMA.S_mo_212657.Ldag S = OMA.S_mo_212657.Ldag S' := sub_eq_zero.1 hD
  simp only [OMA.S_mo_212657.Ldag, sub_left_inj] at hL
  have hA := congrArg (·⁻¹) hL
  simp only [Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.nonsing_inv_nonsing_inv _ hu',
    add_left_inj] at hA
  ext i j
  have := congrFun (congrFun hA (Sum.inl i)) (Sum.inr j)
  simpa [OMA.S_mo_212657.lap] using this
