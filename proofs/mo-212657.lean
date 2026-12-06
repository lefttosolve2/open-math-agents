import OMAStatements.S_mo_212657

open Matrix

namespace OMA.Aux_mo212657
open Matrix OMA.S_mo_212657

variable {n1 n2 : ℕ}

lemma quad (S : Matrix (Fin n1) (Fin n2) ℝ) (p : Fin n1 → ℝ) (q : Fin n2 → ℝ) :
    ∑ i, ∑ j, S i j * (p i - q j) ^ 2 =
      ∑ i, (∑ j, S i j) * p i * p i - 2 * ∑ i, p i * ∑ j, S i j * q j
        + ∑ j, (∑ i, S i j) * q j * q j := by
  have h1 : ∀ i j, S i j * (p i - q j) ^ 2 =
      S i j * p i * p i - 2 * (p i * (S i j * q j)) + S i j * q j * q j := by
    intro i j; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => S i j * q j * q j)]
  simp only [← Finset.sum_mul]

lemma det_ne (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (h1 : 0 < n1) (h2 : 0 < n2) :
    (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set c : ℝ := 1 / (n1 + n2 : ℝ) with hc
  set p : Fin n1 → ℝ := fun i => x (Sum.inl i) with hp
  set q : Fin n2 → ℝ := fun j => x (Sum.inr j) with hq
  set s : ℝ := ∑ i, p i + ∑ j, q j with hs
  have hx' : x = Sum.elim p q := by ext v; rcases v with i | j <;> rfl
  have hJ : OMA.S_mo_212657.J n1 n2 *ᵥ x = fun _ => s := by
    ext u; simp [Matrix.mulVec, dotProduct, OMA.S_mo_212657.J, Fintype.sum_sum_type, hs, hp, hq]
  have hL : lap S *ᵥ x = Sum.elim
      (fun i => (∑ j, S i j) * p i - ∑ j, S i j * q j)
      (fun j => - ∑ i, S i j * p i + (∑ i, S i j) * q j) := by
    rw [hx', lap, Matrix.fromBlocks_mulVec]
    ext v; rcases v with i | j
    · simp only [Pi.add_apply, Sum.elim_inl, Matrix.mulVec_diagonal, Matrix.neg_mulVec]
      simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]
    · simp only [Pi.add_apply, Sum.elim_inr, Matrix.mulVec_diagonal, Matrix.neg_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hM : (lap S *ᵥ x) + c • (OMA.S_mo_212657.J n1 n2 *ᵥ x) = 0 := by
    rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec]; exact hMx
  rw [hJ, hL] at hM
  have e1 : ∀ i, (∑ j, S i j) * p i - ∑ j, S i j * q j + c * s = 0 := by
    intro i
    have := congrFun hM (Sum.inl i)
    simpa using this
  have e2 : ∀ j, - ∑ i, S i j * p i + (∑ i, S i j) * q j + c * s = 0 := by
    intro j
    have := congrFun hM (Sum.inr j)
    simpa using this
  have hsum : ∑ i, p i * ((∑ j, S i j) * p i - ∑ j, S i j * q j + c * s)
      + ∑ j, q j * (- ∑ i, S i j * p i + (∑ i, S i j) * q j + c * s) = 0 := by
    simp [e1, e2]
  have hq2 : ∑ j, q j * ∑ i, S i j * p i = ∑ i, p i * ∑ j, S i j * q j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have ha : ∑ i, p i * ((∑ j, S i j) * p i - ∑ j, S i j * q j + c * s)
      = ∑ i, (∑ j, S i j) * p i * p i - ∑ i, p i * ∑ j, S i j * q j + c * s * ∑ i, p i := by
    have : ∀ i, p i * ((∑ j, S i j) * p i - ∑ j, S i j * q j + c * s)
        = (∑ j, S i j) * p i * p i - p i * ∑ j, S i j * q j + c * s * p i := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hb : ∑ j, q j * (- ∑ i, S i j * p i + (∑ i, S i j) * q j + c * s)
      = - ∑ i, p i * ∑ j, S i j * q j + ∑ j, (∑ i, S i j) * q j * q j + c * s * ∑ j, q j := by
    have : ∀ j, q j * (- ∑ i, S i j * p i + (∑ i, S i j) * q j + c * s)
        = -(q j * ∑ i, S i j * p i) + (∑ i, S i j) * q j * q j + c * s * q j := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hq2]
  have key : ∑ i, ∑ j, S i j * (p i - q j) ^ 2 + c * s ^ 2 = 0 := by
    rw [quad]
    have hc0 : c * s ^ 2 = c * s * ∑ i, p i + c * s * ∑ j, q j := by rw [hs]; ring
    rw [ha, hb] at hsum
    linarith
  have cpos : 0 < c := by rw [hc]; positivity
  have nn : ∀ i j, 0 ≤ S i j * (p i - q j) ^ 2 := fun i j => by
    have := hS i j; positivity
  have hA : 0 ≤ ∑ i, ∑ j, S i j * (p i - q j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j
  have hs0 : s = 0 := by
    have : c * s ^ 2 = 0 := by nlinarith [sq_nonneg s]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h cpos.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have hA0 : ∑ i, ∑ j, S i j * (p i - q j) ^ 2 = 0 := by rw [hs0] at key; linarith
  have hpq : ∀ i j, p i = q j := by
    intro i j
    have h0 : ∀ i ∈ Finset.univ, ∑ j, S i j * (p i - q j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j).mp hA0
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn i j).mp (h0 i (Finset.mem_univ _))
      j (Finset.mem_univ _)
    have := hS i j
    have h4 : (p i - q j) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h this.ne'
      · exact h
    have := pow_eq_zero_iff (by norm_num) |>.mp h4
    linarith
  set i0 : Fin n1 := ⟨0, h1⟩
  set j0 : Fin n2 := ⟨0, h2⟩
  set t := q j0
  have hpt : ∀ i, p i = t := fun i => hpq i j0
  have hqt : ∀ j, q j = t := fun j => by rw [← hpq i0 j, hpt i0]
  have : s = (n1 + n2 : ℝ) * t := by
    rw [hs]; simp [hpt, hqt]; ring
  have hn : (0:ℝ) < n1 + n2 := by
    have : (0:ℝ) < n1 := by exact_mod_cast h1
    positivity
  have ht : t = 0 := by
    rw [hs0] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hn.ne'
    · exact h
  apply hx
  ext v
  rcases v with i | j
  · simpa [hp, ht] using hpt i
  · simpa [hq, ht] using hqt j

lemma alg {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → ι → ℝ)
    (h1 : ∀ u v, 2 * B u v = B u u + B v v) (h2 : ∀ u, ∑ v, B u v = 0) :
    ∀ u v, B u v = 0 := by
  set T := ∑ v, B v v with hT
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h3 : ∀ u, (Fintype.card ι : ℝ) * B u u + T = 0 := by
    intro u
    have : ∑ v, 2 * B u v = ∑ v, (B u u + B v v) := Finset.sum_congr rfl fun v _ => h1 u v
    rw [← Finset.mul_sum, h2 u, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith [hT]
  have h4 : (Fintype.card ι : ℝ) * T + (Fintype.card ι : ℝ) * T = 0 := by
    have : ∑ u, ((Fintype.card ι : ℝ) * B u u + T) = 0 := Finset.sum_eq_zero fun u _ => h3 u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith [hT]
  have hT0 : T = 0 := by
    have : (Fintype.card ι : ℝ) * (2 * T) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hcard.ne'
    · linarith
  have hd : ∀ u, B u u = 0 := by
    intro u
    have := h3 u
    rw [hT0] at this
    rcases mul_eq_zero.mp (by linarith : (Fintype.card ι : ℝ) * B u u = 0) with h | h
    · exact absurd h hcard.ne'
    · exact h
  intro u v
  have := h1 u v
  rw [hd u, hd v] at this
  linarith

lemma resist_eq (S : Matrix (Fin n1) (Fin n2) ℝ) (u v : Fin n1 ⊕ Fin n2) :
    resist S u v = (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ u u
      + (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ v v
      - 2 * (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ u v := by
  simp [resist, Ldag, OMA.S_mo_212657.J]
  ring

lemma inv_one (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (h1 : 0 < n1) (h2 : 0 < n2) :
    ∀ u, ∑ v, (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ u v = 1 := by
  set M := lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 with hM
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne S hS h1 h2)
  have hn : (0:ℝ) < n1 + n2 := by
    have : (0:ℝ) < n1 := by exact_mod_cast h1
    positivity
  have hL : lap S *ᵥ (fun _ => (1:ℝ)) = 0 := by
    ext v; rcases v with i | j
    · simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]
    · simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]
  have hJ : OMA.S_mo_212657.J n1 n2 *ᵥ (fun _ => (1:ℝ)) = fun _ => (n1 + n2 : ℝ) := by
    ext u; simp [Matrix.mulVec, dotProduct, OMA.S_mo_212657.J, Fintype.sum_sum_type]
  have hM1 : M *ᵥ (fun _ => (1:ℝ)) = fun _ => 1 := by
    rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, hL, hJ]
    ext u; simp; field_simp
  intro u
  have := congrFun (congrArg (fun w => M⁻¹ *ᵥ w) hM1) u
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd, Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this.symm

end OMA.Aux_mo212657

open Matrix OMA.S_mo_212657

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' h
  rcases Nat.eq_zero_or_pos n1 with rfl | h1
  · ext i; exact Fin.elim0 i
  rcases Nat.eq_zero_or_pos n2 with rfl | h2
  · ext i j; exact Fin.elim0 j
  have : Nonempty (Fin n1 ⊕ Fin n2) := ⟨Sum.inl ⟨0, h1⟩⟩
  have hu := OMA.Aux_mo212657.inv_one S hS h1 h2
  have hu' := OMA.Aux_mo212657.inv_one S' hS' h1 h2
  set M := lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 with hM
  set M' := lap S' + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 with hM'
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (OMA.Aux_mo212657.det_ne S hS h1 h2)
  have hd' : IsUnit M'.det := isUnit_iff_ne_zero.mpr (OMA.Aux_mo212657.det_ne S' hS' h1 h2)
  have hB := OMA.Aux_mo212657.alg (fun u v => M⁻¹ u v - M'⁻¹ u v)
    (by
      intro u v
      have := h u v
      rw [OMA.Aux_mo212657.resist_eq, OMA.Aux_mo212657.resist_eq] at this
      beta_reduce
      linarith)
    (by
      intro u
      simp only [Finset.sum_sub_distrib]
      rw [hu u, hu' u]; ring)
  have hAA : M⁻¹ = M'⁻¹ := by
    ext u v; have := hB u v; beta_reduce at this; linarith
  have hMM : M = M' := by
    rw [← Matrix.nonsing_inv_nonsing_inv M hd, hAA, Matrix.nonsing_inv_nonsing_inv M' hd']
  have hL : lap S = lap S' := add_right_cancel hMM
  ext i j
  have := congrFun (congrFun hL (Sum.inl i)) (Sum.inr j)
  simpa [lap] using this
