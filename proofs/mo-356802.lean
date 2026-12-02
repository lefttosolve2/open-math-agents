import OMAStatements.S_mo_356802
import Mathlib

namespace OMA.S_mo_356802.Sol
open Finset

noncomputable def w (a a0 : ℕ) : ℝ := if a = a0 then 1 else 1 / ((a:ℝ) - a0) ^ 2

lemma basel (n : ℕ) : ∑ k ∈ range n, 1 / ((k:ℝ) + 1) ^ 2 ≤ 2 - 2 / ((n:ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have h1 : 1 / ((n:ℝ) + 1) ^ 2 ≤ 2 / ((n:ℝ) + 1) - 2 / ((n:ℝ) + 1 + 1) := by
      have : 2 / ((n:ℝ) + 1) - 2 / ((n:ℝ) + 1 + 1) = 2 / (((n:ℝ) + 1) * ((n:ℝ) + 1 + 1)) := by
        field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma oneD (m a0 : ℕ) (h : a0 < m) : ∑ a ∈ range m, w a a0 ≤ 5 := by
  rw [← Finset.sum_range_add_sum_Ico _ h.le, Finset.sum_eq_sum_Ico_succ_bot h]
  have h1 : ∑ a ∈ range a0, w a a0 ≤ 2 := by
    have : ∑ a ∈ range a0, w a a0 = ∑ k ∈ range a0, 1 / ((k:ℝ) + 1) ^ 2 := by
      refine (Finset.sum_range_reflect (fun a => w a a0) a0).symm.trans ?_
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hc : ((a0 - 1 - j : ℕ) : ℝ) = (a0:ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      simp only [w]
      rw [if_neg (by omega), hc, show ((a0:ℝ) - 1 - j - a0) = -((j:ℝ) + 1) by ring, neg_sq]
    rw [this]
    have := basel a0
    have : 0 ≤ 2 / ((a0:ℝ) + 1) := by positivity
    linarith
  have h2 : ∑ a ∈ Ico (a0+1) m, w a a0 ≤ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have : ∑ k ∈ range (m - (a0+1)), w (a0 + 1 + k) a0
        = ∑ k ∈ range (m - (a0+1)), 1 / ((k:ℝ) + 1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [w]
      rw [if_neg (by omega)]
      push_cast
      rw [show ((a0:ℝ) + 1 + k - a0) = k + 1 by ring]
    rw [this]
    have := basel (m - (a0+1))
    have : 0 ≤ 2 / (((m - (a0+1) : ℕ) : ℝ) + 1) := by positivity
    linarith
  have h3 : w a0 a0 = 1 := by simp [w]
  linarith

noncomputable def D {m : ℕ} (p q : Fin m × Fin m) : ℝ :=
  (((p.1:ℕ):ℝ) - ((q.1:ℕ):ℝ)) ^ 2 + (((p.2:ℕ):ℝ) - ((q.2:ℕ):ℝ)) ^ 2

lemma termle {m : ℕ} (lam : ℝ) (hl : 0 < lam) (p q : Fin m × Fin m) :
    (if q ≠ p then (lam ^ 2 * D p q)⁻¹ else 0) ≤ (1 / lam ^ 2) * w q.1 p.1 := by
  have hw : 0 ≤ w q.1 p.1 := by
    unfold w; split_ifs <;> positivity
  by_cases hq : q = p
  · subst hq; simp only [ne_eq, not_true_eq_false, if_false]; positivity
  · rw [if_pos hq]
    have hD : (lam ^ 2 * D p q)⁻¹ = (1 / lam ^ 2) * (D p q)⁻¹ := by
      rw [mul_inv]; ring
    rw [hD]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases ha : (q.1:ℕ) = (p.1:ℕ)
    · have hb : (q.2:ℕ) ≠ (p.2:ℕ) := by
        intro hb; apply hq; exact Prod.ext (Fin.ext ha) (Fin.ext hb)
      have : 1 ≤ D p q := by
        unfold D
        rw [ha]
        rcases Nat.lt_or_gt_of_ne hb with h | h
        · have : ((q.2:ℕ):ℝ) + 1 ≤ ((p.2:ℕ):ℝ) := by exact_mod_cast h
          nlinarith
        · have : ((p.2:ℕ):ℝ) + 1 ≤ ((q.2:ℕ):ℝ) := by exact_mod_cast h
          nlinarith
      have h1 : (D p q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      unfold w; rw [if_pos ha]; exact h1
    · have hne : ((q.1:ℕ):ℝ) - ((p.1:ℕ):ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ha)
      have hpos : 0 < (((q.1:ℕ):ℝ) - ((p.1:ℕ):ℝ)) ^ 2 := by positivity
      have hle : (((q.1:ℕ):ℝ) - ((p.1:ℕ):ℝ)) ^ 2 ≤ D p q := by
        unfold D; nlinarith [sq_nonneg (((p.2:ℕ):ℝ) - ((q.2:ℕ):ℝ))]
      have := inv_anti₀ hpos hle
      unfold w; rw [if_neg ha, one_div]; exact this

lemma inner {m : ℕ} (lam : ℝ) (hl : 0 < lam) (p : Fin m × Fin m) :
    ∑ q : Fin m × Fin m, (if q ≠ p then (lam ^ 2 * D p q)⁻¹ else 0) ≤ 5 * m / lam ^ 2 := by
  calc _ ≤ ∑ q : Fin m × Fin m, (1 / lam ^ 2) * w q.1 p.1 :=
        Finset.sum_le_sum (fun q _ => termle lam hl p q)
    _ = (1 / lam ^ 2) * (m * ∑ a ∈ range m, w a p.1) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => w a p.1) m]
    _ ≤ 5 * m / lam ^ 2 := by
        have := oneD m p.1 p.1.2
        have hm : (0:ℝ) ≤ m := by positivity
        have : (m:ℝ) * ∑ a ∈ range m, w a p.1 ≤ m * 5 := mul_le_mul_of_nonneg_left this hm
        have h2 : 0 ≤ 1 / lam ^ 2 := by positivity
        calc _ ≤ (1 / lam ^ 2) * (m * 5) := mul_le_mul_of_nonneg_left this h2
          _ = _ := by ring


noncomputable def y {m : ℕ} (lam : ℝ) (p : Fin m × Fin m) : EuclideanSpace ℝ (Fin 2) :=
  !₂[lam * ((p.1:ℕ):ℝ), lam * ((p.2:ℕ):ℝ)]

lemma ynorm {m : ℕ} (lam : ℝ) (p : Fin m × Fin m) :
    ‖y lam p‖ ^ 2 = lam ^ 2 * ((((p.1:ℕ):ℝ)) ^ 2 + (((p.2:ℕ):ℝ)) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [y, Fin.sum_univ_two, sq_abs]
  try ring

lemma ydist {m : ℕ} (lam : ℝ) (p q : Fin m × Fin m) :
    ‖y lam p - y lam q‖ ^ 2 = lam ^ 2 * D p q := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [y, D, Fin.sum_univ_two, sq_abs]
  try ring

lemma Dpos {m : ℕ} {p q : Fin m × Fin m} (h : p ≠ q) : 0 < D p q := by
  by_contra hD
  have h0 : D p q = 0 := le_antisymm (not_lt.1 hD) (by unfold D; positivity)
  unfold D at h0
  have h1 : (((p.1:ℕ):ℝ) - ((q.1:ℕ):ℝ)) ^ 2 = 0 := by nlinarith [sq_nonneg (((p.1:ℕ):ℝ) - ((q.1:ℕ):ℝ)), sq_nonneg (((p.2:ℕ):ℝ) - ((q.2:ℕ):ℝ))]
  have h2 : (((p.2:ℕ):ℝ) - ((q.2:ℕ):ℝ)) ^ 2 = 0 := by nlinarith [sq_nonneg (((p.1:ℕ):ℝ) - ((q.1:ℕ):ℝ)), sq_nonneg (((p.2:ℕ):ℝ) - ((q.2:ℕ):ℝ))]
  have h1' := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have h2' := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h2)
  apply h
  exact Prod.ext (Fin.ext (by exact_mod_cast h1')) (Fin.ext (by exact_mod_cast h2'))

end OMA.S_mo_356802.Sol

open OMA.S_mo_356802.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, H⟩
  set m : ℕ := max (N₀ + 1) (⌈10 / c ^ 2⌉₊ + 1) with hmdef
  have hm1 : N₀ < m := by omega
  have hm2 : 10 / c ^ 2 < (m:ℝ) := by
    have h1 : (⌈10 / c ^ 2⌉₊ + 1 : ℕ) ≤ m := le_max_right _ _
    have h2 := Nat.le_ceil (10 / c ^ 2)
    have h3 : ((⌈10 / c ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hmpos : (0:ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  set lam : ℝ := Real.sqrt (5 / m) with hlam
  have hl2 : lam ^ 2 = 5 / m := Real.sq_sqrt (by positivity)
  have hl : 0 < lam := Real.sqrt_pos.2 (by positivity)
  let e : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  let x : Fin (m * m) → EuclideanSpace ℝ (Fin 2) := fun i => y lam (e.symm i)
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hne' : e.symm i ≠ e.symm j := fun h => hne (e.symm.injective h)
    have h1 : ‖x i - x j‖ ^ 2 = lam ^ 2 * D (e.symm i) (e.symm j) := ydist lam _ _
    have h0 : ‖x i - x j‖ ^ 2 = 0 := by rw [hij, sub_self, norm_zero]; norm_num
    have := Dpos hne'
    have : 0 < lam ^ 2 * D (e.symm i) (e.symm j) := by positivity
    linarith
  have hs : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
      = ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, (if q ≠ p then (lam ^ 2 * D p q)⁻¹ else 0) := by
    simp only [Finset.sum_filter]
    refine Fintype.sum_equiv e.symm _ _ (fun i => Fintype.sum_equiv e.symm _ _ (fun j => ?_))
    simp only [x, ydist, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have hF : OMA.S_mo_356802.F x ≤ 1 := by
    unfold OMA.S_mo_356802.F
    rw [hs]
    have hb : ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, (if q ≠ p then (lam ^ 2 * D p q)⁻¹ else 0)
        ≤ ∑ p : Fin m × Fin m, 5 * (m:ℝ) / lam ^ 2 :=
      Finset.sum_le_sum (fun p _ => inner lam hl p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hb
    have hc2 : ((m * m : ℕ) : ℝ) ^ 2 = (m:ℝ) ^ 4 := by push_cast; ring
    have hc3 : ((m:ℝ) * m) * (5 * m / lam ^ 2) = (m:ℝ) ^ 4 := by
      rw [hl2]; field_simp
    rw [hc2]
    push_cast at hb
    have hm4 : (0:ℝ) < (m:ℝ) ^ 4 := by positivity
    calc 1 / (m:ℝ) ^ 4 * _ ≤ 1 / (m:ℝ) ^ 4 * ((m:ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 1 := by field_simp
  have hmain := H (m * m) (by nlinarith) x hinj hF
  unfold OMA.S_mo_356802.confNorm at hmain
  have hsum : ∑ i, ‖x i‖ ^ 2 = ∑ p : Fin m × Fin m, lam ^ 2 * ((((p.1:ℕ):ℝ)) ^ 2 + (((p.2:ℕ):ℝ)) ^ 2) := by
    rw [← Equiv.sum_comp e.symm (fun p : Fin m × Fin m => lam ^ 2 * ((((p.1:ℕ):ℝ)) ^ 2 + (((p.2:ℕ):ℝ)) ^ 2))]
    exact Finset.sum_congr rfl (fun i _ => ynorm lam _)
  have hS : ∑ i, ‖x i‖ ^ 2 ≤ 10 * (m:ℝ) ^ 3 := by
    rw [hsum]
    have hp : ∀ p : Fin m × Fin m, lam ^ 2 * ((((p.1:ℕ):ℝ)) ^ 2 + (((p.2:ℕ):ℝ)) ^ 2) ≤ lam ^ 2 * (2 * (m:ℝ) ^ 2) := by
      intro p
      have a1 : ((p.1:ℕ):ℝ) ≤ m := by exact_mod_cast p.1.2.le
      have a2 : ((p.2:ℕ):ℝ) ≤ m := by exact_mod_cast p.2.2.le
      have b1 : (0:ℝ) ≤ ((p.1:ℕ):ℝ) := by positivity
      have b2 : (0:ℝ) ≤ ((p.2:ℕ):ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    calc _ ≤ ∑ p : Fin m × Fin m, lam ^ 2 * (2 * (m:ℝ) ^ 2) := Finset.sum_le_sum (fun p _ => hp p)
      _ = 10 * (m:ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        rw [hl2]; push_cast; field_simp; ring
  have hsq : (c * ((m * m : ℕ) : ℝ)) ^ 2 ≤ 10 * (m:ℝ) ^ 3 := by
    have h0 : 0 ≤ c * ((m * m : ℕ) : ℝ) := by positivity
    have := pow_le_pow_left₀ h0 hmain 2
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  push_cast at hsq
  have h10 : 10 < c ^ 2 * m := by
    rw [div_lt_iff₀ (by positivity)] at hm2
    linarith
  have h3 : 0 < (m:ℝ) ^ 3 := by positivity
  have : 0 < (c ^ 2 * m - 10) * (m:ℝ) ^ 3 := mul_pos (by linarith) h3
  nlinarith
