import OMAStatements.S_mo_356802
import Mathlib

namespace OMA.X_mo_356802

open Finset

noncomputable def g (u : ℝ) : ℝ := if u = 0 then 1 else 1 / |u|

theorem g_nonneg (u : ℝ) : 0 ≤ g u := by
  unfold g; split_ifs <;> positivity

theorem key (u v : ℝ) (hu : u = 0 ∨ 1 ≤ |u|) (hv : v = 0 ∨ 1 ≤ |v|) (h : ¬(u = 0 ∧ v = 0)) :
    (u ^ 2 + v ^ 2)⁻¹ ≤ g u * g v := by
  unfold g
  rcases hu with hu | hu
  · have hv' : v ≠ 0 := fun hv0 => h ⟨hu, hv0⟩
    rcases hv with hv | hv
    · exact absurd hv hv'
    rw [if_pos hu, if_neg hv', hu, one_mul]
    have : |v| ≤ v ^ 2 := by
      rw [← sq_abs]; nlinarith
    rw [one_div]
    apply inv_anti₀ (by positivity)
    linarith [sq_nonneg (0 : ℝ)]
  · have hu' : u ≠ 0 := by intro h0; rw [h0, abs_zero] at hu; linarith
    rcases hv with hv | hv
    · rw [if_neg hu', if_pos hv, hv, mul_one]
      have : |u| ≤ u ^ 2 := by
        rw [← sq_abs]; nlinarith
      rw [one_div]
      apply inv_anti₀ (by positivity)
      linarith [sq_nonneg (0 : ℝ)]
    · have hv' : v ≠ 0 := by intro h0; rw [h0, abs_zero] at hv; linarith
      rw [if_neg hu', if_neg hv', div_mul_div_comm, one_mul, one_div]
      apply inv_anti₀ (by positivity)
      have h1 : |u| * |v| ≤ |u| ^ 2 + |v| ^ 2 := by nlinarith [sq_nonneg (|u| - |v|)]
      rw [sq_abs, sq_abs] at h1
      exact h1

theorem nat_diff (a a' : ℕ) : ((a : ℝ) - a' = 0) ∨ 1 ≤ |(a : ℝ) - a'| := by
  rcases lt_trichotomy a a' with h | h | h
  · right
    have h1 : (a : ℝ) + 1 ≤ a' := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · left; rw [h]; ring
  · right
    have h1 : (a' : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def hr (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j : ℝ) + 1)

theorem hr_mono {n m : ℕ} (h : n ≤ m) : hr n ≤ hr m := by
  unfold hr
  apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h)
  intro i _ _; positivity

theorem hr_eq (n : ℕ) : hr n = (harmonic n : ℝ) := by
  simp [hr, harmonic]

theorem row (m a : ℕ) (ha : a < m) :
    ∑ a' ∈ range m, g ((a : ℝ) - a') ≤ 1 + 2 * hr m := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a) ha.le, sum_eq_sum_Ico_succ_bot ha]
  have hL : ∑ a' ∈ Ico 0 a, g ((a : ℝ) - a') = hr a := by
    rw [← range_eq_Ico, hr, ← sum_range_reflect (fun j : ℕ => 1 / ((j : ℝ) + 1)) a]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hne : (a : ℝ) - j ≠ 0 := by
      have : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj'
      linarith
    have hpos : 0 ≤ (a : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj'
      linarith
    simp only [g, if_neg hne, abs_of_nonneg hpos]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hR : ∑ a' ∈ Ico (a + 1) m, g ((a : ℝ) - a') = hr (m - (a + 1)) := by
    rw [sum_Ico_eq_sum_range, hr]
    refine sum_congr rfl fun k _ => ?_
    have hne : (a : ℝ) - ((a + 1 + k : ℕ) : ℝ) ≠ 0 := by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    simp only [g, if_neg hne]
    push_cast
    rw [show (a : ℝ) - (a + 1 + k) = -((k : ℝ) + 1) by ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [hL, hR]
  have h1 := hr_mono (show a ≤ m by omega)
  have h2 := hr_mono (show m - (a + 1) ≤ m by omega)
  simp only [sub_self, g, if_true]
  linarith

noncomputable def pt (s : ℝ) (a b : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[s * a, s * b]

theorem pt_dist (s : ℝ) (a b a' b' : ℕ) :
    ‖pt s a b - pt s a' b'‖ ^ 2 = s ^ 2 * (((a : ℝ) - a') ^ 2 + ((b : ℝ) - b') ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pt, Fin.sum_univ_two]
  ring

theorem pt_norm (s : ℝ) (a b : ℕ) : ‖pt s a b‖ ^ 2 = s ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pt, Fin.sum_univ_two]
  ring

noncomputable def grid (m : ℕ) (s : ℝ) : Fin (m * m) → EuclideanSpace ℝ (Fin 2) := fun i =>
  pt s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem rowF (m a : ℕ) (ha : a < m) :
    ∑ a' : Fin m, g ((a : ℝ) - (a' : ℕ)) ≤ 1 + 2 * hr m := by
  rw [Fin.sum_univ_eq_sum_range (fun a' => g ((a : ℝ) - a'))]
  exact row m a ha

theorem inner_le (m : ℕ) (s : ℝ) (hs : 0 < s) (i : Fin (m * m)) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖grid m s i - grid m s j‖ ^ 2)⁻¹ ≤
      (s ^ 2)⁻¹ * (1 + 2 * hr m) ^ 2 := by
  set p := finProdFinEquiv.symm i with hp
  let G : Fin m × Fin m → ℝ := fun q =>
    g ((p.1 : ℕ) - ((q.1 : ℕ) : ℝ)) * g ((p.2 : ℕ) - ((q.2 : ℕ) : ℝ))
  calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖grid m s i - grid m s j‖ ^ 2)⁻¹
      ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (s ^ 2)⁻¹ * G (finProdFinEquiv.symm j) := by
        refine sum_le_sum fun j hj => ?_
        have hji : j ≠ i := (mem_filter.mp hj).2
        simp only [grid, pt_dist]
        rw [mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply key _ _ (nat_diff _ _) (nat_diff _ _)
        rintro ⟨h1, h2⟩
        apply hji
        apply finProdFinEquiv.symm.injective
        have e1 : ((finProdFinEquiv.symm i).1 : ℕ) = (finProdFinEquiv.symm j).1 := by
          have : (((finProdFinEquiv.symm i).1 : ℕ) : ℝ) = ((finProdFinEquiv.symm j).1 : ℕ) := by
            linarith
          exact_mod_cast this
        have e2 : ((finProdFinEquiv.symm i).2 : ℕ) = (finProdFinEquiv.symm j).2 := by
          have : (((finProdFinEquiv.symm i).2 : ℕ) : ℝ) = ((finProdFinEquiv.symm j).2 : ℕ) := by
            linarith
          exact_mod_cast this
        exact (Prod.ext (Fin.ext e1) (Fin.ext e2)).symm
    _ ≤ ∑ j, (s ^ 2)⁻¹ * G (finProdFinEquiv.symm j) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j _ _
        exact mul_nonneg (by positivity) (mul_nonneg (g_nonneg _) (g_nonneg _))
    _ = (s ^ 2)⁻¹ * ((∑ a' : Fin m, g ((p.1 : ℕ) - ((a' : ℕ) : ℝ))) *
          (∑ b' : Fin m, g ((p.2 : ℕ) - ((b' : ℕ) : ℝ)))) := by
        rw [← mul_sum, Equiv.sum_comp finProdFinEquiv.symm G, Fintype.sum_prod_type, sum_mul_sum]
    _ ≤ (s ^ 2)⁻¹ * (1 + 2 * hr m) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sq]
        exact mul_le_mul (rowF m _ p.1.2) (rowF m _ p.2.2)
          (sum_nonneg fun _ _ => g_nonneg _) (by linarith [rowF m _ p.1.2,
            (sum_nonneg fun _ _ => g_nonneg _ : (0:ℝ) ≤ ∑ a' : Fin m, g ((p.1 : ℕ) - ((a' : ℕ) : ℝ)))])

end OMA.X_mo_356802

open OMA.X_mo_356802 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  set t : ℕ := N₀ + ⌈6 / c⌉₊ + 1 with ht
  set m : ℕ := t * t with hm
  have ht1 : (1 : ℝ) ≤ t := by rw [ht]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ N₀),
    (Nat.cast_nonneg _ : (0:ℝ) ≤ ⌈6 / c⌉₊)]
  have hct : 6 ≤ c * t := by
    have h1 : 6 / c ≤ ⌈6 / c⌉₊ := Nat.le_ceil _
    have h2 : (⌈6 / c⌉₊ : ℝ) ≤ t := by rw [ht]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ N₀)]
    have h3 : 6 / c ≤ t := le_trans h1 h2
    rw [div_le_iff₀ hc] at h3; linarith
  have hmR : (m : ℝ) = t * t := by rw [hm]; push_cast; ring
  have hmpos : (0 : ℝ) < m := by rw [hmR]; positivity
  set B : ℝ := 1 + 2 * hr m with hB
  have hhr : 0 ≤ hr m := sum_nonneg fun _ _ => by positivity
  have hB1 : 1 ≤ B := by linarith
  have hBt : B ≤ 4 * t - 1 := by
    have h1 := harmonic_le_one_add_log m
    rw [← hr_eq] at h1
    have h2 : Real.log (m : ℝ) = 2 * Real.log t := by
      rw [hmR, Real.log_mul (by positivity) (by positivity)]; ring
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t by linarith)
    rw [hB]; linarith
  set s : ℝ := B / m with hs
  have hspos : 0 < s := by positivity
  have hsm : s * m = B := by rw [hs]; field_simp
  set x := grid m s with hx
  have hN : N₀ ≤ m * m := by
    have : N₀ ≤ t := by rw [ht]; omega
    have h1 : t ≤ m := by rw [hm]; exact Nat.le_mul_self t
    have h2 : m ≤ m * m := Nat.le_mul_self m
    omega
  have hinj : Function.Injective x := by
    intro i j hij
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij
    simp only [hx, grid, pt] at c0 c1
    simp at c0 c1
    rcases c0 with c0 | c0
    · rcases c1 with c1 | c1
      · apply finProdFinEquiv.symm.injective
        exact Prod.ext (Fin.ext c0) (Fin.ext c1)
      · exact absurd c1 hspos.ne'
    · exact absurd c0 hspos.ne'
  have hF : OMA.S_mo_356802.F x ≤ 1 := by
    unfold OMA.S_mo_356802.F
    have hsum : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤
        ((m * m : ℕ) : ℝ) * ((s ^ 2)⁻¹ * B ^ 2) := by
      calc _ ≤ ∑ _i : Fin (m * m), (s ^ 2)⁻¹ * B ^ 2 := sum_le_sum fun i _ => inner_le m s hspos i
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by push_cast; positivity
    calc 1 / ((m * m : ℕ) : ℝ) ^ 2 * _ ≤ 1 / ((m * m : ℕ) : ℝ) ^ 2 *
          (((m * m : ℕ) : ℝ) * ((s ^ 2)⁻¹ * B ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by
        rw [← hsm]; push_cast; field_simp
  have hconf : OMA.S_mo_356802.confNorm x < c * ((m * m : ℕ) : ℝ) := by
    unfold OMA.S_mo_356802.confNorm
    have hcN : 0 < c * ((m * m : ℕ) : ℝ) := by push_cast; positivity
    rw [Real.sqrt_lt' hcN]
    have hpt : ∀ i, ‖x i‖ ^ 2 ≤ s ^ 2 * (2 * (m : ℝ) ^ 2) := by
      intro i
      simp only [hx, grid, pt_norm]
      have ha : (((finProdFinEquiv.symm i).1 : ℕ) : ℝ) ≤ m := by
        exact_mod_cast (finProdFinEquiv.symm i).1.2.le
      have hb : (((finProdFinEquiv.symm i).2 : ℕ) : ℝ) ≤ m := by
        exact_mod_cast (finProdFinEquiv.symm i).2.2.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ ((finProdFinEquiv.symm i).1 : ℕ)),
        (Nat.cast_nonneg _ : (0:ℝ) ≤ ((finProdFinEquiv.symm i).2 : ℕ))]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin (m * m), s ^ 2 * (2 * (m : ℝ) ^ 2) := sum_le_sum fun i _ => hpt i
      _ = ((m * m : ℕ) : ℝ) * (2 * (s * m) ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < (c * ((m * m : ℕ) : ℝ)) ^ 2 := by
        rw [hsm]
        push_cast
        rw [hmR]
        have hB2 : 2 * B ^ 2 < c ^ 2 * (t * t) ^ 2 := by
          have : 2 * B ^ 2 ≤ 2 * (4 * t - 1) ^ 2 := by nlinarith
          have hc2 : 36 ≤ (c * t) ^ 2 := by nlinarith
          have h36 : 36 * (t : ℝ) ^ 2 ≤ (c * t) ^ 2 * t ^ 2 :=
            mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
          nlinarith
        have htt : 0 < (t : ℝ) * t := by positivity
        nlinarith
  have := h (m * m) hN x hinj hF
  linarith
