import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

open Filter Finset
open scoped EuclideanGeometry

private lemma image_card_eq_inv_fibers {X Y : Type*} [DecidableEq Y] (s : Finset X) (f : X → Y) :
    ((s.image f).card : ℝ) =
    ∑ y ∈ s, (((s.filter (fun z => f z = f y)).card : ℝ)⁻¹) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem f hy)]
  rw [show ((s.image f).card : ℝ) = ∑ _y ∈ s.image f, (1 : ℝ) by simp]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨y, hy, hby⟩ := Finset.mem_image.1 hb
  let F := s.filter (fun z => f z = b)
  have hF : F.Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hby⟩⟩
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  change 1 = ∑ y ∈ F, (((s.filter (fun z => f z = f y)).card : ℝ)⁻¹)
  calc
    1 = (F.card : ℝ) * (F.card : ℝ)⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ = ∑ _y ∈ F, (F.card : ℝ)⁻¹ := by simp [nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.1 hz).2])

open Classical in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  rintro P ⟨A, hA, h⟩
  let K : ℝ := (A : ℝ) * (2 / Real.log 2)
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hK : 0 < K := mul_pos hAR (div_pos (by norm_num) hl)
  refine ⟨(Real.sqrt K)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hK), ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hn hn₂ B hP hB
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hln : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hL : 0 < Real.log (n : ℝ) := hl.trans_le hln
  have hd : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have lh : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hsmall : ∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n := by
    intro x hx
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans (hB x hx)
    intro y hy
    obtain ⟨hy, ht⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨hy, ?_⟩
    let d := ((B.erase x).filter (fun z => dist z x = dist y x)).card
    change (d : ℝ) ≤ Real.sqrt (Real.log (n : ℝ))
    apply (Real.le_sqrt (by positivity) hL.le).2
    have htR : (2 : ℝ) * (d : ℝ)^2 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast ht
    have hu := mul_le_mul_of_nonneg_left lh (show 0 ≤ (Nat.log 2 n : ℝ) by positivity)
    linarith only [htR, hd, hu]
  let D := ∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card
  have hdc : (Nat.log 2 n : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  have hi : (n : ℝ)^4 ≤ (A : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (D : ℝ)^2 := by
    exact_mod_cast hn B hP hsmall
  have hh : (n : ℝ)^4 ≤ K * Real.log (n : ℝ) * (D : ℝ)^2 := hi.trans (calc
    _ ≤ (A : ℝ) * (2 / Real.log 2 * Real.log (n : ℝ)) * (D : ℝ)^2 := by gcongr
    _ = _ := by dsimp [K]; ring)
  have hroot : (n : ℝ)^2 ≤ (Real.sqrt K * Real.sqrt (Real.log (n : ℝ))) * (D : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hL.le]
    rw [← pow_mul]; exact hh
  have hEq : (D : ℝ) = ∑ x ∈ B, ∑ y ∈ B.erase x,
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹ := by
    push_cast [D]
    exact Finset.sum_congr rfl (fun x _ => image_card_eq_inv_fibers _ _)
  rw [← hEq, inv_mul_eq_div, div_div]
  exact (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hK) (Real.sqrt_pos.2 hL))).2
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hroot)
