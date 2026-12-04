import OMAStatements.S_mo_376078

namespace OMA.X_mo_376078

lemma part1 (η ε : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  obtain ⟨α, hα⟩ := exists_nat_gt (3 / η)
  have hαη : 3 ≤ 2 * (α : ℝ) * η := by
    rw [div_lt_iff₀ hη0] at hα; nlinarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = η ^ (2 * α + 1) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ pow_pos hη0 _
  have hη3p : 0 < η ^ 3 := pow_pos hη0 3
  have hη3 : η ^ 3 < 1 := pow_lt_one₀ hη0.le hη1 (by norm_num)
  have hA : 1 ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (by nlinarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = d * (1 - η ^ 3) / (1 + η ^ 2) ^ α := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; apply div_nonneg _ (by positivity); nlinarith
  have hcd : c ≤ d := by
    rw [hc, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨d, α, fun k => if k = α then c else 0, 0, hd0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact pow_lt_pow_right_of_lt_one₀ hη0 hη1 (by omega)
  · rw [hd]; exact pow_le_pow_of_le_one hη0.le hη1.le (by omega)
  · apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop α] with k hk
    simp [show k ≠ α by omega]
  · intro k
    have hpos : 0 < η ^ (4 + 2 * (k : ℝ) * (1 - η)) := Real.rpow_pos_of_pos hη0 _
    by_cases hk : k = α
    · simp only [hk, if_true, zero_sub, abs_neg, abs_of_nonneg hc0]
      refine hcd.trans ?_
      rw [hd, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le
      push_cast; nlinarith
    · simp [hk, hpos.le]
  · intro k h1 h2
    have e1 : 2 * α + 1 < 2 * k + 2 := (pow_lt_pow_iff_right_of_lt_one₀ hη0 hη1).1 (hd ▸ h1)
    have e2 : 2 * k ≤ 2 * α + 1 := (pow_le_pow_iff_right_of_lt_one₀ hη0 hη1).1 (hd ▸ h2)
    have hk : k = α := by omega
    rw [hk]
    simp only [if_true, abs_of_nonneg hc0]
    have hcd' : c / d = (1 - η ^ 3) / (1 + η ^ 2) ^ α := by
      rw [hc]; field_simp
    rw [hcd']
    refine ⟨le_rfl, ?_⟩
    have h3 : (1 - η ^ 3) / (1 + η ^ 2) ^ α ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h4 : 1 ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ α := by nlinarith
    linarith
  · simp only [abs_zero, zero_div]
    have := Real.rpow_pos_of_pos hd0 ε
    nlinarith

lemma tri {E : Type} [NormedAddCommGroup E] (P Q R : E) :
    ‖P + Q - R‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ ∧ ‖Q‖ ≤ ‖P + Q - R‖ + ‖P‖ + ‖R‖ := by
  constructor
  · calc ‖P + Q - R‖ ≤ ‖P + Q‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + ‖Q‖ + ‖R‖ := by linarith [norm_add_le P Q]
  · have : Q = (P + Q - R) - P + R := by abel
    calc ‖Q‖ = ‖(P + Q - R) - P + R‖ := by rw [← this]
      _ ≤ ‖(P + Q - R) - P‖ + ‖R‖ := norm_add_le _ _
      _ ≤ ‖P + Q - R‖ + ‖P‖ + ‖R‖ := by linarith [norm_sub_le (P + Q - R) P]

lemma part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E)
      (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hηε : η ≤ ε / 8) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) (hdl : η ^ (2 * α + 2) < d) (hdu : d ≤ η ^ (2 * α))
      (hT1 : ∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖)
      (hT2 : ∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖)
      (hTU : ∀ w, ‖T w‖ ≤ 2 * ‖U w‖)
      (h0 : |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α))
      (hx : ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α))
      (hy : ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α)) :
      (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = η ^ (2 * α) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 + η ^ 2) ^ α := ⟨_, rfl⟩
  rw [← ha] at hdu h0 hx hy
  rw [← hA] at hT1 hT2
  have ha0 : 0 < a := ha ▸ pow_pos hη0 _
  have hA1 : 1 ≤ A := hA ▸ one_le_pow₀ (by nlinarith)
  have hda : η ^ 2 * a < d := by
    have : η ^ (2 * α + 2) = η ^ 2 * a := by rw [ha, pow_add]; ring
    linarith
  have hsplit : T (x - y) = T (x - x₀) + T (x₀ - y₀) - T (y - y₀) := by
    rw [← map_add, ← map_sub]; congr 1; abel
  obtain ⟨t1, t2⟩ := tri (T (x - x₀)) (T (x₀ - y₀)) (T (y - y₀))
  rw [← hsplit] at t1 t2
  have hr : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * a) := (hTU _).trans (by linarith)
  obtain ⟨q1, q2⟩ := abs_le.1 h0
  set t := ‖T (x - y)‖
  set n := ‖x - y‖
  set δ := η ^ 4 + 3 * η ^ 2 with hδ
  have hη2 : 0 < η ^ 2 := by positivity
  have herr : η ^ 6 * a + 3 * (η ^ 4 * a) ≤ δ * d := by
    have : η ^ 6 * a + 3 * (η ^ 4 * a) = δ * (η ^ 2 * a) := by rw [hδ]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hda.le (by positivity)
  have htu : t ≤ (1 + δ) * d := by linarith
  have htl : (1 - δ) * d ≤ t := by linarith
  have hn1 : n ≤ A * t := hT2 (x - y)
  have hn2 : t ≤ A * n := hT1 (x - y)
  have hη3 : η ^ 3 ≤ 1 / 64 := by
    calc η ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hη0.le hη4 3
      _ = 1 / 64 := by norm_num
  have hδη : δ ≤ η := by
    have e1 : η ^ 4 = η * η ^ 3 := by ring
    have e2 : η ^ 2 = η * η := by ring
    rw [hδ, e1, e2]; nlinarith
  have hδ0 : 0 ≤ δ := by positivity
  have hl2 : Real.log d ≤ -Real.log 2 := by
    have := Real.log_le_log hd0 hd2
    rwa [one_div, Real.log_inv] at this
  have hlη : Real.log η ≤ -(2 * Real.log 2) := by
    have := Real.log_le_log hη0 hη4
    have e : (1 / 4 : ℝ) = (2 ^ 2)⁻¹ := by norm_num
    rwa [e, Real.log_inv, Real.log_pow] at this
  have hla : Real.log d ≤ 2 * α * Real.log η := by
    have := Real.log_le_log hd0 hdu
    rw [ha, Real.log_pow] at this; push_cast at this; linarith
  have hlog2 := Real.log_two_gt_d9
  have hα0 : (0 : ℝ) ≤ α := Nat.cast_nonneg α
  have hL : Real.log 2 * (1 + 4 * α) / 2 ≤ -Real.log d := by nlinarith
  have hK1 : 8 * η * (-Real.log d) ≤ ε * (-Real.log d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hK2 : 8 * η * (Real.log 2 * (1 + 4 * α) / 2) ≤ 8 * η * (-Real.log d) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hK3 : η + α * η ^ 2 ≤ 8 * η * (Real.log 2 * (1 + 4 * α) / 2) := by
    have : α * η ^ 2 ≤ α * η / 4 := by
      have : η ^ 2 ≤ η / 4 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hα0 |>.trans_eq (by ring)
    have p1 : η * 0.69 ≤ η * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) hη0.le
    have p2 : (α * η) * 0.69 ≤ (α * η) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hα0 hη0.le)
    have e : 8 * η * (Real.log 2 * (1 + 4 * α) / 2) =
        4 * (η * Real.log 2) + 16 * ((α * η) * Real.log 2) := by ring
    rw [e]
    have e3 : 0 ≤ α * η := mul_nonneg hα0 hη0.le
    linarith
  have hK : δ + α * η ^ 2 ≤ -(Real.log d * ε) := by
    have e : -(Real.log d * ε) = ε * (-Real.log d) := by ring
    rw [e]; linarith
  have hAe : A ≤ Real.exp (α * η ^ 2) := by
    rw [hA, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (η ^ 2)]) α
  have hδe : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hA0 : 0 < A := by linarith
  constructor
  · have hlow : (1 - δ) / A ≤ n / d := by
      rw [div_le_div_iff₀ hA0 hd0]
      calc (1 - δ) * d ≤ t := htl
        _ ≤ A * n := hn2
        _ = n * A := mul_comm _ _
    have hdA : d ^ ε * A ≤ 1 := by
      rw [Real.rpow_def_of_pos hd0]
      calc Real.exp (Real.log d * ε) * A ≤ Real.exp (Real.log d * ε) * Real.exp (α * η ^ 2) :=
            mul_le_mul_of_nonneg_left hAe (Real.exp_pos _).le
        _ = Real.exp (Real.log d * ε + α * η ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        _ = 1 := Real.exp_zero
    refine le_trans ?_ hlow
    rw [le_div_iff₀ hA0]
    have hdε : 0 ≤ d ^ ε := (Real.rpow_pos_of_pos hd0 ε).le
    calc (1 - ε) * d ^ ε * A = (1 - ε) * (d ^ ε * A) := by ring
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hdA (by linarith)
      _ ≤ 1 - δ := by linarith
  · rw [div_le_iff₀ hd0, Real.rpow_def_of_pos hd0]
    have hup : (1 + δ) * A ≤ Real.exp (Real.log d * -ε) := by
      calc (1 + δ) * A ≤ Real.exp δ * Real.exp (α * η ^ 2) :=
            mul_le_mul hδe hAe hA0.le (Real.exp_pos _).le
        _ = Real.exp (δ + α * η ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log d * -ε) := Real.exp_le_exp.2 (by linarith)
    calc n ≤ A * t := hn1
      _ ≤ A * ((1 + δ) * d) := mul_le_mul_of_nonneg_left htu hA0.le
      _ = ((1 + δ) * A) * d := by ring
      _ ≤ Real.exp (Real.log d * -ε) * d := mul_le_mul_of_nonneg_right hup hd0.le

end OMA.X_mo_376078

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨fun η ε h1 h2 h3 h4 => OMA.X_mo_376078.part1 η ε h1 h2 h3 h4, ?_⟩
  intro E _ _ η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact OMA.X_mo_376078.part2 E η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
