import OMAStatements.S_arxiv_2304_11368
import Mathlib

namespace OMA.PMesh

lemma t_bounds (m i : ℕ) (ε u t : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) (hε1 : ε < 1) (hi : i + 2 ≤ m)
    (hu : u = 1 - (1 - ε) * ((i + 1 : ℕ) : ℝ) / m) (ht : t = 1 - (1 - ε) * (i : ℝ) / m) :
    0 < u ∧ u ≤ 1 ∧ u ≤ t ∧ t ≤ 2 * u ∧ t - u ≤ 1 / m := by
  have hi' : (i : ℝ) + 2 ≤ m := by exact_mod_cast hi
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hum : u * m = m - (1 - ε) * ((i : ℝ) + 1) := by
    rw [hu, sub_mul, div_mul_cancel₀ _ hmpos.ne']
    push_cast
    ring
  have htm : t * m = m - (1 - ε) * (i : ℝ) := by
    rw [ht, sub_mul, div_mul_cancel₀ _ hmpos.ne']
    ring
  have hεi : 0 ≤ ε * i := mul_nonneg hε.le hi0
  have h1i : 0 ≤ (1 - ε) * ((i : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [le_div_iff₀ hmpos]
    nlinarith

lemma gap_bounds (σ β ε : ℝ) (m : ℕ) (u t : ℝ) (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε)
    (hm : (0 : ℝ) < m) (hu : 0 < u) (hut : u ≤ t) (htu : t - u ≤ 1 / m) :
    0 ≤ -(σ * ε / β) * Real.log u - -(σ * ε / β) * Real.log t ∧
    -(σ * ε / β) * Real.log u - -(σ * ε / β) * Real.log t ≤
      (2 * σ / β) * ε * (2 * (m : ℝ))⁻¹ / u := by
  have ht : 0 < t := lt_of_lt_of_le hu hut
  have hk : 0 < σ * ε / β := by positivity
  have e : -(σ * ε / β) * Real.log u - -(σ * ε / β) * Real.log t =
      (σ * ε / β) * (Real.log t - Real.log u) := by ring
  rw [e]
  constructor
  · apply mul_nonneg hk.le
    have := Real.log_le_log hu hut
    linarith
  · have h1 : Real.log t - Real.log u ≤ t / u - 1 := by
      rw [← Real.log_div ht.ne' hu.ne']
      exact Real.log_le_sub_one_of_pos (div_pos ht hu)
    have h2 : t / u - 1 ≤ 1 / m / u := by
      rw [div_sub_one hu.ne']
      gcongr
    have h3 : (2 * σ / β) * ε * (2 * (m : ℝ))⁻¹ / u = (σ * ε / β) * (1 / m / u) := by
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hk.le

lemma exp_bound (σ β ε x t : ℝ) (hβ : 0 < β) (hε : 0 < ε) (ht : 0 < t)
    (hx : -(σ * ε / β) * Real.log t ≤ x) :
    Real.exp (-β * x / ε) ≤ t ^ σ := by
  rw [Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  have h1 : -β * x ≤ -β * (-(σ * ε / β) * Real.log t) := by nlinarith
  have h2 : -β * x / ε ≤ -β * (-(σ * ε / β) * Real.log t) / ε := by gcongr
  calc -β * x / ε ≤ -β * (-(σ * ε / β) * Real.log t) / ε := h2
    _ = Real.log t * σ := by field_simp

lemma final_bound (σ ρ h E u t a : ℝ) (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) (hu : 0 < u) (hu1 : u ≤ 1)
    (ht : 0 < t) (ht2 : t ≤ 2 * u) (hh0 : 0 ≤ h) (hh : h ≤ a / u) (hE : E ≤ t ^ σ)
    (hE0 : 0 ≤ E) (ha : 0 ≤ a) (hσ : 0 ≤ σ) :
    h ^ ρ * E ≤ 2 ^ σ * a ^ ρ := by
  have h1 : h ^ ρ ≤ (a / u) ^ ρ := Real.rpow_le_rpow hh0 hh hρ
  have h2 : t ^ σ ≤ (2 * u) ^ σ := Real.rpow_le_rpow ht.le ht2 hσ
  have h3 : (2 * u) ^ σ = 2 ^ σ * u ^ σ := Real.mul_rpow (by norm_num) hu.le
  have h4 : u ^ σ ≤ u ^ ρ := Real.rpow_le_rpow_of_exponent_ge hu hu1 hρσ
  have h5 : (a / u) ^ ρ * u ^ ρ = a ^ ρ := by
    rw [← Real.mul_rpow (div_nonneg ha hu.le) hu.le, div_mul_cancel₀ a hu.ne']
  have h6 : E ≤ 2 ^ σ * u ^ ρ := by
    calc E ≤ t ^ σ := hE
      _ ≤ (2 * u) ^ σ := h2
      _ = 2 ^ σ * u ^ σ := h3
      _ ≤ 2 ^ σ * u ^ ρ := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc h ^ ρ * E ≤ (a / u) ^ ρ * (2 ^ σ * u ^ ρ) :=
        mul_le_mul h1 h6 hE0 (by positivity)
    _ = 2 ^ σ * a ^ ρ := by rw [← h5]; ring

end OMA.PMesh

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hσ0 : 0 < σ := by linarith
  have hA0 : (0 : ℝ) < max 1 (2 * σ / β) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨2 ^ σ * (max 1 (2 * σ / β)) ^ σ,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hA0 _), ?_⟩
  intro m ε hm hε hεm i ρ x hi hρ hρσ hx
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by norm_num
  rw [hcast] at hεm ⊢
  have hε1 : ε < 1 := by
    have : (2 * (m : ℝ))⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one (by linarith)]
      linarith
    linarith
  obtain ⟨hx1, hx2⟩ := hx
  unfold OMA.S_arxiv_2304_11368.fineNode at hx1 hx2 ⊢
  set u := 1 - (1 - ε) * ((i + 1 : ℕ) : ℝ) / m with hu
  set t := 1 - (1 - ε) * (i : ℝ) / m with ht
  obtain ⟨hu0, hu1, hut, ht2, htu⟩ := OMA.PMesh.t_bounds m i ε u t hm hε hε1 hi hu ht
  have ht0 : 0 < t := lt_of_lt_of_le hu0 hut
  obtain ⟨hh0, hh⟩ := OMA.PMesh.gap_bounds σ β ε m u t hσ0 hβ hε hmpos hu0 hut htu
  have hE := OMA.PMesh.exp_bound σ β ε x t hβ hε ht0 hx1
  have key := OMA.PMesh.final_bound σ ρ _ _ u t _ hρ hρσ hu0 hu1 ht0 ht2 hh0 hh hE
    (Real.exp_pos _).le (by positivity) hσ0.le
  refine key.trans ?_
  have ha : ((2 * σ / β) * ε * (2 * (m : ℝ))⁻¹) ^ ρ =
      (2 * σ / β) ^ ρ * ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hA1 : (2 * σ / β) ^ ρ ≤ (max 1 (2 * σ / β)) ^ σ := by
    calc (2 * σ / β) ^ ρ ≤ (max 1 (2 * σ / β)) ^ ρ :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hρ
      _ ≤ (max 1 (2 * σ / β)) ^ σ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hρσ
  rw [ha]
  have hY : 0 ≤ ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ σ := by positivity
  calc 2 ^ σ * ((2 * σ / β) ^ ρ * ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ)
        = 2 ^ σ * ((2 * σ / β) ^ ρ * (ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ)) := by ring
    _ ≤ 2 ^ σ * ((max 1 (2 * σ / β)) ^ σ * (ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 hY) h2
    _ = 2 ^ σ * (max 1 (2 * σ / β)) ^ σ * ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ := by ring
