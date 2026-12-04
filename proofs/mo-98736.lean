import OMAStatements.S_mo_98736

namespace OMA.X_mo_98736

open Filter Finset
open OMA.S_mo_98736
open scoped Topology BigOperators

noncomputable def height (a : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * a⌋

noncomputable def carry (a : ℝ) (n r : ℕ) : ℤ := height a (n+r) - height a n - height a r

noncomputable def threeCarries (a : ℝ) (n r : ℕ) : ℤ := height a (n+3*r) - height a n - 3*height a r

lemma carry_eq_zero_or_one (a : ℝ) (n r : ℕ) : carry a n r = 0 ∨ carry a n r = 1 := by
  have hl := Int.le_floor_add ((n : ℝ) * a) ((r : ℝ) * a)
  have hu := Int.le_floor_add_floor ((n : ℝ) * a) ((r : ℝ) * a)
  rw [← add_mul, ← Nat.cast_add] at hl hu
  unfold carry height
  omega

lemma threeCarries_sum (a : ℝ) (n r : ℕ) : threeCarries a n r =
    carry a n r + carry a (n+r) r + carry a (n+2*r) r := by
  have h₂ : n + r + r = n + 2*r := by omega
  have h₃ : n + 2*r + r = n + 3*r := by omega
  simp only [threeCarries, carry, h₂, h₃]
  ring

lemma thirdDifference_calc (n r : ℕ) :
    let a := Real.sqrt 3
    let u : ℝ := (carry a n r : ℤ)
    let v : ℝ := (carry a (n+r) r : ℤ)
    let w : ℝ := (carry a (n+2*r) r : ℤ)
    thirdDifference n r = Real.sqrt 2 * ((n : ℝ) * (-u + 2*v - w) + 3*(r : ℝ)*(v-w)) := by
  have h₂ : n + r + r = n + 2*r := by omega
  have h₃ : n + 2*r + r = n + 3*r := by omega
  simp only [thirdDifference, OMA.S_mo_98736.sequence, carry, height, h₂, h₃, Int.cast_sub,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The third difference vanishes exactly when the three carries all agree. -/
lemma vanishes_iff (n r : ℕ) (hn : 0 < n) : thirdDifference n r = 0 ↔
    threeCarries (Real.sqrt 3) n r = 0 ∨ threeCarries (Real.sqrt 3) n r = 3 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr' : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [thirdDifference_calc, threeCarries_sum, mul_eq_zero, or_iff_right hs]
  rcases carry_eq_zero_or_one (Real.sqrt 3) n r with h₁ | h₁ <;>
  rcases carry_eq_zero_or_one (Real.sqrt 3) (n+r) r with h₂ | h₂ <;>
  rcases carry_eq_zero_or_one (Real.sqrt 3) (n+2*r) r with h₃ | h₃ <;>
  norm_num [h₁, h₂, h₃] <;> linarith

lemma threeCarries_fract (a : ℝ) (n r : ℕ) :
    threeCarries a n r = ⌊3 * Int.fract ((r : ℝ) * a) + Int.fract ((n : ℝ) * a)⌋ := by
  unfold threeCarries
  have h : ((n+3*r : ℕ) : ℝ)*a =
      (3 * Int.fract ((r : ℝ)*a) + Int.fract ((n : ℝ)*a)) +
        ((height a n + 3 * height a r : ℤ) : ℝ) := by
    simp only [Int.fract, height, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [height, h, Int.floor_add_intCast]
  ring

lemma threeCarries_range (a : ℝ) (n r : ℕ) :
    let b : ℤ := ⌊3 * Int.fract ((r : ℝ)*a)⌋
    b ≤ threeCarries a n r ∧ threeCarries a n r ≤ b+1 := by
  dsimp only
  rw [threeCarries_fract]
  constructor
  · exact Int.floor_le_floor (le_add_of_nonneg_right (Int.fract_nonneg _))
  · rw [← Int.floor_add_one]
    exact Int.floor_le_floor (add_le_add_right (Int.fract_lt_one _).le _)

/-- A sum of fixed-step differences telescopes to two boundary blocks. -/
lemma shifted_sum (F : ℕ → ℝ) (N t : ℕ) :
    ∑ n ∈ Icc 1 N, (F (n+t) - F n) = ∑ j ∈ range t, (F (N+j+1) - F (j+1)) := by
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  change ∑ k ∈ range (N+1-1), (F (1+k+t) - F (1+k)) = _
  simp only [Nat.add_sub_cancel, sum_sub_distrib]
  let G (n : ℕ) := F (n+1)
  have h₁ := sum_range_add G N t
  have h₂ := sum_range_add G t N
  rw [Nat.add_comm t N] at h₂
  dsimp [G] at h₁ h₂
  simp_rw [show ∀ k : ℕ, 1+k+t = t+k+1 by intro; omega, Nat.add_comm 1]
  linarith

noncomputable def average (a : ℝ) (r N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, (threeCarries a n r : ℝ)) / N

lemma average_tendsto (a : ℝ) (r : ℕ) :
    Tendsto (average a r) atTop (𝓝 (3 * Int.fract ((r : ℝ) * a))) := by
  let F (n : ℕ) : ℝ := height a n
  let t : ℕ := 3*r
  let c : ℝ := 3 * Int.fract ((r : ℝ) * a)
  have hSum (N : ℕ) :
      (∑ n ∈ Icc 1 N, (threeCarries a n r : ℝ)) - (N : ℝ)*c =
      ∑ j ∈ range t, (F (N+j+1) - F (j+1) - (N : ℝ)*a) := by
    have hN : #(Icc 1 N) = N := by simp
    have ht : (t : ℝ) = 3 * (r : ℝ) := by simp [t]
    have he (n : ℕ) : (threeCarries a n r : ℝ) = F (n+t) - F n - 3 * F r := by
      simp only [threeCarries, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, F, t]
    simp_rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, hN, card_range]
    have hh := shifted_sum F N t
    rw [sum_sub_distrib, sum_sub_distrib] at hh
    rw [hh, ht]
    dsimp only [c, Int.fract, F, height]
    ring
  have hErr (N : ℕ) : |(∑ n ∈ Icc 1 N, (threeCarries a n r : ℝ)) - (N : ℝ)*c| ≤ t := by
    rw [hSum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range t, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        have h₁ := Int.floor_le (((N+j+1 : ℕ) : ℝ)*a)
        have h₂ := Int.lt_floor_add_one (((N+j+1 : ℕ) : ℝ)*a)
        have h₃ := Int.floor_le (((j+1 : ℕ) : ℝ)*a)
        have h₄ := Int.lt_floor_add_one (((j+1 : ℕ) : ℝ)*a)
        dsimp [F, height]
        push_cast at h₁ h₂ h₃ h₄ ⊢
        exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = t := by simp
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / ε)
  refine ⟨M+1, fun N hN => ?_⟩
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htN : (t : ℝ)/ε < (N : ℝ) := hM.trans_le (Nat.cast_le.mpr (by omega))
  change dist (average a r N) c < ε
  rw [Real.dist_eq, average, div_sub' hNpos.ne', abs_div, abs_of_pos hNpos]
  exact (div_le_div_of_nonneg_right (hErr N) hNpos.le).trans_lt
    ((div_lt_iff₀ hNpos).2 (by linarith [(div_lt_iff₀ hε).1 htN]))

lemma fixed_step_limit (r : ℕ) :
    let s := Int.fract ((r : ℝ) * Real.sqrt 3)
    Tendsto (proportion r) atTop (𝓝 (max 0 (1 - 3*s) + max 0 (3*s - 2))) := by
  classical
  dsimp only
  let a : ℝ := Real.sqrt 3
  let c := 3 * Int.fract ((r : ℝ)*a)
  let b : ℤ := ⌊c⌋
  let u : ℝ := if b = 0 then 1 else if b = 2 then -2 else 0
  let v : ℝ := if b = 0 then -1 else if b = 2 then 1 else 0
  have hc₀ : 0 ≤ c := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hc₃ : c < 3 := by dsimp [c]; linarith [Int.fract_lt_one ((r : ℝ)*a)]
  have hb₀ : 0 ≤ b := Int.le_floor.2 (by simpa using hc₀)
  have hb₃ : b < 3 := Int.floor_lt.2 (by simpa using hc₃)
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hBounds : (b : ℝ) ≤ c ∧ c < (b : ℝ)+1 := Int.floor_eq_iff.1 rfl
  have hLimit : u+v*c = max 0 (1-c) + max 0 (c-2) := by
    rcases hb with h | h | h
    · norm_num [h] at hBounds
      simp [u, v, h, max_eq_right (by linarith : 0 ≤ 1-c), max_eq_left (by linarith : c-2 ≤ 0)]
      ring
    · norm_num [h] at hBounds
      simp [u, v, h, max_eq_left (by linarith : 1-c ≤ 0), max_eq_left (by linarith : c-2 ≤ 0)]
    · norm_num [h] at hBounds
      simp [u, v, h, max_eq_left (by linarith : 1-c ≤ 0), max_eq_right (by linarith : 0 ≤ c-2)]
      ring
  have hIndicator (n : ℕ) (hn : 0 < n) :
      (if thirdDifference n r = 0 then 1 else 0 : ℝ) = u + v * (threeCarries a n r : ℝ) := by
    have hRange : b ≤ threeCarries a n r ∧ threeCarries a n r ≤ b+1 := threeCarries_range a n r
    have hIff : thirdDifference n r = 0 ↔ threeCarries a n r = 0 ∨ threeCarries a n r = 3 :=
      vanishes_iff n r hn
    simp only [hIff]
    rcases hb with h | h | h
    · have hCases : threeCarries a n r = 0 ∨ threeCarries a n r = 1 := by omega
      rcases hCases with hh | hh <;> norm_num [h, hh, u, v]
    · have hCases : threeCarries a n r = 1 ∨ threeCarries a n r = 2 := by omega
      rcases hCases with hh | hh <;> norm_num [h, hh, u, v]
    · have hCases : threeCarries a n r = 2 ∨ threeCarries a n r = 3 := by omega
      rcases hCases with hh | hh <;> norm_num [h, hh, u, v]
  change Tendsto (proportion r) atTop (𝓝 (max 0 (1-c) + max 0 (c-2)))
  rw [← hLimit]
  refine Filter.Tendsto.congr' ?_ (((average_tendsto a r).const_mul v).const_add u)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hCount : (((Icc 1 N).filter fun n => thirdDifference n r = 0).card : ℝ) =
      ∑ n ∈ Icc 1 N, (u + v * (threeCarries a n r : ℝ)) := by
    rw [← sum_boole]
    exact sum_congr rfl fun n hn => hIndicator n (mem_Icc.mp hn).1
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [proportion, average, hCount, sum_add_distrib, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

end OMA.X_mo_98736

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := by
  intro r _
  exact OMA.X_mo_98736.fixed_step_limit r
