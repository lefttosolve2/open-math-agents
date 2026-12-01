import OMAStatements.S_mo_470412
import Mathlib

/-!
Proof of mo-470412. If `12 ∣ k`, write `k = 12 m` and take `a = η ^ (24 m) = Δ ^ m`, which is
holomorphic and nowhere zero on the upper half-plane, and transforms with weight `12 m` because
`Δ` is a modular form of weight 12 for `SL(2, ℤ)` (Mathlib's `CuspForm.discriminant`).
Conversely, evaluate the transformation law at the fixed points: `S = [[0,-1],[1,0]]` fixes `i`
with `j(S, i) = i`, so `i ^ k = 1` and `4 ∣ k`; `[[0,-1],[1,1]]` fixes `ρ = w ^ 2` with
`w = 1/2 + (√3/2) i` and `j = ρ + 1 = w`, a primitive sixth root of unity, so `6 ∣ k`.
Credit: @yhay81
-/

open UpperHalfPlane MatrixGroups

private theorem eta_transform (g : SL(2, ℤ)) (z : ℂ) (hz : 0 < z.im) :
    (ModularForm.eta ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)))) ^ 24 =
      (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 12 * ModularForm.eta z ^ 24 := by
  set zH : ℍ := ⟨z, hz⟩
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.2 ⟨g, rfl⟩) zH
  have e1 : ((Matrix.SpecialLinearGroup.mapGL ℝ g • zH : ℍ) : ℂ) = (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
    show ((g • zH : ℍ) : ℂ) = _
    rw [specialLinearGroup_apply]; simp [zH]
  simp only [CuspForm.coe_discriminant, ModularForm.discriminant] at h
  rw [← e1, h]
  simp [denom, zH]

private theorem zpow_eq_one_of_pow {w : ℂ} {n : ℕ} (hn : 0 < n) (hw : w ^ n = 1) (k : ℤ)
    (hk : w ^ k = 1) (hr : ∀ r : ℕ, 0 < r → r < n → w ^ r ≠ 1) : (n : ℤ) ∣ k := by
  have hw0 : w ≠ 0 := by
    rintro rfl; simp [zero_pow hn.ne'] at hw
  have hmod : w ^ (k % n) = 1 := by
    have : k = k % n + n * (k / n) := (Int.emod_add_mul_ediv k n).symm
    rw [this, zpow_add₀ hw0, zpow_mul, zpow_natCast, hw, one_zpow, mul_one] at hk
    exact hk
  have h0 : 0 ≤ k % n := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have h1 : k % n < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, k % n = r := ⟨(k % n).toNat, (Int.toNat_of_nonneg h0).symm⟩
  rw [hr', zpow_natCast] at hmod
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact Int.dvd_of_emod_eq_zero (by simpa using hr')
  · exact absurd hmod (hr r hrpos (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_470412.main := by
  intro k hk
  constructor
  · rintro ⟨a, -, ha0, ha⟩
    -- the element S fixes i
    have hS := ha ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ Complex.I (by simp)
    simp at hS
    have hI : Complex.I ^ k = 1 := by
      have hne := ha0 Complex.I (by simp)
      exact (mul_eq_right₀ hne).1 hS.symm
    have h4 : (4 : ℤ) ∣ k := by
      apply zpow_eq_one_of_pow (n := 4) (by norm_num) Complex.I_pow_four k hI
      intro r hr0 hr4
      interval_cases r <;> norm_num [pow_succ, Complex.ext_iff]
    -- the element [[0,-1],[1,1]] fixes ρ = w ^ 2
    set w : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩ with hwdef
    have s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hw2 : w ^ 2 = w - 1 := by
      apply Complex.ext <;> simp [pow_two, hwdef] <;> (try nlinarith [s3])
    have hw3 : w ^ 3 = -1 := by
      rw [pow_succ, hw2]; linear_combination hw2
    have hw6 : w ^ 6 = 1 := by
      rw [show 6 = 3 * 2 by rfl, pow_mul, hw3]; norm_num
    have hwne : w ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hwdef] at this
    have hρim : 0 < (w ^ 2).im := by
      rw [hw2]; simp [hwdef]; (try positivity)
    have hG := ha ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩ (w ^ 2) hρim
    simp at hG
    have hfix : -1 / (w ^ 2 + 1) = w ^ 2 := by
      have h1 : w ^ 2 + 1 = w := by rw [hw2]; ring
      rw [h1, div_eq_iff hwne]
      linear_combination -hw3
    have hj : w ^ 2 + 1 = w := by rw [hw2]; ring
    rw [hfix, hj] at hG
    have hW : w ^ k = 1 := (mul_eq_right₀ (ha0 _ hρim)).1 hG.symm
    have h6 : (6 : ℤ) ∣ k := by
      apply zpow_eq_one_of_pow (n := 6) (by norm_num) hw6 k hW
      intro r hr0 hr6
      have hre : ∀ v : ℂ, v = 1 → v.re = 1 := fun v hv => by rw [hv]; simp
      interval_cases r
      · intro h; have := hre _ h; norm_num [hwdef] at this
      · intro h; rw [hw2] at h; have := hre _ h; norm_num [hwdef] at this
      · intro h; rw [hw3] at h; norm_num at h
      · intro h
        rw [show w ^ 4 = w ^ 3 * w by ring, hw3] at h
        have := hre _ h; norm_num [hwdef] at this
      · intro h
        rw [show w ^ 5 = w ^ 3 * w ^ 2 by ring, hw3, hw2] at h
        have := hre _ h; norm_num [hwdef] at this
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨fun z => (ModularForm.eta z ^ 24) ^ m, ?_, ?_, ?_⟩
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24).zpow
        (Or.inl (pow_ne_zero _ (ModularForm.eta_ne_zero hz)))
    · intro z hz
      exact zpow_ne_zero _ (pow_ne_zero _ (ModularForm.eta_ne_zero hz))
    · intro g z hz
      simp only
      rw [eta_transform g z hz, mul_zpow, ← zpow_natCast _ 12, ← zpow_mul]
      norm_num
