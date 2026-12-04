import OMAStatements.S_arxiv_1803_10224
import Mathlib

open Filter Asymptotics
open scoped Topology

theorem alg_id (q a ρ c : ℂ) (hc : c = 1 + q * a) (hc0 : c ≠ 0) (hρ1 : 1 + ρ ≠ 0)
    (hq : q = (1 - ρ ^ 2) * c) :
    (1 - ρ) / 2 - q / 4 = q ^ 2 * (-a / (4 * c) + 1 / (4 * c ^ 2 * (1 + ρ) ^ 2)) := by
  rw [← sub_eq_zero]
  have key : (1 - ρ) / 2 - q / 4 - q ^ 2 * (-a / (4 * c) + 1 / (4 * c ^ 2 * (1 + ρ) ^ 2)) =
      (2 * (1 - ρ) * c ^ 2 * (1 + ρ) ^ 2 - q * c ^ 2 * (1 + ρ) ^ 2 + q ^ 2 * a * c * (1 + ρ) ^ 2 - q ^ 2)
        / (4 * c ^ 2 * (1 + ρ) ^ 2) := by
    field_simp
    ring
  rw [key]
  have h1 : q * a = c - 1 := by rw [hc]; ring
  have H : 2 * (1 - ρ) * c ^ 2 * (1 + ρ) ^ 2 - q * c ^ 2 * (1 + ρ) ^ 2 + q ^ 2 * a * c * (1 + ρ) ^ 2 - q ^ 2 = 0 := by
    linear_combination (q * c * (1 + ρ) ^ 2) * h1 - (q + (1 - ρ ^ 2) * c + c * (1 + ρ) ^ 2) * hq
  rw [H, zero_div]

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hAc hj
  have hcont : ContinuousAt (fun q => 1 + q * A q) 0 := continuousAt_const.add (continuousAt_id.mul hAc)
  have hc0 : (fun q => 1 + q * A q) 0 = 1 := by simp
  set u : ℂ → ℂ := fun q => q / (1 + q * A q) with hu_def
  have hu : ContinuousAt u 0 := continuousAt_id.div hcont (by simp)
  have hu0 : u 0 = 0 := by simp [u]
  set ρ : ℂ → ℂ := fun q => (1 - u q) ^ (2⁻¹ : ℂ) with hρ_def
  have hρc : ContinuousAt ρ 0 :=
    (continuousAt_const.sub hu).cpow continuousAt_const (by simp [hu0, Complex.one_mem_slitPlane])
  have hρ0 : ρ 0 = 1 := by simp [ρ, hu0]
  have hρsq : ∀ q, ρ q ^ 2 = 1 - u q := fun q => Complex.cpow_ofNat_inv_pow _ 2
  have tw : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have Ec : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + q * A q ≠ 0 := by
    have := hcont.eventually_ne (by simp : (fun q => 1 + q * A q) 0 ≠ 0)
    exact tw this
  have Eρ : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + ρ q ≠ 0 := by
    have hcc : ContinuousAt (fun q => 1 + ρ q) 0 := continuousAt_const.add hρc
    have := hcc.eventually_ne (by simp [hρ0] : (fun q => 1 + ρ q) 0 ≠ 0)
    exact tw this
  have Eq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
  -- j q * u q = d and j q ≠ 0
  have Eju : ∀ᶠ q in 𝓝[≠] (0 : ℂ), j q * u q = d ∧ j q ≠ 0 := by
    filter_upwards [Eq, Ec, hj] with q hq hc hjq
    have h1 : j q * u q = d := by
      rw [hjq]; simp only [u]; field_simp
    refine ⟨h1, ?_⟩
    intro h0; rw [h0, zero_mul] at h1; exact hd h1.symm
  let s : ℂ → ℂ := fun q => j q ^ (2⁻¹ : ℂ)
  have hssq : ∀ q, s q ^ 2 = j q := fun q => Complex.cpow_ofNat_inv_pow _ 2
  let x : ℂ → ℂ := fun q => (1 - ρ q) / 2
  refine ⟨x, fun q => s q * ρ q, s, ?_, ?_, ?_⟩
  · -- big O
    let B : ℂ → ℂ := fun q => -A q / (4 * (1 + q * A q)) + 1 / (4 * (1 + q * A q) ^ 2 * (1 + ρ q) ^ 2)
    have hB : ContinuousAt B 0 := by
      apply ContinuousAt.add
      · exact (hAc.neg).div (continuousAt_const.mul hcont) (by simp)
      · exact continuousAt_const.div
          ((continuousAt_const.mul (hcont.pow 2)).mul ((continuousAt_const.add hρc).pow 2))
          (by simp [hρ0])
    have hBO : B =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      ((hB.tendsto).mono_left tw).isBigO_one ℂ
    have heq : (fun q => x q - q / 4) =ᶠ[𝓝[≠] (0 : ℂ)] (fun q => q ^ (2 : ℕ) * B q) := by
      filter_upwards [Ec, Eρ] with q hc hρ1
      apply alg_id q (A q) (ρ q) (1 + q * A q) rfl hc hρ1
      have := hρsq q
      simp only [u] at this
      rw [this]; field_simp; ring
    refine (IsBigO.congr' ?_ heq.symm EventuallyEq.rfl)
    simpa using (isBigO_refl (fun q : ℂ => q ^ (2 : ℕ)) (𝓝[≠] (0 : ℂ))).mul hBO
  · filter_upwards [Eju, Eρ] with q ⟨hju, hj0⟩ hρ1
    have hs0 : s q ≠ 0 := by
      intro h; apply hj0; rw [← hssq q, h]; ring
    refine ⟨?_, hssq q, ?_, ?_, ?_⟩
    · rw [mul_pow, hssq, hρsq]; linear_combination -hju
    · simp only [x]; intro h; apply hρ1; linear_combination -2 * h
    · intro h; apply hρ1
      have : s q * (1 + ρ q) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left hs0
    · have hx1 : x q - 1 ≠ 0 := by simp only [x]; intro h; apply hρ1; linear_combination -2 * h
      have hrs : s q * ρ q + s q ≠ 0 := by
        intro h; apply hρ1
        have : s q * (1 + ρ q) = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left hs0
      rw [div_eq_div_iff hx1 hrs]
      simp only [x]; ring
  · intro y r' s' hy hrel
    have Ey : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 - 2 * y q + ρ q ≠ 0 := by
      have ht : Tendsto (fun q => 1 - 2 * y q + ρ q) (𝓝[≠] (0 : ℂ)) (𝓝 (1 - 2 * 0 + 1)) :=
        ((tendsto_const_nhds.sub (hy.const_mul 2)).add ((hρc.tendsto.mono_left tw).trans (by rw [hρ0])))
      exact ht.eventually_ne (by norm_num)
    filter_upwards [hrel, Eju, Ey] with q ⟨hr, hs, hy1, hrs, hdiv⟩ ⟨hju, hj0⟩ hne
    have hs0 : s' q ≠ 0 := by
      intro h; apply hj0; rw [← hs, h]; ring
    rw [div_eq_div_iff hy1 hrs] at hdiv
    have hr' : r' q = s' q * (1 - 2 * y q) := by linear_combination hdiv
    have hsq : (1 - 2 * y q) ^ 2 = ρ q ^ 2 := by
      have e1 : s' q ^ 2 * (1 - 2 * y q) ^ 2 = s' q ^ 2 * ρ q ^ 2 := by
        rw [← mul_pow, ← hr', hr, hs, hρsq]; linear_combination hju
      exact mul_left_cancel₀ (pow_ne_zero 2 hs0) e1
    have : (1 - 2 * y q - ρ q) * (1 - 2 * y q + ρ q) = 0 := by linear_combination hsq
    have h0 := (mul_eq_zero.mp this).resolve_right hne
    simp only [x]; linear_combination -h0 / 2
