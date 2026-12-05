import OMAStatements.S_arxiv_1803_10224
import Mathlib

open Filter Asymptotics Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  -- the principal square root, written with complex powers
  have hpow : ∀ z : ℂ, (z ^ (((2 : ℕ) : ℂ)⁻¹)) ^ (2 : ℕ) = z :=
    fun z => Complex.cpow_nat_inv_pow z two_ne_zero
  have hq0 : Tendsto (fun q : ℂ => q) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hA' : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (A 0)) :=
    hA.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun q : ℂ => 1 + q * A q) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add (hq0.mul hA')
    simpa using h
  have hu : Tendsto (fun q : ℂ => q / (1 + q * A q)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h : Tendsto (fun q : ℂ => q / (1 + q * A q)) (𝓝[≠] (0 : ℂ)) (𝓝 (0 / 1)) :=
      hq0.div hB one_ne_zero
    simpa using h
  have h1u : Tendsto (fun q : ℂ => 1 - q / (1 + q * A q)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h : Tendsto (fun q : ℂ => 1 - q / (1 + q * A q)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hu
    simpa using h
  -- the three functions
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ → ℂ,
      ∀ q : ℂ, w q = (1 - q / (1 + q * A q)) ^ (((2 : ℕ) : ℂ)⁻¹) := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ → ℂ, ∀ q : ℂ, s q = (j q) ^ (((2 : ℕ) : ℂ)⁻¹) :=
    ⟨_, fun _ => rfl⟩
  have hw2 : ∀ q, w q ^ (2 : ℕ) = 1 - q / (1 + q * A q) := by
    intro q; rw [hwdef]; exact hpow _
  have hs2 : ∀ q, s q ^ (2 : ℕ) = j q := by
    intro q; rw [hsdef]; exact hpow _
  have hw : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h := h1u.cpow (tendsto_const_nhds (x := (((2 : ℕ) : ℂ)⁻¹)))
      (by simp : (1 : ℂ) ∈ Complex.slitPlane)
    rw [Complex.one_cpow] at h
    exact Tendsto.congr (fun q => (hwdef q).symm) h
  have hW : Tendsto (fun q : ℂ => 1 + w q) (𝓝[≠] (0 : ℂ)) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add hw
  have hBne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + q * A q ≠ 0 := hB.eventually_ne one_ne_zero
  have hWne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + w q ≠ 0 :=
    hW.eventually_ne (by norm_num)
  have hqne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
  clear hwdef hsdef
  -- the conditions for x, r, s
  have hcond : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      (w q * s q) ^ (2 : ℕ) = j q - d ∧ s q ^ (2 : ℕ) = j q ∧
      (1 - w q) / 2 - 1 ≠ 0 ∧ w q * s q + s q ≠ 0 ∧
      (1 - w q) / 2 / ((1 - w q) / 2 - 1) = (w q * s q - s q) / (w q * s q + s q) := by
    filter_upwards [hj, hqne, hBne, hWne] with q hjq hq hBq hWq
    have hjne : j q ≠ 0 := by
      rw [hjq]
      have h : q⁻¹ + A q = (1 + q * A q) / q := by field_simp
      rw [h]
      exact mul_ne_zero hd (div_ne_zero hBq hq)
    have hsne : s q ≠ 0 := by
      intro h
      apply hjne
      rw [← hs2 q, h]
      simp
    have h3 : (1 - w q) / 2 - 1 ≠ 0 := by
      intro h
      apply hWq
      linear_combination (-2 : ℂ) * h
    have h4 : w q * s q + s q ≠ 0 := by
      have : w q * s q + s q = (1 + w q) * s q := by ring
      rw [this]
      exact mul_ne_zero hWq hsne
    refine ⟨?_, hs2 q, h3, h4, ?_⟩
    · rw [mul_pow, hw2, hs2, hjq]
      field_simp
    · rw [div_eq_div_iff h3 h4]
      ring
  have hx0 : Tendsto (fun q : ℂ => (1 - w q) / 2) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub hw).div_const 2
    simpa using h
  -- consequence of the conditions
  have hkey : ∀ (jq x r t : ℂ), r ^ (2 : ℕ) = jq - d → t ^ (2 : ℕ) = jq → x - 1 ≠ 0 →
      r + t ≠ 0 → x / (x - 1) = (r - t) / (r + t) → jq * (1 - 2 * x) ^ (2 : ℕ) = jq - d := by
    intro jq x r t h1 h2 h3 h4 h5
    rw [div_eq_div_iff h3 h4] at h5
    linear_combination (-(1 - 2 * x) ^ 2) * h2 - (r + t * (1 - 2 * x)) * h5 + h1
  refine ⟨fun q => (1 - w q) / 2, fun q => w q * s q, s, ?_, hcond, ?_⟩
  · -- the asymptotics
    have hG : Tendsto (fun q : ℂ => (1 / ((1 + q * A q) * (1 + w q)) - A q * (1 + w q)) /
        (4 * ((1 + q * A q) * (1 + w q)))) (𝓝[≠] (0 : ℂ))
        (𝓝 ((1 / (1 * (1 + 1)) - A 0 * (1 + 1)) / (4 * (1 * (1 + 1))))) := by
      have hBW := hB.mul hW
      refine Tendsto.div ((tendsto_const_nhds.div hBW (by norm_num)).sub (hA'.mul hW))
        (tendsto_const_nhds.mul hBW) (by norm_num)
    have hO := (isBigO_refl (fun q : ℂ => q ^ (2 : ℕ)) (𝓝[≠] (0 : ℂ))).mul (hG.isBigO_one ℂ)
    simp only [mul_one] at hO
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [hBne, hWne] with q hBq hWq
    have h2 := hw2 q
    have h2' : (1 + q * A q) * ((1 - w q) * (1 + w q)) = q := by
      have : (1 - w q) * (1 + w q) = q / (1 + q * A q) := by linear_combination -h2
      rw [this]
      field_simp
    have hpoly : (2 * (1 - w q) - q) * ((1 + q * A q) ^ 2 * (1 + w q) ^ 2) =
        q ^ 2 * (1 - A q * (1 + q * A q) * (1 + w q) ^ 2) := by
      linear_combination (q + (1 + q * A q) * ((1 - w q) * (1 + w q)) +
        (1 + q * A q) * (1 + w q) ^ 2) * h2'
    field_simp
    linear_combination (-2 : ℂ) * hpoly
  · -- uniqueness
    intro y r' s' hy hcond'
    have hne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), (1 - w q) / 2 + y q ≠ 1 :=
      (hx0.add hy).eventually_ne (by norm_num)
    filter_upwards [hcond, hcond', hne] with q hc hc' hneq
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc
    obtain ⟨b1, b2, b3, b4, b5⟩ := hc'
    have kx := hkey _ _ _ _ a1 a2 a3 a4 a5
    have ky := hkey _ _ _ _ b1 b2 b3 b4 b5
    have hj0 : j q ≠ 0 := by
      intro h0
      rw [h0] at kx
      apply hd
      linear_combination kx
    have hprod : j q * ((y q - (1 - w q) / 2) * (1 - (1 - w q) / 2 - y q)) = 0 := by
      linear_combination (1 / 4 : ℂ) * kx - (1 / 4 : ℂ) * ky
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h hj0
    · rcases mul_eq_zero.mp h with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        apply hneq
        linear_combination -h
