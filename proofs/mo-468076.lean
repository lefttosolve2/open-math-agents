import OMAStatements.S_mo_468076
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_468076.main := by
  constructor
  · rintro c ⟨σ, hσ, hT⟩
    have hev : ∀ᶠ x in 𝓝[<] (1:ℝ), OMA.S_mo_468076.S σ x ∈ Set.Icc (0:ℝ) 1 := by
      have h0 : Set.Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [h0] with x hx
      obtain ⟨hx0, hx1⟩ := hx
      set f : ℕ → ℝ := fun n => x ^ σ n with hf
      have hfa : Antitone f := by
        intro m n hmn
        exact pow_le_pow_of_le_one hx0.le hx1.le (hσ.monotone hmn)
      have hfs : Summable f := by
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
          (summable_geometric_of_lt_one hx0.le hx1)
        exact pow_le_pow_of_le_one hx0.le hx1.le (hσ.id_le n)
      have h := hfs.tendsto_alternating_series_tsum
      have lo := hfa.alternating_series_le_tendsto h 0
      have up := hfa.tendsto_le_alternating_series h 0
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_add,
        Finset.sum_range_one, pow_zero, one_mul] at lo up
      have : f 0 ≤ 1 := pow_le_one₀ hx0.le hx1.le
      exact ⟨lo, up.trans this⟩
    exact isClosed_Icc.mem_of_tendsto hT hev
  · obtain ⟨σ, hσd⟩ : ∃ σ : ℕ → ℕ, σ = fun n => 10 * (n / 2) + 3 * (n % 2) := ⟨_, rfl⟩
    refine ⟨σ, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ (fun n => ?_)
      simp only [hσd]
      omega
    · let g : ℝ → ℝ := fun x => (∑ i ∈ Finset.range 3, x ^ i) / (∑ i ∈ Finset.range 10, x ^ i)
      have hg : Tendsto g (𝓝[<] 1) (𝓝 (3/10)) := by
        have hc : ContinuousAt g 1 := by
          apply ContinuousAt.div
          · fun_prop
          · fun_prop
          · simp
        have : g 1 = 3/10 := by
          simp [g, Finset.sum_range_succ]; norm_num
        rw [← this]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hg.congr' ?_
      have h0 : Set.Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [h0] with x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hq0 : 0 ≤ x ^ 10 := by positivity
      have hq1 : x ^ 10 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      have hgeo := hasSum_geometric_of_lt_one hq0 hq1
      have he : ∀ k : ℕ, (-1:ℝ) ^ (2 * k) * x ^ σ (2 * k) = (x ^ 10) ^ k := by
        intro k
        have : σ (2 * k) = 10 * k := by simp only [hσd]; omega
        rw [this, pow_mul, pow_mul]; simp
      have ho : ∀ k : ℕ, (-1:ℝ) ^ (2 * k + 1) * x ^ σ (2 * k + 1) = (-x ^ 3) * (x ^ 10) ^ k := by
        intro k
        have : σ (2 * k + 1) = 10 * k + 3 := by simp only [hσd]; omega
        rw [this, show (-1:ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; simp]
        rw [pow_add, pow_mul]; ring
      have hse : HasSum (fun k => (-1:ℝ) ^ (2 * k) * x ^ σ (2 * k)) (1 - x ^ 10)⁻¹ := by
        simpa only [he] using hgeo
      have hso : HasSum (fun k => (-1:ℝ) ^ (2 * k + 1) * x ^ σ (2 * k + 1))
          ((-x ^ 3) * (1 - x ^ 10)⁻¹) := by
        simpa only [ho] using hgeo.mul_left (-x ^ 3)
      have hS : OMA.S_mo_468076.S σ x = (1 - x ^ 10)⁻¹ + (-x ^ 3) * (1 - x ^ 10)⁻¹ := by
        unfold OMA.S_mo_468076.S
        exact (HasSum.even_add_odd (f := fun k => (-1:ℝ) ^ k * x ^ σ k) hse hso).tsum_eq
      rw [hS]
      have ha : (∑ i ∈ Finset.range 3, x ^ i) = 1 + x + x ^ 2 := by
        simp [Finset.sum_range_succ]
      have hb : (∑ i ∈ Finset.range 10, x ^ i)
          = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 := by
        simp [Finset.sum_range_succ]
      show (∑ i ∈ Finset.range 3, x ^ i) / (∑ i ∈ Finset.range 10, x ^ i) = _
      rw [ha, hb]
      have hne : (1:ℝ) - x ^ 10 ≠ 0 := by linarith
      have hpos : (0:ℝ) < 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 := by
        positivity
      have hfac : (1:ℝ) - x ^ 10
          = (1 - x) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9) := by
        ring
      rw [hfac]
      have h1x : (1:ℝ) - x ≠ 0 := by linarith
      field_simp
      ring
