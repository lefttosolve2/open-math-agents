import OMAStatements.S_mo_468076

open Filter Topology

namespace OMA.P_mo_468076
open OMA.S_mo_468076

theorem summ (σ : ℕ → ℕ) (hσ : StrictMono σ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Summable (fun n => (-1 : ℝ) ^ n * x ^ σ n) := by
  refine Summable.of_norm_bounded (g := fun n => x ^ n)
    (summable_geometric_of_lt_one h0.le h1) (fun n => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_pos (pow_pos h0 _)]
  exact pow_le_pow_of_le_one h0.le h1.le (hσ.id_le n)

theorem bound (σ : ℕ → ℕ) (hσ : StrictMono σ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    S σ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := summ σ hσ h0 h1
  have hT := hs.hasSum.tendsto_sum_nat
  have hanti : Antitone (fun n => x ^ σ n) := fun a b hab =>
    pow_le_pow_of_le_one h0.le h1.le (hσ.monotone hab)
  have l0 := Antitone.alternating_series_le_tendsto hT hanti 0
  have l1 := Antitone.tendsto_le_alternating_series hT hanti 0
  simp only [S]
  refine ⟨by simpa using l0, ?_⟩
  refine l1.trans ?_
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
  exact pow_le_one₀ h0.le h1.le

theorem part1 (c : ℝ) (hc : IsLimitValue c) : c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, hT⟩ := hc
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), S σ x ∈ Set.Icc (0 : ℝ) 1 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with x hx
    exact bound σ hσ hx.1 hx.2
  exact isClosed_Icc.mem_of_tendsto hT hev

def sig (n : ℕ) : ℕ := 10 * (n / 2) + 3 * (n % 2)

theorem sig_mono : StrictMono sig := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  simp only [sig]; omega

theorem S_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    S sig x = (1 - x ^ 3) / (1 - x ^ 10) := by
  have hx10 : x ^ 10 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hg : Summable (fun k : ℕ => (x ^ 10) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hx10
  have he : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) * x ^ sig (2 * k) = (x ^ 10) ^ k := by
    intro k
    have : sig (2 * k) = 10 * k := by simp only [sig]; omega
    rw [this, pow_mul, pow_mul]; simp
  have ho : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * x ^ sig (2 * k + 1) = -(x ^ 3 * (x ^ 10) ^ k) := by
    intro k
    have : sig (2 * k + 1) = 10 * k + 3 := by simp only [sig]; omega
    rw [this, pow_succ, pow_mul, pow_add, pow_mul]; simp; ring
  have hse : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) * x ^ sig (2 * k)) := by
    simp_rw [he]; exact hg
  have hso : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * x ^ sig (2 * k + 1)) := by
    simp_rw [ho]; exact (hg.mul_left _).neg
  have hsplit := tsum_even_add_odd (f := fun n => (-1 : ℝ) ^ n * x ^ sig n) hse hso
  simp only [S]
  rw [← hsplit]
  have e1 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) * x ^ sig (2 * k)) = ∑' k : ℕ, (x ^ 10) ^ k :=
    tsum_congr he
  have e2 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * x ^ sig (2 * k + 1)) =
      ∑' k : ℕ, -(x ^ 3 * (x ^ 10) ^ k) := tsum_congr ho
  rw [e1, e2, tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hx10,
    div_eq_mul_inv]
  ring

theorem part2 : IsLimitValue (3 / 10) := by
  refine ⟨sig, sig_mono, ?_⟩
  let g : ℝ → ℝ := fun x => (1 + x + x ^ 2) / (∑ i ∈ Finset.range 10, x ^ i)
  have hg : Tendsto g (𝓝[<] 1) (𝓝 (3 / 10)) := by
    have hc : ContinuousAt g 1 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num [Finset.sum_range_succ]
    have : g 1 = 3 / 10 := by simp [g, Finset.sum_range_succ]; norm_num
    rw [← this]
    exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  refine hg.congr' ?_
  have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [this] with x hx
  rw [S_eq hx.1 hx.2]
  have hs : (∑ i ∈ Finset.range 10, x ^ i) ≠ 0 := by
    have : 0 < ∑ i ∈ Finset.range 10, x ^ i :=
      Finset.sum_pos (fun i _ => pow_pos hx.1 i) (by simp)
    exact this.ne'
  have h10 : (1 - x ^ 10) ≠ 0 := by
    have := pow_lt_one₀ hx.1.le hx.2 (by norm_num : (10:ℕ) ≠ 0); linarith
  simp only [g]
  rw [div_eq_div_iff hs h10]
  simp [Finset.sum_range_succ]
  ring

end OMA.P_mo_468076

theorem OMA.solution : type_of% @OMA.S_mo_468076.main :=
  ⟨OMA.P_mo_468076.part1, OMA.P_mo_468076.part2⟩
