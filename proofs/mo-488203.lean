import OMAStatements.S_mo_488203
import Mathlib

namespace OMA.P488203

open Filter Topology

/-- The single function of the constant sequence: `x ↦ cos (π / x)`. -/
noncomputable def g : ℝ → ℝ := fun x => Real.cos (Real.pi / x)

/-- The exceptional points `1 / (n + 1)`, which tend to `0`. -/
noncomputable def an : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)

/-- The limits `L n = g (an n) = (-1) ^ (n + 1)`. -/
def L : ℕ → ℝ := fun n => (-1) ^ (n + 1)

theorem an_ne (n : ℕ) : an n ≠ 0 := by
  unfold an; positivity

theorem g_an (n : ℕ) : g (an n) = L n := by
  unfold g an L
  have : Real.pi / (1 / ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [this, Real.cos_nat_mul_pi]

theorem L_not_tendsto (ℓ : ℝ) : ¬ Tendsto L atTop (𝓝 ℓ) := by
  intro h
  have hmono1 : StrictMono (fun n : ℕ => 2 * n) := fun a b hab => by dsimp only; omega
  have hmono2 : StrictMono (fun n : ℕ => 2 * n + 1) := fun a b hab => by dsimp only; omega
  have h1 := h.comp hmono1.tendsto_atTop
  have h2 := h.comp hmono2.tendsto_atTop
  have e1 : L ∘ (fun n : ℕ => 2 * n) = fun _ => -1 := by
    funext n; simp [L, pow_succ, pow_mul]
  have e2 : L ∘ (fun n : ℕ => 2 * n + 1) = fun _ => 1 := by
    funext n; simp [L, pow_succ, pow_mul]
  rw [e1] at h1
  rw [e2] at h2
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

end OMA.P488203

open OMA.P488203 OMA.S_mo_488203 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488203.main) := by
  intro h
  have hT : Tendsto an atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : TendstoUniformlyOn (fun _ : ℕ => g) g atTop (Dom 0 an) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      Eventually.of_forall fun _ x _ => by simpa using hε
  have hL : ∀ n, Tendsto ((fun _ : ℕ => g) n) (𝓝[Dom 0 an] (an n)) (𝓝 (L n)) := by
    intro n
    show Tendsto g _ _
    rw [← g_an n]
    have hc : ContinuousAt g (an n) :=
      Real.continuous_cos.continuousAt.comp
        (continuousAt_const.div continuousAt_id (an_ne n))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ℓ, hℓ, -⟩ := h (fun _ => g) g 0 an L hT an_ne hU hL
  exact L_not_tendsto ℓ hℓ
