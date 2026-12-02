import OMAStatements.S_mo_311641
import Mathlib

namespace OMA.R_mo_311641_R1

open OMA.S_mo_311641
open Filter
open scoped Topology

/-- Each incidence class has at most one labelled configuration for each
permutation of the chosen halfplanes. -/
private theorem labeledCount_le_factorial_mul (n : ℕ) :
    {R : RegionRows n | Realizable R}.ncard ≤ n.factorial * incidenceCount n := by
  classical
  let S := {R : RegionRows n | Realizable R}
  let C := relabelingClass '' S
  let rep (c : C) : RegionRows n := c.property.choose
  have rep_eq (c : C) : relabelingClass (rep c) = c.val := c.property.choose_spec.2
  let build (z : Equiv.Perm (Fin n) × C) : RegionRows n :=
    Finset.univ.filter (fun w => w ∘ z.1 ∈ rep z.2)
  have cover : S ⊆ build '' Set.univ := by
    intro r hr
    let c : C := ⟨relabelingClass r, ⟨r, hr, rfl⟩⟩
    have mem : r ∈ relabelingClass (rep c) := by
      rw [rep_eq]
      exact ⟨Equiv.refl _, fun _ => Iff.rfl⟩
    obtain ⟨σ, hσ⟩ := mem
    refine ⟨(σ, c), Set.mem_univ _, ?_⟩
    ext w
    simpa [build] using (hσ w).symm
  calc
    S.ncard ≤ (build '' Set.univ).ncard := Set.ncard_le_ncard cover
    _ ≤ (Set.univ : Set (Equiv.Perm (Fin n) × C)).ncard := Set.ncard_image_le
    _ = n.factorial * incidenceCount n := by
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_perm, Nat.card_fin, Nat.card_coe_set_eq]
      rfl

private theorem factorial_log_bounds (n : ℕ) (hn : 0 < n) :
    n * Real.log (n : ℝ) - n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ n * Real.log (n : ℝ) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (n : ℝ)^n / n.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp (n : ℝ) hx.le n
  have h := Real.log_le_log (div_pos (pow_pos hx _) hf) hp
  rw [Real.log_div (pow_ne_zero n hx.ne') hf.ne', Real.log_pow, Real.log_exp] at h
  have hupper : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have u := Real.log_le_log hf hupper
  rw [Real.log_pow] at u
  exact ⟨by linarith, u⟩

private theorem log_inv_limit : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The n-th Taylor term of exp(n) already gives the logarithmic form of Stirling's formula. -/
private theorem factorial_log_limit :
    Tendsto (fun n : ℕ => Real.log (n.factorial : ℝ) / (n * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - (Real.log (n : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub log_inv_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_pos hn'
    have hd : (0 : ℝ) < n * Real.log (n : ℝ) := mul_pos (by linarith) hl
    apply (le_div_iff₀ hd).2
    calc
      _ = n * Real.log (n : ℝ) - n := by field_simp
      _ ≤ _ := (factorial_log_bounds n (by omega)).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hd : (0 : ℝ) < n * Real.log (n : ℝ) := mul_pos (by linarith) (Real.log_pos hn')
    simpa using (div_le_iff₀ hd).2 (by simpa using (factorial_log_bounds n (by omega)).2)

/-- The leading exponent when the lines carry distinct names. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => Real.log (({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard : ℝ) / (n * Real.log (n : ℝ))) atTop (𝓝 4)

/-- Counting relabelings. A particular unlabelled structure contributes
between n!/(4n) and n! labelled representatives. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n.factorial * incidenceCount n ≤ (4*n) * ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard

/-- Decision complexity of the recognition question. -/
def H3 : Prop := Recognition.Complete @Realizable

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_311641.main := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  let base (n : ℕ) := Real.log (({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard : ℝ) / (n * Real.log (n : ℝ)) -
    Real.log (n.factorial : ℝ) / (n * Real.log (n : ℝ))
  have hb : Tendsto base atTop (𝓝 3) := by
    simpa [base,show (4:ℝ)-1=3 by norm_num] using (show Tendsto _ _ _ from h1).sub factorial_log_limit
  have hu : Tendsto (fun n : ℕ => base n + 4 * (Real.log (n : ℝ))⁻¹) atTop (𝓝 3) := by
    simpa using hb.add ((tendsto_const_nhds (x := (4 : ℝ))).mul log_inv_limit)
  have positiveLabels : ∀ᶠ n : ℕ in atTop, 0 < ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard := by
    filter_upwards [(tendsto_order.mp h1).1 0 (by norm_num)] with n hn
    by_contra! hz
    have hz' : ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard = 0 := by omega
    simp [hz'] at hn
  have bounds : ∀ᶠ n : ℕ in atTop,
      base n ≤ Real.log (incidenceCount n : ℝ) / (n * Real.log (n : ℝ)) ∧
      Real.log (incidenceCount n : ℝ) / (n * Real.log (n : ℝ)) ≤
        base n + 4 * (Real.log (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2, positiveLabels] with n hn hL
    have hhigh := h2 n hn
    have hlow : ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard ≤ n.factorial * incidenceCount n := labeledCount_le_factorial_mul n
    have hI : 0 < incidenceCount n := by
      by_contra! hz
      have hz' : incidenceCount n = 0 := by omega
      simp [hz'] at hlow
      omega
    have hL' : (0 : ℝ) < ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard := by exact_mod_cast hL
    have hI' : (0 : ℝ) < incidenceCount n := by exact_mod_cast hI
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hx : (0 : ℝ) < n := by linarith
    have hl := Real.log_pos hn'
    have hd := mul_pos hx hl
    have low := Real.log_le_log hL'
      (show (({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard : ℝ) ≤ n.factorial * (incidenceCount n : ℝ) by exact_mod_cast hlow)
    have high := Real.log_le_log (mul_pos hf hI')
      (show (n.factorial : ℝ) * incidenceCount n ≤ (4 * (n : ℝ)) * ({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard by exact_mod_cast hhigh)
    have hfour : (0 : ℝ) < 4 * n := by positivity
    rw [Real.log_mul hf.ne' hI'.ne'] at low high
    rw [Real.log_mul hfour.ne' hL'.ne'] at high
    have herr := Real.log_le_sub_one_of_pos hfour
    change _ - _ ≤ _ ∧ _ ≤ _ - _ + _
    rw [← sub_div]
    constructor
    · exact (div_le_div_iff_of_pos_right hd).2 (by linarith)
    · apply (div_le_iff₀ hd).2
      calc
        _ ≤ Real.log (({R : RegionRows n | Realizable R} : Set (RegionRows n)).ncard : ℝ) - Real.log (n.factorial : ℝ) + 4 * n := by linarith
        _ = _ := by field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)

end OMA.R_mo_311641_R1
