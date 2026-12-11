import OMAStatements.S_mo_455279

open OMA.S_mo_455279

open Filter Topology

namespace OMA.P_mo_455279
end OMA.P_mo_455279

theorem OMA.solution : type_of% @OMA.S_mo_455279.main := by
  intro K V H _ _ _ _ _ J φ E u hE hJ hJu hu hd
  have hmono : ∀ m n, m ≤ n → (trial (K := K) φ m) ≤ trial (K := K) φ n := fun m n h =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
  have hbound : ∀ x : V, ‖J x‖ ≤ Real.sqrt E⁻¹ * ‖x‖ := by
    intro x
    have h1 : ‖J x‖ ^ 2 ≤ (Real.sqrt E⁻¹ * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hE.le), inv_mul_eq_div, le_div_iff₀ hE, mul_comm]
      exact hJ x
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  have hJc : Continuous J := AddMonoidHomClass.continuous_of_bound J _ hbound
  have hJu0 : 0 < ‖J u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hJu) 2
  have hfu : ‖u‖ ^ 2 / ‖J u‖ ^ 2 = E := by
    rw [hu, mul_div_assoc, div_self hJu0.ne', mul_one]
  have hfc : ContinuousAt (fun x : V => ‖x‖ ^ 2 / ‖J x‖ ^ 2) u :=
    ContinuousAt.div (continuous_norm.pow 2).continuousAt
      ((continuous_norm.comp hJc).pow 2).continuousAt hJu0.ne'
  have hlow : ∀ x : V, J x ≠ 0 → E ≤ ‖x‖ ^ 2 / ‖J x‖ ^ 2 := by
    intro x hJx
    have : 0 < ‖J x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hJx) 2
    rw [le_div_iff₀ this]
    exact hJ x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ x in 𝓝 u, J x ≠ 0 ∧ ‖x‖ ^ 2 / ‖J x‖ ^ 2 < E + ε :=
    (hJc.continuousAt.eventually_ne hJu).and
      (hfc.eventually (gt_mem_nhds (by show ‖u‖ ^ 2 / ‖J u‖ ^ 2 < E + ε; rw [hfu]; linarith)))
  obtain ⟨x, ⟨hJx, hfx⟩, hxs⟩ := mem_closure_iff_nhds.mp (hd u) _ hev
  obtain ⟨N, hxN⟩ := Set.mem_iUnion.mp hxs
  refine ⟨N, fun n hn => ?_⟩
  have hxn : x ∈ trial (K := K) φ n := hmono N n hn hxN
  have hne : ({r : ℝ | ∃ y ∈ trial (K := K) φ n, J y ≠ 0 ∧ r = ‖y‖ ^ 2 / ‖J y‖ ^ 2}).Nonempty :=
    ⟨_, x, hxn, hJx, rfl⟩
  have hlb : E ∈ lowerBounds {r : ℝ | ∃ y ∈ trial (K := K) φ n, J y ≠ 0 ∧ r = ‖y‖ ^ 2 / ‖J y‖ ^ 2} := by
    rintro r ⟨y, _, hJy, rfl⟩
    exact hlow y hJy
  have hge := le_csInf hne hlb
  have hle : sInf {r : ℝ | ∃ y ∈ trial (K := K) φ n, J y ≠ 0 ∧ r = ‖y‖ ^ 2 / ‖J y‖ ^ 2}
      ≤ ‖x‖ ^ 2 / ‖J x‖ ^ 2 := csInf_le ⟨E, hlb⟩ ⟨x, hxn, hJx, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
