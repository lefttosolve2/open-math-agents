import OMAStatements.S_mo_457054
import Mathlib

namespace P11j0D457054
open Filter Set

theorem bound (X : ℝ → ℝ → ℝ) (x : ℝ)
    (hX : ∀ t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Ici 0) t)
    (t : ℝ) (ht : 0 < t) : (X x t) ^ 2 ≤ 1 / (2 * t) := by
  have hd : ∀ s, 0 < s → HasDerivAt (X x) (-(X x s) ^ 3) s := fun s hs =>
    (hX s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hc : ContinuousOn (X x) (Icc 0 t) :=
    fun s hs => (hX s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  let g := fun s => (X x s) ^ 2
  have hgc : ContinuousOn g (Icc 0 t) := hc.pow 2
  have hgd (s : ℝ) (hs : 0 < s) : HasDerivAt g (2 * X x s * (-(X x s) ^ 3)) s :=
    ((hd s hs).pow 2).congr_deriv (by norm_num)
  have hanti : AntitoneOn g (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hgc
    · rw [interior_Icc]
      exact fun s hs => (hgd s hs.1).hasDerivWithinAt
    · intro s _
      nlinarith [show 0 ≤ (X x s) ^ 4 by positivity]
  by_contra! hcon
  have gp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < g s :=
    ((by positivity : 0 < 1 / (2 * t)).trans hcon).trans_le (hanti hs ⟨ht.le, le_rfl⟩ hs.2)
  let h := fun s => 1 / g s
  have hhd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt h 2 s := by
    have g0 := gp s (Ioo_subset_Icc_self hs)
    refine ((hasDerivAt_const s (1:ℝ)).div (hgd s hs.1) g0.ne').congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 g0.ne')]
    dsimp [g]
    ring
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope h (fun _ => (2:ℝ)) ht
    (continuousOn_const.div hgc fun s hs => (gp s hs).ne') hhd
  rw [sub_zero, eq_div_iff ht.ne'] at he
  have h0 : 0 ≤ h 0 := by dsimp [h, g]; positivity
  have hh : 2 * t ≤ 1 / g t := by change 2 * t ≤ h t; linarith
  rw [le_div_iff₀ (gp t ⟨ht.le, le_rfl⟩)] at hh
  exact (not_le_of_gt hcon) ((le_div_iff₀ (by positivity)).2 (by linarith))

end P11j0D457054

open Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X _ hX t ht
  refine ⟨fun y => 1 / (1 + y ^ 2), ?_, ?_, ?_⟩
  · apply Continuous.div continuous_const (by fun_prop)
    intro y; positivity
  · have h1 : Tendsto (fun y : ℝ => 1 + y ^ 2) (cocompact ℝ) atTop := by
      apply tendsto_atTop_add_const_left
      have h2 : Tendsto (fun y : ℝ => ‖y‖ ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop (by norm_num)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
      simpa [Real.norm_eq_abs, sq_abs] using h2
    simp only [one_div]
    exact h1.inv_tendsto_atTop
  · intro hcon
    set c := 1 / (1 + 1 / (2 * t)) with hc
    have cpos : 0 < c := by positivity
    have hev := hcon.eventually (gt_mem_nhds cpos)
    obtain ⟨x, hx⟩ := hev.exists
    have hb := P11j0D457054.bound X x (hX x) t ht
    have : c ≤ 1 / (1 + X x t ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
