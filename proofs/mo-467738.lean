import OMAStatements.S_mo_467738
import Mathlib

/-!
Chain rule along the trajectories, the mean value inequality on `[0, T]` for
`t ↦ F (x t, t)` (derivative zero) and `t ↦ F (y t, t)` (derivative bounded by `ε`),
and the mean value theorem for `z ↦ F (z, T)` between `x T` and `y T`.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy hres hdef hslope
  have hφ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => F (x s, s))
      (OMA.S_mo_467738.residualDefect D x v t) t := fun t ht =>
    (hF (x t, t)).comp_hasDerivAt (f := fun s => (x s, s)) t ((hx t ht).prodMk (hasDerivAt_id' t))
  have hψ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => F (y s, s))
      (OMA.S_mo_467738.residualDefect D y w t) t := fun t ht =>
    (hF (y t, t)).comp_hasDerivAt (f := fun s => (y s, s)) t ((hy t ht).prodMk (hasDerivAt_id' t))
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hT' : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have hA := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hφ t ht).hasDerivWithinAt) (C := 0)
    (fun t ht => by rw [hres t ht, norm_zero]) h0 hT'
  have hB := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hψ t ht).hasDerivWithinAt) (C := ε)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hdef t ht) h0 hT'
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hA
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hB
  have hg : ∀ z, HasDerivAt (fun z => F (z, T))
      (OMA.S_mo_467738.horizontalSlope D z T) z := fun z =>
    (hF (z, T)).comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
  have key : ∀ a b, a < b → (∀ c ∈ Ioo a b, m ≤ |OMA.S_mo_467738.horizontalSlope D c T|) →
      m * (b - a) ≤ |F (b, T) - F (a, T)| := by
    intro a b hab hm'
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun z => F (z, T))
      (fun z => OMA.S_mo_467738.horizontalSlope D z T) hab
      (continuous_iff_continuousAt.mpr (fun z => (hg z).continuousAt)).continuousOn
      (fun z _ => hg z)
    have := hm' c hc
    rw [hc', abs_div, abs_of_pos (sub_pos.mpr hab), le_div_iff₀ (sub_pos.mpr hab)] at this
    exact this
  have hmain : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    rcases lt_trichotomy (x T) (y T) with h | h | h
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact key _ _ h (fun c hc => hslope c (Set.mem_uIcc.mpr (Or.inl ⟨hc.1.le, hc.2.le⟩)))
    · rw [h, sub_self, abs_zero, mul_zero]
      exact abs_nonneg _
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), abs_sub_comm]
      exact key _ _ h (fun c hc => hslope c (Set.mem_uIcc.mpr (Or.inr ⟨hc.1.le, hc.2.le⟩)))
  have htri : |F (y T, T) - F (x T, T)| ≤
      |F (y T, T) - F (y 0, 0)| + |F (y 0, 0) - F (x 0, 0)| := by
    have : F (y T, T) - F (x T, T) =
        (F (y T, T) - F (y 0, 0)) + (F (y 0, 0) - F (x 0, 0)) := by
      have hA' : F (x T, T) = F (x 0, 0) := hA
      rw [hA']
      ring
    rw [this]
    exact abs_add_le _ _
  linarith
