import OMAStatements.S_mo_285978
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_285978

lemma Z_mem (z : Z) : z.1.2 = level z.1.1 := by
  obtain ⟨n, hn⟩ := z.2
  rw [← hn]; rfl

lemma f_inj : Function.Injective (fun z : Z => ((z.1.1 : ℝ))^2) := by
  intro a b h
  have h' : (a.1.1 : ℝ) = b.1.1 := by
    have := (pow_left_inj₀ (Nat.cast_nonneg a.1.1) (Nat.cast_nonneg b.1.1) two_ne_zero).mp h
    exact this
  have h2 : a.1.1 = b.1.1 := by exact_mod_cast h'
  exact Subtype.ext (Prod.ext h2 (by rw [Z_mem a, Z_mem b, h2]))

lemma g_inj : Function.Injective (fun z : Z => z.1.1) := by
  intro a b h
  exact Subtype.ext (Prod.ext h (by rw [Z_mem a, Z_mem b]; simp only at h; rw [h]))

end OMA_Helpers

open OMA.S_mo_285978 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285978.main := by
  have hclosed : IsClosed Z := by
    have : Z = {w : ℕ × ℝ | w.2 = level w.1} := by
      ext w
      constructor
      · rintro ⟨n, rfl⟩; rfl
      · intro h
        exact ⟨w.1, Prod.ext rfl h.symm⟩
    rw [this]
    exact isClosed_eq continuous_snd ((continuous_of_discreteTopology (f := level)).comp continuous_fst)
  have h1 : DiscreteTopology Z :=
    DiscreteTopology.of_continuous_injective (f := fun z : Z => z.1.1)
      (continuous_fst.comp continuous_subtype_val) g_inj
  refine ⟨hclosed, MetricSpace.induced _ f_inj inferInstance, ?_, ?_, ?_⟩
  · let dm : MetricSpace Z := MetricSpace.induced _ f_inj (inferInstance : MetricSpace ℝ)
    have hs : ∀ a : Z, @IsOpen Z dm.toUniformSpace.toTopologicalSpace {a} := by
      intro a
      refine (@Metric.isOpen_singleton_iff Z dm.toPseudoMetricSpace a).mpr ⟨1, one_pos, fun b hb => ?_⟩
      apply f_inj
      have hb' : |((b.1.1 : ℝ))^2 - ((a.1.1 : ℝ))^2| < 1 := hb
      rw [abs_lt] at hb'
      have e1 : (b.1.1)^2 < (a.1.1)^2 + 1 := by
        have : ((b.1.1)^2 : ℝ) < (a.1.1)^2 + 1 := by linarith
        exact_mod_cast this
      have e2 : (a.1.1)^2 < (b.1.1)^2 + 1 := by
        have : ((a.1.1)^2 : ℝ) < (b.1.1)^2 + 1 := by linarith
        exact_mod_cast this
      have : (b.1.1)^2 = (a.1.1)^2 := by omega
      show ((b.1.1 : ℝ))^2 = ((a.1.1 : ℝ))^2
      exact_mod_cast this
    have hd : @DiscreteTopology Z dm.toUniformSpace.toTopologicalSpace :=
      @discreteTopology_iff_isOpen_singleton Z dm.toUniformSpace.toTopologicalSpace |>.mpr hs
    exact (@DiscreteTopology.eq_bot Z _ hd).trans h1.eq_bot.symm
  · intro z z' h
    rw [Z_mem z, Z_mem z'] at h
    have h2 : z.1.1 = z'.1.1 := by
      have := inv_inj.mp h
      have : (z.1.1 : ℝ) = z'.1.1 := by linarith
      exact_mod_cast this
    have := g_inj h2
    subst this
    change |((z.1.1 : ℝ))^2 - ((z.1.1 : ℝ))^2| = _
    simp
  · rintro ⟨D, hc, hh, hd⟩
    have hg : Continuous (fun q : ℝ => @dist (ℕ × ℝ) D.toDist ((0 : ℕ), q) ((0 : ℕ), (1:ℝ))) := by
      have : Continuous (fun q : ℝ => (((0:ℕ), q), ((0:ℕ), (1:ℝ)))) := by fun_prop
      exact hc.comp this
    have ht : Filter.Tendsto (fun m : ℕ => level m) Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr (fun n => ?_)
      simp [level]
    have ht2 := (hg.tendsto 0).comp ht
    obtain ⟨B, hB⟩ := ht2.bddAbove_range
    have hB' : ∀ m : ℕ, @dist (ℕ × ℝ) D.toDist ((0 : ℕ), level m) ((0 : ℕ), (1:ℝ)) ≤ B :=
      fun m => hB ⟨m, rfl⟩
    set m := ⌈B⌉₊ + 2 with hm
    have hmB : B + 2 ≤ (m : ℝ) := by
      have := Nat.le_ceil B
      rw [hm]; push_cast; linarith
    have h3 := hd ⟨graphPoint m, m, rfl⟩ ⟨graphPoint 0, 0, rfl⟩
    have h4 : (m : ℝ)^2 ≤ @dist (ℕ × ℝ) D.toDist (m, level m) ((0:ℕ), (1:ℝ)) := by
      have : |((m : ℝ))^2 - ((0:ℕ) : ℝ)^2| ≤ @dist (ℕ × ℝ) D.toDist (m, level m) ((0:ℕ), (1:ℝ)) := by
        have h5 : graphPoint 0 = ((0:ℕ), (1:ℝ)) := by simp [graphPoint, level]
        rw [← h5]
        exact h3
      simpa using this
    have h6 : @dist (ℕ × ℝ) D.toDist (m, level m) ((0:ℕ), (1:ℝ)) ≤
        @dist (ℕ × ℝ) D.toDist (m, level m) ((0:ℕ), level m) +
        @dist (ℕ × ℝ) D.toDist ((0:ℕ), level m) ((0:ℕ), (1:ℝ)) :=
      @dist_triangle (ℕ × ℝ) D.toPseudoMetricSpace _ _ _
    have h7 : @dist (ℕ × ℝ) D.toDist ((m:ℕ), level m) ((0:ℕ), level m) = m := by
      rw [hh]
      show |((m:ℕ):ℝ) - ((0:ℕ):ℝ)| = _
      simp
    have h8 := hB' m
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have h9 : (m:ℝ)^2 ≤ m + B := by linarith
    nlinarith
