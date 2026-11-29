import OMAStatements.S_mo_298478

open Set

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ S hS f L hf
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rcases isEmpty_or_nonempty S with he | hn
  · exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken (by positivity), fun a => (he.false a).elim⟩
  let q (x : C(K, ℝ)) (t : K) (a : S) : ℝ :=
    (f a : C(K, ℝ)) t + (L : ℝ) * dist x a
  have hq (x : C(K, ℝ)) : Continuous (fun z : K × S => q x z.1 z.2) := by
    apply Continuous.add
    · exact continuous_eval.comp
        ((continuous_subtype_val.comp (hf.continuous.comp continuous_snd)).prodMk continuous_fst)
    · exact continuous_const.mul (continuous_const.dist (continuous_subtype_val.comp continuous_snd))
  let F (x : C(K, ℝ)) : C(K, ℝ) :=
    ⟨fun t => sInf (q x t '' univ), isCompact_univ.continuous_sInf (hq x)⟩
  have hbd (x : C(K, ℝ)) (t : K) : BddBelow (q x t '' univ) :=
    isCompact_univ.bddBelow_image ((hq x).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hne (x : C(K, ℝ)) (t : K) : (q x t '' univ).Nonempty :=
    univ_nonempty.image _
  have hle (x y : C(K, ℝ)) (t : K) :
      F x t ≤ F y t + (L : ℝ) * dist x y := by
    have hy : Continuous (q y t) :=
      (hq y).comp (continuous_const.prodMk continuous_id)
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hy.continuousOn
    have hmin : F y t = q y t a := by
      apply le_antisymm (csInf_le (hbd y t) (mem_image_of_mem _ (mem_univ a)))
      apply le_csInf (hne y t)
      rintro _ ⟨b, hb, rfl⟩
      exact ha hb
    rw [hmin]
    apply (csInf_le (hbd x t) (mem_image_of_mem _ (mem_univ a))).trans
    change (f a : C(K, ℝ)) t + (L : ℝ) * dist x a ≤
      (f a : C(K, ℝ)) t + (L : ℝ) * dist y a + (L : ℝ) * dist x y
    have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (a : C(K, ℝ))) L.coe_nonneg
    linarith only [ht]
  refine ⟨F, LipschitzWith.of_dist_le_mul fun x y => ?_, fun a => ?_⟩
  · apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    rw [Real.dist_eq, abs_le]
    have hxy := hle x y t
    have hyx := hle y x t
    rw [dist_comm y x] at hyx
    constructor <;> linarith only [hxy, hyx]
  · ext t
    change sInf (q a t '' univ) = (f a : C(K, ℝ)) t
    apply le_antisymm
    · have hh := csInf_le (hbd a t) (mem_image_of_mem (q a t) (mem_univ a))
      simpa [q] using hh
    · apply le_csInf (hne a t)
      rintro _ ⟨b, _, rfl⟩
      have hh := (ContinuousMap.dist_apply_le_dist (f := (f a : C(K, ℝ)))
        (g := (f b : C(K, ℝ))) t).trans (hf.dist_le_mul a b)
      rw [Real.dist_eq] at hh
      have hd := (le_abs_self _).trans hh
      change _ ≤ (L : ℝ) * dist (a : C(K, ℝ)) (b : C(K, ℝ)) at hd
      dsimp [q]
      linarith only [hd]
