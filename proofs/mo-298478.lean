import OMAStatements.S_mo_298478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ A f L hA hf
  by_cases hne : Nonempty A
  · obtain ⟨C, hC⟩ := hA.isBounded.exists_norm_le
    have hlow : ∀ (a : A) (k : K), -C ≤ (f a : C(K, ℝ)) k := by
      intro a k
      have h1 := ContinuousMap.norm_coe_le_norm (f a : C(K, ℝ)) k
      have h2 := hC _ (f a).2
      have h3 := neg_abs_le ((f a : C(K, ℝ)) k)
      rw [Real.norm_eq_abs] at h1
      linarith
    have hbdd : ∀ (y : C(K, ℝ)) (k : K), BddBelow (Set.range fun a : A =>
        (f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ))) := by
      intro y k
      refine ⟨-C, ?_⟩
      rintro _ ⟨a, rfl⟩
      have := hlow a k
      have : (0:ℝ) ≤ L * dist y (a : C(K, ℝ)) := by positivity
      linarith
    have hcont : ∀ y : C(K, ℝ), Continuous fun k : K =>
        ⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ))) := by
      intro y
      have : CompactSpace A := isCompact_iff_compactSpace.mp hA
      have hfc : Continuous fun a : A => (f a : C(K, ℝ)) := continuous_subtype_val.comp hf.continuous
      have h := IsCompact.continuous_sInf (f := fun (k : K) (a : A) =>
        (f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ))) (K := Set.univ) isCompact_univ (by
          have e : Continuous fun p : K × A => (f p.2 : C(K, ℝ)) p.1 :=
            (ContinuousEval.continuous_eval (F := C(K, ℝ)) (X := K) (Y := ℝ)).comp
              ((hfc.comp continuous_snd).prodMk continuous_fst)
          have e2 : Continuous fun p : K × A => (L:ℝ) * dist y (p.2 : C(K, ℝ)) :=
            continuous_const.mul (continuous_const.dist (continuous_subtype_val.comp continuous_snd))
          exact e.add e2)
      simpa [Set.image_univ, sInf_range] using h
    have key : ∀ (y y' : C(K, ℝ)) (k : K),
        (⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ)))) ≤
        (⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y' (a : C(K, ℝ)))) + L * dist y y' := by
      intro y y' k
      have : (⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ)))) - L * dist y y' ≤
          (⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y' (a : C(K, ℝ)))) := by
        refine le_ciInf fun a => ?_
        have h1 := ciInf_le (hbdd y k) a
        have h2 : dist y (a : C(K, ℝ)) ≤ dist y y' + dist y' (a : C(K, ℝ)) := dist_triangle _ _ _
        have h3 : (L:ℝ) * dist y (a : C(K, ℝ)) ≤ L * (dist y y' + dist y' (a : C(K, ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      linarith
    refine ⟨fun y => ⟨fun k => ⨅ a : A, ((f a : C(K, ℝ)) k + L * dist y (a : C(K, ℝ))), hcont y⟩, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      refine (ContinuousMap.dist_le (by positivity)).mpr fun k => ?_
      rw [Real.dist_eq, abs_le]
      have h1 := key y y' k
      have h2 := key y' y k
      rw [dist_comm y' y] at h2
      show _ ≤ _ ∧ _ ≤ _
      constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith
    · intro a
      ext k
      show (⨅ b : A, ((f b : C(K, ℝ)) k + L * dist (a : C(K, ℝ)) (b : C(K, ℝ)))) = _
      apply le_antisymm
      · have := ciInf_le (hbdd a k) a
        simpa using this
      · refine le_ciInf fun b => ?_
        have h1 : dist (f b) (f a) ≤ L * dist b a := hf.dist_le_mul b a
        have h2 : dist ((f b : C(K, ℝ)) k) ((f a : C(K, ℝ)) k) ≤ dist (f b : C(K, ℝ)) (f a) :=
          ContinuousMap.dist_apply_le_dist k
        have h3 : dist (b : C(K, ℝ)) a = dist (a : C(K, ℝ)) b := dist_comm _ _
        have h4 : dist (f b) (f a) = dist (f b : C(K, ℝ)) (f a) := rfl
        have h5 : dist b a = dist (b : C(K, ℝ)) a := rfl
        rw [Real.dist_eq, abs_le] at h2
        rw [h4, h5, h3] at h1
        show (f a : C(K, ℝ)) k ≤ (f b : C(K, ℝ)) k + L * dist (a : C(K, ℝ)) (b : C(K, ℝ))
        linarith [h2.1, h2.2]
  · refine ⟨fun _ => 0, (LipschitzWith.const _).weaken (by simp), ?_⟩
    intro a
    exact absurd ⟨a⟩ hne
