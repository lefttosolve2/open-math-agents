import OMAStatements.S_mo_212866
import Mathlib
/-- assocDefect = gerstComp − hochDiff2; second components of the square-zero products differ by Hochschild coboundaries; pentagon identity for the deformed product; geometric series inverse. -/
theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  open OMA.S_mo_212866 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ μ
    have hkey : ∀ (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S),
        assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
      intro μ x y z
      simp only [assocDefect, gerstComp, hochDiff2, map_add, LinearMap.add_apply]
      noncomm_ring
    simp only [hkey μ, sub_eq_zero]
    exact ⟨fun H x y z => (H x y z).symm, fun H x y z => (H x y z).symm⟩
  · intro R S _ _ _ μ μ'
    refine ⟨⟨fun H x y z => ?_, fun H a₀ a₁ b₀ b₁ c₀ c₁ => ?_⟩, fun φ => ⟨fun H x y => ?_, fun H a₀ a₁ b₀ b₁ => ?_⟩⟩
    · have e := congrArg Prod.snd (H x 0 y 0 z 0)
      simp only [mul_zero, zero_mul, add_zero, zero_add] at e
      rw [← sub_eq_zero] at e
      simp only [hochDiff2]
      rw [← neg_eq_zero, ← e]
      noncomm_ring
    · have h := H a₀ b₀ c₀
      simp only [hochDiff2] at h
      simp only
      refine Prod.ext (by simp [mul_assoc]) ?_
      simp only
      rw [← sub_eq_zero, ← neg_zero, ← h]
      noncomm_ring
    · have e := congrArg Prod.snd (H x 0 y 0)
      simp only [mul_zero, zero_mul, add_zero, zero_add] at e
      rw [← sub_eq_zero] at e
      simp only [hochDiff1]
      rw [← sub_eq_zero, ← e]
      noncomm_ring
    · have h := H a₀ b₀
      simp only [hochDiff1] at h
      rw [← sub_eq_zero] at h
      simp only
      refine Prod.ext rfl ?_
      simp only
      rw [← sub_eq_zero, ← h]
      noncomm_ring
  · intro R S _ _ _ J M hJM μ hμM hAJ hμJ hAM
    obtain ⟨s, hs⟩ : ∃ s : S → S → S, ∀ u v, s u v = u * v + μ u v := ⟨_, fun _ _ => rfl⟩
    have hA : ∀ a b c, assocDefect μ a b c = s (s a b) c - s a (s b c) := by
      intro a b c; simp only [hs, assocDefect]
    have sl : ∀ u v w, s (u - v) w = s u w - s v w := by
      intro u v w; simp only [hs, sub_mul, map_sub, LinearMap.sub_apply]; abel
    have sr : ∀ u v w, s w (u - v) = s w u - s w v := by
      intro u v w; simp only [hs, mul_sub, map_sub]; abel
    have pent : ∀ a b c d, s a (assocDefect μ b c d) - assocDefect μ (s a b) c d +
        assocDefect μ a (s b c) d - assocDefect μ a b (s c d) + s (assocDefect μ a b c) d = 0 := by
      intro a b c d
      simp only [hA, sl, sr]
      abel
    have A1 : ∀ u v c d, assocDefect μ (u + v) c d = assocDefect μ u c d + assocDefect μ v c d := by
      intro u v c d
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]; abel
    have A2 : ∀ u v c d, assocDefect μ c (u + v) d = assocDefect μ c u d + assocDefect μ c v d := by
      intro u v c d
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]; abel
    have A3 : ∀ u v c d, assocDefect μ c d (u + v) = assocDefect μ c d u + assocDefect μ c d v := by
      intro u v c d
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]; abel
    refine ⟨fun x y z w => ?_, fun η hηJ hηM x y z => ?_, ?_⟩
    · have e1 : x * assocDefect μ y z w = s x (assocDefect μ y z w) := by
        rw [hs, (hμJ x _ (hAJ y z w)).1, add_zero]
      have e5 : assocDefect μ x y z * w = s (assocDefect μ x y z) w := by
        rw [hs, (hμJ w _ (hAJ x y z)).2, add_zero]
      have e2 : assocDefect μ (x * y) z w = assocDefect μ (s x y) z w := by
        rw [hs, A1, (hAM _ (hμM x y) z w).1, add_zero]
      have e3 : assocDefect μ x (y * z) w = assocDefect μ x (s y z) w := by
        rw [hs, A2, (hAM _ (hμM y z) x w).2.1, add_zero]
      have e4 : assocDefect μ x y (z * w) = assocDefect μ x y (s z w) := by
        rw [hs, A3, (hAM _ (hμM z w) x y).2.2, add_zero]
      simp only [hochDiff3]
      rw [e1, e2, e3, e4, e5]
      exact pent x y z w
    · have z1 : ∀ x y z, μ (η x y) z = 0 := fun x y z => (hμJ z _ (hηJ x y)).2
      have z2 : ∀ x y z, μ x (η y z) = 0 := fun x y z => (hμJ x _ (hηJ y z)).1
      have z3 : ∀ x y z, η (μ x y) z = 0 := fun x y z => (hηM z _ (hμM x y)).2
      have z4 : ∀ x y z, η (η x y) z = 0 := fun x y z => (hηM z _ (hJM (hηJ x y))).2
      have z5 : ∀ x y z, η x (μ y z) = 0 := fun x y z => (hηM x _ (hμM y z)).1
      have z6 : ∀ x y z, η x (η y z) = 0 := fun x y z => (hηM x _ (hJM (hηJ y z))).1
      simp only [assocDefect, hochDiff2, LinearMap.add_apply, map_add, z1, z2, z3, z4, z5, z6,
        add_zero]
      noncomm_ring
    · have hd : ∀ η : S →ₗ[R] S →ₗ[R] S, (∀ x y : S, η x y ∈ J) →
          (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) → ∀ x y z,
          assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
        intro η hηJ hηM x y z
        have z1 : ∀ x y z, μ (η x y) z = 0 := fun x y z => (hμJ z _ (hηJ x y)).2
        have z2 : ∀ x y z, μ x (η y z) = 0 := fun x y z => (hμJ x _ (hηJ y z)).1
        have z3 : ∀ x y z, η (μ x y) z = 0 := fun x y z => (hηM z _ (hμM x y)).2
        have z4 : ∀ x y z, η (η x y) z = 0 := fun x y z => (hηM z _ (hJM (hηJ x y))).2
        have z5 : ∀ x y z, η x (μ y z) = 0 := fun x y z => (hηM x _ (hμM y z)).1
        have z6 : ∀ x y z, η x (η y z) = 0 := fun x y z => (hηM x _ (hJM (hηJ y z))).1
        simp only [assocDefect, hochDiff2, LinearMap.add_apply, map_add, z1, z2, z3, z4, z5, z6,
          add_zero]
        noncomm_ring
      constructor
      · rintro ⟨η, h1, h2, h3⟩
        exact ⟨η, h1, h2, fun x y z => by
          have := h3 x y z; rw [hd η h1 h2, sub_eq_zero] at this; exact this⟩
      · rintro ⟨η, h1, h2, h3⟩
        exact ⟨η, h1, h2, fun x y z => by rw [hd η h1 h2, sub_eq_zero]; exact h3 x y z⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro R S _ _ _ φ N hN
      simp only
      have hz : (-φ) ^ N = 0 := by
        calc (-φ) ^ N = ((-1 : Module.End R S) * φ) ^ N := by congr 1
          _ = (-1) ^ N * φ ^ N := (Commute.neg_one_left φ).mul_pow N
          _ = 0 := by rw [hN, mul_zero]
      constructor
      · have := mul_neg_geom_sum (-φ) N
        rw [sub_neg_eq_add, hz, sub_zero] at this
        exact this
      · have := geom_sum_mul_neg (-φ) N
        rw [sub_neg_eq_add, hz, sub_zero] at this
        exact this
    · intro R S _ _ _ g μ hμ
      have hkey : ∀ (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S),
          assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
        intro μ x y z
        simp only [assocDefect, gerstComp, hochDiff2, map_add, LinearMap.add_apply]
        noncomm_ring
      let f : S → S → S := fun x y => g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y
      let μ' : S →ₗ[R] S →ₗ[R] S := LinearMap.mk₂ R f
        (fun m₁ m₂ n => by
          simp only [f, map_add, add_mul, LinearMap.add_apply]; abel)
        (fun c m n => by
          simp only [f, map_smul, smul_mul_assoc, LinearMap.smul_apply, ← smul_add, smul_sub])
        (fun m n₁ n₂ => by
          simp only [f, map_add, mul_add]; abel)
        (fun c m n => by
          simp only [f, map_smul, mul_smul_comm, ← smul_add, smul_sub])
      have hμ' : ∀ x y, x * y + μ' x y = g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) := by
        intro x y; simp only [μ', LinearMap.mk₂_apply, f]; abel
      refine ⟨μ', fun x y => rfl, fun x y z => ?_⟩
      have h0 : assocDefect μ' x y z = 0 := by
        have := hμ (g.symm x) (g.symm y) (g.symm z)
        simp only [assocDefect] at this ⊢
        rw [hμ', hμ', hμ', hμ']
        simp only [LinearEquiv.symm_apply_apply]
        rw [← map_sub, this, map_zero]
      rw [hkey μ', sub_eq_zero] at h0
      exact h0.symm
    · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hbr x hx
      simp only [mcSet, Set.mem_ofPred_eq] at hx ⊢
      rw [← hd, ← hbr, ← map_smul, ← map_add, hx, map_zero]
