import OMAStatements.S_mo_227004
import Mathlib

/-!
Part 1 is block multiplication and idempotent algebra. Part 2: for `y` with `k • y = j x`,
`k • (y - j (s y)) = 0`, so torsion-freeness gives `y = j (s y)`. Part 3: in degrees `i ≥ 1`
a retraction of a bijection is its inverse. If a graded retraction extends `s₀`, then for
`y ∈ ker s₀` the element `actN r y` is sent to `actM r 0 = 0`, hence vanishes. Conversely,
put `s₀` in degree `0` and the inverses of `f i` elsewhere; equivariance follows from that
of `f`, using in degree `(i, 0)` the splitting `y = f₀ (s₀ y) + (y - f₀ (s₀ y))`.
-/

open OMA.S_mo_227004 in
theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n m e₁ e₂ h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [karDirectSum, Matrix.fromBlocks_multiply, h1, h2]
    · simp only [karCompl, sub_mul, mul_sub, one_mul, mul_one, h1]
      abel
    · rw [karCompl, mul_sub, mul_one, h1, sub_self]
    · rw [karCompl, sub_mul, one_mul, h1, sub_self]
    · rw [karCompl]
      abel
  · intro A B _ _ j hB hj s hs
    refine ⟨hj.1, fun y => ⟨s y, ?_⟩⟩
    obtain ⟨k, hk, x, hx⟩ := hj.2 y
    have h1 : k • j (s y) = k • y := by rw [← map_nsmul, ← map_nsmul, hx, hs]
    have h2 := hB k (y - j (s y)) hk (by rw [smul_sub, h1, sub_self])
    exact (sub_eq_zero.1 h2).symm
  · intro R M N _ _ actM actN hactM0 hactN_add f hequiv hinj0 hbij
    have P1 : ∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
        ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y := by
      intro s hs i hi y
      obtain ⟨x, rfl⟩ := (hbij i hi).2 y
      rw [hs]
    refine ⟨P1, ?_, ?_⟩
    · intro hT hR s hs i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine ⟨hinj0, fun y => ⟨s 0 y, ?_⟩⟩
        obtain ⟨k, hk, x, hx⟩ := hR.2 y
        have h1 : k • f 0 (s 0 y) = k • y := by rw [← map_nsmul, ← map_nsmul, hx, hs]
        have h2 := hT k (y - f 0 (s 0 y)) hk (by rw [smul_sub, h1, sub_self])
        exact (sub_eq_zero.1 h2).symm
      · exact hbij i hi
    · intro s₀ hs₀ hequiv0
      constructor
      · rintro ⟨s, hs0, hs, hseq⟩ i hi r y hy
        have h1 : s (i + 0) (actN i 0 r y) = 0 := by rw [hseq, hs0, hy, hactM0]
        have h1' : s i (actN i 0 r y) = 0 := h1
        calc actN i 0 r y = f i (s i (actN i 0 r y)) := (P1 s hs i hi _).symm
          _ = f i 0 := by rw [h1']
          _ = 0 := map_zero _
      · intro hker
        let s : ∀ i, N i →+ M i := fun i => match i with
          | 0 => s₀
          | k + 1 => ((AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (Nat.succ_pos k))).symm :
              N (k + 1) ≃+ M (k + 1)).toAddMonoidHom
        have hsf : ∀ i x, s i (f i x) = x := by
          intro i x
          rcases i with _ | k
          · exact hs₀ x
          · exact (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (Nat.succ_pos k))).symm_apply_apply x
        have hfs : ∀ k (y : N (k + 1)), f (k + 1) (s (k + 1) y) = y := fun k y =>
          (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (Nat.succ_pos k))).apply_symm_apply y
        refine ⟨s, rfl, hsf, ?_⟩
        intro i j r y
        rcases j with _ | k
        · rcases i with _ | m
          · exact hequiv0 r y
          · have hz : s₀ (y - f 0 (s₀ y)) = 0 := by rw [map_sub, hs₀, sub_self]
            have hy : y = f 0 (s₀ y) + (y - f 0 (s₀ y)) := by abel
            calc s (m + 1 + 0) (actN (m + 1) 0 r y)
                = s (m + 1 + 0) (actN (m + 1) 0 r (f 0 (s₀ y)) +
                    actN (m + 1) 0 r (y - f 0 (s₀ y))) := by rw [← hactN_add, ← hy]
              _ = s (m + 1 + 0) (f (m + 1 + 0) (actM (m + 1) 0 r (s₀ y))) := by
                rw [hker (m + 1) (by omega) r _ hz, add_zero (actN (m + 1) 0 r (f 0 (s₀ y))),
                  ← hequiv]
              _ = actM (m + 1) 0 r (s₀ y) := hsf _ _
        · calc s (i + (k + 1)) (actN i (k + 1) r y)
              = s (i + (k + 1)) (actN i (k + 1) r (f (k + 1) (s (k + 1) y))) := by rw [hfs k y]
            _ = s (i + (k + 1)) (f (i + (k + 1)) (actM i (k + 1) r (s (k + 1) y))) := by
              rw [hequiv]
            _ = actM i (k + 1) r (s (k + 1) y) := hsf _ _
