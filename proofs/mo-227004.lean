import OMAStatements.S_mo_227004
import Mathlib.Tactic

open OMA.S_mo_227004 in
/-- Block idempotent algebra; torsion-freeness forces retractions of rational equivalences to be
inverses; graded retractions are built from `s₀` and the inverses of `f i` (`i ≥ 1`). -/
theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n m e₁ e₂ h1 h2
    unfold karDirectSum karCompl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.fromBlocks_multiply]
      simp [h1, h2]
    · rw [sub_mul, one_mul, mul_sub, mul_one, h1, sub_self, sub_zero]
    · rw [mul_sub, mul_one, h1, sub_self]
    · rw [sub_mul, one_mul, h1, sub_self]
    · abel
  · intro A B _ _ j htf ⟨hinj, hrat⟩ s hs
    refine ⟨hinj, fun y => ⟨s y, ?_⟩⟩
    obtain ⟨k, hk, x, hx⟩ := hrat y
    have e : k • j (s y) = j x := by
      rw [← map_nsmul j k (s y), ← map_nsmul s k y, hx, hs]
    have : y - j (s y) = 0 := htf k _ hk (by rw [smul_sub, hx, e, sub_self])
    exact (sub_eq_zero.mp this).symm
  · intro R M N _ _ actM actN hactM0 hactN_add f hequiv hinj0 hbij
    refine ⟨?_, ?_, ?_⟩
    · intro s hs i hi y
      obtain ⟨x, rfl⟩ := (hbij i hi).2 y
      rw [hs]
    · intro htf hrat s hs i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine ⟨hinj0, fun y => ⟨s 0 y, ?_⟩⟩
        obtain ⟨k, hk, x, hx⟩ := hrat.2 y
        have e : k • f 0 (s 0 y) = f 0 x := by
          rw [← map_nsmul (f 0) k (s 0 y), ← map_nsmul (s 0) k y, hx, hs]
        have : y - f 0 (s 0 y) = 0 := htf k _ hk (by rw [smul_sub, hx, e, sub_self])
        exact (sub_eq_zero.mp this).symm
      · exact hbij i hi
    · intro s₀ hs₀ hequiv0
      constructor
      · rintro ⟨s, hs0, hsf, hseq⟩ i hi r y hy
        have h1 : s (i + 0) (actN i 0 r y) = actM i 0 r (s 0 y) := hseq i 0 r y
        rw [hs0, hy, hactM0] at h1
        obtain ⟨x, hx⟩ := (hbij (i + 0) (by omega)).2 (actN i 0 r y)
        rw [← hx] at h1 ⊢
        rw [hsf] at h1
        rw [h1, map_zero]
      · intro hker
        let s : ∀ i, N i →+ M i := fun i => match i with
          | 0 => s₀
          | k + 1 => (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).symm.toAddMonoidHom
        have hsf : ∀ i x, s i (f i x) = x := by
          intro i x
          cases i with
          | zero => exact hs₀ x
          | succ k => exact (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).symm_apply_apply x
        have hfs : ∀ i, 1 ≤ i → ∀ y, f i (s i y) = y := by
          intro i hi y
          cases i with
          | zero => omega
          | succ k => exact (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).apply_symm_apply y
        refine ⟨s, rfl, hsf, ?_⟩
        have gen : ∀ i j (r : R i) (y : N j), 1 ≤ i + j →
            actN i j r y = actN i j r (f j (s j y)) →
            s (i + j) (actN i j r y) = actM i j r (s j y) := by
          intro i j r y h hh
          apply (hbij (i + j) h).1
          rw [hfs _ h, hequiv, ← hh]
        intro i j r y
        rcases i with _ | i <;> rcases j with _ | j
        · exact hequiv0 r y
        · exact gen _ _ r y (by omega) (by rw [hfs _ (by omega)])
        · refine gen _ _ r y (by omega) ?_
          show actN (i + 1) 0 r y = actN (i + 1) 0 r (f 0 (s₀ y))
          calc actN (i + 1) 0 r y = actN (i + 1) 0 r ((y - f 0 (s₀ y)) + f 0 (s₀ y)) := by
                rw [sub_add_cancel]
            _ = actN (i + 1) 0 r (f 0 (s₀ y)) := by
                rw [hactN_add, hker (i + 1) (by omega) r _ (by rw [map_sub, hs₀, sub_self]), zero_add]
        · exact gen _ _ r y (by omega) (by rw [hfs _ (by omega)])
