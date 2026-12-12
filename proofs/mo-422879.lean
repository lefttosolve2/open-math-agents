import OMAStatements.S_mo_422879
import Mathlib

/-!
Parts 1-2: direct rewriting. Part 3: finite computation in `ZMod 2 × ZMod 2`.
Part 4: Leibniz rule; the Massey cocycle is the image of
`εD (φ s) * v + εD u * φ t - εD (u * φ b) * v` under `dD`.
Part 5: componentwise identities over `Fin 9`, finite checks by `decide`, and the
explicit primitive `φ s * v + u * φ t - u * φ b * v` of `φ m`, contradicting `¬ I m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ θX θY h1 h2 x hx
    rw [h1, hx, h2]
  · intro R _ h2 Sq1 x y hadd hmul hx hy
    have hx2 : Sq1 (x ^ 2) = 0 := by
      rw [pow_two, hmul, hx]
      linear_combination h2 (x ^ 3)
    have hy2 : Sq1 (y ^ 2) = 0 := by
      rw [pow_two, hmul, hy]
      linear_combination h2 (y ^ 3)
    have hx3 : Sq1 (x ^ 3) = x ^ 4 := by
      rw [show x ^ 3 = x ^ 2 * x by ring, hmul, hx2, hx]
      ring
    have hy3 : Sq1 (y ^ 3) = y ^ 4 := by
      rw [show y ^ 3 = y ^ 2 * y by ring, hmul, hy2, hy]
      ring
    rw [hadd, hx3, hy3]
  · intro mulF4 α oneF4 α2 α3 α4
    decide
  · intro C D _ _ dC εC dD εD φ _ hεε hdε hleib _ hεε' hdε' hleib' hφd hφε a b c s t ha hb hc
      hs ht
    refine ⟨?_, ?_⟩
    · rw [map_sub, hleib, hleib, hs, hc, hdε, ha, map_zero, ht, hεε]
      noncomm_ring
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨εD (φ s) * v + εD u * φ t - εD (u * φ b) * v, ?_⟩
      have hdb : dD (φ b) = 0 := by rw [← hφd, hb, map_zero]
      have hds : dD (φ s) = dD u * φ b := by rw [← hφd, hs, map_mul, hu]
      have hdt : dD (φ t) = φ b * dD v := by rw [← hφd, ht, map_mul, hv]
      have hdub : dD (u * φ b) = dD u * φ b := by rw [hleib', hdb, mul_zero, add_zero]
      rw [map_sub φ, map_mul φ s c, map_mul φ (εC a) t, hφε, hu, hv, map_sub dD, map_add dD,
        hleib', hleib', hleib', hdε', hdε', hdε', hεε', hεε', hεε', hds, hdt, hdub]
      noncomm_ring
  · intro mulB dB oneB aB bB cB sB tB mB I
    have hdB0 : ∀ z : Fin 9 → ZMod 2, z 4 = 0 → z 5 = 0 → dB z = 0 := by
      intro z h4 h5
      funext i
      fin_cases i <;> first | rfl | exact h4 | exact h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, ?_⟩
    · intro x y z
      funext i
      fin_cases i <;> simp [mulB] <;> ring
    · intro x
      constructor <;> funext i <;> fin_cases i <;> simp [mulB, oneB]
    · intro x
      funext i
      fin_cases i <;> rfl
    · intro x y
      funext i
      fin_cases i <;> simp [mulB, dB] <;> ring
    · intro x y hx hdy
      obtain ⟨hdx, hx0, hx2, hx8⟩ := hx
      have hx4 : x 4 = 0 := congrFun hdx 6
      have hx5 : x 5 = 0 := congrFun hdx 7
      have hy4 : y 4 = 0 := congrFun hdy 6
      have hy5 : y 5 = 0 := congrFun hdy 7
      refine ⟨⟨hdB0 _ ?_ ?_, ?_, ?_, ?_⟩, ⟨hdB0 _ ?_ ?_, ?_, ?_, ?_⟩⟩
      · show x 0 * y 4 + x 4 * y 0 = 0
        rw [hx0, hx4]
        ring
      · show x 0 * y 5 + x 5 * y 0 = 0
        rw [hx0, hx5]
        ring
      · show x 0 * y 0 = 0
        rw [hx0]
        ring
      · show x 0 * y 2 + x 2 * y 0 = 0
        rw [hx0, hx2]
        ring
      · show x 0 * y 8 + x 8 * y 0 + x 4 * y 3 = 0
        rw [hx0, hx8, hx4]
        ring
      · show y 0 * x 4 + y 4 * x 0 = 0
        rw [hx4, hy4]
        ring
      · show y 0 * x 5 + y 5 * x 0 = 0
        rw [hx5, hy5]
        ring
      · show y 0 * x 0 = 0
        rw [hx0]
        ring
      · show y 0 * x 2 + y 2 * x 0 = 0
        rw [hx0, hx2]
        ring
      · show y 0 * x 8 + y 8 * x 0 + y 4 * x 3 = 0
        rw [hx0, hx8, hy4]
        ring
    · intro x hdx hx0
      have hx4 : x 4 = 0 := congrFun hdx 6
      refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
      funext i
      fin_cases i
      · show (0 : ZMod 2) = x 0 * x 0
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 1 + x 1 * x 0
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 2 + x 2 * x 0
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 3 + x 3 * x 0
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 4 + x 4 * x 0
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 5 + x 5 * x 0
        rw [hx0]
        ring
      · show x 1 * x 2 = x 0 * x 6 + x 6 * x 0 + x 1 * x 2
        rw [hx0]
        ring
      · show x 2 * x 3 = x 0 * x 7 + x 7 * x 0 + x 2 * x 3
        rw [hx0]
        ring
      · show (0 : ZMod 2) = x 0 * x 8 + x 8 * x 0 + x 4 * x 3
        rw [hx0, hx4]
        ring
    · intro D _ dD εD φ _ _ _ hleib hadd hmul hφd hφε hiff
      have h0 : φ 0 = 0 := by
        calc φ 0 = φ 0 + φ 0 - φ 0 := by abel
          _ = φ (0 + 0) - φ 0 := by rw [hadd]
          _ = 0 := by rw [add_zero, sub_self]
      obtain ⟨u, hu⟩ := (hiff aB (by decide)).mpr (by decide)
      obtain ⟨v, hv⟩ := (hiff cB (by decide)).mpr (by decide)
      have hnot : ¬ ∃ w, φ mB = dD w := fun hex =>
        (by decide : ¬ I mB) ((hiff mB (by decide)).mp hex)
      apply hnot
      refine ⟨φ sB * v + u * φ tB - u * φ bB * v, ?_⟩
      have hdB : dD (φ bB) = 0 := by rw [← hφd, (by decide : dB bB = 0), h0]
      have hdS : dD (φ sB) = dD u * φ bB := by
        rw [← hφd, (by decide : dB sB = mulB aB bB), hmul, hu]
      have hdT : dD (φ tB) = φ bB * dD v := by
        rw [← hφd, (by decide : dB tB = mulB bB cB), hmul, hv]
      rw [(by decide : mB = mulB sB cB + mulB aB tB), hadd, hmul, hmul, hv, hu, map_sub dD,
        map_add dD, hleib, hleib, hleib, hleib, hdS, hdT, hdB, map_mul εD u (φ bB),
        ← hφε sB, ← hφε bB]
      noncomm_ring
