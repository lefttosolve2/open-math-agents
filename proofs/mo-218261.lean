import OMAStatements.S_mo_218261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218261.main := by
  intro X _ _
  constructor
  · rintro ⟨hLoc, hSig⟩
    have : LocallyCompactSpace X := hLoc
    have : SigmaCompactSpace X := hSig
    let K : CompactExhaustion X := CompactExhaustion.choice X
    choose f h1 hcomp hsupp hIcc using fun n : ℕ =>
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
    refine ⟨f, hcomp, hIcc, ?_, ?_⟩
    · intro x
      refine monotone_nat_of_le_succ fun n => ?_
      by_cases hx : x ∈ K (n + 1)
      · have hfx : f (n + 1) x = 1 := h1 (n + 1) hx
        rw [hfx]
        exact (hIcc n x).2
      · have h0 : f n x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hsupp n h))
        rw [h0]
        exact (hIcc (n + 1) x).1
    · intro x
      obtain ⟨N, hN⟩ := K.exists_mem x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      exact (h1 n (K.subset hn hN)).symm
  · rintro ⟨f, hcomp, -, -, htend⟩
    have hpos : ∀ x : X, ∃ n : ℕ, 0 < f n x := fun x =>
      ((htend x).eventually (Ioi_mem_nhds zero_lt_one)).exists
    have hWeak : WeaklyLocallyCompactSpace X := by
      refine ⟨fun x => ?_⟩
      obtain ⟨n, hn⟩ := hpos x
      refine ⟨tsupport (f n), hcomp n, ?_⟩
      have hU : IsOpen ((f n) ⁻¹' Set.Ioi (0 : ℝ)) := isOpen_Ioi.preimage (f n).continuous
      refine Filter.mem_of_superset (hU.mem_nhds hn) ?_
      intro y hy
      exact subset_tsupport (f n) (ne_of_gt hy)
    refine ⟨WeaklyLocallyCompactSpace.locallyCompactSpace, ⟨⟨fun n => tsupport (f n), hcomp, ?_⟩⟩⟩
    refine Set.iUnion_eq_univ_iff.mpr fun x => ?_
    obtain ⟨n, hn⟩ := hpos x
    exact ⟨n, subset_tsupport (f n) (ne_of_gt hn)⟩
