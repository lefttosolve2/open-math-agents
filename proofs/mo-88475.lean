import OMAStatements.S_mo_88475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx hx0 T hT
  have hg : Continuous (fun t => ‖x t‖) := hx.norm
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) hg.continuousOn
  have hmax' : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ ‖x t₀‖ := fun t ht => hmax ht
  refine ⟨‖x t₀‖, ⟨t₀, ht₀, rfl⟩, ?_, ?_⟩
  · intro r
    constructor
    · intro h
      exact h t₀ ht₀
    · intro h t ht
      exact le_trans (hmax' t ht) h
  · intro R hR
    constructor
    · intro hRM
      have hCne : (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}).Nonempty := ⟨t₀, ht₀, hRM⟩
      have hCcl : IsClosed (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}) :=
        isClosed_Icc.inter (isClosed_le continuous_const hg)
      have hCbdd : BddBelow (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}) := ⟨0, fun t ht => ht.1.1⟩
      have hτ : sInf (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}) ∈ Set.Icc 0 T ∩ {t | R ≤ ‖x t‖} :=
        hCcl.csInf_mem hCne hCbdd
      obtain ⟨τ, hτdef⟩ : ∃ τ, τ = sInf (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}) := ⟨_, rfl⟩
      rw [← hτdef] at hτ
      have hτR : R ≤ ‖x τ‖ := hτ.2
      have hlt : ∀ s, 0 ≤ s → s < τ → ‖x s‖ < R := by
        intro s hs0 hsτ
        by_contra hcon
        have hcon' : R ≤ ‖x s‖ := not_lt.1 hcon
        have hsC : s ∈ Set.Icc 0 T ∩ {t | R ≤ ‖x t‖} :=
          ⟨⟨hs0, le_trans hsτ.le hτ.1.2⟩, hcon'⟩
        have hle : τ ≤ s := by
          rw [hτdef]
          exact csInf_le hCbdd hsC
        exact absurd hle (not_le.2 hsτ)
      refine ⟨τ, hτ.1, ?_, hlt⟩
      apply le_antisymm _ hτR
      have hτpos : 0 < τ := by
        rcases eq_or_lt_of_le hτ.1.1 with h | h
        · exfalso
          rw [← h, hx0, norm_zero] at hτR
          linarith
        · exact h
      have htend : Filter.Tendsto (fun t => ‖x t‖) (nhdsWithin τ (Set.Iio τ)) (nhds ‖x τ‖) :=
        hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto htend
      have hmem : Set.Ioo 0 τ ∈ nhdsWithin τ (Set.Iio τ) := Ioo_mem_nhdsLT hτpos
      filter_upwards [hmem] with s hs
      exact (hlt s hs.1.le hs.2).le
    · rintro ⟨τ, hτ, hτR, -⟩
      rw [← hτR]
      exact hmax' τ hτ
