import OMAStatements.S_mo_88475
import Mathlib

/-!
The norm of the path attains its maximum `M` on the compact interval `[0, T]`. For `0 < R ≤ M`
the first passage time is the infimum of the closed set of times in `[0, T]` where the norm is
at least `R`; continuity and `x 0 = 0` show that the norm equals `R` there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx hx0 T hT
  have hφ : Continuous (fun t => ‖x t‖) := continuous_norm.comp hx
  obtain ⟨t0, ht0, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hφ.continuousOn
  have hmax' : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ ‖x t0‖ := fun t ht => hmax ht
  refine ⟨‖x t0‖, ⟨t0, ht0, rfl⟩,
    fun r => ⟨fun h => h t0 ht0, fun h t ht => (hmax' t ht).trans h⟩,
    fun R hR => ⟨fun hRM => ?_, ?_⟩⟩
  · set S : Set ℝ := Set.Icc 0 T ∩ (fun t => ‖x t‖) ⁻¹' Set.Ici R
    have hne : S.Nonempty := ⟨t0, ht0, hRM⟩
    have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hφ)
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    obtain ⟨⟨hτ0, hτT⟩, hτR⟩ := hclosed.csInf_mem hne hbdd
    have hτR' : R ≤ ‖x (sInf S)‖ := hτR
    have hbelow : ∀ s : ℝ, 0 ≤ s → s < sInf S → ‖x s‖ < R := by
      intro s hs0 hs
      by_contra hcon
      rw [not_lt] at hcon
      have : sInf S ≤ s := csInf_le hbdd ⟨⟨hs0, hs.le.trans hτT⟩, hcon⟩
      linarith
    refine ⟨sInf S, ⟨hτ0, hτT⟩, le_antisymm ?_ hτR', hbelow⟩
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < sInf S := by
      rcases hτ0.lt_or_eq with h | h
      · exact h
      · have : ‖x (sInf S)‖ = 0 := by rw [← h, hx0, norm_zero]
        linarith
    have hev : ∀ᶠ s in nhds (sInf S), R < ‖x s‖ :=
      hφ.continuousAt.eventually (lt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have h1 : sInf S - ε / 2 ≤ max (sInf S - ε / 2) (sInf S / 2) := le_max_left _ _
    have h2 : sInf S / 2 ≤ max (sInf S - ε / 2) (sInf S / 2) := le_max_right _ _
    have h3 : max (sInf S - ε / 2) (sInf S / 2) < sInf S :=
      max_lt (by linarith) (by linarith)
    have hd : dist (max (sInf S - ε / 2) (sInf S / 2)) (sInf S) < ε := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have := hball hd
    have := hbelow _ (by linarith) h3
    linarith
  · rintro ⟨τ, hτ, hτR, -⟩
    rw [← hτR]
    exact hmax' τ hτ
