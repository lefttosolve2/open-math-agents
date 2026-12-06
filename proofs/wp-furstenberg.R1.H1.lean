import OMAReductions.R_wp_furstenberg_R1

open MeasureTheory Set Function OMA.S_wp_furstenberg
open scoped ENNReal


theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  classical
  intro h μ hμ h2 h3 he
  letI : IsProbabilityMeasure μ := hμ
  by_cases hn : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (h μ hμ h2 h3 he hn)
  push_neg at hn
  obtain ⟨z, hz⟩ := hn
  let A : Set Circle1 := {x | 0 < μ {x}}
  have hc : A.Countable := by
    simpa [A] using (Measure.countable_meas_level_set_pos (μ := μ) measurable_id)
  have hm := hc.measurableSet
  let f := mulBy 2
  let g := mulBy 3
  have hfg : Function.Commute f g := by
    intro x
    change (2 : ℕ) • ((3 : ℕ) • x) = (3 : ℕ) • ((2 : ℕ) • x)
    rw [smul_smul, smul_smul, Nat.mul_comm 2 3]
  have forward (k : Circle1 → Circle1) (hk : MeasurePreserving k μ μ) {x : Circle1}
      (hx : x ∈ A) : k x ∈ A := by
    have hs : ({x} : Set Circle1) ⊆ k ⁻¹' {k x} := by
      intro y hy
      rw [mem_singleton_iff.mp hy]
      rfl
    have hle := measure_mono (μ := μ) hs
    rw [hk.measure_preimage (measurableSet_singleton (k x)).nullMeasurableSet] at hle
    exact lt_of_lt_of_le hx hle
  let C (m n : ℕ) : Set Circle1 := (f^[m]) ⁻¹' ((g^[n]) ⁻¹' A)
  let B : Set Circle1 := ⋃ m, ⋃ n, C m n
  have hmp (m n : ℕ) : MeasurePreserving ((g^[n]) ∘ (f^[m])) μ μ :=
    (h3.iterate n).comp (h2.iterate m)
  have hmB : MeasurableSet B :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => (hmp m n).measurable hm
  have hAB : A ⊆ B := fun x hx => mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, hx⟩⟩
  have char (x : Circle1) : x ∈ B ↔ ∃ m n : ℕ, (g^[n]) ((f^[m]) x) ∈ A := by
    simp only [B, C, mem_iUnion, mem_preimage]
  have equF : f ⁻¹' B = B := by
    ext x
    change f x ∈ B ↔ x ∈ B
    constructor
    · intro hx
      obtain ⟨m, n, hh⟩ := (char _).mp hx
      exact (char _).mpr ⟨m + 1, n, by rwa [iterate_succ_apply]⟩
    · intro hx
      obtain ⟨m, n, hh⟩ := (char _).mp hx
      cases m with
      | zero =>
        refine (char _).mpr ⟨0, n, ?_⟩
        change (g^[n]) (f x) ∈ A
        rw [← (hfg.iterate_right n) x]
        exact forward f h2 hh
      | succ m => exact (char _).mpr ⟨m, n, by rwa [iterate_succ_apply] at hh⟩
  have equG : g ⁻¹' B = B := by
    ext x
    change g x ∈ B ↔ x ∈ B
    constructor
    · intro hx
      obtain ⟨m, n, hh⟩ := (char _).mp hx
      refine (char _).mpr ⟨m, n + 1, ?_⟩
      rw [iterate_succ_apply, ← (hfg.iterate_left m) x]
      exact hh
    · intro hx
      obtain ⟨m, n, hh⟩ := (char _).mp hx
      cases n with
      | zero =>
        refine (char _).mpr ⟨m, 0, ?_⟩
        change (f^[m]) (g x) ∈ A
        rw [(hfg.iterate_left m) x]
        exact forward g h3 hh
      | succ n =>
        refine (char _).mpr ⟨m, n, ?_⟩
        rw [(hfg.iterate_left m) x]
        rwa [iterate_succ_apply] at hh
  have hzA : z ∈ A := bot_lt_iff_ne_bot.mpr hz
  have hBpos : 0 < μ B := lt_of_lt_of_le hzA (measure_mono (singleton_subset_iff.mpr (hAB hzA)))
  have hnull := (he B hmB equF equG).resolve_left hBpos.ne'
  have hAC (m n : ℕ) : A ⊆ C m n := by
    have iter (k : Circle1 → Circle1) (hk : MeasurePreserving k μ μ) (i : ℕ)
        {x : Circle1} (hx : x ∈ A) : (k^[i]) x ∈ A := by
      induction i with
      | zero => exact hx
      | succ i ih => rw [iterate_succ_apply']; exact forward k hk ih
    exact fun x hx => iter g h3 n (iter f h2 m hx)
  have hCnull (m n : ℕ) : μ (C m n \ A) = 0 := by
    rw [measure_sdiff (hAC m n) hm.nullMeasurableSet (measure_ne_top μ A),
      show μ (C m n) = μ A from (hmp m n).measure_preimage hm.nullMeasurableSet, tsub_self]
  have hBA : μ (B \ A) = 0 := by
    rw [show B \ A = ⋃ m, ⋃ n, C m n \ A by ext x; simp [B]]
    exact measure_iUnion_null fun m => measure_iUnion_null (hCnull m)
  refine Or.inr ⟨A, hc, ?_⟩
  have eqC : Aᶜ = Bᶜ ∪ (B \ A) := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    by_cases hB : x ∈ B
    · simp [hB]
    · have hA : x ∉ A := fun h => hB (hAB h)
      simp [hB, hA]
  rw [eqC]
  exact measure_union_null hnull hBA
