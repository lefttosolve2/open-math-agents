import OMAStatements.S_mo_355222
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  -- A monotone sequence that is bounded converges along any infinite set it is monotone on (from some point on).
  have key : ∀ (g : ℕ → ℝ) (A : Set ℕ) (N : ℕ) (C : ℝ), A.Infinite → (∀ n, |g n| ≤ C) →
      MonotoneOn g (A ∩ Set.Ici N) → ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
    intro g A N C hA hC hmono
    have hne : (A ∩ Set.Ici N).Nonempty := by
      obtain ⟨x, hxA, hx⟩ := (hA.diff (Set.finite_Iio N)).nonempty
      exact ⟨x, hxA, by simpa using hx⟩
    have hbdd : BddAbove (g '' (A ∩ Set.Ici N)) := ⟨C, by
      rintro _ ⟨n, -, rfl⟩
      exact (abs_le.1 (hC n)).2⟩
    refine ⟨sSup (g '' (A ∩ Set.Ici N)), Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image g)
      (show sSup (g '' (A ∩ Set.Ici N)) - ε < sSup (g '' (A ∩ Set.Ici N)) by linarith)
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop m] with n hn hnA
    have hnS : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans hm.2 hn⟩
    have h1 : g m ≤ g n := hmono hm hnS hn
    have h2 : g n ≤ sSup (g '' (A ∩ Set.Ici N)) := le_csSup hbdd ⟨n, hnS, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨fun κ hM f hb => ?_, fun h => ?_⟩
  · obtain ⟨A, hA, hmono⟩ := hM f
    refine ⟨A, hA, fun α => ?_⟩
    obtain ⟨C, hC⟩ := hb α
    obtain ⟨N, hN | hN⟩ := hmono α
    · exact key (fun n => f n α) A N C hA hC hN
    · obtain ⟨l, hl⟩ := key (fun n => -f n α) A N C hA (fun n => by simpa [abs_neg] using hC n)
        (fun a ha b hb hab => neg_le_neg (hN ha hb hab))
      exact ⟨-l, by simpa using hl.neg⟩
  · -- `κ = Unit`: `M Unit` holds (every real sequence has a monotone subsequence), but `f n _ = n`
    -- is bounded for each `n` and has no convergent subsequence.
    have hMU : OMA.S_mo_355222.M Unit := by
      intro f
      obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) (fun n => f n ())
      · refine ⟨Set.range g, Set.infinite_range_of_injective g.injective, fun u => ⟨0, Or.inl ?_⟩⟩
        rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hmn
        rcases (g.le_iff_le.1 hmn).lt_or_eq with hlt | heq
        · exact hg m n hlt
        · rw [heq]
      · refine ⟨Set.range g, Set.infinite_range_of_injective g.injective, fun u => ⟨0, Or.inr ?_⟩⟩
        rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hmn
        rcases (g.le_iff_le.1 hmn).lt_or_eq with hlt | heq
        · exact (not_le.1 (hg m n hlt)).le
        · rw [heq]
    obtain ⟨A, hA, hconv⟩ := h Unit hMU (fun n _ => (n : ℝ)) (fun n => ⟨n, fun _ => by simp⟩)
    obtain ⟨l, hl⟩ := hconv ()
    haveI : NeBot (atTop ⊓ 𝓟 A) := by
      rw [Filter.inf_principal_neBot_iff]
      intro U hU
      obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hU
      obtain ⟨x, hxA, hx⟩ := (hA.diff (Set.finite_Iio N)).nonempty
      exact ⟨x, hN x (by simpa using hx), hxA⟩
    have htop : Tendsto (fun n : ℕ => (n : ℝ)) (atTop ⊓ 𝓟 A) atTop :=
      tendsto_natCast_atTop_atTop.mono_left inf_le_left
    exact not_tendsto_nhds_of_tendsto_atTop htop l hl
