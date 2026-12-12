import OMAStatements.S_mo_252872
open Filter MeasureTheory TopologicalSpace OMA.S_mo_252872
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_252872.main := by
  intro Ω _ P _ X Y A B he ha hb
  have hs (t : ℝ≥0) (n : ℕ) : realized X t n =ᵐ[P] realized Y t n := by
    have e (j : ℕ) : ∀ᵐ ω ∂P, X (t * (j : ℝ≥0) / (n+1)) ω =
        Y (t * (j : ℝ≥0) / (n+1)) ω := he _
    filter_upwards [ae_all_iff.mpr e] with ω hω
    unfold realized
    apply Finset.sum_congr rfl
    intro j _
    have hj := hω (j+1)
    rw [Nat.cast_add, Nat.cast_one] at hj
    rw [hj, hω j]
  have same (t : ℝ≥0) : ∀ᵐ ω ∂P, A t ω = B t ω :=
    tendstoInMeasure_ae_unique (TendstoInMeasure.congr_left (hs t) (ha.2 t)) (hb.2 t)
  filter_upwards [ha.1, hb.1, ae_all_iff.mpr (fun n => same (denseSeq ℝ≥0 n))] with ω ca cb hd
  intro t
  exact (denseRange_denseSeq ℝ≥0).induction_on (p := fun s => A s ω = B s ω) t
    (isClosed_eq ca cb) hd
