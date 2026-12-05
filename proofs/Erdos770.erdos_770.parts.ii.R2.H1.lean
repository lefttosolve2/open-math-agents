import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2

open Set ENat Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R2.H1 := by
  intro H
  have key : ∀ M : ℕ, ∀ᶠ n in atTop, ((M + 1 : ℕ) : ℕ∞) ≤ Erdos770.h n := by
    intro M
    obtain ⟨N, hN⟩ := H M
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    unfold Erdos770.h
    refine le_sInf ?_
    rintro m ⟨h2, hg⟩
    induction m using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      rw [ENat.toNat_coe] at hg
      have h2m : 2 < m := by exact_mod_cast h2
      by_contra hc
      have hlt : m < M + 1 := by
        have := not_le.mp hc
        exact_mod_cast this
      exact hN n hn m h2m (by omega) hg
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hc.ne
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ liminf Erdos770.h atTop :=
    le_liminf_of_le (by isBoundedDefault) (key k)
  refine lt_of_lt_of_le ?_ h1
  exact_mod_cast Nat.lt_succ_self k
