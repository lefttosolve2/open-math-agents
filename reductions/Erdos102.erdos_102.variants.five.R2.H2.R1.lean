import OMAReductions.R_Erdos102_erdos_102_variants_five_R2

namespace OMA.R_Erdos102_erdos_102_variants_five_R2_H2_R1

open Filter EuclideanGeometry Erdos102

/-- A coarse bound obtained by choosing two distinct points on each rich line. -/
def H1 : Prop :=
  ∀ P : Finset ℝ², richLineCount P ≤ P.card ^ 2

/-- In sufficiently large sets with at most four points per line,
some point lies on at most a prescribed fraction of the set size in rich lines. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N < P.card →
    (∀ L, IsLine L → pointsOn P L ≤ 4) →
    ∃ x ∈ P, d * ({L : AffineSubspace ℝ ℝ² | (IsLine L ∧ 3 < pointsOn P L) ∧ x ∈ L}).ncard ≤ P.card

lemma deletion (P : Finset ℝ²) (x : ℝ²) :
    richLineCount P ≤ richLineCount (P.erase x) + ({L : AffineSubspace ℝ ℝ² | (IsLine L ∧ 3 < pointsOn P L) ∧ x ∈ L}).ncard := by
  classical
  let rich := fun Q : Finset ℝ² => {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < pointsOn Q L}
  change (rich P).ncard ≤ (rich (P.erase x)).ncard + _
  by_cases hf : (rich P).Finite
  · have he : rich (P.erase x) ⊆ rich P := by
      rintro L ⟨hl, hc⟩
      exact ⟨hl, hc.trans_le (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset x P)))⟩
    have hs : rich P ⊆ rich (P.erase x) ∪ {L : AffineSubspace ℝ ℝ² | (IsLine L ∧ 3 < pointsOn P L) ∧ x ∈ L} := by
      intro L hL
      by_cases hx : x ∈ L
      · exact Or.inr ⟨hL, hx⟩
      left
      refine ⟨hL.1, ?_⟩
      apply lt_of_lt_of_le hL.2
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyP, hyL⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hx (e ▸ hyL), hyP⟩, hyL⟩
    exact (Set.ncard_le_ncard hs ((hf.subset he).union
      (hf.subset (fun _ h => h.1)))).trans (Set.ncard_union_le _ _)
  · rw [Set.Infinite.ncard hf]
    exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_variants_five_R2.H2 := by
  classical
  intro crude sparse k
  let d := 2 * (k + 1)
  obtain ⟨N, step⟩ := sparse d
  have bound (P : Finset ℝ²) (cap : ∀ L, IsLine L → pointsOn P L ≤ 4) :
      d * richLineCount P ≤ d * N ^ 2 + P.card ^ 2 := by
    induction P using Finset.strongInductionOn with
    | _ P ih =>
      by_cases h : N < P.card
      · obtain ⟨x, hx, hd⟩ := step P h cap
        have hi := ih (P.erase x) (Finset.erase_ssubset hx) (by
          intro L hl
          exact (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.erase_subset x P))).trans (cap L hl))
        have hc := Finset.card_erase_add_one hx
        calc
          _ ≤ d * (richLineCount (P.erase x) + ({L : AffineSubspace ℝ ℝ² | (IsLine L ∧ 3 < pointsOn P L) ∧ x ∈ L}).ncard) :=
            Nat.mul_le_mul_left d (deletion P x)
          _ ≤ d * N ^ 2 + (P.erase x).card ^ 2 + P.card := by
            rw [Nat.mul_add]
            exact Nat.add_le_add hi hd
          _ ≤ _ := by rw [← hc]; nlinarith
      · exact (Nat.mul_le_mul_left d ((crude P).trans
          (Nat.pow_le_pow_left (le_of_not_gt h) 2))).trans (Nat.le_add_right _ _)
  filter_upwards [eventually_gt_atTop (d * N ^ 2)] with n hn
  apply (le_h_iff _ n 5).mpr
  rintro P ⟨hp, hr⟩
  by_contra! hbad
  have hb := bound P (fun L hl => Nat.le_of_lt_succ (hbad L hl))
  rw [hp] at hb
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hr
  have lower : n ^ 2 ≤ richLineCount P * (k + 1) := by exact_mod_cast hr
  have hs : n ≤ n ^ 2 := by nlinarith
  unfold d at hb hn
  nlinarith

end OMA.R_Erdos102_erdos_102_variants_five_R2_H2_R1
