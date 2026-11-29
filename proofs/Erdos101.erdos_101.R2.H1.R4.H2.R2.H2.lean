import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R4.H2.R2.H2

For each `v : Y`, pick `k v : K` maximizing the fiber size `|F v c|`, and let `U` consist of
elements `e ∈ T` with `D e = k (y e)` and `|F (y e) (D e)| ≥ 2`. Partitioning the off-diagonal
pairs by `(y p.1, D p.1)` bounds each `v`-slice by `|Tv v| * |F v (k v)| ≤ n * |U ∩ Tv v|`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2.H2 := by
  intro E Y K _ _ _ _ T y D n hn
  let Tv : Y → Finset E := fun v => T.filter (fun e => y e = v)
  let F : Y → K → Finset E := fun v c => (Tv v).filter (fun e => D e = c)
  have hk_ex : ∀ v : Y, ∃ kv : K, ∀ c : K, (F v c).card ≤ (F v kv).card := by
    intro v
    by_cases hv : (Tv v).Nonempty
    · obtain ⟨kv, _hkv_mem, hkv_max⟩ :=
        Finset.exists_max_image ((Tv v).image D) (fun c => (F v c).card) (hv.image D)
      refine ⟨kv, fun c => ?_⟩
      by_cases hc : c ∈ (Tv v).image D
      · exact hkv_max c hc
      · have hF0 : (F v c).card = 0 := by
          by_contra hpos
          obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          rcases Finset.mem_filter.mp he with ⟨heTv, rfl⟩
          exact hc (Finset.mem_image_of_mem D heTv)
        omega
    · refine ⟨Classical.arbitrary K, fun c => ?_⟩
      have hF0 : (F v c).card = 0 := by
        by_contra hpos
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
        exact hv ⟨e, (Finset.mem_filter.mp he).1⟩
      omega
  choose k hk using hk_ex
  let U : Finset E := T.filter (fun e => D e = k (y e) ∧ 2 ≤ (F (y e) (D e)).card)
  have hU_sub : U ⊆ T := Finset.filter_subset _ _
  refine ⟨k, U, hU_sub, ?_, ?_⟩
  · let S := T.offDiag.filter (fun p => y p.1 = y p.2 ∧ D p.1 = D p.2)
    have hS_split : S.card = ∑ v ∈ T.image y, (S.filter (fun p => y p.1 = v)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact Finset.mem_image_of_mem y (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
    have hU_split : U.card = ∑ v ∈ T.image y, (U.filter (fun e => y e = v)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro e he
      exact Finset.mem_image_of_mem y (hU_sub he)
    change S.card ≤ n * U.card
    rw [hS_split, hU_split, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _hv
    have hSv_split : (S.filter (fun p => y p.1 = v)).card =
        ∑ c ∈ (Tv v).image D, ((S.filter (fun p => y p.1 = v)).filter (fun p => D p.1 = c)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hyv⟩
      have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpS).1).1
      exact Finset.mem_image_of_mem D (Finset.mem_filter.mpr ⟨hp1, hyv⟩)
    have hfiber_eq : ∀ c : K,
        (S.filter (fun p => y p.1 = v)).filter (fun p => D p.1 = c) = (F v c).offDiag := by
      intro c
      ext ⟨e₁, e₂⟩
      simp only [S, F, Tv, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2, hne⟩, hy12, hD12⟩, hy1⟩, hD1⟩
        exact ⟨⟨⟨h1, hy1⟩, hD1⟩, ⟨⟨h2, hy12.symm.trans hy1⟩, hD12.symm.trans hD1⟩, hne⟩
      · rintro ⟨⟨⟨h1, hy1⟩, hD1⟩, ⟨⟨h2, hy2⟩, hD2⟩, hne⟩
        exact ⟨⟨⟨⟨h1, h2, hne⟩, hy1.trans hy2.symm, hD1.trans hD2.symm⟩, hy1⟩, hD1⟩
    rw [hSv_split]
    have hsum_eq :
        ∑ c ∈ (Tv v).image D, ((S.filter (fun p => y p.1 = v)).filter (fun p => D p.1 = c)).card =
        ∑ c ∈ (Tv v).image D, (F v c).offDiag.card := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [hfiber_eq c]
    rw [hsum_eq]
    by_cases hge2 : 2 ≤ (F v (k v)).card
    · have hsubU : F v (k v) ⊆ U.filter (fun e => y e = v) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heTv, hDe⟩
        rcases Finset.mem_filter.mp heTv with ⟨heT, hye⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heT, ?_, ?_⟩, hye⟩
        · rw [hye]; exact hDe
        · rw [hye, hDe]; exact hge2
      have hTv_split : (Tv v).card = ∑ c ∈ (Tv v).image D, (F v c).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro e he
        exact Finset.mem_image_of_mem D he
      calc ∑ c ∈ (Tv v).image D, (F v c).offDiag.card
          ≤ ∑ c ∈ (Tv v).image D, (F v c).card * (F v (k v)).card := by
            apply Finset.sum_le_sum
            intro c _hc
            rw [Finset.offDiag_card]
            exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (hk v c))
        _ = (∑ c ∈ (Tv v).image D, (F v c).card) * (F v (k v)).card := (Finset.sum_mul _ _ _).symm
        _ = (Tv v).card * (F v (k v)).card := by rw [← hTv_split]
        _ ≤ n * (U.filter (fun e => y e = v)).card :=
            Nat.mul_le_mul (hn v) (Finset.card_le_card hsubU)
    · have hzero : ∑ c ∈ (Tv v).image D, (F v c).offDiag.card = 0 := by
        apply Finset.sum_eq_zero
        intro c _hc
        rw [Finset.offDiag_card]
        have hle1 : (F v c).card ≤ 1 := by
          have := hk v c
          omega
        exact Nat.sub_eq_zero_of_le (by nlinarith)
      rw [hzero]
      exact Nat.zero_le _
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heT, hDe, hcard⟩
    refine ⟨hDe, ?_⟩
    obtain ⟨f, hfF, hfe⟩ := Finset.exists_mem_ne (by omega : 1 < (F (y e) (D e)).card) e
    rcases Finset.mem_filter.mp hfF with ⟨hfTv, hDf⟩
    rcases Finset.mem_filter.mp hfTv with ⟨hfT, hyf⟩
    exact ⟨f, hfT, hfe.symm, hyf.symm, hDf.symm⟩
