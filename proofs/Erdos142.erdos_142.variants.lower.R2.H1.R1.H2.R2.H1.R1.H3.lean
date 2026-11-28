import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-! The increasing greedy cover from @Mapika's PR #37407 and rpinho's
PR #41027. Counting unordered pairs sharpens the induction to
`q * (q + 1) ≤ 2 * S.card`. -/

namespace Erdos142TriangularCover

open Finset

private def threeFree (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → a + c ≠ 2 * b

private theorem greedy (S : Finset ℕ) :
    ∃ B ⊆ S, threeFree B ∧
      ∀ x ∈ S, x ∉ B → ∃ a ∈ B, ∃ b ∈ B, a < b ∧ b < x ∧ a + x = 2 * b := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, subset_rfl, by simp [threeFree], by simp⟩
  | insert x S hx ih =>
    obtain ⟨B, hBS, hfree, hskip⟩ := ih
    by_cases h : ∃ a ∈ B, ∃ b ∈ B, a < b ∧ b < x ∧ a + x = 2 * b
    · refine ⟨B, hBS.trans (subset_insert _ _), hfree, ?_⟩
      intro y hy hyB
      rcases mem_insert.mp hy with rfl | hy
      · exact h
      · exact hskip y hy hyB
    · refine ⟨insert x B, insert_subset_insert _ hBS, ?_, ?_⟩
      · intro a ha b hb c hc hab hbc he
        have ha' : a ∈ B := by
          rcases mem_insert.mp ha with rfl | ha
          · rcases mem_insert.mp hb with rfl | hb
            · omega
            · exact ((hx _ (hBS hb)).not_gt hab).elim
          · exact ha
        have hb' : b ∈ B := by
          rcases mem_insert.mp hb with rfl | hb
          · rcases mem_insert.mp hc with rfl | hc
            · omega
            · exact ((hx _ (hBS hc)).not_gt hbc).elim
          · exact hb
        rcases mem_insert.mp hc with rfl | hc
        · exact h ⟨a, ha', b, hb', hab, hbc, he⟩
        · exact hfree a ha' b hb' c hc hab hbc he
      · intro y hy hyB
        have hyS : y ∈ S := (mem_insert.mp hy).resolve_left (fun e => hyB (e ▸ mem_insert_self _ _))
        obtain ⟨a, ha, b, hb, hab, hby, he⟩ :=
          hskip y hyS (fun hy' => hyB (mem_insert_of_mem hy'))
        exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, hab, hby, he⟩

private theorem omitted_card {S A : Finset ℕ}
    (hskip : ∀ x ∈ S, x ∉ A →
      ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b < x ∧ a + x = 2 * b) :
    2 * (S \ A).card ≤ A.card * (A.card - 1) := by
  let third (P : Finset ℕ) := 2 * P.max.unbotD 0 - P.min.untopD 0
  have hsub : S \ A ⊆ (A.powersetCard 2).image third := by
    intro x hx
    obtain ⟨hx, hxA⟩ := mem_sdiff.mp hx
    obtain ⟨a, ha, b, hb, hab, _, he⟩ := hskip x hx hxA
    refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair hab.ne⟩, ?_⟩
    unfold third
    rw [max_insert, max_singleton, min_insert, min_singleton,
      max_eq_right (WithBot.coe_le_coe.mpr hab.le),
      min_eq_left (WithTop.coe_le_coe.mpr hab.le), WithBot.unbotD_coe, WithTop.untopD_coe]
    omega
  have hb := (card_le_card hsub).trans card_image_le
  rw [card_powersetCard, Nat.choose_two_right] at hb
  have := Nat.mul_div_le (A.card * (A.card - 1)) 2
  omega

private theorem cover (S : Finset ℕ) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ),
      S ⊆ univ.biUnion B ∧ (∀ i, B i ⊆ S ∧ threeFree (B i)) ∧
      q * (q + 1) ≤ 2 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · exact ⟨0, Fin.elim0, empty_subset _, fun i => Fin.elim0 i, by simp⟩
    obtain ⟨A, hAS, hAfree, hskip⟩ := greedy S
    have hA : A.Nonempty := by
      by_cases h : x ∈ A
      · exact ⟨x, h⟩
      · obtain ⟨a, ha, _⟩ := hskip x hx h
        exact ⟨a, ha⟩
    obtain ⟨q, B, hcover, hB, hcost⟩ := ih (S \ A) (sdiff_ssubset hAS hA)
    have hsum := card_sdiff_add_card_eq_card hAS
    have hcount := omitted_card hskip
    have ha := Nat.sub_add_cancel (card_pos.mpr hA)
    have hq : q + 1 ≤ A.card := by
      by_contra! h
      have hprod := Nat.mul_le_mul (show A.card ≤ q by omega)
        (show A.card ≤ q + 1 by omega)
      nlinarith
    refine ⟨q + 1, Fin.cases A B, ?_, ?_, by nlinarith⟩
    · intro y hy
      by_cases hyA : y ∈ A
      · exact mem_biUnion.mpr ⟨0, mem_univ _, hyA⟩
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hcover (mem_sdiff.mpr ⟨hy, hyA⟩))
        exact mem_biUnion.mpr ⟨i.succ, mem_univ _, hi⟩
    · exact Fin.cases ⟨hAS, hAfree⟩
        (fun j => ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩)

end Erdos142TriangularCover

open Erdos142TriangularCover in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H3 := by
  intro N S hS _ hsparse
  obtain ⟨q, B, hcover, hB, hcost⟩ := cover S
  refine ⟨q, B, hcover, fun i => ⟨(hB i).1.trans hS, ?_⟩, ?_⟩
  · rintro T hsub ⟨a, d, hcard, hT⟩
    exfalso
    change T.encard = 3 at hcard
    have hd : d ≠ 0 := by
      rintro rfl
      have hs : T ⊆ {a} := by
        rw [hT]
        rintro _ ⟨_, _, rfl⟩
        simp
      have hle := Set.encard_le_encard hs
      norm_num [hcard] at hle
    have hm (j : ℕ) (hj : (j : ℕ∞) < 3) : a + j*d ∈ B i := by
      apply hsub
      rw [hT]
      exact ⟨j, hj, by simp⟩
    have h0 := hm 0 (by decide)
    have h1 := hm 1 (by decide)
    have h2 := hm 2 (by decide)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    exact (hB i).2 _ h0 _ h1 _ h2 (by omega) (by omega) (by omega)
  · have hq : q ^ 2 ≤ 2 * S.card := by nlinarith
    have hh := Nat.mul_le_mul_right S.card hq
    have h : q ^ 2 * S.card ≤ 4 * N := by nlinarith
    exact_mod_cast h
