import OMAReductions.R_Erdos101_erdos_101_R14_H2_R3
import Mathlib
namespace OMAProof86623H1
open EuclideanGeometry
open scoped Classical
lemma split_parts {α : Type*} [DecidableEq α] {S P B C : Finset α} (hB : B ⊆ P) (hC : C ⊆ S \ P) :
    (B ∪ C) ∩ P = B ∧ (B ∪ C) \ P = C := by
  constructor
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd hx (Finset.mem_sdiff.mp (hC h)).2
    · intro h; exact ⟨Or.inl h, hB h⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd (hB h) hx
      · exact h
    · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (hC h)).2⟩

lemma count_fix {α : Type*} [DecidableEq α] (S P B : Finset α) (hP : P ⊆ S) (hB : B ⊆ P) :
    (S.powerset.filter (fun A => A ∩ P = B)).card = 2 ^ (S.card - P.card) := by
  have hc : ((S \ P).powerset).card = 2 ^ (S.card - P.card) := by
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset hP]
  rw [← hc]
  symm
  apply Finset.card_bij (fun C _ => B ∪ C)
  · intro C hC
    have hCs := Finset.mem_powerset.mp hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hB.trans hP) (hCs.trans Finset.sdiff_subset)), (split_parts hB hCs).1⟩
  · intro a ha b hb hab
    have ka := split_parts hB (Finset.mem_powerset.mp ha)
    have kb := split_parts hB (Finset.mem_powerset.mp hb)
    rw [← ka.2, ← kb.2, hab]
  · intro A hA
    obtain ⟨hAS, hAB⟩ := Finset.mem_filter.mp hA
    have hAS' := Finset.mem_powerset.mp hAS
    refine ⟨A \ P, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAS' le_rfl), ?_⟩
    rw [← hAB]
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

lemma good_mem {A1 A2 : Finset ℝ²} {a b c d : ℝ²} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : A1 ∩ {a, b, c, d} = {a, b}) (h2 : A2 ∩ {a, b, c, d} = {a, c}) :
    (a ∈ A1 ∧ a ∈ A2) ∧ (b ∈ A1 ∧ b ∉ A2) ∧ (c ∉ A1 ∧ c ∈ A2) ∧ (d ∉ A1 ∧ d ∉ A2) := by
  have m1 : ∀ x ∈ ({a, b, c, d} : Finset ℝ²), (x ∈ A1 ↔ x ∈ ({a, b} : Finset ℝ²)) := by
    intro x hx; rw [← h1]; simp [hx]
  have m2 : ∀ x ∈ ({a, b, c, d} : Finset ℝ²), (x ∈ A2 ↔ x ∈ ({a, c} : Finset ℝ²)) := by
    intro x hx; rw [← h2]; simp [hx]
  have ha1 := m1 a (by simp); have ha2 := m2 a (by simp)
  have hb1 := m1 b (by simp); have hb2 := m2 b (by simp)
  have hc1 := m1 c (by simp); have hc2 := m2 c (by simp)
  have hd1 := m1 d (by simp); have hd2 := m2 d (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2
  refine ⟨⟨ha1.mpr (by simp), ha2.mpr (by simp)⟩, ⟨hb1.mpr (by simp), ?_⟩,
    ⟨?_, hc2.mpr (by simp)⟩, ⟨?_, ?_⟩⟩
  · intro h; rcases hb2.mp h with h' | h'
    · exact hab h'.symm
    · exact hbc h'
  · intro h; rcases hc1.mp h with h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
  · intro h; rcases hd1.mp h with h' | h'
    · exact hda h'
    · exact hbd h'.symm
  · intro h; rcases hd2.mp h with h' | h'
    · exact hda h'
    · exact hcd h'.symm

theorem main : OMA.R_Erdos101_erdos_101_R14_H2_R3.H1 := by
  intro c hc
  refine ⟨c / 512, by positivity, ?_⟩
  intro S Q hQ hQc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hQc ⊢
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases Q.eq_empty_or_nonempty with hQe | ⟨q0, hq0⟩
  · -- empty family: n = 0
    rw [hQe, Finset.card_empty, Nat.cast_zero] at hQc
    have hn4 : (n : ℝ) ^ 4 ≤ 0 := by
      by_contra h; push_neg at h; have := mul_pos hc h; linarith
    have hnz : (n : ℝ) = 0 :=
      (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp (le_antisymm hn4 (pow_nonneg hn0 4))
    refine ⟨∅, ∅, ∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩
    rw [hnz]; simp
  -- the four points of a quadruple
  let Pt : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}
  have hPtS : ∀ q ∈ Q, Pt q ⊆ S := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, -⟩ := hQ q hq
    intro x hx
    simp only [Pt, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hPtc : ∀ q ∈ Q, (Pt q).card = 4 := by
    intro q hq
    obtain ⟨-, -, -, -, d1, d2, d3, d4, d5, d6⟩ := hQ q hq
    simp only [Pt]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d3]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d2, d6⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d1, d5, d4.symm⟩
  have hn4 : 4 ≤ n := by rw [hn, ← hPtc q0 hq0]; exact Finset.card_le_card (hPtS q0 hq0)
  -- averaging over pairs of subsets
  let good : Finset ℝ² × Finset ℝ² → ℝ² × ℝ² × ℝ² × ℝ² → Prop := fun A q =>
    A.1 ∩ Pt q = {q.1, q.2.1} ∧ A.2 ∩ Pt q = {q.1, q.2.2.1}
  have hcnt : ∀ q ∈ Q, ((S.powerset ×ˢ S.powerset).filter (fun A => good A q)).card =
      2 ^ (n - 4) * 2 ^ (n - 4) := by
    intro q hq
    have hsub1 : ({q.1, q.2.1} : Finset ℝ²) ⊆ Pt q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Pt, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsub2 : ({q.1, q.2.2.1} : Finset ℝ²) ⊆ Pt q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Pt, Finset.mem_insert, Finset.mem_singleton]; tauto
    have e : (S.powerset ×ˢ S.powerset).filter (fun A => good A q) =
        (S.powerset.filter (fun A => A ∩ Pt q = {q.1, q.2.1})) ×ˢ
        (S.powerset.filter (fun A => A ∩ Pt q = {q.1, q.2.2.1})) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_product, good]; tauto
    rw [e, Finset.card_product, count_fix S (Pt q) _ (hPtS q hq) hsub1,
      count_fix S (Pt q) _ (hPtS q hq) hsub2, hPtc q hq, ← hn]
  have hsum : ∑ A ∈ S.powerset ×ˢ S.powerset, (Q.filter (good A)).card =
      Q.card * (2 ^ (n - 4) * 2 ^ (n - 4)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones Q, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [one_mul, ← hcnt q hq, Finset.card_filter]
  obtain ⟨A, hAS, hAgood⟩ : ∃ A ∈ S.powerset ×ˢ S.powerset, Q.card ≤ 256 * (Q.filter (good A)).card := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ A ∈ S.powerset ×ˢ S.powerset, 256 * (Q.filter (good A)).card <
        ∑ A ∈ S.powerset ×ˢ S.powerset, Q.card :=
      Finset.sum_lt_sum_of_nonempty ⟨(∅, ∅), Finset.mem_product.mpr
        ⟨Finset.empty_mem_powerset S, Finset.empty_mem_powerset S⟩⟩ hcon
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_product, Finset.card_powerset,
      smul_eq_mul, ← hn] at hlt
    have : 2 ^ n = 2 ^ (n - 4) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel hn4]
    rw [this] at hlt
    nlinarith
  obtain ⟨hA1S', hA2S'⟩ := Finset.mem_product.mp hAS
  have hA1S := Finset.mem_powerset.mp hA1S'
  have hA2S := Finset.mem_powerset.mp hA2S'
  let A1 := A.1
  let A2 := A.2
  let Q0 := Q.filter (good A)
  have hmem : ∀ q ∈ Q0, (q.1 ∈ A1 ∧ q.1 ∈ A2) ∧ (q.2.1 ∈ A1 ∧ q.2.1 ∉ A2) ∧
      (q.2.2.1 ∉ A1 ∧ q.2.2.1 ∈ A2) ∧ (q.2.2.2 ∉ A1 ∧ q.2.2.2 ∉ A2) := by
    intro q hq
    obtain ⟨hqQ, hg1, hg2⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, -, -, -, d1, d2, d3, d4, d5, d6⟩ := hQ q hqQ
    exact good_mem d1 d2 d3 d4 d5 d6 hg1 hg2
  have hQ0 : 2 * (c / 512) * (n : ℝ) ^ 4 ≤ Q0.card := by
    have h1 : (Q.card : ℝ) ≤ 256 * (Q0.card : ℝ) := by exact_mod_cast hAgood
    nlinarith
  -- pruning
  let inc : ℝ² × ℝ² × ℝ² × ℝ² → ℝ² → Prop := fun q x =>
    q.1 = x ∨ q.2.1 = x ∨ q.2.2.1 = x ∨ q.2.2.2 = x
  let GX : Finset ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    fun X => Q0.filter (fun q => q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X)
  have hGXS : GX S = Q0 := by
    apply Finset.filter_true_of_mem
    intro q hq
    obtain ⟨h1, h2, h3, h4, -⟩ := hQ q (Finset.mem_filter.mp hq).1
    exact ⟨h1, h2, h3, h4⟩
  let δ : ℝ := c / 512 * (n : ℝ) ^ 3
  have hδ : 0 ≤ δ := by positivity
  let c0 : ℝ := (Q0.card : ℝ) - δ * n
  let s := S.powerset.filter (fun X => c0 ≤ ((GX X).card : ℝ) - δ * X.card)
  have hSs : S ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le_refl _), ?_⟩
    rw [hGXS, ← hn]
  obtain ⟨X, hXs, hmin⟩ := Finset.exists_min_image s Finset.card ⟨S, hSs⟩
  obtain ⟨hXU', hXΦ⟩ := Finset.mem_filter.mp hXs
  have hXU : X ⊆ S := Finset.mem_powerset.mp hXU'
  have hGX_big : c / 512 * (n : ℝ) ^ 4 ≤ ((GX X).card : ℝ) := by
    have : 0 ≤ δ * (X.card : ℝ) := by positivity
    have e : δ * n = c / 512 * (n : ℝ) ^ 4 := by simp only [δ]; ring
    have : c0 = (Q0.card : ℝ) - c / 512 * (n : ℝ) ^ 4 := by simp only [c0]; rw [e]
    linarith
  have hdeg : ∀ x ∈ X, δ ≤ (((GX X).filter (fun q => inc q x)).card : ℝ) := by
    intro x hxX
    by_contra hd
    push_neg at hd
    have hsub : (GX X).filter (fun q => ¬ inc q x) ⊆ GX (X.erase x) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqQ, m1, m2, m3, m4⟩ := Finset.mem_filter.mp hq1
      simp only [inc, not_or] at hq2
      obtain ⟨n1, n2, n3, n4⟩ := hq2
      exact Finset.mem_filter.mpr ⟨hqQ, Finset.mem_erase.mpr ⟨n1, m1⟩,
        Finset.mem_erase.mpr ⟨n2, m2⟩, Finset.mem_erase.mpr ⟨n3, m3⟩, Finset.mem_erase.mpr ⟨n4, m4⟩⟩
    have hsplit : ((GX X).filter (fun q => inc q x)).card +
        ((GX X).filter (fun q => ¬ inc q x)).card = (GX X).card :=
      Finset.card_filter_add_card_filter_not _
    have hcard1 : (((GX X).filter (fun q => ¬ inc q x)).card : ℝ) ≤ (GX (X.erase x)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hsplitR : (((GX X).filter (fun q => inc q x)).card : ℝ) +
        (((GX X).filter (fun q => ¬ inc q x)).card : ℝ) = ((GX X).card : ℝ) := by
      exact_mod_cast hsplit
    have hXe : ((X.erase x).card : ℝ) = (X.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hxX]
      have : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hxX⟩
      push_cast [this]; ring
    have hmem' : X.erase x ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset x X).trans hXU), ?_⟩
      rw [hXe]
      nlinarith
    have := hmin _ hmem'
    rw [Finset.card_erase_of_mem hxX] at this
    have : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hxX⟩
    omega
  have hGXQ0 : GX X ⊆ Q0 := Finset.filter_subset _ _
  have hδeq : δ = c / 512 * (n : ℝ) ^ 3 := rfl
  refine ⟨(A1 ∩ A2).filter (· ∈ X), (A1 \ A2).filter (· ∈ X), (A2 \ A1).filter (· ∈ X),
    (S \ (A1 ∪ A2)).filter (· ∈ X), GX X, ?_, ?_, ?_, ?_, hGXQ0.trans (Finset.filter_subset _ _),
    ?_, ?_, ?_, ?_, ?_, ?_, hGX_big, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.inter_subset_left.trans hA1S)
  · exact (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hA1S)
  · exact (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hA2S)
  · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  all_goals first
    | (rw [Finset.disjoint_left]; intro x hx1 hx2
       simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hx1 hx2
       tauto)
    | skip
  · intro q hq
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem q (hGXQ0 hq)
    obtain ⟨-, m1, m2, m3, m4⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, -, -, hd4, -⟩ := hQ q (Finset.mem_filter.mp (hGXQ0 hq)).1
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨⟨⟨a1, a2⟩, m1⟩, ⟨⟨b1, b2⟩, m2⟩, ⟨⟨c2, c1⟩, m3⟩, ⟨⟨hd4, fun h => h.elim d1 d2⟩, m4⟩⟩
  · intro a ha
    obtain ⟨⟨ha1, ha2⟩, haX⟩ := by simpa only [Finset.mem_filter, Finset.mem_inter] using ha
    refine (hdeg a haX).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hqG, hinc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem q (hGXQ0 hqG)
    refine Finset.mem_filter.mpr ⟨hqG, ?_⟩
    rcases hinc with h | h | h | h
    · exact h
    · exact absurd (h ▸ ha2) b2
    · exact absurd (h ▸ ha1) c1
    · exact absurd (h ▸ ha1) d1
  · intro b hb
    obtain ⟨⟨hb1, hb2⟩, hbX⟩ := by simpa only [Finset.mem_filter, Finset.mem_sdiff] using hb
    refine (hdeg b hbX).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hqG, hinc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem q (hGXQ0 hqG)
    refine Finset.mem_filter.mpr ⟨hqG, ?_⟩
    rcases hinc with h | h | h | h
    · exact absurd (h ▸ a2) hb2
    · exact h
    · exact absurd (h ▸ hb1) c1
    · exact absurd (h ▸ hb1) d1
  · intro x hx
    obtain ⟨⟨hx2, hx1⟩, hxX⟩ := by simpa only [Finset.mem_filter, Finset.mem_sdiff] using hx
    refine (hdeg x hxX).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hqG, hinc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem q (hGXQ0 hqG)
    refine Finset.mem_filter.mpr ⟨hqG, ?_⟩
    rcases hinc with h | h | h | h
    · exact absurd (h ▸ a1) hx1
    · exact absurd (h ▸ b1) hx1
    · exact h
    · exact absurd (h ▸ hx2) d2
  · intro d hd
    obtain ⟨⟨hdS, hdn⟩, hdX⟩ := by simpa only [Finset.mem_filter, Finset.mem_sdiff] using hd
    rw [Finset.mem_union, not_or] at hdn
    refine (hdeg d hdX).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hqG, hinc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem q (hGXQ0 hqG)
    refine Finset.mem_filter.mpr ⟨hqG, ?_⟩
    rcases hinc with h | h | h | h
    · exact absurd (h ▸ a1) hdn.1
    · exact absurd (h ▸ b1) hdn.1
    · exact absurd (h ▸ c2) hdn.2
    · exact h

end OMAProof86623H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R3.H1 := OMAProof86623H1.main
