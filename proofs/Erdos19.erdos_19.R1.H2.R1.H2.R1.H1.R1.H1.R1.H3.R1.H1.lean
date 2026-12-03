import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos19.erdos_19.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1`

Proves the integer-weighted Kahn–Seymour fractional Erdős–Faber–Lovász bound for linear
hypergraphs: if `K` is a linear hypergraph on a finite ground set `V` (all blocks of size `≥ 2`,
pairwise intersections of size `≤ 1`) and `w : Finset α → ℕ` satisfies `∑ A ∈ I, w A ≤ C` on every
pairwise-disjoint subfamily `I ⊆ K`, then `∑ A ∈ K, w A ≤ C * V.card`.

The proof proceeds by strong induction on `V.card`: completing `K` with all uncovered pairs of `V`
(of weight `0`) yields a linear space `K₂` in which every vertex `v ∈ V` satisfies
`∑ A ∈ K₂ with v ∈ A, (A.card - 1) = V.card - 1`. Applying the inductive hypothesis to `V \ A` for
each `A ∈ K₂` with capacity `C - w₂ A` gives a per-block inequality whose `(A.card - 1)`-weighted
sum cancels all internal terms and forces `(M - (V.card - 1)) * S ≤ (M - (V.card - 1)) * C * V.card`
with `M > V.card - 1`. Specializing to `C = 2` and weights `2` on `W`, `0` on the disjointness
neighborhood `N`, and `1` on `K \ (W ∪ N)` yields `K.card + W.card ≤ 2 * n + N.card`.
-/

private lemma sum_mem_swap {α : Type*} [DecidableEq α]
    (V : Finset α) (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ V)
    (f : Finset α → α → ℕ) :
    ∑ A ∈ F, ∑ v ∈ A, f A v = ∑ v ∈ V, ∑ A ∈ F.filter (fun A => v ∈ A), f A v := by
  calc
    ∑ A ∈ F, ∑ v ∈ A, f A v
        = ∑ A ∈ F, ∑ v ∈ V, if v ∈ A then f A v else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hsub A hA)]
    _ = ∑ v ∈ V, ∑ A ∈ F, if v ∈ A then f A v else 0 := Finset.sum_comm
    _ = ∑ v ∈ V, ∑ A ∈ F.filter (fun A => v ∈ A), f A v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]

private theorem kahn_seymour_int {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (V : Finset α), V.card = m →
    ∀ (K : Finset (Finset α)) (w : Finset α → ℕ) (C : ℕ),
      (∀ A ∈ K, A ⊆ V ∧ 2 ≤ A.card) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ I ⊆ K, (∀ A ∈ I, ∀ B ∈ I, A ≠ B → Disjoint A B) → ∑ A ∈ I, w A ≤ C) →
      ∑ A ∈ K, w A ≤ C * V.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV K w C hKsub hKlin hKmatch
  classical
  by_cases hVsmall : V.card ≤ 1
  · have hKempty : K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have h1 := Finset.card_le_card (hKsub A hA).1
      have h2 := (hKsub A hA).2
      omega
    rw [hKempty, Finset.sum_empty]
    exact Nat.zero_le _
  have hV2 : 2 ≤ V.card := by omega
  have hV1 : 1 ≤ V.card := by omega
  let U : Finset (Finset α) := (V.powersetCard 2).filter (fun P => ∀ A ∈ K, ¬ P ⊆ A)
  let K₂ : Finset (Finset α) := K ∪ U
  have hKU : Disjoint K U := by
    rw [Finset.disjoint_left]
    intro A hAK hAU
    exact (Finset.mem_filter.mp hAU).2 A hAK (Finset.Subset.refl A)
  have hK₂sub : ∀ A ∈ K₂, A ⊆ V ∧ 2 ≤ A.card := by
    intro A hA
    rcases Finset.mem_union.mp hA with hAK | hAU
    · exact hKsub A hAK
    · obtain ⟨hP, _⟩ := Finset.mem_filter.mp hAU
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
      exact ⟨hsub, by omega⟩
  have hK₂lin : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hAK | hAU <;> rcases Finset.mem_union.mp hB with hBK | hBU
    · exact hKlin A hAK B hBK hne
    · obtain ⟨hP, hnot⟩ := Finset.mem_filter.mp hBU
      have hB2 : B.card = 2 := (Finset.mem_powersetCard.mp hP).2
      by_contra hgt
      have hge : B.card ≤ (A ∩ B).card := by omega
      have heq : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hge
      exact hnot A hAK (heq ▸ Finset.inter_subset_left)
    · obtain ⟨hP, hnot⟩ := Finset.mem_filter.mp hAU
      have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hP).2
      by_contra hgt
      have hge : A.card ≤ (A ∩ B).card := by omega
      have heq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge
      exact hnot B hBK (heq ▸ Finset.inter_subset_right)
    · have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAU).1).2
      have hB2 : B.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hBU).1).2
      by_contra hgt
      have heqA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heqB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (heqA.symm.trans heqB)
  have hpair_ex : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∃ A ∈ K₂, u ∈ A ∧ v ∈ A := by
    intro u hu v hv huv
    let P : Finset α := {u, v}
    have hPsub : P ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']; exact hv
    have hP2 : P.card = 2 := Finset.card_pair huv
    have hPmem : P ∈ V.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hPsub, hP2⟩
    by_cases hex : ∃ A ∈ K, P ⊆ A
    · obtain ⟨A, hAK, hPA⟩ := hex
      exact ⟨A, Finset.mem_union_left U hAK,
        hPA (Finset.mem_insert_self u {v}),
        hPA (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    · push Not at hex
      exact ⟨P, Finset.mem_union_right K (Finset.mem_filter.mpr ⟨hPmem, hex⟩),
        Finset.mem_insert_self u {v},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  have hpair_uniq : ∀ A ∈ K₂, ∀ B ∈ K₂, ∀ {u v : α},
      u ∈ A → v ∈ A → u ∈ B → v ∈ B → u ≠ v → A = B := by
    intro A hA B hB u v huA hvA huB hvB huv
    by_contra hne
    have hsub : ({u, v} : Finset α) ⊆ A ∩ B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨huA, huB⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      calc
        2 = ({u, v} : Finset α).card := (Finset.card_pair huv).symm
        _ ≤ (A ∩ B).card := Finset.card_le_card hsub
    have h1 := hK₂lin A hA B hB hne
    omega
  by_cases hVmem : V ∈ K₂
  · have hKsubV : K ⊆ {V} := by
      intro A hAK
      rw [Finset.mem_singleton]
      by_contra hne
      have hinter : A ∩ V = A := Finset.inter_eq_left.mpr (hKsub A hAK).1
      have h1 := hK₂lin A (Finset.mem_union_left U hAK) V hVmem hne
      rw [hinter] at h1
      have h2 := (hKsub A hAK).2
      omega
    by_cases hVK : V ∈ K
    · have hKeq : K = {V} := Finset.Subset.antisymm hKsubV (Finset.singleton_subset_iff.mpr hVK)
      rw [hKeq, Finset.sum_singleton]
      have hwV : w V ≤ C := by
        have h := hKmatch {V} (Finset.singleton_subset_iff.mpr hVK) (by
          intro A hA B hB hne
          rw [Finset.mem_singleton] at hA hB
          exact absurd (hA.trans hB.symm) hne)
        simpa using h
      calc
        w V ≤ C := hwV
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * V.card := Nat.mul_le_mul_left C hV1
    · have hKeq : K = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        exact hVK (Finset.mem_singleton.mp (hKsubV hA) ▸ hA)
      rw [hKeq, Finset.sum_empty]
      exact Nat.zero_le _
  let w₂ : Finset α → ℕ := fun A => if A ∈ K then w A else 0
  let S : ℕ := ∑ B ∈ K, w B
  let d : α → ℕ := fun v => ∑ B ∈ K.filter (fun B => v ∈ B), w B
  have hdeg_pair : ∀ v ∈ V, ∑ A ∈ K₂.filter (fun A => v ∈ A), (A.card - 1) = V.card - 1 := by
    intro v hv
    let Fv := K₂.filter (fun A => v ∈ A)
    have hdisj : (Fv : Set (Finset α)).PairwiseDisjoint (fun A => A.erase v) := by
      intro A hA B hB hne
      simp only [Finset.mem_coe, Fv, Finset.mem_filter] at hA hB
      change Disjoint (A.erase v) (B.erase v)
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Finset.mem_erase] at hxA hxB
      exact hne (hpair_uniq A hA.1 B hB.1 hA.2 hxA.2 hB.2 hxB.2 hxA.1.symm)
    have hbi : Fv.biUnion (fun A => A.erase v) = V.erase v := by
      ext x
      simp only [Finset.mem_biUnion, Fv, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨A, ⟨hAK₂, _⟩, hxv, hxA⟩
        exact ⟨hxv, (hK₂sub A hAK₂).1 hxA⟩
      · rintro ⟨hxv, hxV⟩
        obtain ⟨A, hAK₂, hvA, hxA⟩ := hpair_ex v hv x hxV hxv.symm
        exact ⟨A, ⟨hAK₂, hvA⟩, hxv, hxA⟩
    calc
      ∑ A ∈ Fv, (A.card - 1) = ∑ A ∈ Fv, (A.erase v).card := by
        refine Finset.sum_congr rfl fun A hA => ?_
        exact (Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2).symm
      _ = (Fv.biUnion (fun A => A.erase v)).card := (Finset.card_biUnion hdisj).symm
      _ = (V.erase v).card := by rw [hbi]
      _ = V.card - 1 := Finset.card_erase_of_mem hv
  have hsum_pairs : ∑ A ∈ K₂, A.card * (A.card - 1) = V.card * (V.card - 1) := by
    calc
      ∑ A ∈ K₂, A.card * (A.card - 1)
          = ∑ A ∈ K₂, ∑ _v ∈ A, (A.card - 1) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ v ∈ V, ∑ A ∈ K₂.filter (fun A => v ∈ A), (A.card - 1) :=
            sum_mem_swap V K₂ (fun A hA => (hK₂sub A hA).1) (fun A _ => A.card - 1)
      _ = ∑ _v ∈ V, (V.card - 1) := Finset.sum_congr rfl fun v hv => hdeg_pair v hv
      _ = V.card * (V.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  let M : ℕ := ∑ A ∈ K₂, (A.card - 1)
  have hM_gt : V.card - 1 < M := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    have hex_avoid : ∃ A₀ ∈ K₂, v₀ ∉ A₀ := by
      by_contra hall
      push Not at hall
      have her1 : 1 ≤ (V.erase v₀).card := by
        rw [Finset.card_erase_of_mem hv₀]
        omega
      obtain ⟨u₁, hu₁e⟩ := Finset.card_pos.mp (by omega : 0 < (V.erase v₀).card)
      obtain ⟨hu₁ne, hu₁V⟩ := Finset.mem_erase.mp hu₁e
      by_cases hVeq2 : V.card = 2
      · obtain ⟨B, hBK₂, hv₀B, hu₁B⟩ := hpair_ex v₀ hv₀ u₁ hu₁V hu₁ne.symm
        have hsub : ({v₀, u₁} : Finset α) ⊆ B := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv₀B
          · rw [Finset.mem_singleton.mp hx']; exact hu₁B
        have hBcard : V.card ≤ B.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hu₁ne.symm] at this
          omega
        exact hVmem (Finset.eq_of_subset_of_card_le (hK₂sub B hBK₂).1 hBcard ▸ hBK₂)
      · have her2 : 0 < ((V.erase v₀).erase u₁).card := by
          rw [Finset.card_erase_of_mem hu₁e, Finset.card_erase_of_mem hv₀]
          omega
        obtain ⟨u₂, hu₂e⟩ := Finset.card_pos.mp her2
        obtain ⟨hu₂ne1, hu₂e0⟩ := Finset.mem_erase.mp hu₂e
        obtain ⟨hu₂ne0, hu₂V⟩ := Finset.mem_erase.mp hu₂e0
        obtain ⟨B, hBK₂, hu₁B, hu₂B⟩ := hpair_ex u₁ hu₁V u₂ hu₂V hu₂ne1.symm
        have hv₀B : v₀ ∈ B := hall B hBK₂
        have hVsubB : V ⊆ B := by
          intro x hxV
          by_cases hx0 : x = v₀
          · exact hx0.symm ▸ hv₀B
          · by_cases hx1 : x = u₁
            · exact hx1.symm ▸ hu₁B
            · obtain ⟨B', hB'K₂, hu₁B', hxB'⟩ := hpair_ex u₁ hu₁V x hxV (Ne.symm hx1)
              have hv₀B' : v₀ ∈ B' := hall B' hB'K₂
              have hBeq : B' = B := hpair_uniq B' hB'K₂ B hBK₂ hv₀B' hu₁B' hv₀B hu₁B hu₁ne.symm
              exact hBeq ▸ hxB'
        exact hVmem (Finset.Subset.antisymm (hK₂sub B hBK₂).1 hVsubB ▸ hBK₂)
    obtain ⟨A₀, hA₀K₂, hv₀A₀⟩ := hex_avoid
    let Fv₀ := K₂.filter (fun A => v₀ ∈ A)
    have hnotmem : A₀ ∉ Fv₀ := by
      intro hmem
      exact hv₀A₀ (Finset.mem_filter.mp hmem).2
    have hsub : insert A₀ Fv₀ ⊆ K₂ := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hAf
      · exact hA₀K₂
      · exact (Finset.mem_filter.mp hAf).1
    have hle : ∑ A ∈ insert A₀ Fv₀, (A.card - 1) ≤ M :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hnotmem, hdeg_pair v₀ hv₀] at hle
    have hA₀2 := (hK₂sub A₀ hA₀K₂).2
    omega
  have hblock : ∀ A ∈ K₂,
      S + C * A.card + (V.card - 1) * w₂ A ≤ (∑ v ∈ A, d v) + C * V.card := by
    intro A hAK₂
    have hAsub : A ⊆ V := (hK₂sub A hAK₂).1
    have hA2 : 2 ≤ A.card := (hK₂sub A hAK₂).2
    have hA1 : 1 ≤ A.card := by omega
    have hAle : A.card ≤ V.card := Finset.card_le_card hAsub
    have hw₂le : w₂ A ≤ C := by
      by_cases hAK : A ∈ K
      · have hwA : w A ≤ C := by
          have h := hKmatch {A} (Finset.singleton_subset_iff.mpr hAK) (by
            intro X hX Y hY hne
            rw [Finset.mem_singleton] at hX hY
            exact absurd (hX.trans hY.symm) hne)
          simpa using h
        simpa only [w₂, if_pos hAK] using hwA
      · simp only [w₂, if_neg hAK]
        exact Nat.zero_le C
    have hD_le : ∑ B ∈ K.filter (Disjoint A), w B ≤ (C - w₂ A) * (V.card - A.card) := by
      have hcardV' : (V \ A).card = V.card - A.card := Finset.card_sdiff_of_subset hAsub
      have hlt : (V \ A).card < m := by omega
      have hDsub : ∀ B ∈ K.filter (Disjoint A), B ⊆ V \ A ∧ 2 ≤ B.card := by
        intro B hB
        obtain ⟨hBK, hdisj⟩ := Finset.mem_filter.mp hB
        exact ⟨Finset.subset_sdiff.mpr ⟨(hKsub B hBK).1, hdisj.symm⟩, (hKsub B hBK).2⟩
      have hDlin : ∀ B₁ ∈ K.filter (Disjoint A), ∀ B₂ ∈ K.filter (Disjoint A),
          B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 := by
        intro B₁ hB₁ B₂ hB₂ hne
        exact hKlin B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne
      have hDmatch : ∀ I ⊆ K.filter (Disjoint A),
          (∀ B₁ ∈ I, ∀ B₂ ∈ I, B₁ ≠ B₂ → Disjoint B₁ B₂) → ∑ B ∈ I, w B ≤ C - w₂ A := by
        intro I hIsub hIdisj
        by_cases hAK : A ∈ K
        · have hAnotI : A ∉ I := by
            intro hAI
            have hdd : Disjoint A A := (Finset.mem_filter.mp (hIsub hAI)).2
            have he := Finset.disjoint_iff_inter_eq_empty.mp hdd
            rw [Finset.inter_self] at he
            have : A.card = 0 := by rw [he, Finset.card_empty]
            omega
          have hins_sub : insert A I ⊆ K := by
            intro B hB
            rcases Finset.mem_insert.mp hB with rfl | hBI
            · exact hAK
            · exact (Finset.mem_filter.mp (hIsub hBI)).1
          have hins_disj : ∀ B₁ ∈ insert A I, ∀ B₂ ∈ insert A I, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
            intro B₁ hB₁ B₂ hB₂ hne
            rcases Finset.mem_insert.mp hB₁ with rfl | hB₁I <;>
              rcases Finset.mem_insert.mp hB₂ with rfl | hB₂I
            · exact absurd rfl hne
            · exact (Finset.mem_filter.mp (hIsub hB₂I)).2
            · exact (Finset.mem_filter.mp (hIsub hB₁I)).2.symm
            · exact hIdisj B₁ hB₁I B₂ hB₂I hne
          have hsum_ins := hKmatch (insert A I) hins_sub hins_disj
          rw [Finset.sum_insert hAnotI] at hsum_ins
          simp only [w₂, if_pos hAK]
          omega
        · simp only [w₂, if_neg hAK, Nat.sub_zero]
          exact hKmatch I (hIsub.trans (Finset.filter_subset _ K)) hIdisj
      have hrec := ih (V \ A).card hlt (V \ A) rfl (K.filter (Disjoint A)) w (C - w₂ A)
        hDsub hDlin hDmatch
      rwa [hcardV'] at hrec
    have hd_expand : ∑ v ∈ A, d v = ∑ B ∈ K, (A ∩ B).card * w B := by
      calc
        ∑ v ∈ A, d v = ∑ v ∈ A, ∑ B ∈ K, if v ∈ B then w B else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [d]
          rw [Finset.sum_filter]
        _ = ∑ B ∈ K, ∑ v ∈ A, if v ∈ B then w B else 0 := Finset.sum_comm
        _ = ∑ B ∈ K, (A ∩ B).card * w B := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul]
    have hsum_d :
        (∑ v ∈ A, d v) + ∑ B ∈ K.filter (Disjoint A), w B = (A.card - 1) * w₂ A + S := by
      rw [hd_expand]
      have hsplit_S :
          ∑ B ∈ K.filter (Disjoint A), w B +
            ∑ B ∈ K.filter (fun B => ¬ Disjoint A B), w B = S :=
        Finset.sum_filter_add_sum_filter_not K (Disjoint A) w
      have hsplit_I :
          ∑ B ∈ K.filter (Disjoint A), (A ∩ B).card * w B +
            ∑ B ∈ K.filter (fun B => ¬ Disjoint A B), (A ∩ B).card * w B =
            ∑ B ∈ K, (A ∩ B).card * w B :=
        Finset.sum_filter_add_sum_filter_not K (Disjoint A) (fun B => (A ∩ B).card * w B)
      have hdisj_zero : ∑ B ∈ K.filter (Disjoint A), (A ∩ B).card * w B = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hAB : Disjoint A B := (Finset.mem_filter.mp hB).2
        rw [Finset.disjoint_iff_inter_eq_empty.mp hAB, Finset.card_empty, zero_mul]
      rw [← hsplit_I, hdisj_zero, zero_add]
      let I := K.filter (fun B => ¬ Disjoint A B)
      have hsplit_S' : ∑ B ∈ K.filter (Disjoint A), w B + ∑ B ∈ I, w B = S := hsplit_S
      have hone : ∀ B ∈ I, B ≠ A → (A ∩ B).card = 1 := by
        intro B hB hBA
        obtain ⟨hBK, hnd⟩ := Finset.mem_filter.mp hB
        have hpos : 0 < (A ∩ B).card := by
          rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
          exact fun he => hnd (Finset.disjoint_iff_inter_eq_empty.mpr he)
        have hle := hK₂lin A hAK₂ B (Finset.mem_union_left U hBK) hBA.symm
        omega
      by_cases hAK : A ∈ K
      · have hAI : A ∈ I := by
          refine Finset.mem_filter.mpr ⟨hAK, fun hdd => ?_⟩
          have he := Finset.disjoint_iff_inter_eq_empty.mp hdd
          rw [Finset.inter_self] at he
          have : A.card = 0 := by rw [he, Finset.card_empty]
          omega
        have hI_eq : ∑ B ∈ I, (A ∩ B).card * w B = (A.card - 1) * w A + ∑ B ∈ I, w B := by
          rw [← Finset.add_sum_erase I (fun B => (A ∩ B).card * w B) hAI,
            ← Finset.add_sum_erase I w hAI, Finset.inter_self]
          have herase : ∑ B ∈ I.erase A, (A ∩ B).card * w B = ∑ B ∈ I.erase A, w B := by
            refine Finset.sum_congr rfl fun B hB => ?_
            rw [hone B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1, one_mul]
          rw [herase]
          have hAw : A.card * w A = (A.card - 1) * w A + w A := by
            calc
              A.card * w A = (A.card - 1 + 1) * w A := by rw [Nat.sub_add_cancel hA1]
              _ = (A.card - 1) * w A + w A := by rw [add_mul, one_mul]
          omega
        have hw₂A : w₂ A = w A := if_pos hAK
        rw [hI_eq, hw₂A]
        omega
      · have hI_eq : ∑ B ∈ I, (A ∩ B).card * w B = ∑ B ∈ I, w B := by
          refine Finset.sum_congr rfl fun B hB => ?_
          have hBA : B ≠ A := fun h => hAK (h ▸ (Finset.mem_filter.mp hB).1)
          rw [hone B hB hBA, one_mul]
        have hw₂A : w₂ A = 0 := if_neg hAK
        rw [hI_eq, hw₂A, mul_zero, zero_add]
        omega
    have hmul_id :
        (C - w₂ A) * (V.card - A.card) + C * A.card + (V.card - 1) * w₂ A =
          C * V.card + (A.card - 1) * w₂ A := by
      zify [hw₂le, hAle, hA1, hV1]
      ring
    omega
  have hS₂ : ∑ A ∈ K₂, w₂ A = S := by
    rw [Finset.sum_union hKU]
    have hK_eq : ∑ A ∈ K, w₂ A = S := Finset.sum_congr rfl fun A hA => if_pos hA
    have hU_eq : ∑ A ∈ U, w₂ A = 0 :=
      Finset.sum_eq_zero fun A hA => if_neg (Finset.disjoint_right.mp hKU hA)
    rw [hK_eq, hU_eq, add_zero]
  have hsum_dv : ∑ v ∈ V, d v = ∑ A ∈ K₂, A.card * w₂ A := by
    calc
      ∑ v ∈ V, d v = ∑ A ∈ K, ∑ _v ∈ A, w A :=
        (sum_mem_swap V K (fun A hA => (hKsub A hA).1) (fun A _ => w A)).symm
      _ = ∑ A ∈ K, A.card * w A := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ A ∈ K₂, A.card * w₂ A := by
        rw [Finset.sum_union hKU]
        have hK_eq : ∑ A ∈ K, A.card * w₂ A = ∑ A ∈ K, A.card * w A :=
          Finset.sum_congr rfl fun A hA => by dsimp only [w₂]; rw [if_pos hA]
        have hU_eq : ∑ A ∈ U, A.card * w₂ A = 0 :=
          Finset.sum_eq_zero fun A hA => by
            dsimp only [w₂]
            rw [if_neg (Finset.disjoint_right.mp hKU hA), mul_zero]
        rw [hK_eq, hU_eq, add_zero]
  have hsum_Ad : ∑ A ∈ K₂, (A.card - 1) * ∑ v ∈ A, d v = (V.card - 1) * ∑ v ∈ V, d v := by
    calc
      ∑ A ∈ K₂, (A.card - 1) * ∑ v ∈ A, d v
          = ∑ A ∈ K₂, ∑ v ∈ A, (A.card - 1) * d v := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ v ∈ V, ∑ A ∈ K₂.filter (fun A => v ∈ A), (A.card - 1) * d v :=
            sum_mem_swap V K₂ (fun A hA => (hK₂sub A hA).1) (fun A v => (A.card - 1) * d v)
      _ = ∑ v ∈ V, (V.card - 1) * d v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [← Finset.sum_mul, hdeg_pair v hv]
      _ = (V.card - 1) * ∑ v ∈ V, d v := by rw [Finset.mul_sum]
  have hAw₂_split : ∑ A ∈ K₂, A.card * w₂ A = (∑ A ∈ K₂, (A.card - 1) * w₂ A) + S := by
    rw [← hS₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA1 : 1 ≤ A.card := by have := (hK₂sub A hA).2; omega
    calc
      A.card * w₂ A = (A.card - 1 + 1) * w₂ A := by rw [Nat.sub_add_cancel hA1]
      _ = (A.card - 1) * w₂ A + w₂ A := by rw [add_mul, one_mul]
  have hsum_ineq :
      ∑ A ∈ K₂, (A.card - 1) * (S + C * A.card + (V.card - 1) * w₂ A) ≤
        ∑ A ∈ K₂, (A.card - 1) * ((∑ v ∈ A, d v) + C * V.card) :=
    Finset.sum_le_sum fun A hA => Nat.mul_le_mul_left (A.card - 1) (hblock A hA)
  have hLHS :
      ∑ A ∈ K₂, (A.card - 1) * (S + C * A.card + (V.card - 1) * w₂ A) =
        M * S + C * (V.card * (V.card - 1)) +
          (V.card - 1) * ∑ A ∈ K₂, (A.card - 1) * w₂ A := by
    calc
      ∑ A ∈ K₂, (A.card - 1) * (S + C * A.card + (V.card - 1) * w₂ A)
          = ∑ A ∈ K₂, ((A.card - 1) * S + C * (A.card * (A.card - 1)) +
              (V.card - 1) * ((A.card - 1) * w₂ A)) := by
            refine Finset.sum_congr rfl fun A _ => by ring
      _ = (∑ A ∈ K₂, (A.card - 1) * S) + (∑ A ∈ K₂, C * (A.card * (A.card - 1))) +
            ∑ A ∈ K₂, (V.card - 1) * ((A.card - 1) * w₂ A) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = M * S + C * (V.card * (V.card - 1)) +
            (V.card - 1) * ∑ A ∈ K₂, (A.card - 1) * w₂ A := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum_pairs]
  have hRHS :
      ∑ A ∈ K₂, (A.card - 1) * ((∑ v ∈ A, d v) + C * V.card) =
        (V.card - 1) * (∑ A ∈ K₂, (A.card - 1) * w₂ A) + (V.card - 1) * S + M * (C * V.card) := by
    calc
      ∑ A ∈ K₂, (A.card - 1) * ((∑ v ∈ A, d v) + C * V.card)
          = (∑ A ∈ K₂, (A.card - 1) * ∑ v ∈ A, d v) + ∑ A ∈ K₂, (A.card - 1) * (C * V.card) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
      _ = (V.card - 1) * ∑ v ∈ V, d v + M * (C * V.card) := by
            rw [hsum_Ad, ← Finset.sum_mul]
      _ = (V.card - 1) * ((∑ A ∈ K₂, (A.card - 1) * w₂ A) + S) + M * (C * V.card) := by
            rw [hsum_dv, hAw₂_split]
      _ = (V.card - 1) * (∑ A ∈ K₂, (A.card - 1) * w₂ A) + (V.card - 1) * S +
            M * (C * V.card) := by ring
  rw [hLHS, hRHS] at hsum_ineq
  have hfinal : M * S + C * (V.card * (V.card - 1)) ≤ (V.card - 1) * S + M * (C * V.card) := by
    omega
  have hZ :
      (M : ℤ) * (S : ℤ) + (C : ℤ) * ((V.card : ℤ) * ((V.card - 1 : ℕ) : ℤ)) ≤
        ((V.card - 1 : ℕ) : ℤ) * (S : ℤ) + (M : ℤ) * ((C : ℤ) * (V.card : ℤ)) := by
    exact_mod_cast hfinal
  have hpos : (0 : ℤ) < (M : ℤ) - ((V.card - 1 : ℕ) : ℤ) := by
    have : ((V.card - 1 : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast hM_gt
    linarith
  have hfac :
      ((M : ℤ) - ((V.card - 1 : ℕ) : ℤ)) * ((S : ℤ) - (C : ℤ) * (V.card : ℤ)) =
        ((M : ℤ) * (S : ℤ) + (C : ℤ) * ((V.card : ℤ) * ((V.card - 1 : ℕ) : ℤ))) -
          (((V.card - 1 : ℕ) : ℤ) * (S : ℤ) + (M : ℤ) * ((C : ℤ) * (V.card : ℤ))) := by
    ring
  have hleZ : (S : ℤ) ≤ (C : ℤ) * (V.card : ℤ) := by
    by_contra hnot
    have hgt : (0 : ℤ) < (S : ℤ) - (C : ℤ) * (V.card : ℤ) := sub_pos.mpr (lt_of_not_ge hnot)
    have hmul := mul_pos hpos hgt
    linarith
  exact_mod_cast hleZ

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n K W hcard hlin hno3 hWK hWint
  classical
  let N : Finset (Finset (Fin n)) := K.filter (fun A => ∃ B ∈ W, Disjoint B A)
  let w : Finset (Fin n) → ℕ := fun A => if A ∈ W then 2 else if A ∈ N then 0 else 1
  have hWN : Disjoint W N := by
    rw [Finset.disjoint_left]
    intro A hAW hAN
    obtain ⟨_, B, hBW, hdisj⟩ := Finset.mem_filter.mp hAN
    exact hWint B hBW A hAW hdisj
  have hmatch : ∀ I ⊆ K, (∀ A ∈ I, ∀ B ∈ I, A ≠ B → Disjoint A B) → ∑ A ∈ I, w A ≤ 2 := by
    intro I hIK hIdisj
    have hIcard : I.card ≤ 2 := by
      by_contra hgt
      obtain ⟨T, hTI, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ I.card)
      exact hno3 ⟨T, hTI.trans hIK, hT3, fun A hA B hB hne => hIdisj A (hTI hA) B (hTI hB) hne⟩
    have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      omega
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton]
      dsimp only [w]
      split_ifs <;> omega
    · obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.sum_pair hAB]
      have hdisjAB : Disjoint A B :=
        hIdisj A (Finset.mem_insert_self A {B})
          B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)) hAB
      have hAK : A ∈ K := hIK (Finset.mem_insert_self A {B})
      have hBK : B ∈ K := hIK (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
      by_cases hAW : A ∈ W
      · have hBW : B ∉ W := fun hBW => hWint A hAW B hBW hdisjAB
        have hBN : B ∈ N := Finset.mem_filter.mpr ⟨hBK, A, hAW, hdisjAB⟩
        simp only [w, if_pos hAW, if_neg hBW, if_pos hBN]
        omega
      · by_cases hBW : B ∈ W
        · have hAN : A ∈ N := Finset.mem_filter.mpr ⟨hAK, B, hBW, hdisjAB.symm⟩
          simp only [w, if_neg hAW, if_pos hAN, if_pos hBW]
          omega
        · simp only [w, if_neg hAW, if_neg hBW]
          split_ifs <;> omega
  have hks : ∑ A ∈ K, w A ≤ 2 * (Finset.univ : Finset (Fin n)).card :=
    kahn_seymour_int n Finset.univ (by simp) K w 2
      (fun A hA => ⟨Finset.subset_univ A, hcard A hA⟩) hlin hmatch
  rw [Finset.card_univ, Fintype.card_fin] at hks
  have hsum_eq : (∑ A ∈ K, w A) + N.card = K.card + W.card := by
    have hpt : ∀ A ∈ K, w A + (if A ∈ N then 1 else 0) = 1 + (if A ∈ W then 1 else 0) := by
      intro A _
      dsimp only [w]
      by_cases hAW : A ∈ W
      · have hAN : A ∉ N := Finset.disjoint_left.mp hWN hAW
        simp [hAW, hAN]
      · by_cases hAN : A ∈ N
        · simp [hAW, hAN]
        · simp [hAW, hAN]
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hKN : K.filter (fun A => A ∈ N) = N := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ K)]
    have hKW : K.filter (fun A => A ∈ W) = W := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hWK]
    rw [hKN, hKW] at hsum
    exact hsum
  have hbound : K.card + W.card ≤ 2 * n + N.card := by omega
  convert hbound
