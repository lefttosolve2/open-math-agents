import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R4

-- Proof of Erdos500.erdos_500.variants.turan_conjecture.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos500.erdos_500.variants.turan_conjecture.R4.H1`

Constructs Turán's classical balanced 3-partite `K_4^3`-free 3-uniform hypergraph `T(n)` on
`Fin n` (partitioning `Fin n` by `v.val % 3 ∈ {0, 1, 2}` and taking all rainbow triples plus
all `(2 in V_i, 1 in V_{i+1 mod 3})` triples), proves `¬ T(n).ContainsCompleteHypergraph 3 4`,
counts `|T(n)|` exactly in terms of part sizes `a, b, c ≥ n / 3`, and derives
`(5 * k - 9) * n.choose 3 ≤ 9 * k * Hypergraph.cliqueExtremalNumber n 3 4` for all `n ≥ 9 * k + 18`.
-/

namespace OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1

open Finset
open scoped Classical

def part (n : ℕ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => v.val % 3 = i)

def isTuranTriple {n : ℕ} (e : Finset (Fin n)) : Prop :=
  let c0 := (e ∩ part n 0).card
  let c1 := (e ∩ part n 1).card
  let c2 := (e ∩ part n 2).card
  (c0 = 1 ∧ c1 = 1 ∧ c2 = 1) ∨ (c0 = 2 ∧ c1 = 1) ∨ (c1 = 2 ∧ c2 = 1) ∨ (c2 = 2 ∧ c0 = 1)

noncomputable def turanGraph (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter isTuranTriple

lemma part_sum_card {n : ℕ} (S : Finset (Fin n)) :
    (S ∩ part n 0).card + (S ∩ part n 1).card + (S ∩ part n 2).card = S.card := by
  have hd01 : Disjoint (S ∩ part n 0) (S ∩ part n 1) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h0).2).2
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    omega
  have hd012 : Disjoint ((S ∩ part n 0) ∪ (S ∩ part n 1)) (S ∩ part n 2) := by
    rw [Finset.disjoint_left]
    intro x h01 h2
    have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h0).2).2; omega
    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; omega
  have hunion : (S ∩ part n 0) ∪ (S ∩ part n 1) ∪ (S ∩ part n 2) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, part, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion]

lemma turanGraph_free (n : ℕ) : ¬ (turanGraph n).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hScard, hSsub⟩
  set s0 := (S ∩ part n 0).card
  set s1 := (S ∩ part n 1).card
  set s2 := (S ∩ part n 2).card
  have hsum : s0 + s1 + s2 = 4 := by
    simpa [s0, s1, s2, hScard] using part_sum_card S
  -- Helper: given a 3-subset e ⊆ S, it must satisfy isTuranTriple e
  have hmem : ∀ e : Finset (Fin n), e ⊆ S → e.card = 3 → isTuranTriple e := by
    intro e he hcard
    have heT : e ∈ turanGraph n := hSsub (Finset.mem_powersetCard.mpr ⟨he, hcard⟩)
    exact (Finset.mem_filter.mp heT).2
  -- Helper: pick 3 vertices from one part → contradiction
  have hlt3 : ∀ i : ℕ, i < 3 → (S ∩ part n i).card < 3 := by
    intro i hi
    by_contra hge
    obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (S ∩ part n i).card)
    have ht := hmem e (hesub.trans Finset.inter_subset_left) hecard
    have he_eq : e ∩ part n i = e := Finset.inter_eq_left.mpr (hesub.trans Finset.inter_subset_right)
    have hci : (e ∩ part n i).card = 3 := by rw [he_eq, hecard]
    have hes := part_sum_card e
    rw [hecard] at hes
    dsimp only [isTuranTriple] at ht
    interval_cases i <;> omega
  have hs0 : s0 < 3 := hlt3 0 (by omega)
  have hs1 : s1 < 3 := hlt3 1 (by omega)
  have hs2 : s2 < 3 := hlt3 2 (by omega)
  -- Helper: if part i has ≥ 2 vertices and part j (with j = (i + 2) % 3) has ≥ 1 vertex, contradiction
  have hbad : ∀ i j : ℕ, (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) →
      2 ≤ (S ∩ part n i).card → 1 ≤ (S ∩ part n j).card → False := by
    intro i j hij h2 h1
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq h1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have hi' := (Finset.mem_filter.mp (Finset.mem_inter.mp (hAsub hxA)).2).2
      have hj' := (Finset.mem_filter.mp (Finset.mem_inter.mp (hBsub hxB)).2).2
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    let e := A ∪ B
    have hesub : e ⊆ S := Finset.union_subset (hAsub.trans Finset.inter_subset_left)
      (hBsub.trans Finset.inter_subset_left)
    have hecard : e.card = 3 := by rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    have hci : (e ∩ part n i).card = 2 := by
      have heq : e ∩ part n i = A := by
        ext x
        simp only [e, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxi⟩
          · exact hxA
          · exfalso
            have hi' := (Finset.mem_filter.mp hxi).2
            have hj' := (Finset.mem_filter.mp (Finset.mem_inter.mp (hBsub hxB)).2).2
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · intro hxA
          exact ⟨Or.inl hxA, (Finset.mem_inter.mp (hAsub hxA)).2⟩
      rw [heq, hAcard]
    have hcj : (e ∩ part n j).card = 1 := by
      have heq : e ∩ part n j = B := by
        ext x
        simp only [e, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxj⟩
          · exfalso
            have hj' := (Finset.mem_filter.mp hxj).2
            have hi' := (Finset.mem_filter.mp (Finset.mem_inter.mp (hAsub hxA)).2).2
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, (Finset.mem_inter.mp (hBsub hxB)).2⟩
      rw [heq, hBcard]
    have ht := hmem e hesub hecard
    have hes := part_sum_card e
    rw [hecard] at hes
    dsimp only [isTuranTriple] at ht
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- With s0 + s1 + s2 = 4 and each < 3, the multiset {s0, s1, s2} is either {2, 2, 0} or {2, 1, 1}.
  by_cases h02 : 2 ≤ s0 ∧ 1 ≤ s2
  · exact hbad 0 2 (Or.inl ⟨rfl, rfl⟩) h02.1 h02.2
  · by_cases h10 : 2 ≤ s1 ∧ 1 ≤ s0
    · exact hbad 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h10.1 h10.2
    · by_cases h21 : 2 ≤ s2 ∧ 1 ≤ s1
      · exact hbad 2 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h21.1 h21.2
      · omega

lemma part_card_ge_div_three (n i : ℕ) (hi : i < 3) : n / 3 ≤ (part n i).card := by
  let q := n / 3
  let f : Fin q → Fin n := fun j => ⟨3 * j.val + i, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image f) ⊆ part n i := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    omega
  calc n / 3 = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (part n i).card := Finset.card_le_card hsub

lemma turanGraph_card_ge (n : ℕ) :
    (n / 3) ^ 3 + 3 * (n / 3).choose 2 * (n / 3) ≤ (turanGraph n).card := by
  set a := (part n 0).card
  set b := (part n 1).card
  set c := (part n 2).card
  -- Four pairwise disjoint families of triples inside turanGraph n:
  let F_abc := ((part n 0) ×ˢ ((part n 1) ×ˢ (part n 2))).image
    (fun t : Fin n × Fin n × Fin n => ({t.1, t.2.1, t.2.2} : Finset (Fin n)))
  let F_01 := (((part n 0).powersetCard 2) ×ˢ (part n 1)).image
    (fun t : Finset (Fin n) × Fin n => insert t.2 t.1)
  let F_12 := (((part n 1).powersetCard 2) ×ˢ (part n 2)).image
    (fun t : Finset (Fin n) × Fin n => insert t.2 t.1)
  let F_20 := (((part n 2).powersetCard 2) ×ˢ (part n 0)).image
    (fun t : Finset (Fin n) × Fin n => insert t.2 t.1)
  have hmod_of_part : ∀ {i : ℕ} {x : Fin n}, x ∈ part n i → x.val % 3 = i :=
    fun hx => (Finset.mem_filter.mp hx).2
  have hdisj_part : ∀ {i j : ℕ}, i ≠ j → Disjoint (part n i) (part n j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hi hj
    exact hij ((hmod_of_part hi).symm.trans (hmod_of_part hj))
  -- Cardinalities and membership for each family
  have hF_abc_card : F_abc.card = a * (b * c) := by
    rw [Finset.card_image_of_injOn]
    · simp [a, b, c]
    · rintro ⟨x0, x1, x2⟩ hx ⟨y0, y1, y2⟩ hy heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
      have hx0 := hmod_of_part hx.1; have hx1 := hmod_of_part hx.2.1; have hx2 := hmod_of_part hx.2.2
      have hy0 := hmod_of_part hy.1; have hy1 := hmod_of_part hy.2.1; have hy2 := hmod_of_part hy.2.2
      have h0 : x0 = y0 := by
        have hm : x0 ∈ ({y0, y1, y2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [rfl; omega; omega]
      have h1 : x1 = y1 := by
        have hm : x1 ∈ ({y0, y1, y2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [omega; rfl; omega]
      have h2 : x2 = y2 := by
        have hm : x2 ∈ ({y0, y1, y2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [omega; omega; rfl]
      subst h0; subst h1; subst h2; rfl
  have hpair_card : ∀ (i j : ℕ), i ≠ j →
      ((((part n i).powersetCard 2) ×ˢ (part n j)).image
        (fun t : Finset (Fin n) × Fin n => insert t.2 t.1)).card =
      (part n i).card.choose 2 * (part n j).card := by
    intro i j hij
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_powersetCard]
    · rintro ⟨A1, b1⟩ h1 ⟨A2, b2⟩ h2 heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at h1 h2
      have hb : b1 = b2 := by
        have hm : b1 ∈ insert b2 A2 := by rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with rfl | hA2
        · rfl
        · exfalso
          exact Finset.disjoint_left.mp (hdisj_part hij) (h2.1.1 hA2) h1.2
      subst hb
      have hnot1 : b1 ∉ A1 := fun h => Finset.disjoint_left.mp (hdisj_part hij) (h1.1.1 h) h1.2
      have hnot2 : b1 ∉ A2 := fun h => Finset.disjoint_left.mp (hdisj_part hij) (h2.1.1 h) h2.2
      have hA : A1 = A2 := by
        have := congrArg (fun S => S.erase b1) heq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      subst hA; rfl
  have hF01_card : F_01.card = a.choose 2 * b := hpair_card 0 1 (by omega)
  have hF12_card : F_12.card = b.choose 2 * c := hpair_card 1 2 (by omega)
  have hF20_card : F_20.card = c.choose 2 * a := hpair_card 2 0 (by omega)
  -- Show each family's intersection profile with part n 0, 1, 2
  have hprof_abc : ∀ e ∈ F_abc,
      e.card = 3 ∧ (e ∩ part n 0).card = 1 ∧ (e ∩ part n 1).card = 1 ∧ (e ∩ part n 2).card = 1 := by
    intro e he
    obtain ⟨⟨x0, x1, x2⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product] at hmem
    have h0 := hmod_of_part hmem.1; have h1 := hmod_of_part hmem.2.1; have h2 := hmod_of_part hmem.2.2
    have h01 : x0 ≠ x1 := fun h => by subst h; omega
    have h02 : x0 ≠ x2 := fun h => by subst h; omega
    have h12 : x1 ≠ x2 := fun h => by subst h; omega
    have hc3 : ({x0, x1, x2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hi0 : ({x0, x1, x2} : Finset (Fin n)) ∩ part n 0 = {x0} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hy⟩
        · rfl
        · exfalso; have := hmod_of_part hy; omega
        · exfalso; have := hmod_of_part hy; omega
      · rintro rfl; exact ⟨Or.inl rfl, hmem.1⟩
    have hi1 : ({x0, x1, x2} : Finset (Fin n)) ∩ part n 1 = {x1} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hy⟩
        · exfalso; have := hmod_of_part hy; omega
        · rfl
        · exfalso; have := hmod_of_part hy; omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hmem.2.1⟩
    have hi2 : ({x0, x1, x2} : Finset (Fin n)) ∩ part n 2 = {x2} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hy⟩
        · exfalso; have := hmod_of_part hy; omega
        · exfalso; have := hmod_of_part hy; omega
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hmem.2.2⟩
    exact ⟨hc3, by rw [hi0, Finset.card_singleton], by rw [hi1, Finset.card_singleton],
      by rw [hi2, Finset.card_singleton]⟩
  have hprof_pair : ∀ (i j : ℕ), i ≠ j → ∀ e ∈ (((part n i).powersetCard 2) ×ˢ (part n j)).image
      (fun t : Finset (Fin n) × Fin n => insert t.2 t.1),
      e.card = 3 ∧ (e ∩ part n i).card = 2 ∧ (e ∩ part n j).card = 1 := by
    intro i j hij e he
    obtain ⟨⟨A, b0⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hmem
    have hnot : b0 ∉ A := fun h => Finset.disjoint_left.mp (hdisj_part hij) (hmem.1.1 h) hmem.2
    have hc3 : (insert b0 A).card = 3 := by rw [Finset.card_insert_of_notMem hnot, hmem.1.2]
    have hi : (insert b0 A) ∩ part n i = A := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxA, hxi⟩
        · exact absurd hxi (Finset.disjoint_left.mp (hdisj_part hij.symm) hmem.2)
        · exact hxA
      · intro hxA; exact ⟨Or.inr hxA, hmem.1.1 hxA⟩
    have hj : (insert b0 A) ∩ part n j = {b0} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxA, hxj⟩
        · rfl
        · exact absurd hxj (Finset.disjoint_left.mp (hdisj_part hij) (hmem.1.1 hxA))
      · rintro rfl; exact ⟨Or.inl rfl, hmem.2⟩
    exact ⟨hc3, by rw [hi, hmem.1.2], by rw [hj, Finset.card_singleton]⟩
  -- Inclusion in turanGraph n and pairwise disjointness
  have hsub_abc : F_abc ⊆ turanGraph n := by
    intro e he
    obtain ⟨hc3, h0, h1, h2⟩ := hprof_abc e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hc3⟩,
      Or.inl ⟨h0, h1, h2⟩⟩
  have hsub_01 : F_01 ⊆ turanGraph n := by
    intro e he
    obtain ⟨hc3, h0, h1⟩ := hprof_pair 0 1 (by omega) e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hc3⟩,
      Or.inr (Or.inl ⟨h0, h1⟩)⟩
  have hsub_12 : F_12 ⊆ turanGraph n := by
    intro e he
    obtain ⟨hc3, h1, h2⟩ := hprof_pair 1 2 (by omega) e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hc3⟩,
      Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
  have hsub_20 : F_20 ⊆ turanGraph n := by
    intro e he
    obtain ⟨hc3, h2, h0⟩ := hprof_pair 2 0 (by omega) e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hc3⟩,
      Or.inr (Or.inr (Or.inr ⟨h2, h0⟩))⟩
  have hd_abc_01 : Disjoint F_abc F_01 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_abc e h1).2.1; have := (hprof_pair 0 1 (by omega) e h2).2.1; omega
  have hd_abc_12 : Disjoint F_abc F_12 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_abc e h1).2.2.1; have := (hprof_pair 1 2 (by omega) e h2).2.1; omega
  have hd_abc_20 : Disjoint F_abc F_20 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_abc e h1).2.2.2; have := (hprof_pair 2 0 (by omega) e h2).2.1; omega
  have hd_01_12 : Disjoint F_01 F_12 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_pair 0 1 (by omega) e h1).2.2; have := (hprof_pair 1 2 (by omega) e h2).2.1; omega
  have hd_01_20 : Disjoint F_01 F_20 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_pair 0 1 (by omega) e h1).2.1; have := (hprof_pair 2 0 (by omega) e h2).2.2; omega
  have hd_12_20 : Disjoint F_12 F_20 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hprof_pair 1 2 (by omega) e h1).2.2; have := (hprof_pair 2 0 (by omega) e h2).2.1; omega
  have hunion_sub : F_abc ∪ F_01 ∪ F_12 ∪ F_20 ⊆ turanGraph n :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hsub_abc hsub_01) hsub_12) hsub_20
  have hcard_union : (F_abc ∪ F_01 ∪ F_12 ∪ F_20).card =
      a * (b * c) + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd_abc_20, hd_01_20⟩, hd_12_20⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_abc_12, hd_01_12⟩),
        Finset.card_union_of_disjoint hd_abc_01,
        hF_abc_card, hF01_card, hF12_card, hF20_card]
  have ha : n / 3 ≤ a := part_card_ge_div_three n 0 (by omega)
  have hb : n / 3 ≤ b := part_card_ge_div_three n 1 (by omega)
  have hc : n / 3 ≤ c := part_card_ge_div_three n 2 (by omega)
  have hle_choose : ∀ x : ℕ, n / 3 ≤ x → (n / 3).choose 2 ≤ x.choose 2 :=
    fun x hx => Nat.choose_le_choose 2 hx
  have hcomb : (n / 3) ^ 3 + 3 * (n / 3).choose 2 * (n / 3) ≤
      a * (b * c) + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a := by
    have h1 : (n / 3) ^ 3 ≤ a * (b * c) := by
      rw [pow_three]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
    have h2 : (n / 3).choose 2 * (n / 3) ≤ a.choose 2 * b :=
      Nat.mul_le_mul (hle_choose a ha) hb
    have h3 : (n / 3).choose 2 * (n / 3) ≤ b.choose 2 * c :=
      Nat.mul_le_mul (hle_choose b hb) hc
    have h4 : (n / 3).choose 2 * (n / 3) ≤ c.choose 2 * a :=
      Nat.mul_le_mul (hle_choose c hc) ha
    have h3sum : 3 * (n / 3).choose 2 * (n / 3) =
        (n / 3).choose 2 * (n / 3) + (n / 3).choose 2 * (n / 3) + (n / 3).choose 2 * (n / 3) := by ring
    omega
  exact hcomb.trans (hcard_union ▸ Finset.card_le_card hunion_sub)

lemma turanGraph_le_extremal (n : ℕ) :
    (turanGraph n).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.filter_subset _ _, turanGraph_free n⟩

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 : 6 * k.choose 2 = 3 * (k * (k - 1)) := by have := two_mul_choose_two k; omega
    rw [h2]
    rcases k with _ | _ | r
    · simp
    · simp
    · rw [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 + 1 - 2 = r by omega,
          show r + 1 + 1 + 1 - 1 = r + 2 by omega, show r + 1 + 1 + 1 - 2 = r + 1 by omega]
      ring

end OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R4.H1 := by
  intro k hk1
  refine ⟨9 * k + 18, fun n hn => ?_⟩
  by_cases hk2 : 5 * k ≤ 9
  · have h0 : 5 * k - 9 = 0 := by omega
    rw [h0, zero_mul]
    exact Nat.zero_le _
  have hge := (OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1.turanGraph_card_ge n).trans
    (OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1.turanGraph_le_extremal n)
  set q := n / 3
  have hq_ge : 3 * k + 6 ≤ q := by omega
  have hn_le : n ≤ 3 * q + 2 := by omega
  -- Multiply both sides by 6 so all binomial coefficients become exact polynomials in q
  have hchoose3 : 6 * n.choose 3 ≤ (3 * q + 2) * (3 * q + 1) * (3 * q) := by
    rw [OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1.six_mul_choose_three]
    have h1 : n - 1 ≤ 3 * q + 1 := by omega
    have h2 : n - 2 ≤ 3 * q := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul hn_le h1) h2
  have h6ex : 6 * (q ^ 3 + 3 * q.choose 2 * q) = 15 * q ^ 3 - 9 * q ^ 2 := by
    have h2 := OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R4_H1.two_mul_choose_two q
    have hq1 : q - 1 + 1 = q := by omega
    zify [show 9 * q ^ 2 ≤ 15 * q ^ 3 by nlinarith, show 1 ≤ q by omega]
    have h2z : (2 : ℤ) * (q.choose 2 : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      have : (2 * q.choose 2 : ℕ) = q * (q - 1) := h2
      zify [show 1 ≤ q by omega] at this
      exact this
    nlinarith
  have hpoly : (5 * k - 9) * ((3 * q + 2) * (3 * q + 1) * (3 * q)) ≤
      9 * k * (15 * q ^ 3 - 9 * q ^ 2) := by
    zify [show 9 ≤ 5 * k by omega, show 9 * q ^ 2 ≤ 15 * q ^ 3 by nlinarith]
    have hq_geZ : (3 : ℤ) * (k : ℤ) + 6 ≤ (q : ℤ) := by exact_mod_cast hq_ge
    have hk_geZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith [sq_nonneg ((q : ℤ) - 3 * (k : ℤ))]
  have h6goal : 6 * ((5 * k - 9) * n.choose 3) ≤
      6 * (9 * k * Hypergraph.cliqueExtremalNumber n 3 4) := by
    calc 6 * ((5 * k - 9) * n.choose 3)
        = (5 * k - 9) * (6 * n.choose 3) := by ring
      _ ≤ (5 * k - 9) * ((3 * q + 2) * (3 * q + 1) * (3 * q)) :=
          Nat.mul_le_mul_left _ hchoose3
      _ ≤ 9 * k * (15 * q ^ 3 - 9 * q ^ 2) := hpoly
      _ = 9 * k * (6 * (q ^ 3 + 3 * q.choose 2 * q)) := by rw [h6ex]
      _ = 6 * (9 * k * (q ^ 3 + 3 * q.choose 2 * q)) := by ring
      _ ≤ 6 * (9 * k * Hypergraph.cliqueExtremalNumber n 3 4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hge)
  omega
