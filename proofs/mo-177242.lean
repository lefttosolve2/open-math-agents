import OMAStatements.S_mo_177242

namespace OMA.S_mo_177242_Proof

open OMA.S_mo_177242

private def listSubsets {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: xs => let r := listSubsets xs; r ++ r.map (a :: ·)

private def allSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  ((listSubsets (List.finRange n)).map List.toFinset).toFinset

private lemma mem_allSubsets {n : ℕ} (A : Finset (Fin n)) : A ∈ allSubsets n := by
  have hgen : ∀ (l : List (Fin n)) (B : Finset (Fin n)),
      (∀ x ∈ B, x ∈ l) → ∃ s ∈ listSubsets l, s.toFinset = B := by
    intro l
    induction l with
    | nil =>
      intro B hB
      refine ⟨[], by simp [listSubsets], ?_⟩
      ext x
      simp only [List.toFinset_nil, Finset.notMem_empty, false_iff]
      intro hx; exact List.not_mem_nil (hB x hx)
    | cons a xs ih =>
      intro B hB
      by_cases ha : a ∈ B
      · have hsub : ∀ x ∈ B.erase a, x ∈ xs := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          rcases List.mem_cons.mp (hB x hx'.2) with rfl | hxs
          · exact False.elim (hx'.1 rfl)
          · exact hxs
        rcases ih (B.erase a) hsub with ⟨s, hs, hseq⟩
        refine ⟨a :: s, ?_, ?_⟩
        · simp only [listSubsets, List.mem_append, List.mem_map]
          exact Or.inr ⟨s, hs, rfl⟩
        · rw [List.toFinset_cons, hseq, Finset.insert_erase ha]
      · have hsub : ∀ x ∈ B, x ∈ xs := by
          intro x hx
          rcases List.mem_cons.mp (hB x hx) with rfl | hxs
          · exact False.elim (ha hx)
          · exact hxs
        rcases ih B hsub with ⟨s, hs, hseq⟩
        refine ⟨s, ?_, hseq⟩
        simp only [listSubsets, List.mem_append]
        exact Or.inl hs
  rcases hgen (List.finRange n) A (fun x _ => List.mem_finRange x) with ⟨s, hs, hseq⟩
  unfold allSubsets
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨s, hs, hseq⟩

/-! ### General Rank Matroid Lemmas -/

private lemma card_sdiff_univ {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ \ A).card + A.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  simpa [Finset.card_univ] using h

private lemma r_empty {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r) :
    r ∅ = 0 := by
  have h := hr.1 ∅
  simp only [Finset.card_empty] at h
  omega

private lemma r_le_r_add_card_sdiff {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) (A B : Finset (Fin n)) :
    r B ≤ r A + (B \ A).card := by
  have hsub : B ⊆ A ∪ (B \ A) := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact Finset.mem_union_left _ hxa
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
  have h1 := hr.2.1 B (A ∪ (B \ A)) hsub
  have h2 := hr.2.2 A (B \ A)
  have h3 := hr.1 (B \ A)
  omega

private lemma r_sdiff_add_ge {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) (A : Finset (Fin n)) :
    r Finset.univ ≤ r A + r (Finset.univ \ A) := by
  have h1 := hr.2.2 A (Finset.univ \ A)
  have hu : A ∪ (Finset.univ \ A) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact Decidable.em (x ∈ A)
  rw [hu] at h1
  omega

private lemma r_le_r_univ {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) (A : Finset (Fin n)) :
    r A ≤ r Finset.univ :=
  hr.2.1 A Finset.univ (Finset.subset_univ A)

private lemma isRankMatroid_uniform (k n : ℕ) :
    IsRankMatroid (uniformRank k n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact Nat.min_le_left A.card k
  · intro A B hAB
    have hc := Finset.card_le_card hAB
    unfold uniformRank
    omega
  · intro A B
    have hc := Finset.card_union_add_card_inter A B
    have hle1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    unfold uniformRank
    omega

private lemma isRankMatroid_pavingRank3 {n : ℕ} (L : List (Finset (Fin n)))
    (hLint : ∀ t₁ ∈ L, ∀ t₂ ∈ L, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1) :
    IsRankMatroid (pavingRank3 L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold pavingRank3
    split_ifs <;> omega
  · intro A B hAB
    have hc : A.card ≤ B.card := Finset.card_le_card hAB
    unfold pavingRank3
    by_cases hA2 : A.card ≤ 2
    · by_cases hB2 : B.card ≤ 2
      · simp [hA2, hB2, hc]
      · simp only [hA2, ↓reduceIte, hB2]
        split_ifs <;> omega
    · have hB2 : ¬ B.card ≤ 2 := by omega
      simp only [hA2, ↓reduceIte, hB2]
      by_cases hB3 : B.card = 3 ∧ B ∈ L
      · have hAeq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
        subst hAeq
        simp [hB3]
      · simp only [hB3, ↓reduceIte]
        split_ifs <;> omega
  · intro A B
    have hc := Finset.card_union_add_card_inter A B
    have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have hleB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hrle : ∀ X : Finset (Fin n), pavingRank3 L X ≤ 3 ∧ pavingRank3 L X ≤ X.card := by
      intro X
      unfold pavingRank3
      split_ifs <;> omega
    by_cases hA2 : A.card ≤ 2
    · have hrA : pavingRank3 L A = A.card := by unfold pavingRank3; simp [hA2]
      have hrI : pavingRank3 L (A ∩ B) = (A ∩ B).card := by
        unfold pavingRank3
        have hI2 : (A ∩ B).card ≤ 2 := by omega
        simp [hI2]
      by_cases hB2 : B.card ≤ 2
      · have hrB : pavingRank3 L B = B.card := by unfold pavingRank3; simp [hB2]
        have := (hrle (A ∪ B)).2
        omega
      · by_cases hBL : B.card = 3 ∧ B ∈ L
        · have hrB : pavingRank3 L B = 2 := by unfold pavingRank3; simp [hBL]
          by_cases hsub : A ⊆ B
          · have hu : A ∪ B = B := Finset.union_eq_right.mpr hsub
            have hi : A ∩ B = A := Finset.inter_eq_left.mpr hsub
            rw [hu, hi]; omega
          · have hlt : (A ∩ B).card < A.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun heq => hsub (by rw [← heq]; exact Finset.inter_subset_right)⟩)
            have := (hrle (A ∪ B)).1
            omega
        · have hrB : pavingRank3 L B = 3 := by unfold pavingRank3; simp [hB2, hBL]
          have := (hrle (A ∪ B)).1
          omega
    · by_cases hB2 : B.card ≤ 2
      · have hrB : pavingRank3 L B = B.card := by unfold pavingRank3; simp [hB2]
        have hrI : pavingRank3 L (A ∩ B) = (A ∩ B).card := by
          unfold pavingRank3
          have hI2 : (A ∩ B).card ≤ 2 := by omega
          simp [hI2]
        by_cases hAL : A.card = 3 ∧ A ∈ L
        · have hrA : pavingRank3 L A = 2 := by unfold pavingRank3; simp [hAL]
          by_cases hsub : B ⊆ A
          · have hu : A ∪ B = A := Finset.union_eq_left.mpr hsub
            have hi : A ∩ B = B := Finset.inter_eq_right.mpr hsub
            rw [hu, hi]
          · have hlt : (A ∩ B).card < B.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_right, fun heq => hsub (by rw [← heq]; exact Finset.inter_subset_left)⟩)
            have := (hrle (A ∪ B)).1
            omega
        · have hrA : pavingRank3 L A = 3 := by unfold pavingRank3; simp [hA2, hAL]
          have := (hrle (A ∪ B)).1
          omega
      · by_cases hAL : A.card = 3 ∧ A ∈ L
        · have hrA : pavingRank3 L A = 2 := by unfold pavingRank3; simp [hAL]
          by_cases hBL : B.card = 3 ∧ B ∈ L
          · have hrB : pavingRank3 L B = 2 := by unfold pavingRank3; simp [hBL]
            by_cases heq : A = B
            · subst heq; simp [hrA]
            · have hi1 := hLint A hAL.2 B hBL.2 heq
              have := (hrle (A ∪ B)).1
              have := (hrle (A ∩ B)).2
              omega
          · have hrB : pavingRank3 L B = 3 := by unfold pavingRank3; simp [hB2, hBL]
            by_cases hsub : A ⊆ B
            · have hu : A ∪ B = B := Finset.union_eq_right.mpr hsub
              have hi : A ∩ B = A := Finset.inter_eq_left.mpr hsub
              rw [hu, hi]; omega
            · have hlt : (A ∩ B).card < A.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_left, fun heq => hsub (by rw [← heq]; exact Finset.inter_subset_right)⟩)
              have := (hrle (A ∪ B)).1
              have := (hrle (A ∩ B)).2
              omega
        · have hrA : pavingRank3 L A = 3 := by unfold pavingRank3; simp [hA2, hAL]
          by_cases hBL : B.card = 3 ∧ B ∈ L
          · have hrB : pavingRank3 L B = 2 := by unfold pavingRank3; simp [hBL]
            by_cases hsub : B ⊆ A
            · have hu : A ∪ B = A := Finset.union_eq_left.mpr hsub
              have hi : A ∩ B = B := Finset.inter_eq_right.mpr hsub
              rw [hu, hi]
            · have hlt : (A ∩ B).card < B.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_right, fun heq => hsub (by rw [← heq]; exact Finset.inter_subset_left)⟩)
              have := (hrle (A ∪ B)).1
              have := (hrle (A ∩ B)).2
              omega
          · have hrB : pavingRank3 L B = 3 := by unfold pavingRank3; simp [hB2, hBL]
            have := (hrle (A ∪ B)).1
            have := (hrle (A ∩ B)).1
            omega

private lemma isRankMatroid_dual {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) : IsRankMatroid (dualRank r) := by
  have hge : ∀ A : Finset (Fin n), r Finset.univ ≤ A.card + r (Finset.univ \ A) := by
    intro A
    have h1 := r_sdiff_add_ge hr A
    have h2 := hr.1 A
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold dualRank
    have := r_le_r_univ hr (Finset.univ \ A)
    omega
  · intro A B hAB
    unfold dualRank
    have h1 := r_le_r_add_card_sdiff hr (Finset.univ \ B) (Finset.univ \ A)
    have hsd : (Finset.univ \ A) \ (Finset.univ \ B) = B \ A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Decidable.not_not]
      exact ⟨fun ⟨hna, hb⟩ => ⟨hb, hna⟩, fun ⟨hb, hna⟩ => ⟨hna, hb⟩⟩
    rw [hsd] at h1
    have hcb := Finset.card_sdiff_add_card_eq_card hAB
    have := hge A
    have := hge B
    omega
  · intro A B
    unfold dualRank
    have hu : Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have hi : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    rw [hu, hi]
    have hsub := hr.2.2 (Finset.univ \ A) (Finset.univ \ B)
    have hc := Finset.card_union_add_card_inter A B
    have := hge (A ∪ B)
    have := hge (A ∩ B)
    have := hge A
    have := hge B
    rw [hu] at *
    rw [hi] at *
    omega

private lemma dualRank_univ {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) :
    dualRank r Finset.univ = n - r Finset.univ := by
  unfold dualRank
  rw [Finset.sdiff_self, r_empty hr, Finset.card_univ, Fintype.card_fin]
  omega

private lemma sdiff_sdiff_univ {n : ℕ} (A : Finset (Fin n)) :
    Finset.univ \ (Finset.univ \ A) = A := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Decidable.not_not]

private lemma dualRank_dualRank {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) :
    dualRank (dualRank r) = r := by
  funext A
  unfold dualRank
  rw [Finset.sdiff_self, r_empty hr, sdiff_sdiff_univ, Finset.card_univ, Fintype.card_fin]
  have hc := card_sdiff_univ A
  have h1 := r_sdiff_add_ge hr A
  have h2 := hr.1 (Finset.univ \ A)
  have h3 := hr.1 Finset.univ
  have h4 := r_le_r_univ hr A
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

private lemma is3Connected_dual {n : ℕ} {r : Finset (Fin n) → ℕ}
    (hr : IsRankMatroid r) :
    Is3Connected (dualRank r) ↔ Is3Connected r := by
  have hconn : ∀ A : Finset (Fin n),
      dualRank r A + dualRank r (Finset.univ \ A) - dualRank r Finset.univ =
      r A + r (Finset.univ \ A) - r Finset.univ ∧
      dualRank r Finset.univ ≤ dualRank r A + dualRank r (Finset.univ \ A) ∧
      r Finset.univ ≤ r A + r (Finset.univ \ A) := by
    intro A
    have hc := card_sdiff_univ A
    have h1 := r_sdiff_add_ge hr A
    have h2 := hr.1 A
    have h3 := hr.1 (Finset.univ \ A)
    have h4 := hr.1 Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h4
    unfold dualRank
    rw [sdiff_sdiff_univ, Finset.sdiff_self, r_empty hr, Finset.card_univ, Fintype.card_fin]
    omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun A ha1 ha2 => ?_, fun A ha1 ha2 => ?_⟩
    · have := h1 A ha1 ha2
      have := hconn A
      omega
    · have := h2 A ha1 ha2
      have := hconn A
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun A ha1 ha2 => ?_, fun A ha1 ha2 => ?_⟩
    · have := h1 A ha1 ha2
      have := hconn A
      omega
    · have := h2 A ha1 ha2
      have := hconn A
      omega

private lemma pavingRank3_univ {n : ℕ} (hn : 6 ≤ n) (L : List (Finset (Fin n))) :
    pavingRank3 L Finset.univ = 3 := by
  unfold pavingRank3
  rw [Finset.card_univ, Fintype.card_fin]
  have h1 : ¬ n ≤ 2 := by omega
  have h2 : n ≠ 3 := by omega
  simp [h1, h2]

private lemma isSimple_pavingRank3 {n : ℕ} (L : List (Finset (Fin n))) :
    IsSimple (pavingRank3 L) := by
  intro A hA
  unfold pavingRank3
  simp [hA]

private lemma isCosimple_pavingRank3 {n : ℕ} (hn : 6 ≤ n) (L : List (Finset (Fin n))) :
    IsCosimple (pavingRank3 L) := by
  intro A hA
  unfold dualRank
  rw [pavingRank3_univ hn L]
  unfold pavingRank3
  have hc := card_sdiff_univ A
  have h1 : ¬ (Finset.univ \ A).card ≤ 2 := by omega
  have h2 : (Finset.univ \ A).card ≠ 3 := by omega
  simp [h1, h2]

private lemma is3Connected_pavingRank3 {n : ℕ} (hn : 6 ≤ n) (L : List (Finset (Fin n)))
    (hnoDisj : ∀ A ∈ L, A.card = 3 →
      (Finset.univ \ A).card = 3 → (Finset.univ \ A) ∉ L) :
    Is3Connected (pavingRank3 L) := by
  have hu := pavingRank3_univ hn L
  refine ⟨fun A ha1 ha2 => ?_, fun A ha1 ha2 => ?_⟩
  · rw [hu]
    have hc := card_sdiff_univ A
    unfold pavingRank3
    split_ifs <;> omega
  · rw [hu]
    have hc := card_sdiff_univ A
    by_cases hA3 : A.card = 3 ∧ A ∈ L
    · by_cases hB3 : (Finset.univ \ A).card = 3 ∧ (Finset.univ \ A) ∈ L
      · exact False.elim (hnoDisj A hA3.2 hA3.1 hB3.1 hB3.2)
      · unfold pavingRank3
        have hB2 : ¬ (Finset.univ \ A).card ≤ 2 := by omega
        simp [hB2, hA3, hB3]
    · unfold pavingRank3
      split_ifs <;> omega

private lemma dualRank_uniform (k n : ℕ) (hk : k ≤ n) :
    dualRank (uniformRank k n) = uniformRank (n - k) n := by
  funext A
  unfold dualRank uniformRank
  have hc := card_sdiff_univ A
  have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hu]
  omega

private lemma is3Connected_uniform2_6 : Is3Connected (uniformRank 2 6) := by
  have hu : uniformRank 2 6 Finset.univ = 2 := by unfold uniformRank; simp
  refine ⟨fun A ha1 ha2 => ?_, fun A ha1 ha2 => ?_⟩ <;>
    (rw [hu]; have hc := card_sdiff_univ A; unfold uniformRank; omega)

private lemma is3Connected_uniform4_6 : Is3Connected (uniformRank 4 6) := by
  rw [← dualRank_uniform 2 6 (by omega)]
  exact (is3Connected_dual (isRankMatroid_uniform 2 6)).mpr is3Connected_uniform2_6

/-! ### Invariants and Isomorphism Helpers -/

private lemma image_univ_bijective {n : ℕ} {f g : Fin n → Fin n}
    (hgf : ∀ y, f (g y) = y) :
    Finset.univ.image f = Finset.univ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨g y, hgf y⟩

private lemma isIso_refl {n : ℕ} (r : Finset (Fin n) → ℕ) : IsIso r r :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun A => by simp⟩

private lemma isIso_symm {n : ℕ} {r₁ r₂ : Finset (Fin n) → ℕ}
    (h : IsIso r₁ r₂) : IsIso r₂ r₁ := by
  rcases h with ⟨f, g, hfg, hgf, hr⟩
  refine ⟨g, f, hgf, hfg, fun A => ?_⟩
  have h1 := hr (A.image g)
  have himg : (A.image g).image f = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, hgf x⟩
  rw [himg] at h1
  exact h1.symm

private lemma isIso_univ_eq {n : ℕ} {r₁ r₂ : Finset (Fin n) → ℕ}
    (h : IsIso r₁ r₂) : r₁ Finset.univ = r₂ Finset.univ := by
  rcases h with ⟨f, g, _, hgf, hr⟩
  have := hr Finset.univ
  rw [image_univ_bijective hgf] at this
  exact this.symm

private lemma card_image_bijective {n : ℕ} {f g : Fin n → Fin n}
    (hfg : ∀ x, g (f x) = x) (A : Finset (Fin n)) :
    (A.image f).card = A.card :=
  Finset.card_image_of_injective A (fun x y hxy => by have := congrArg g hxy; rwa [hfg, hfg] at this)

private lemma sdiff_image_bijective {n : ℕ} {f g : Fin n → Fin n}
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) (A : Finset (Fin n)) :
    Finset.univ \ (A.image f) = (Finset.univ \ A).image f := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨g y, fun hga => hy ⟨g y, hga, hgf y⟩, hgf y⟩
  · rintro ⟨x, hxA, rfl⟩ ⟨z, hzA, hfz⟩
    have : z = x := by have := congrArg g hfz; rwa [hfg, hfg] at this
    exact hxA (this ▸ hzA)

private lemma isIso_is3Connected {n : ℕ} {r₁ r₂ : Finset (Fin n) → ℕ}
    (h : IsIso r₁ r₂) : Is3Connected r₁ → Is3Connected r₂ := by
  rcases h with ⟨f, g, hfg, hgf, hr⟩
  rintro ⟨h1, h2⟩
  have huniv : r₂ Finset.univ = r₁ Finset.univ := by
    have := hr Finset.univ
    rwa [image_univ_bijective hgf] at this
  have hback : ∀ B : Finset (Fin n), (B.image g).image f = B := by
    intro B; ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, hgf x⟩
  refine ⟨fun B hb1 hb2 => ?_, fun B hb1 hb2 => ?_⟩
  · have hc : (B.image g).card = B.card := card_image_bijective hgf B
    have hstep := h1 (B.image g) (by omega) (by omega)
    have hrB : r₂ B = r₁ (B.image g) := by
      have := hr (B.image g); rwa [hback B] at this
    have hrS : r₂ (Finset.univ \ B) = r₁ (Finset.univ \ B.image g) := by
      have hsd : Finset.univ \ B = (Finset.univ \ B.image g).image f := by
        rw [← sdiff_image_bijective hfg hgf (B.image g), hback B]
      rw [hsd, hr]
    rw [huniv, hrB, hrS]
    exact hstep
  · have hc : (B.image g).card = B.card := card_image_bijective hgf B
    have hstep := h2 (B.image g) (by omega) (by omega)
    have hrB : r₂ B = r₁ (B.image g) := by
      have := hr (B.image g); rwa [hback B] at this
    have hrS : r₂ (Finset.univ \ B) = r₁ (Finset.univ \ B.image g) := by
      have hsd : Finset.univ \ B = (Finset.univ \ B.image g).image f := by
        rw [← sdiff_image_bijective hfg hgf (B.image g), hback B]
      rw [hsd, hr]
    rw [huniv, hrB, hrS]
    exact hstep

private lemma isIso_dual {n : ℕ} {r₁ r₂ : Finset (Fin n) → ℕ}
    (h : IsIso r₁ r₂) : IsIso (dualRank r₁) (dualRank r₂) := by
  rcases h with ⟨f, g, hfg, hgf, hr⟩
  have huniv : r₂ Finset.univ = r₁ Finset.univ := by
    have := hr Finset.univ
    rwa [image_univ_bijective hgf] at this
  refine ⟨f, g, hfg, hgf, fun A => ?_⟩
  unfold dualRank
  rw [card_image_bijective hfg A, sdiff_image_bijective hfg hgf A, hr, huniv]

private def countLines3 {n : ℕ} (r : Finset (Fin n) → ℕ) : ℕ :=
  ((allSubsets n).filter (fun A => A.card = 3 ∧ r A = 2)).card

private lemma isIso_countLines3 {n : ℕ} {r₁ r₂ : Finset (Fin n) → ℕ}
    (h : IsIso r₁ r₂) : countLines3 r₁ = countLines3 r₂ := by
  rcases h with ⟨f, g, hfg, hgf, hr⟩
  unfold countLines3
  refine Finset.card_bij (fun A _ => A.image f) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, mem_allSubsets, true_and] at hA ⊢
    exact ⟨by rw [card_image_bijective hfg]; exact hA.1, by rw [hr]; exact hA.2⟩
  · intro A _ B _ hAB
    ext x
    constructor
    · intro hx
      have : f x ∈ B.image f := hAB ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hfy⟩
      have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
      exact this ▸ hy
    · intro hx
      have : f x ∈ A.image f := hAB.symm ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hfy⟩
      have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
      exact this ▸ hy
  · intro B hB
    simp only [Finset.mem_filter, mem_allSubsets, true_and] at hB
    have hback : (B.image g).image f = B := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [hgf]
      · intro hx
        exact ⟨g x, ⟨x, hx, rfl⟩, hgf x⟩
    refine ⟨B.image g, ?_, hback⟩
    simp only [Finset.mem_filter, mem_allSubsets, true_and]
    exact ⟨by rw [card_image_bijective hgf]; exact hB.1, by rw [← hr, hback]; exact hB.2⟩

private lemma countLines3_pavingRank3 {n : ℕ} (L : List (Finset (Fin n)))
    (hL3 : ∀ t ∈ L, t.card = 3) (hnd : L.Nodup) :
    countLines3 (pavingRank3 L) = L.length := by
  unfold countLines3
  have heq : (allSubsets n).filter
      (fun A => A.card = 3 ∧ pavingRank3 L A = 2) = L.toFinset := by
    ext A
    simp only [Finset.mem_filter, mem_allSubsets, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨hc, hr⟩
      unfold pavingRank3 at hr
      simp only [hc, Nat.reduceLeDiff, ↓reduceIte, true_and] at hr
      by_cases hmem : A ∈ L
      · exact hmem
      · simp [hmem] at hr
    · intro hmem
      have hc := hL3 A hmem
      refine ⟨hc, ?_⟩
      unfold pavingRank3
      simp [hc, hmem]
  rw [heq, List.toFinset_card_of_nodup hnd]

/-! ### Duality and Self-Duality of Paving Matroids on `Fin 6` -/

private lemma dualRank_pavingRank3_six (L : List (Finset (Fin 6))) :
    dualRank (pavingRank3 L) = pavingRank3 (L.map (fun t => Finset.univ \ t)) := by
  funext A
  have hc := card_sdiff_univ A
  have hu : pavingRank3 L Finset.univ = 3 := pavingRank3_univ (by omega) L
  unfold dualRank
  rw [hu]
  by_cases hA2 : A.card ≤ 2
  · have h1 : ¬ (Finset.univ \ A).card ≤ 2 := by omega
    have h2 : (Finset.univ \ A).card ≠ 3 := by omega
    unfold pavingRank3
    simp [hA2, h1, h2]
  · by_cases hA3 : A.card = 3
    · have hB3 : (Finset.univ \ A).card = 3 := by omega
      have hiff : A ∈ L.map (fun t => Finset.univ \ t) ↔ (Finset.univ \ A) ∈ L := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨t, ht, hta⟩
          have : Finset.univ \ A = t := by rw [← hta, sdiff_sdiff_univ]
          exact this ▸ ht
        · intro hmem
          exact ⟨Finset.univ \ A, hmem, sdiff_sdiff_univ A⟩
      unfold pavingRank3
      by_cases hmem : (Finset.univ \ A) ∈ L
      · have hmem' : A ∈ L.map (fun t => Finset.univ \ t) := hiff.mpr hmem
        simp [hA3, hB3, hmem, hmem']
      · have hmem' : A ∉ L.map (fun t => Finset.univ \ t) := fun h => hmem (hiff.mp h)
        simp [hA3, hB3, hmem, hmem']
    · have hB2 : (Finset.univ \ A).card ≤ 2 := by omega
      unfold pavingRank3
      simp [hA2, hA3, hB2]
      omega

private lemma isIso_pavingRank3 {n : ℕ} (L₁ L₂ : List (Finset (Fin n)))
    (f g : Fin n → Fin n) (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hL : ∀ A ∈ allSubsets n, A.card = 3 → (A.image f ∈ L₂ ↔ A ∈ L₁)) :
    IsIso (pavingRank3 L₁) (pavingRank3 L₂) := by
  refine ⟨f, g, hfg, hgf, fun A => ?_⟩
  unfold pavingRank3
  rw [card_image_bijective hfg A]
  by_cases h2 : A.card ≤ 2
  · simp [h2]
  · by_cases h3 : A.card = 3
    · simp [h3, hL A (mem_allSubsets A) h3]
    · simp [h2, h3]

/-! ### Part 1: 6-Element Catalog Properties and Pairwise Non-Isomorphism -/

private lemma uniformRank3_eq_paving_nil :
    uniformRank 3 6 = pavingRank3 ([] : List (Finset (Fin 6))) := by
  funext A
  unfold uniformRank pavingRank3
  split_ifs <;> simp_all <;> omega

private lemma catalog_valid :
    (∀ i : Fin 8, IsRankMatroid (sixElementCatalog i) ∧
      IsSimple (sixElementCatalog i) ∧ IsCosimple (sixElementCatalog i)) ∧
    (∀ i : Fin 7, Is3Connected (sixElementCatalog i.castSucc)) ∧
    ¬ Is3Connected rankR6 := by
  have hP6 : IsRankMatroid rankP6 := isRankMatroid_pavingRank3 _ (by decide)
  have hQ6 : IsRankMatroid rankQ6 := isRankMatroid_pavingRank3 _ (by decide)
  have hW3 : IsRankMatroid rankW3 := isRankMatroid_pavingRank3 _ (by decide)
  have hMK4 : IsRankMatroid rankMK4 := isRankMatroid_pavingRank3 _ (by decide)
  have hR6 : IsRankMatroid rankR6 := isRankMatroid_pavingRank3 _ (by decide)
  have hU2s : IsSimple (uniformRank 2 6) := fun A hA => by unfold uniformRank; omega
  have hU4s : IsSimple (uniformRank 4 6) := fun A hA => by unfold uniformRank; omega
  have hU3s : IsSimple (uniformRank 3 6) := fun A hA => by unfold uniformRank; omega
  have hU2c : IsCosimple (uniformRank 2 6) := by
    unfold IsCosimple; rw [dualRank_uniform 2 6 (by omega)]; exact hU4s
  have hU4c : IsCosimple (uniformRank 4 6) := by
    unfold IsCosimple; rw [dualRank_uniform 4 6 (by omega)]; exact hU2s
  have hU3c : IsCosimple (uniformRank 3 6) := by
    unfold IsCosimple; rw [dualRank_uniform 3 6 (by omega)]; exact hU3s
  refine ⟨?_, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact ⟨isRankMatroid_uniform 2 6, hU2s, hU2c⟩
    | ⟨1, _⟩ => exact ⟨isRankMatroid_uniform 4 6, hU4s, hU4c⟩
    | ⟨2, _⟩ => exact ⟨isRankMatroid_uniform 3 6, hU3s, hU3c⟩
    | ⟨3, _⟩ => exact ⟨hP6, isSimple_pavingRank3 _, isCosimple_pavingRank3 (by omega) _⟩
    | ⟨4, _⟩ => exact ⟨hQ6, isSimple_pavingRank3 _, isCosimple_pavingRank3 (by omega) _⟩
    | ⟨5, _⟩ => exact ⟨hW3, isSimple_pavingRank3 _, isCosimple_pavingRank3 (by omega) _⟩
    | ⟨6, _⟩ => exact ⟨hMK4, isSimple_pavingRank3 _, isCosimple_pavingRank3 (by omega) _⟩
    | ⟨7, _⟩ => exact ⟨hR6, isSimple_pavingRank3 _, isCosimple_pavingRank3 (by omega) _⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact is3Connected_uniform2_6
    | ⟨1, _⟩ => exact is3Connected_uniform4_6
    | ⟨2, _⟩ =>
      change Is3Connected (uniformRank 3 6)
      rw [uniformRank3_eq_paving_nil]
      exact is3Connected_pavingRank3 (by omega) [] (by decide)
    | ⟨3, _⟩ => exact is3Connected_pavingRank3 (by omega) _ (by decide)
    | ⟨4, _⟩ => exact is3Connected_pavingRank3 (by omega) _ (by decide)
    | ⟨5, _⟩ => exact is3Connected_pavingRank3 (by omega) _ (by decide)
    | ⟨6, _⟩ => exact is3Connected_pavingRank3 (by omega) _ (by decide)
  · intro h3
    have h := h3.2 {0, 1, 2} (by decide) (by decide)
    have h1 : rankR6 Finset.univ = 3 := pavingRank3_univ (by omega) _
    have h2 : rankR6 {0, 1, 2} = 2 := by unfold rankR6 pavingRank3; decide
    have h3' : rankR6 (Finset.univ \ {0, 1, 2}) = 2 := by unfold rankR6 pavingRank3; decide
    omega

private lemma catalog_noniso :
    ∀ i j : Fin 8, i ≠ j → ¬ IsIso (sixElementCatalog i) (sixElementCatalog j) := by
  have hr : ∀ i : Fin 8, sixElementCatalog i Finset.univ =
      match i.val with | 0 => 2 | 1 => 4 | _ => 3 := by
    intro i
    match i with
    | ⟨0, _⟩ => simp [sixElementCatalog, uniformRank]
    | ⟨1, _⟩ => simp [sixElementCatalog, uniformRank]
    | ⟨2, _⟩ => simp [sixElementCatalog, uniformRank]
    | ⟨3, _⟩ => show rankP6 Finset.univ = 3; exact pavingRank3_univ (by omega) _
    | ⟨4, _⟩ => show rankQ6 Finset.univ = 3; exact pavingRank3_univ (by omega) _
    | ⟨5, _⟩ => show rankW3 Finset.univ = 3; exact pavingRank3_univ (by omega) _
    | ⟨6, _⟩ => show rankMK4 Finset.univ = 3; exact pavingRank3_univ (by omega) _
    | ⟨7, _⟩ => show rankR6 Finset.univ = 3; exact pavingRank3_univ (by omega) _
  have hc2 : countLines3 (uniformRank 3 6) = 0 := by
    rw [uniformRank3_eq_paving_nil]
    exact countLines3_pavingRank3 [] (by decide) (by decide)
  have hc3 : countLines3 rankP6 = 1 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hc4 : countLines3 rankQ6 = 2 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hc5 : countLines3 rankW3 = 3 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hc6 : countLines3 rankMK4 = 4 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hc7 : countLines3 rankR6 = 2 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hQ3 : Is3Connected rankQ6 := catalog_valid.2.1 4
  have hR3 : ¬ Is3Connected rankR6 := catalog_valid.2.2
  intro i j hij hiso
  have hreq := isIso_univ_eq hiso
  have hceq := isIso_countLines3 hiso
  rw [hr i, hr j] at hreq
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hij rfl
  | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
  | ⟨2, _⟩, ⟨2, _⟩ => exact hij rfl
  | ⟨3, _⟩, ⟨3, _⟩ => exact hij rfl
  | ⟨4, _⟩, ⟨4, _⟩ => exact hij rfl
  | ⟨5, _⟩, ⟨5, _⟩ => exact hij rfl
  | ⟨6, _⟩, ⟨6, _⟩ => exact hij rfl
  | ⟨7, _⟩, ⟨7, _⟩ => exact hij rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
  | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
  | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨0, _⟩ | ⟨7, _⟩, ⟨1, _⟩ =>
    simp at hreq
  | ⟨4, _⟩, ⟨7, _⟩ => exact hR3 (isIso_is3Connected hiso hQ3)
  | ⟨7, _⟩, ⟨4, _⟩ => exact hR3 (isIso_is3Connected (isIso_symm hiso) hQ3)
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩
  | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩ | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨7, _⟩
  | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩ | ⟨7, _⟩, ⟨5, _⟩ | ⟨7, _⟩, ⟨6, _⟩ =>
    simp [sixElementCatalog, hc2, hc3, hc4, hc5, hc6, hc7] at hceq

/-! ### Complete Classification of Simple Cosimple and 3-Connected Matroids on `Fin 6` -/

private lemma is3Connected_imp_simple_cosimple (r : Finset (Fin 6) → ℕ)
    (hr : IsRankMatroid r) (h3 : Is3Connected r) :
    IsSimple r ∧ IsCosimple r := by
  have aux : ∀ (q : Finset (Fin 6) → ℕ), IsRankMatroid q → Is3Connected q → IsSimple q := by
    intro q hq hq3
    have h2 : ∀ A : Finset (Fin 6), A.card = 2 → q A = 2 := by
      intro A hA
      have hsep := hq3.2 A (by omega) (by omega)
      have hle1 := hq.1 A
      have hle2 := r_le_r_univ hq (Finset.univ \ A)
      omega
    have h1 : ∀ x : Fin 6, q {x} = 1 := by
      intro x
      let y : Fin 6 := if x = 0 then 1 else 0
      have hxy : x ≠ y := by dsimp [y]; split_ifs <;> omega
      have hpair : ({x, y} : Finset (Fin 6)).card = 2 := Finset.card_pair hxy
      have hsub := hq.2.2 {x} {y}
      have hu : ({x} : Finset (Fin 6)) ∪ {y} = {x, y} := rfl
      have hle_x := hq.1 {x}
      have hle_y := hq.1 {y}
      rw [hu, h2 {x, y} hpair] at hsub
      simp only [Finset.card_singleton] at hle_x hle_y
      omega
    intro A hA
    rcases Nat.lt_or_eq_of_le hA with hlt | heq
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt1 | heq1
      · have h0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        subst h0; exact r_empty hq
      · rcases Finset.card_eq_one.mp heq1 with ⟨x, rfl⟩
        exact h1 x
    · rw [heq]; exact h2 A heq
  exact ⟨aux r hr h3, aux (dualRank r) (isRankMatroid_dual hr) ((is3Connected_dual hr).mpr h3)⟩

private lemma simple_rank2_eq_uniform (r : Finset (Fin 6) → ℕ)
    (hr : IsRankMatroid r) (hs : IsSimple r) (hu : r Finset.univ = 2) :
    r = uniformRank 2 6 := by
  funext A
  unfold uniformRank
  by_cases h2 : A.card ≤ 2
  · rw [hs A h2]; omega
  · rcases Finset.exists_subset_card_eq (by omega : 2 ≤ A.card) with ⟨B, hBA, hBc⟩
    have h1 := hr.2.1 B A hBA
    have h2' := hs B (by omega)
    have h3 := r_le_r_univ hr A
    omega

private lemma mkBij6 (a0 a1 a2 a3 a4 a5 : Fin 6)
    (hd : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)).card = 6) :
    ∃ (f g : Fin 6 → Fin 6),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
      f a0 = 0 ∧ f a1 = 1 ∧ f a2 = 2 ∧ f a3 = 3 ∧ f a4 = 4 ∧ f a5 = 5 := by
  let g : Fin 6 → Fin 6
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
  have hImg : Finset.univ.image g = {a0, a1, a2, a3, a4, a5} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      match i with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; left; rfl
      | ⟨2, _⟩ => right; right; left; rfl
      | ⟨3, _⟩ => right; right; right; left; rfl
      | ⟨4, _⟩ => right; right; right; right; left; rfl
      | ⟨5, _⟩ => right; right; right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hginj : Function.Injective g := by
    have hcard : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 6)).card := by
      rw [hImg, hd]; simp
    exact fun x y hxy =>
      Finset.injOn_of_card_image_eq hcard (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hgsurj : Function.Surjective g := by
    have hfull : Finset.univ.image g = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hImg, hd]; simp)
    intro x
    have hx : x ∈ Finset.univ.image g := hfull.symm ▸ Finset.mem_univ x
    rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let f : Fin 6 → Fin 6 := fun x =>
    if x = a0 then 0 else if x = a1 then 1 else if x = a2 then 2
    else if x = a3 then 3 else if x = a4 then 4 else 5
  have hgf : ∀ i : Fin 6, f (g i) = i := by
    intro i
    have hne : ∀ u v : Fin 6, u ≠ v → g u ≠ g v := fun u v huv h => huv (hginj h)
    match i with
    | ⟨0, _⟩ => simp [f, g]
    | ⟨1, _⟩ => simp [f, g, hne 1 0 (by decide)]
    | ⟨2, _⟩ => simp [f, g, hne 2 0 (by decide), hne 2 1 (by decide)]
    | ⟨3, _⟩ => simp [f, g, hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
    | ⟨4, _⟩ => simp [f, g, hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)]
    | ⟨5, _⟩ => simp [f, g, hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide), hne 5 4 (by decide)]
  have hfg : ∀ x : Fin 6, g (f x) = x := by
    intro x
    rcases hgsurj x with ⟨i, rfl⟩
    rw [hgf i]
  exact ⟨f, g, hfg, hgf, hgf 0, hgf 1, hgf 2, hgf 3, hgf 4, hgf 5⟩

private lemma iso_from_lines {r : Finset (Fin 6) → ℕ} {S : Finset (Finset (Fin 6))}
    {L : List (Finset (Fin 6))}
    (hr : ∀ A : Finset (Fin 6),
      r A = if A.card ≤ 2 then A.card else if A ∈ S then 2 else 3)
    (f g : Fin 6 → Fin 6) (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hS3 : ∀ t ∈ S, t.card = 3)
    (hmap : ∀ A : Finset (Fin 6), A.card = 3 → (A.image f ∈ L ↔ A ∈ S)) :
    IsIso r (pavingRank3 L) := by
  refine ⟨f, g, hfg, hgf, fun A => ?_⟩
  rw [hr A]
  unfold pavingRank3
  rw [card_image_bijective hfg A]
  by_cases h2 : A.card ≤ 2
  · simp [h2]
  · by_cases h3 : A.card = 3
    · simp [h3, hmap A h3]
    · have hnot : A ∉ S := fun h => h3 (hS3 A h)
      simp [h2, h3, hnot]

private lemma list_sum_deg_eq_three_mul (S : Finset (Finset (Fin 6)))
    (hS3 : ∀ t ∈ S, t.card = 3) :
    ((List.finRange 6).map (fun x => (S.filter (fun t => x ∈ t)).card)).sum = 3 * S.card := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs3 : ∀ t ∈ s, t.card = 3 := fun t ht => hS3 t (Finset.mem_cons.mpr (Or.inr ht))
    have ha3 : a.card = 3 := hS3 a (Finset.mem_cons_self a s)
    have hstep : ∀ l : List (Fin 6),
        (l.map (fun x => ((Finset.cons a s ha).filter (fun t => x ∈ t)).card)).sum =
        (l.map (fun x => (s.filter (fun t => x ∈ t)).card)).sum +
        (l.map (fun x => if x ∈ a then 1 else 0)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, ihx]
        have hflt : ((Finset.cons a s ha).filter (fun t => x ∈ t)).card =
            (s.filter (fun t => x ∈ t)).card + (if x ∈ a then 1 else 0) := by
          rw [Finset.filter_cons]
          by_cases hxa : x ∈ a
          · rw [if_pos hxa, if_pos hxa, Finset.card_cons]
          · rw [if_neg hxa, if_neg hxa]; omega
        omega
    have hcard_a : ((List.finRange 6).map (fun x => if x ∈ a then 1 else 0)).sum = a.card := by
      have hgen : ∀ l : List (Fin 6), l.Nodup →
          (l.map (fun x => if x ∈ a then 1 else 0)).sum = (l.toFinset ∩ a).card := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ihx =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, ihx hnd'.2, List.toFinset_cons]
          by_cases hxa : x ∈ a
          · have hnotin : x ∉ xs.toFinset ∩ a := by
              intro hm; exact hnd'.1 (List.mem_toFinset.mp (Finset.mem_inter.mp hm).1)
            have heq : insert x xs.toFinset ∩ a = insert x (xs.toFinset ∩ a) := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hya⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hy, hya⟩
              · rintro (rfl | ⟨hy, hya⟩)
                · exact ⟨Or.inl rfl, hxa⟩
                · exact ⟨Or.inr hy, hya⟩
            rw [if_pos hxa, heq, Finset.card_insert_of_notMem hnotin]; omega
          · have heq : insert x xs.toFinset ∩ a = xs.toFinset ∩ a := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hya⟩
                · exact False.elim (hxa hya)
                · exact ⟨hy, hya⟩
              · rintro ⟨hy, hya⟩
                exact ⟨Or.inr hy, hya⟩
            rw [if_neg hxa, heq]; omega
      rw [hgen (List.finRange 6) (List.nodup_finRange 6)]
      congr 1
      ext x
      simp
    rw [hstep (List.finRange 6), ih hs3, hcard_a, ha3, Finset.card_cons]
    omega

private lemma list_sum_le_of_le (l : List (Fin 6)) (f : Fin 6 → ℕ) (k : ℕ)
    (hf : ∀ x ∈ l, f x ≤ k) :
    (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma classify_simple_cosimple_six (r : Finset (Fin 6) → ℕ)
    (hr : IsRankMatroid r) (hs : IsSimple r) (hc : IsCosimple r) :
    ∃ i : Fin 8, IsIso r (sixElementCatalog i) := by
  have hge2 : 2 ≤ r Finset.univ := by
    have h1 := hr.2.1 {0, 1} Finset.univ (Finset.subset_univ _)
    have h2 := hs {0, 1} (by decide)
    have h3 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    omega
  have hle4 : r Finset.univ ≤ 4 := by
    have h1 := hc {0, 1} (by decide)
    unfold dualRank at h1
    have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    have h3 := hr.1 (Finset.univ \ {0, 1})
    have h4 : (Finset.univ \ ({0, 1} : Finset (Fin 6))).card = 4 := by decide
    omega
  have hr_cases : r Finset.univ = 2 ∨ r Finset.univ = 4 ∨ r Finset.univ = 3 := by omega
  rcases hr_cases with hu2 | hu4 | hu3
  · refine ⟨0, ?_⟩
    rw [simple_rank2_eq_uniform r hr hs hu2]
    exact isIso_refl _
  · refine ⟨1, ?_⟩
    have hdu : dualRank r Finset.univ = 2 := by rw [dualRank_univ hr, hu4]
    have hd2 : dualRank r = uniformRank 2 6 :=
      simple_rank2_eq_uniform (dualRank r) (isRankMatroid_dual hr) hc hdu
    have hr4 : r = uniformRank 4 6 := by
      rw [← dualRank_dualRank hr, hd2, dualRank_uniform 2 6 (by omega)]
    rw [hr4]
    exact isIso_refl _
  · have hr4 : ∀ A : Finset (Fin 6), 4 ≤ A.card → r A = 3 := by
      intro A hA
      have hsc := card_sdiff_univ A
      have hB2 : (Finset.univ \ A).card ≤ 2 := by omega
      have hd := hc (Finset.univ \ A) hB2
      unfold dualRank at hd
      rw [sdiff_sdiff_univ, hu3] at hd
      have hle := r_le_r_univ hr A
      by_cases h6 : A.card = 6
      · have : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using h6)
        rw [this, hu3]
      · omega
    have hr3_bounds : ∀ A : Finset (Fin 6), A.card = 3 → r A = 2 ∨ r A = 3 := by
      intro A hA
      rcases Finset.exists_subset_card_eq (by omega : 2 ≤ A.card) with ⟨B, hBA, hBc⟩
      have h1 := hr.2.1 B A hBA
      have h2 := hs B (by omega)
      have h3 := r_le_r_univ hr A
      omega
    let S : Finset (Finset (Fin 6)) :=
      (allSubsets 6).filter (fun A => A.card = 3 ∧ r A = 2)
    have hS3 : ∀ t ∈ S, t.card = 3 := fun t ht => (Finset.mem_filter.mp ht).2.1
    have hr_form : ∀ A : Finset (Fin 6),
        r A = if A.card ≤ 2 then A.card else if A ∈ S then 2 else 3 := by
      intro A
      by_cases h2 : A.card ≤ 2
      · simp [h2, hs A h2]
      · by_cases h3 : A.card = 3
        · by_cases hm : A ∈ S
          · simp [h2, hm, (Finset.mem_filter.mp hm).2.2]
          · simp only [h2, ↓reduceIte, hm]
            rcases hr3_bounds A h3 with h | h
            · exact False.elim (hm (Finset.mem_filter.mpr
                ⟨mem_allSubsets A, h3, h⟩))
            · exact h
        · have hnot : A ∉ S := fun h => h3 (hS3 A h)
          simp [h2, hnot, hr4 A (by omega)]
    have hSint : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := by
      intro t₁ ht₁ t₂ ht₂ hne
      by_contra hgt
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hle : (t₁ ∩ t₂).card ≤ 2 := by
        have hlt : (t₁ ∩ t₂).card < t₁.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun heq => hne (Finset.eq_of_subset_of_card_le
              (by rw [← heq]; exact Finset.inter_subset_right) (by omega))⟩)
        omega
      have hi2 : (t₁ ∩ t₂).card = 2 := by omega
      have hcu := Finset.card_union_add_card_inter t₁ t₂
      have hu4 : (t₁ ∪ t₂).card = 4 := by omega
      have hsub := hr.2.2 t₁ t₂
      rw [hr4 (t₁ ∪ t₂) (by omega), hs (t₁ ∩ t₂) (by omega), hi2, h1.2, h2.2] at hsub
      omega
    have hdeg : ∀ x : Fin 6, (S.filter (fun t => x ∈ t)).card ≤ 2 := by
      intro x
      by_contra hgt
      rcases Finset.exists_subset_card_eq (by omega : 3 ≤ (S.filter (fun t => x ∈ t)).card)
        with ⟨T, hTsub, hT3⟩
      rcases Finset.card_eq_three.mp hT3 with ⟨t₁, t₂, t₃, h12, h13, h23, hTeq⟩
      have hm1 := Finset.mem_filter.mp (hTsub (hTeq.symm ▸ (by simp : t₁ ∈ ({t₁, t₂, t₃} : Finset (Finset (Fin 6))))))
      have hm2 := Finset.mem_filter.mp (hTsub (hTeq.symm ▸ (by simp : t₂ ∈ ({t₁, t₂, t₃} : Finset (Finset (Fin 6))))))
      have hm3 := Finset.mem_filter.mp (hTsub (hTeq.symm ▸ (by simp : t₃ ∈ ({t₁, t₂, t₃} : Finset (Finset (Fin 6))))))
      have disj_of : ∀ u v : Finset (Fin 6), u ∈ S → v ∈ S → x ∈ u → x ∈ v → u ≠ v →
          Disjoint (u.erase x) (v.erase x) := by
        intro u v hu hv hxu hxv huv
        rw [Finset.disjoint_left]
        intro y hyu hyv
        have hxy : y ≠ x := (Finset.mem_erase.mp hyu).1
        have hsub : {x, y} ⊆ u ∩ v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxu, hxv⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hyu).2, (Finset.mem_erase.mp hyv).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hxy.symm] at hle
        have := hSint u hu v hv huv
        omega
      have hd12 := disj_of t₁ t₂ hm1.1 hm2.1 hm1.2 hm2.2 h12
      have hd13 := disj_of t₁ t₃ hm1.1 hm3.1 hm1.2 hm3.2 h13
      have hd23 := disj_of t₂ t₃ hm2.1 hm3.1 hm2.2 hm3.2 h23
      have hcard_u : ((t₁.erase x ∪ t₂.erase x) ∪ t₃.erase x).card = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            Finset.card_union_of_disjoint hd12,
            Finset.card_erase_of_mem hm1.2, Finset.card_erase_of_mem hm2.2,
            Finset.card_erase_of_mem hm3.2, hS3 t₁ hm1.1, hS3 t₂ hm2.1, hS3 t₃ hm3.1]
      have hsub_ex : (t₁.erase x ∪ t₂.erase x) ∪ t₃.erase x ⊆ Finset.univ.erase x := by
        intro y hy
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
        rcases hy with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hle := Finset.card_le_card hsub_ex
      rw [hcard_u, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hScard_le4 : S.card ≤ 4 := by
      have h1 := list_sum_deg_eq_three_mul S hS3
      have h2 := list_sum_le_of_le (List.finRange 6) (fun x => (S.filter (fun t => x ∈ t)).card) 2
        (fun x _ => hdeg x)
      rw [List.length_finRange] at h2
      omega
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · refine ⟨2, ?_⟩
      have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      have heq : r = uniformRank 3 6 := by
        funext A
        rw [hr_form A, hSe, uniformRank3_eq_paving_nil]
        unfold pavingRank3
        simp
      rw [heq]; exact isIso_refl _
    · rcases Finset.card_eq_one.mp h1 with ⟨t, hSt⟩
      have ht3 : t.card = 3 := hS3 t (hSt.symm ▸ Finset.mem_singleton_self t)
      rcases Finset.card_eq_three.mp ht3 with ⟨a0, a1, a2, _, _, _, rfl⟩
      have hc3 : (Finset.univ \ ({a0, a1, a2} : Finset (Fin 6))).card = 3 := by
        have := card_sdiff_univ ({a0, a1, a2} : Finset (Fin 6)); omega
      rcases Finset.card_eq_three.mp hc3 with ⟨a3, a4, a5, _, _, _, hcomp⟩
      have hfull : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = Finset.univ := by
        have hu : ({a0, a1, a2} : Finset (Fin 6)) ∪ (Finset.univ \ {a0, a1, a2}) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          exact Decidable.em _
        rw [hcomp] at hu
        rw [← hu]; ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      rcases mkBij6 a0 a1 a2 a3 a4 a5 (by rw [hfull]; simp) with
        ⟨f, g, hfg, hgf, hf0, hf1, hf2, _, _, _⟩
      refine ⟨3, iso_from_lines hr_form f g hfg hgf hS3 fun A _ => ?_⟩
      rw [hSt, List.mem_singleton, Finset.mem_singleton]
      have himg : ({a0, a1, a2} : Finset (Fin 6)).image f = {0, 1, 2} := by
        ext x; simp [hf0, hf1, hf2]
      constructor
      · intro h
        rw [← himg] at h
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
        · intro hx
          rcases Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
      · rintro rfl; exact himg
    · rcases Finset.card_eq_two.mp h2 with ⟨t₁, t₂, h12, hSt⟩
      have ht1 : t₁.card = 3 := hS3 t₁ (by rw [hSt]; simp)
      have ht2 : t₂.card = 3 := hS3 t₂ (by rw [hSt]; simp)
      have hi_le : (t₁ ∩ t₂).card ≤ 1 := hSint t₁ (by rw [hSt]; simp) t₂ (by rw [hSt]; simp) h12
      rcases Nat.lt_or_eq_of_le hi_le with hi0 | hi1
      · have hdisj : t₁ ∩ t₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases Finset.card_eq_three.mp ht1 with ⟨a0, a1, a2, _, _, _, rfl⟩
        rcases Finset.card_eq_three.mp ht2 with ⟨a3, a4, a5, _, _, _, rfl⟩
        have hcu := Finset.card_union_add_card_inter ({a0, a1, a2} : Finset (Fin 6)) {a3, a4, a5}
        rw [hdisj, Finset.card_empty] at hcu
        have hu6 : ({a0, a1, a2} ∪ {a3, a4, a5} : Finset (Fin 6)).card = 6 := by omega
        have hequ : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = {a0, a1, a2} ∪ {a3, a4, a5} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        rcases mkBij6 a0 a1 a2 a3 a4 a5 (by rw [hequ, hu6]) with
          ⟨f, g, hfg, hgf, hf0, hf1, hf2, hf3, hf4, hf5⟩
        have hinj : ∀ A B : Finset (Fin 6), A.image f = B.image f → A = B := by
          intro A B hAB; ext x
          constructor
          · intro hx
            rcases Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
            have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
            exact this ▸ hy
          · intro hx
            rcases Finset.mem_image.mp (hAB.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
            have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
            exact this ▸ hy
        have himg1 : ({a0, a1, a2} : Finset (Fin 6)).image f = {0, 1, 2} := by ext x; simp [hf0, hf1, hf2]
        have himg2 : ({a3, a4, a5} : Finset (Fin 6)).image f = {3, 4, 5} := by ext x; simp [hf3, hf4, hf5]
        refine ⟨7, iso_from_lines hr_form f g hfg hgf hS3 fun A _ => ?_⟩
        rw [hSt]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact hinj _ _ (h.trans himg1.symm)
          · right; exact hinj _ _ (h.trans himg2.symm)
        · rintro (rfl | rfl)
          · left; exact himg1
          · right; exact himg2
      · rcases Finset.card_eq_one.mp hi1 with ⟨a0, hcap⟩
        have ha0_1 : a0 ∈ t₁ := (Finset.mem_inter.mp (hcap.symm ▸ Finset.mem_singleton_self a0)).1
        have ha0_2 : a0 ∈ t₂ := (Finset.mem_inter.mp (hcap.symm ▸ Finset.mem_singleton_self a0)).2
        rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha0_1, ht1] : (t₁.erase a0).card = 2)
          with ⟨a1, a2, _, he1⟩
        rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha0_2, ht2] : (t₂.erase a0).card = 2)
          with ⟨a3, a4, _, he2⟩
        have ht1eq : t₁ = {a0, a1, a2} := by rw [← Finset.insert_erase ha0_1, he1]
        have ht2eq : t₂ = {a0, a3, a4} := by rw [← Finset.insert_erase ha0_2, he2]
        have hcu := Finset.card_union_add_card_inter t₁ t₂
        have hu5 : (t₁ ∪ t₂).card = 5 := by omega
        have hcomp1 : (Finset.univ \ (t₁ ∪ t₂)).card = 1 := by
          have := card_sdiff_univ (t₁ ∪ t₂); omega
        rcases Finset.card_eq_one.mp hcomp1 with ⟨a5, hcomp⟩
        have hfull : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = Finset.univ := by
          have hu : (t₁ ∪ t₂) ∪ (Finset.univ \ (t₁ ∪ t₂)) = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
            exact Decidable.em _
          rw [hcomp, ht1eq, ht2eq] at hu
          rw [← hu]; ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | rfl) <;> simp
        rcases mkBij6 a0 a1 a2 a3 a4 a5 (by rw [hfull]; simp) with
          ⟨f, g, hfg, hgf, hf0, hf1, hf2, hf3, hf4, _⟩
        have hinj : ∀ A B : Finset (Fin 6), A.image f = B.image f → A = B := by
          intro A B hAB; ext x
          constructor
          · intro hx
            rcases Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
            have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
            exact this ▸ hy
          · intro hx
            rcases Finset.mem_image.mp (hAB.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
            have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
            exact this ▸ hy
        have himg1 : t₁.image f = {0, 1, 2} := by rw [ht1eq]; ext x; simp [hf0, hf1, hf2]
        have himg2 : t₂.image f = {0, 3, 4} := by rw [ht2eq]; ext x; simp [hf0, hf3, hf4]
        refine ⟨4, iso_from_lines hr_form f g hfg hgf hS3 fun A _ => ?_⟩
        rw [hSt]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact hinj _ _ (h.trans himg1.symm)
          · right; exact hinj _ _ (h.trans himg2.symm)
        · rintro (rfl | rfl)
          · left; exact himg1
          · right; exact himg2
    · rcases Finset.card_eq_three.mp h3 with ⟨t₁, t₂, t₃, h12, h13, h23, hSt⟩
      have hm1 : t₁ ∈ S := by rw [hSt]; simp
      have hm2 : t₂ ∈ S := by rw [hSt]; simp
      have hm3 : t₃ ∈ S := by rw [hSt]; simp
      have pair_inter_one : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u ∩ v).card = 1 := by
        intro u hu v hv huv
        have hle := hSint u hu v hv huv
        by_contra hne1
        have h0 : (u ∩ v).card = 0 := by omega
        have hcu := Finset.card_union_add_card_inter u v
        have hu6 : (u ∪ v).card = 6 := by rw [hS3 u hu, hS3 v hv] at hcu; omega
        have huv_full : u ∪ v = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hu6)
        have hthird : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
          have : ((S.erase u).erase v).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
                Finset.card_erase_of_mem hu, h3]
          rcases Finset.card_eq_one.mp this with ⟨w, hw⟩
          have hwm : w ∈ (S.erase u).erase v := hw.symm ▸ Finset.mem_singleton_self w
          exact ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2,
                 (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1, (Finset.mem_erase.mp hwm).1⟩
        rcases hthird with ⟨w, hwm, hwu, hwv⟩
        have hsub : w = (w ∩ u) ∪ (w ∩ v) := by
          rw [← Finset.inter_union_distrib_left, huv_full, Finset.inter_univ]
        have hcw := Finset.card_union_le (w ∩ u) (w ∩ v)
        rw [← hsub, hS3 w hwm] at hcw
        have := hSint w hwm u hu hwu
        have := hSint w hwm v hv hwv
        omega
      rcases Finset.card_eq_one.mp (pair_inter_one t₁ hm1 t₂ hm2 h12) with ⟨a0, hc12⟩
      rcases Finset.card_eq_one.mp (pair_inter_one t₁ hm1 t₃ hm3 h13) with ⟨a2, hc13⟩
      rcases Finset.card_eq_one.mp (pair_inter_one t₂ hm2 t₃ hm3 h23) with ⟨a3, hc23⟩
      have ha0_1 : a0 ∈ t₁ := (Finset.mem_inter.mp (hc12.symm ▸ Finset.mem_singleton_self a0)).1
      have ha0_2 : a0 ∈ t₂ := (Finset.mem_inter.mp (hc12.symm ▸ Finset.mem_singleton_self a0)).2
      have ha2_1 : a2 ∈ t₁ := (Finset.mem_inter.mp (hc13.symm ▸ Finset.mem_singleton_self a2)).1
      have ha2_3 : a2 ∈ t₃ := (Finset.mem_inter.mp (hc13.symm ▸ Finset.mem_singleton_self a2)).2
      have ha3_2 : a3 ∈ t₂ := (Finset.mem_inter.mp (hc23.symm ▸ Finset.mem_singleton_self a3)).1
      have ha3_3 : a3 ∈ t₃ := (Finset.mem_inter.mp (hc23.symm ▸ Finset.mem_singleton_self a3)).2
      have hnot3 : ∀ x : Fin 6, ¬ (x ∈ t₁ ∧ x ∈ t₂ ∧ x ∈ t₃) := by
        intro x ⟨hx1, hx2, hx3⟩
        have hsub : ({t₁, t₂, t₃} : Finset (Finset (Fin 6))) ⊆ S.filter (fun t => x ∈ t) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        have hle := Finset.card_le_card hsub
        rw [← hSt, h3] at hle
        have := hdeg x
        omega
      have h02 : a0 ≠ a2 := fun h => hnot3 a0 ⟨ha0_1, ha0_2, h ▸ ha2_3⟩
      have h03 : a0 ≠ a3 := fun h => hnot3 a0 ⟨ha0_1, ha0_2, h ▸ ha3_3⟩
      have h23' : a2 ≠ a3 := fun h => hnot3 a2 ⟨ha2_1, h ▸ ha3_2, ha2_3⟩
      have he1c : ((t₁.erase a0).erase a2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h02.symm, ha2_1⟩),
            Finset.card_erase_of_mem ha0_1, hS3 t₁ hm1]
      have he2c : ((t₂.erase a0).erase a3).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h03.symm, ha3_2⟩),
            Finset.card_erase_of_mem ha0_2, hS3 t₂ hm2]
      have he3c : ((t₃.erase a2).erase a3).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23'.symm, ha3_3⟩),
            Finset.card_erase_of_mem ha2_3, hS3 t₃ hm3]
      rcases Finset.card_eq_one.mp he1c with ⟨a1, he1⟩
      rcases Finset.card_eq_one.mp he2c with ⟨a4, he2⟩
      rcases Finset.card_eq_one.mp he3c with ⟨a5, he3⟩
      have ht1eq : t₁ = {a0, a1, a2} := by
        have h := Finset.insert_erase ha0_1
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h02.symm, ha2_1⟩)
        rw [he1] at h'
        rw [← h, ← h']; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      have ht2eq : t₂ = {a0, a3, a4} := by
        have h := Finset.insert_erase ha0_2
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h03.symm, ha3_2⟩)
        rw [he2] at h'
        rw [← h, ← h']
      have ht3eq : t₃ = {a2, a3, a5} := by
        have h := Finset.insert_erase ha2_3
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h23'.symm, ha3_3⟩)
        rw [he3] at h'
        rw [← h, ← h']
      have hcard6 : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)).card = 6 := by
        have hu12 : (t₁ ∪ t₂).card = 5 := by
          have := Finset.card_union_add_card_inter t₁ t₂
          rw [hS3 t₁ hm1, hS3 t₂ hm2, hc12, Finset.card_singleton] at this; omega
        have ha5_notin : a5 ∉ t₁ ∪ t₂ := by
          intro hmem
          have ha5_3 : a5 ∈ t₃ := by rw [ht3eq]; simp
          have ha5_ne2 : a5 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (he3.symm ▸ Finset.mem_singleton_self a5)).2).1
          have ha5_ne3 : a5 ≠ a3 := (Finset.mem_erase.mp (he3.symm ▸ Finset.mem_singleton_self a5)).1
          rcases Finset.mem_union.mp hmem with h | h
          · have : a5 ∈ ({a2} : Finset (Fin 6)) := hc13 ▸ Finset.mem_inter.mpr ⟨h, ha5_3⟩
            exact ha5_ne2 (Finset.mem_singleton.mp this)
          · have : a5 ∈ ({a3} : Finset (Fin 6)) := hc23 ▸ Finset.mem_inter.mpr ⟨h, ha5_3⟩
            exact ha5_ne3 (Finset.mem_singleton.mp this)
        have heq6 : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = insert a5 (t₁ ∪ t₂) := by
          rw [ht1eq, ht2eq]; ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        rw [heq6, Finset.card_insert_of_notMem ha5_notin, hu12]
      rcases mkBij6 a0 a1 a2 a3 a4 a5 hcard6 with ⟨f, g, hfg, hgf, hf0, hf1, hf2, hf3, hf4, hf5⟩
      have hinj : ∀ A B : Finset (Fin 6), A.image f = B.image f → A = B := by
        intro A B hAB; ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
        · intro hx
          rcases Finset.mem_image.mp (hAB.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
      have himg1 : t₁.image f = {0, 1, 2} := by rw [ht1eq]; ext x; simp [hf0, hf1, hf2]
      have himg2 : t₂.image f = {0, 3, 4} := by rw [ht2eq]; ext x; simp [hf0, hf3, hf4]
      have himg3 : t₃.image f = {2, 3, 5} := by rw [ht3eq]; ext x; simp [hf2, hf3, hf5]
      refine ⟨5, iso_from_lines hr_form f g hfg hgf hS3 fun A _ => ?_⟩
      rw [hSt]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · left; exact hinj _ _ (h.trans himg1.symm)
        · right; left; exact hinj _ _ (h.trans himg2.symm)
        · right; right; exact hinj _ _ (h.trans himg3.symm)
      · rintro (rfl | rfl | rfl)
        · left; exact himg1
        · right; left; exact himg2
        · right; right; exact himg3
    · rcases Finset.exists_subset_card_eq (by omega : 3 ≤ S.card) with ⟨S3, hS3sub, hS3c⟩
      rcases Finset.card_eq_three.mp hS3c with ⟨t₁, t₂, t₃, h12, h13, h23, hS3eq⟩
      have hm1 : t₁ ∈ S := hS3sub (by rw [hS3eq]; simp)
      have hm2 : t₂ ∈ S := hS3sub (by rw [hS3eq]; simp)
      have hm3 : t₃ ∈ S := hS3sub (by rw [hS3eq]; simp)
      have hrem1 : (S \ S3).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hS3sub; omega
      rcases Finset.card_eq_one.mp hrem1 with ⟨t₄, hrem⟩
      have hm4 : t₄ ∈ S := (Finset.mem_sdiff.mp (hrem.symm ▸ Finset.mem_singleton_self t₄)).1
      have hnotS3 : t₄ ∉ S3 := (Finset.mem_sdiff.mp (hrem.symm ▸ Finset.mem_singleton_self t₄)).2
      have h14 : t₁ ≠ t₄ := fun h => hnotS3 (by rw [hS3eq, ← h]; simp)
      have h24 : t₂ ≠ t₄ := fun h => hnotS3 (by rw [hS3eq, ← h]; simp)
      have h34 : t₃ ≠ t₄ := fun h => hnotS3 (by rw [hS3eq, ← h]; simp)
      have hSt : S = {t₁, t₂, t₃, t₄} := by
        ext t
        have hu : S = (S \ S3) ∪ S3 := (Finset.sdiff_union_of_subset hS3sub).symm
        rw [hu, hrem, hS3eq]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      have pair_inter_one : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u ∩ v).card = 1 := by
        intro u hu v hv huv
        have hle := hSint u hu v hv huv
        by_contra hne1
        have h0 : (u ∩ v).card = 0 := by omega
        have hcu := Finset.card_union_add_card_inter u v
        have hu6 : (u ∪ v).card = 6 := by rw [hS3 u hu, hS3 v hv] at hcu; omega
        have huv_full : u ∪ v = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hu6)
        have hthird : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
          have : ((S.erase u).erase v).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
                Finset.card_erase_of_mem hu, h4]
          rcases Finset.card_eq_two.mp this with ⟨w, _, _, hw⟩
          have hwm : w ∈ (S.erase u).erase v := by rw [hw]; simp
          exact ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2,
                 (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1, (Finset.mem_erase.mp hwm).1⟩
        rcases hthird with ⟨w, hwm, hwu, hwv⟩
        have hsub : w = (w ∩ u) ∪ (w ∩ v) := by
          rw [← Finset.inter_union_distrib_left, huv_full, Finset.inter_univ]
        have hcw := Finset.card_union_le (w ∩ u) (w ∩ v)
        rw [← hsub, hS3 w hwm] at hcw
        have := hSint w hwm u hu hwu
        have := hSint w hwm v hv hwv
        omega
      rcases Finset.card_eq_one.mp (pair_inter_one t₁ hm1 t₂ hm2 h12) with ⟨a0, hc12⟩
      rcases Finset.card_eq_one.mp (pair_inter_one t₁ hm1 t₃ hm3 h13) with ⟨a2, hc13⟩
      rcases Finset.card_eq_one.mp (pair_inter_one t₂ hm2 t₃ hm3 h23) with ⟨a3, hc23⟩
      have ha0_1 : a0 ∈ t₁ := (Finset.mem_inter.mp (hc12.symm ▸ Finset.mem_singleton_self a0)).1
      have ha0_2 : a0 ∈ t₂ := (Finset.mem_inter.mp (hc12.symm ▸ Finset.mem_singleton_self a0)).2
      have ha2_1 : a2 ∈ t₁ := (Finset.mem_inter.mp (hc13.symm ▸ Finset.mem_singleton_self a2)).1
      have ha2_3 : a2 ∈ t₃ := (Finset.mem_inter.mp (hc13.symm ▸ Finset.mem_singleton_self a2)).2
      have ha3_2 : a3 ∈ t₂ := (Finset.mem_inter.mp (hc23.symm ▸ Finset.mem_singleton_self a3)).1
      have ha3_3 : a3 ∈ t₃ := (Finset.mem_inter.mp (hc23.symm ▸ Finset.mem_singleton_self a3)).2
      have hnot3 : ∀ x : Fin 6, ∀ u v w : Finset (Fin 6),
          u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w → ¬ (x ∈ u ∧ x ∈ v ∧ x ∈ w) := by
        intro x u v w hu hv hw huv huw hvw ⟨hxu, hxv, hxw⟩
        have hsub : ({u, v, w} : Finset (Finset (Fin 6))) ⊆ S.filter (fun t => x ∈ t) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        have hle := Finset.card_le_card hsub
        have hc3 : ({u, v, w} : Finset (Finset (Fin 6))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
        have := hdeg x
        omega
      have h02 : a0 ≠ a2 := fun h => hnot3 a0 t₁ t₂ t₃ hm1 hm2 hm3 h12 h13 h23 ⟨ha0_1, ha0_2, h ▸ ha2_3⟩
      have h03 : a0 ≠ a3 := fun h => hnot3 a0 t₁ t₂ t₃ hm1 hm2 hm3 h12 h13 h23 ⟨ha0_1, ha0_2, h ▸ ha3_3⟩
      have h23' : a2 ≠ a3 := fun h => hnot3 a2 t₁ t₂ t₃ hm1 hm2 hm3 h12 h13 h23 ⟨ha2_1, h ▸ ha3_2, ha2_3⟩
      have he1c : ((t₁.erase a0).erase a2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h02.symm, ha2_1⟩),
            Finset.card_erase_of_mem ha0_1, hS3 t₁ hm1]
      have he2c : ((t₂.erase a0).erase a3).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h03.symm, ha3_2⟩),
            Finset.card_erase_of_mem ha0_2, hS3 t₂ hm2]
      have he3c : ((t₃.erase a2).erase a3).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23'.symm, ha3_3⟩),
            Finset.card_erase_of_mem ha2_3, hS3 t₃ hm3]
      rcases Finset.card_eq_one.mp he1c with ⟨a1, he1⟩
      rcases Finset.card_eq_one.mp he2c with ⟨a4, he2⟩
      rcases Finset.card_eq_one.mp he3c with ⟨a5, he3⟩
      have ht1eq : t₁ = {a0, a1, a2} := by
        have h := Finset.insert_erase ha0_1
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h02.symm, ha2_1⟩)
        rw [he1] at h'
        rw [← h, ← h']; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      have ht2eq : t₂ = {a0, a3, a4} := by
        have h := Finset.insert_erase ha0_2
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h03.symm, ha3_2⟩)
        rw [he2] at h'
        rw [← h, ← h']
      have ht3eq : t₃ = {a2, a3, a5} := by
        have h := Finset.insert_erase ha2_3
        have h' := Finset.insert_erase (Finset.mem_erase.mpr ⟨h23'.symm, ha3_3⟩)
        rw [he3] at h'
        rw [← h, ← h']
      have hcard6 : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)).card = 6 := by
        have hu12 : (t₁ ∪ t₂).card = 5 := by
          have := Finset.card_union_add_card_inter t₁ t₂
          rw [hS3 t₁ hm1, hS3 t₂ hm2, hc12, Finset.card_singleton] at this; omega
        have ha5_notin : a5 ∉ t₁ ∪ t₂ := by
          intro hmem
          have ha5_3 : a5 ∈ t₃ := by rw [ht3eq]; simp
          have ha5_ne2 : a5 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (he3.symm ▸ Finset.mem_singleton_self a5)).2).1
          have ha5_ne3 : a5 ≠ a3 := (Finset.mem_erase.mp (he3.symm ▸ Finset.mem_singleton_self a5)).1
          rcases Finset.mem_union.mp hmem with h | h
          · have : a5 ∈ ({a2} : Finset (Fin 6)) := hc13 ▸ Finset.mem_inter.mpr ⟨h, ha5_3⟩
            exact ha5_ne2 (Finset.mem_singleton.mp this)
          · have : a5 ∈ ({a3} : Finset (Fin 6)) := hc23 ▸ Finset.mem_inter.mpr ⟨h, ha5_3⟩
            exact ha5_ne3 (Finset.mem_singleton.mp this)
        have heq6 : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = insert a5 (t₁ ∪ t₂) := by
          rw [ht1eq, ht2eq]; ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        rw [heq6, Finset.card_insert_of_notMem ha5_notin, hu12]
      have hfull : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard6)
      have ht4eq : t₄ = {a1, a4, a5} := by
        have hsub : t₄ ⊆ {a1, a4, a5} := by
          intro x hx
          have hmem : x ∈ ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) := hfull.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hnot3 x t₁ t₂ t₄ hm1 hm2 hm4 h12 h14 h24 ⟨ha0_1, ha0_2, hx⟩)
          · left; rfl
          · exact False.elim (hnot3 x t₁ t₃ t₄ hm1 hm3 hm4 h13 h14 h34 ⟨ha2_1, ha2_3, hx⟩)
          · exact False.elim (hnot3 x t₂ t₃ t₄ hm2 hm3 hm4 h23 h24 h34 ⟨ha3_2, ha3_3, hx⟩)
          · right; left; rfl
          · right; right; rfl
        have hc3 : ({a1, a4, a5} : Finset (Fin 6)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hS3 t₄ hm4]; exact hc3)
      rcases mkBij6 a0 a1 a2 a3 a4 a5 hcard6 with ⟨f, g, hfg, hgf, hf0, hf1, hf2, hf3, hf4, hf5⟩
      have hinj : ∀ A B : Finset (Fin 6), A.image f = B.image f → A = B := by
        intro A B hAB; ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
        · intro hx
          rcases Finset.mem_image.mp (hAB.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hfy⟩
          have : y = x := by have := congrArg g hfy; rwa [hfg, hfg] at this
          exact this ▸ hy
      have himg1 : t₁.image f = {0, 1, 2} := by rw [ht1eq]; ext x; simp [hf0, hf1, hf2]
      have himg2 : t₂.image f = {0, 3, 4} := by rw [ht2eq]; ext x; simp [hf0, hf3, hf4]
      have himg3 : t₃.image f = {2, 3, 5} := by rw [ht3eq]; ext x; simp [hf2, hf3, hf5]
      have himg4 : t₄.image f = {1, 4, 5} := by rw [ht4eq]; ext x; simp [hf1, hf4, hf5]
      refine ⟨6, iso_from_lines hr_form f g hfg hgf hS3 fun A _ => ?_⟩
      rw [hSt]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · left; exact hinj _ _ (h.trans himg1.symm)
        · right; left; exact hinj _ _ (h.trans himg2.symm)
        · right; right; left; exact hinj _ _ (h.trans himg3.symm)
        · right; right; right; exact hinj _ _ (h.trans himg4.symm)
      · rintro (rfl | rfl | rfl | rfl)
        · left; exact himg1
        · right; left; exact himg2
        · right; right; left; exact himg3
        · right; right; right; exact himg4

private lemma classify_3connected_six (r : Finset (Fin 6) → ℕ)
    (hr : IsRankMatroid r) (h3 : Is3Connected r) :
    ∃ i : Fin 7, IsIso r (sixElementCatalog i.castSucc) := by
  rcases is3Connected_imp_simple_cosimple r hr h3 with ⟨hs, hc⟩
  rcases classify_simple_cosimple_six r hr hs hc with ⟨i, hi⟩
  match i with
  | ⟨0, _⟩ => exact ⟨0, hi⟩
  | ⟨1, _⟩ => exact ⟨1, hi⟩
  | ⟨2, _⟩ => exact ⟨2, hi⟩
  | ⟨3, _⟩ => exact ⟨3, hi⟩
  | ⟨4, _⟩ => exact ⟨4, hi⟩
  | ⟨5, _⟩ => exact ⟨5, hi⟩
  | ⟨6, _⟩ => exact ⟨6, hi⟩
  | ⟨7, _⟩ => exact False.elim (catalog_valid.2.2 (isIso_is3Connected hi h3))

/-! ### Part 2: Geometric Origins, Relaxation, and Self-Duality -/

private def swap03 : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2

private def swapDual : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 0

private lemma part2_origins :
    rankMK4 = graphicRankK4 ∧
    IsCircuitHyperplane rankMK4 {1, 4, 5} ∧
    relaxRank rankMK4 {1, 4, 5} = rankW3 ∧
    dualRank (uniformRank 2 6) = uniformRank 4 6 ∧
    IsIso (dualRank (uniformRank 3 6)) (uniformRank 3 6) ∧
    IsIso (dualRank rankP6) rankP6 ∧
    IsIso (dualRank rankQ6) rankQ6 ∧
    IsIso (dualRank rankR6) rankR6 ∧
    IsIso (dualRank rankW3) rankW3 ∧
    IsIso (dualRank rankMK4) rankMK4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A
    have hmem : A ∈ allSubsets 6 :=
      mem_allSubsets A
    revert A hmem
    decide
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro x hx; revert x hx; decide
    · intro x hx; revert x hx; decide
  · funext A
    unfold relaxRank rankMK4 rankW3 pavingRank3
    by_cases hA : A = {1, 4, 5}
    · subst hA; decide
    · simp only [hA, ↓reduceIte]
      by_cases h2 : A.card ≤ 2
      · simp [h2]
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        by_cases h3 : A.card = 3
        · simp [h3, hA]
        · simp [h3]
  · exact dualRank_uniform 2 6 (by omega)
  · rw [dualRank_uniform 3 6 (by omega)]
    exact isIso_refl _
  · unfold rankP6
    rw [dualRank_pavingRank3_six]
    exact isIso_pavingRank3 _ _ swap03 swap03 (by decide) (by decide) (by decide)
  · unfold rankQ6
    rw [dualRank_pavingRank3_six]
    exact isIso_pavingRank3 _ _ swapDual swapDual (by decide) (by decide) (by decide)
  · unfold rankR6
    rw [dualRank_pavingRank3_six]
    exact isIso_pavingRank3 _ _ id id (fun _ => rfl) (fun _ => rfl) (by decide)
  · unfold rankW3
    rw [dualRank_pavingRank3_six]
    exact isIso_pavingRank3 _ _ swapDual swapDual (by decide) (by decide) (by decide)
  · unfold rankMK4
    rw [dualRank_pavingRank3_six]
    exact isIso_pavingRank3 _ _ swapDual swapDual (by decide) (by decide) (by decide)

/-! ### Part 3: The 7-Element Non-Fano Matroid and Its Dual `(F₇⁻)*` -/

private lemma part3_fano :
    IsRankMatroid rankF7 ∧ Is3Connected rankF7 ∧
    IsCircuitHyperplane rankF7 {2, 4, 5} ∧
    relaxRank rankF7 {2, 4, 5} = rankF7Minus ∧
    IsRankMatroid rankF7Minus ∧ Is3Connected rankF7Minus ∧
    IsRankMatroid (dualRank rankF7Minus) ∧ Is3Connected (dualRank rankF7Minus) ∧
    ¬ IsIso (dualRank rankF7Minus) rankF7Minus ∧
    ¬ IsIso rankF7Minus rankF7 ∧
    ¬ IsIso rankF7Minus (dualRank rankF7) ∧
    ¬ IsIso (dualRank rankF7Minus) rankF7 ∧
    ¬ IsIso (dualRank rankF7Minus) (dualRank rankF7) := by
  have hF7 : IsRankMatroid rankF7 := isRankMatroid_pavingRank3 _ (by decide)
  have hF7_3 : Is3Connected rankF7 :=
    is3Connected_pavingRank3 (by omega) _ (fun A _ hA hB => by
      have := card_sdiff_univ A; omega)
  have hF7M : IsRankMatroid rankF7Minus := isRankMatroid_pavingRank3 _ (by decide)
  have hF7M_3 : Is3Connected rankF7Minus :=
    is3Connected_pavingRank3 (by omega) _ (fun A _ hA hB => by
      have := card_sdiff_univ A; omega)
  have hF7M_d : IsRankMatroid (dualRank rankF7Minus) := isRankMatroid_dual hF7M
  have hF7M_d3 : Is3Connected (dualRank rankF7Minus) := (is3Connected_dual hF7M).mpr hF7M_3
  have hF7_u : rankF7 Finset.univ = 3 := pavingRank3_univ (by omega) _
  have hF7M_u : rankF7Minus Finset.univ = 3 := pavingRank3_univ (by omega) _
  have hF7_du : dualRank rankF7 Finset.univ = 4 := by rw [dualRank_univ hF7, hF7_u]
  have hF7M_du : dualRank rankF7Minus Finset.univ = 4 := by rw [dualRank_univ hF7M, hF7M_u]
  have hcF7 : countLines3 rankF7 = 7 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hcF7M : countLines3 rankF7Minus = 6 := countLines3_pavingRank3 _ (by decide) (by decide)
  have hnot_iso_F7M_F7 : ¬ IsIso rankF7Minus rankF7 := by
    intro h; have := isIso_countLines3 h; omega
  refine ⟨hF7, hF7_3, ?_, ?_, hF7M, hF7M_3, hF7M_d, hF7M_d3, ?_, hnot_iso_F7M_F7, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro x hx; revert x hx; decide
    · intro x hx; revert x hx; decide
  · funext A
    unfold relaxRank rankF7 rankF7Minus pavingRank3
    by_cases hA : A = {2, 4, 5}
    · subst hA; decide
    · simp only [hA, ↓reduceIte]
      by_cases h2 : A.card ≤ 2
      · simp [h2]
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        by_cases h3 : A.card = 3
        · simp [h3, hA]
        · simp [h3]
  · intro h; have := isIso_univ_eq h; omega
  · intro h; have := isIso_univ_eq h; omega
  · intro h; have := isIso_univ_eq h; omega
  · intro h
    have hd := isIso_dual h
    rw [dualRank_dualRank hF7M, dualRank_dualRank hF7] at hd
    exact hnot_iso_F7M_F7 hd

end OMA.S_mo_177242_Proof

open OMA.S_mo_177242 OMA.S_mo_177242_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_177242.main :=
  ⟨catalog_valid.1,
   catalog_valid.2.1,
   catalog_valid.2.2,
   catalog_noniso,
   classify_3connected_six,
   classify_simple_cosimple_six,
   part2_origins,
   part3_fano⟩
