import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2_H4_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

lemma triple_matching {α β : Type*} (W : Finset α) (f g h : α → β)
    (hf : ∀ p ∈ W, (W.filter fun y => f y = f p).card ≤ 3)
    (hg : ∀ p ∈ W, (W.filter fun y => g y = g p).card ≤ 3)
    (hh : ∀ p ∈ W, (W.filter fun y => h y = h p).card ≤ 3) :
    ∃ X ⊆ W, W.card ≤ 7 * X.card ∧
      Set.InjOn f (X : Set α) ∧ Set.InjOn g (X : Set α) ∧ Set.InjOn h (X : Set α) := by
  classical
  let C (y p : α) : Prop := f y = f p ∨ g y = g p ∨ h y = h p
  have pack (T : Finset α) : T ⊆ W → ∃ X ⊆ T, T.card ≤ 7 * X.card ∧
      ∀ x ∈ X, ∀ y ∈ X, C x y → x = y := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro sub
      rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact ⟨∅, by simp, by simp, by simp⟩
      let A := T.filter fun y => f y = f p
      let B := T.filter fun y => g y = g p
      let D := T.filter fun y => h y = h p
      let K := T.filter fun y => C y p
      have hpK : p ∈ K := Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩
      have hKT : K ⊆ T := Finset.filter_subset _ _
      have a : A.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hf p (sub hp))
      have b : B.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hg p (sub hp))
      have e : D.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hh p (sub hp))
      have ub : K.erase p ⊆ (A.erase p ∪ B.erase p) ∪ D.erase p := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hx⟩
        rcases Finset.mem_filter.mp hx with ⟨ht, ha | hb | hd⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨ht, ha⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨ht, hb⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨ht, hd⟩⟩)
      have bound : K.card ≤ 7 := by
        have ha : p ∈ A := Finset.mem_filter.mpr ⟨hp, rfl⟩
        have hb : p ∈ B := Finset.mem_filter.mpr ⟨hp, rfl⟩
        have hd : p ∈ D := Finset.mem_filter.mpr ⟨hp, rfl⟩
        have first := Finset.card_union_le (A.erase p) (B.erase p)
        have both := Finset.card_union_le (A.erase p ∪ B.erase p) (D.erase p)
        have le := Finset.card_le_card ub
        rw [Finset.card_erase_of_mem hpK] at le
        rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb] at first
        rw [Finset.card_erase_of_mem hd] at both
        omega
      obtain ⟨X, hx, size, good⟩ := ih (T \ K) (Finset.sdiff_ssubset hKT ⟨p, hpK⟩)
        (fun _ hm => sub (Finset.mem_sdiff.mp hm).1)
      have outside : ∀ x ∈ X, ¬ C x p := by
        intro x hm hc
        obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp (hx hm)
        exact hn (Finset.mem_filter.mpr ⟨ht, hc⟩)
      have fresh : p ∉ X := fun hm => outside p hm (Or.inl rfl)
      refine ⟨insert p X, Finset.insert_subset hp (fun _ hm => (Finset.mem_sdiff.mp (hx hm)).1), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem fresh]
        have eq := Finset.card_sdiff_add_card_eq_card hKT
        omega
      · intro x hxm y hym hc
        rcases Finset.mem_insert.mp hxm with rfl | hxm
        · rcases Finset.mem_insert.mp hym with rfl | hym
          · rfl
          · exact False.elim (outside y hym (by
              rcases hc with he | he | he
              · exact Or.inl he.symm
              · exact Or.inr (Or.inl he.symm)
              · exact Or.inr (Or.inr he.symm)))
        · rcases Finset.mem_insert.mp hym with rfl | hym
          · exact False.elim (outside x hxm hc)
          · exact good x hxm y hym hc
  obtain ⟨X, sub, size, good⟩ := pack W (fun _ hmem => hmem)
  exact ⟨X, sub, size, fun x hx y hy he => good x hx y hy (Or.inl he),
    fun x hx y hy he => good x hx y hy (Or.inr (Or.inl he)),
    fun x hx y hy he => good x hx y hy (Or.inr (Or.inr he))⟩

lemma half_partition {α : Type*} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    T.card ≤ 2 * (T.filter P).card ∨ T.card ≤ 2 * (T.filter fun x => ¬ P x).card := by
  have eq := Finset.card_filter_add_card_filter_not (s := T) P
  omega

def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S X : Finset ℝ², N ≤ S.card → X ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  β * S.card ≤ X.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ X, p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) →
  (∀ p ∈ X, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  Disjoint (X.image (fun p => line[ℝ, q1, p])) (X.image (fun p => line[ℝ, q2, p])) →
  Disjoint (X.image (fun p => line[ℝ, q2, p])) (X.image (fun p => line[ℝ, q3, p])) →
  Disjoint (X.image (fun p => line[ℝ, q3, p])) (X.image (fun p => line[ℝ, q1, p])) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q1, p]) (X : Set ℝ²) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q2, p]) (X : Set ℝ²) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q3, p]) (X : Set ℝ²) →
  (∀ p ∈ X, ∃ A : Finset (AffineSubspace ℝ ℝ²), β * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ Sbtw ℝ x p y)) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (X.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S X : Finset ℝ², N ≤ S.card → X ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  β * S.card ≤ X.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ X, p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) →
  (∀ p ∈ X, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  Disjoint (X.image (fun p => line[ℝ, q1, p])) (X.image (fun p => line[ℝ, q2, p])) →
  Disjoint (X.image (fun p => line[ℝ, q2, p])) (X.image (fun p => line[ℝ, q3, p])) →
  Disjoint (X.image (fun p => line[ℝ, q3, p])) (X.image (fun p => line[ℝ, q1, p])) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q1, p]) (X : Set ℝ²) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q2, p]) (X : Set ℝ²) →
  Set.InjOn (fun p : ℝ² => line[ℝ, q3, p]) (X : Set ℝ²) →
  (∀ p ∈ X, ∃ A : Finset (AffineSubspace ℝ ℝ²), β * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ¬ (∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ Sbtw ℝ x p y)) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (X.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2.H4 := by
  classical
  intro inside outside _ _ _ η hη
  let β := η / 14
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨di, ci, hci, Ni, hi⟩ := inside β hβ
  obtain ⟨de, ce, hce, Ne, he⟩ := outside β hβ
  refine ⟨max di de, min ci ce, lt_min hci hce, max Ni Ne, ?_⟩
  intro S W hN hWS hcol hW q1 q2 q3 hq1 hq2 hq3 htri hx hlines hrich
  dsimp only
  intro h12 h23 h31 _ _ _ f1 f2 f3
  obtain ⟨X, xW, xcard, inj1, inj2, inj3⟩ := triple_matching W
    (fun p : ℝ² => line[ℝ, q1, p]) (fun p : ℝ² => line[ℝ, q2, p])
    (fun p : ℝ² => line[ℝ, q3, p])
    (fun p hp => f1 _ (Finset.mem_image_of_mem _ hp))
    (fun p hp => f2 _ (Finset.mem_image_of_mem _ hp))
    (fun p hp => f3 _ (Finset.mem_image_of_mem _ hp))
  let inner (p : ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ Sbtw ℝ x p y
  let many (p : ℝ²) : Prop := ∃ A : Finset (AffineSubspace ℝ ℝ²), β * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ inner p L
  have density (Y : Finset ℝ²) (hs : X.card ≤ 2 * Y.card) : β * S.card ≤ Y.card := by
    have h₁ : (W.card : ℝ) ≤ 7 * X.card := by exact_mod_cast xcard
    have h₂ : (X.card : ℝ) ≤ 2 * Y.card := by exact_mod_cast hs
    dsimp [β]
    linarith
  have lift_result (Y : Finset ℝ²) (yW : Y ⊆ W) (d : ℕ) (c : ℝ)
      (hd : d ≤ max di de) (hc : min ci ce ≤ c)
      (found : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (Y.filter fun p => eval (fun i => p i) F = 0).card) :
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ max di de ∧
        min ci ce * S.card ≤ (W.filter fun p => eval (fun i => p i) F = 0).card := by
    obtain ⟨F, nz, deg, hit⟩ := found
    refine ⟨F, nz, deg.trans hd, ?_⟩
    have bigger := Finset.card_le_card (Finset.filter_subset_filter
      (fun p : ℝ² => eval (fun i => p i) F = 0) yW)
    exact ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hit).trans (by exact_mod_cast bigger)
  rcases half_partition X many with hI | hE
  · let Y := X.filter many
    have yX : Y ⊆ X := Finset.filter_subset _ _
    have yW := yX.trans xW
    apply lift_result Y yW di ci (le_max_left _ _) (min_le_left _ _)
    apply hi S Y ((le_max_left _ _).trans hN) (yW.trans hWS) hcol (density Y hI)
      q1 q2 q3 hq1 hq2 hq3 htri (fun p hp => hx p (yW hp)) (fun p hp => hlines p (yW hp))
      (h12.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (h23.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (h31.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (inj1.mono yX) (inj2.mono yX) (inj3.mono yX)
    exact fun p hp => (Finset.mem_filter.mp hp).2
  · let Y := X.filter fun p => ¬ many p
    have yX : Y ⊆ X := Finset.filter_subset _ _
    have yW := yX.trans xW
    apply lift_result Y yW de ce (le_max_right _ _) (min_le_right _ _)
    apply he S Y ((le_max_right _ _).trans hN) (yW.trans hWS) hcol (density Y hE)
      q1 q2 q3 hq1 hq2 hq3 htri (fun p hp => hx p (yW hp)) (fun p hp => hlines p (yW hp))
      (h12.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (h23.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (h31.mono (Finset.image_subset_image yW) (Finset.image_subset_image yW))
      (inj1.mono yX) (inj2.mono yX) (inj3.mono yX)
    intro p hp
    obtain ⟨A, big, rich⟩ := hrich p (yW hp)
    have local_size (B : Finset (AffineSubspace ℝ ℝ²)) (hb : A.card ≤ 2 * B.card) :
        β * S.card ≤ B.card := by
      have hbr : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hb
      have pos : 0 ≤ η * (S.card : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
      dsimp [β]
      linarith
    rcases half_partition A (inner p) with ha | ha
    · exfalso
      apply (Finset.mem_filter.mp hp).2
      refine ⟨A.filter (inner p), local_size _ ha, ?_⟩
      intro L hL
      obtain ⟨hm, insideL⟩ := Finset.mem_filter.mp hL
      exact ⟨(rich L hm).1, (rich L hm).2, insideL⟩
    · refine ⟨A.filter (fun L => ¬ inner p L), local_size _ ha, ?_⟩
      intro L hL
      obtain ⟨hm, outerL⟩ := Finset.mem_filter.mp hL
      exact ⟨(rich L hm).1, (rich L hm).2, outerL⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2_H4_R1
