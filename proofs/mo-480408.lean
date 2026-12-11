import OMAStatements.S_mo_480408

namespace OMA.S_mo_480408

private lemma sub_mem_threeDiff {S : Finset ℤ} (hS : S.Nonempty) {a b : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ threeDiff S := by
  rcases hS with ⟨s₀, hs₀⟩
  refine ⟨a, ha, s₀, hs₀, s₀, hs₀, b, hb, s₀, hs₀, s₀, hs₀, ?_⟩
  omega

private lemma finset_sum_nonneg {s : Finset ℤ} {f : ℤ → ℤ} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy]
    have h1 := h y (Finset.mem_insert_self y s)
    have h2 := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    omega

private lemma finset_sum_le_sum {s : Finset ℤ} {f g : ℤ → ℤ} (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy]
    have h1 := h y (Finset.mem_insert_self y s)
    have h2 := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    omega

private lemma finset_sum_neg {s : Finset ℤ} (f : ℤ → ℤ) :
    -(∑ x ∈ s, f x) = ∑ x ∈ s, -f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, ← ih]
    omega

private lemma finset_dvd_sum {s : Finset ℤ} {f : ℤ → ℤ} {D : ℤ}
    (h : ∀ x ∈ s, D ∣ f x) : D ∣ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy]
    exact Int.dvd_add (h y (Finset.mem_insert_self y s))
      (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

private lemma zipWith_replicate_ones (ys : List ℤ) :
    (List.zipWith (· * ·) (List.replicate ys.length (1 : ℤ)) ys).sum = ys.sum := by
  induction ys with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.sum_cons, one_mul, ih]

private lemma zipWith_replicate_neg_ones (ys : List ℤ) :
    (List.zipWith (· * ·) (List.replicate ys.length (-1 : ℤ)) ys).sum = -ys.sum := by
  induction ys with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.sum_cons, neg_one_mul, ih]
    omega

private lemma zipWith_append_singleton (cs ys : List ℤ) (c y : ℤ) (hlen : cs.length = ys.length) :
    (List.zipWith (· * ·) (cs ++ [c]) (ys ++ [y])).sum =
      (List.zipWith (· * ·) cs ys).sum + c * y := by
  induction cs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons c₀ cs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y₀ ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, ih ys hlen]
      omega

private lemma list_sum_nonneg_of_pos (ys : List ℤ) (hpos : ∀ y ∈ ys, 0 < y) :
    0 ≤ ys.sum := by
  induction ys with
  | nil => simp
  | cons y tl ih =>
    have hy : 0 < y := hpos y (by simp)
    have htl : 0 ≤ tl.sum := ih (fun z hz => hpos z (by simp [hz]))
    simp only [List.sum_cons]
    omega

private lemma greedy_list_cover (L : ℤ) (hL : 1 ≤ L) :
    ∀ ys : List ℤ,
      (∀ y ∈ ys, 0 < y) →
      (∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2 * (ys.take i).sum + L) →
      ∀ g : ℤ, -ys.sum ≤ g → g + L - 1 ≤ ys.sum →
        ∃ x : ℤ, g ≤ x ∧ x ≤ g + L - 1 ∧
          ∃ cs : List ℤ, cs.length = ys.length ∧
            (∀ c ∈ cs, c = -1 ∨ c = 0 ∨ c = 1) ∧
            x = (List.zipWith (· * ·) cs ys).sum := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil =>
    intro _ _ g hg1 hg2
    simp only [List.sum_nil, neg_zero] at hg1 hg2
    exact ⟨0, by omega, by omega, [], rfl, (fun _ h => nomatch h), rfl⟩
  | append_singleton ys y ih =>
    intro hpos hgreedy g hg1 hg2
    have hpos_ys : ∀ z ∈ ys, 0 < z := fun z hz => hpos z (by simp [hz])
    have hy_pos : 0 < y := hpos y (by simp)
    have hT_nn : 0 ≤ ys.sum := list_sum_nonneg_of_pos ys hpos_ys
    have hgreedy_ys : ∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2 * (ys.take i).sum + L := by
      intro i hi
      have hi' : i < (ys ++ [y]).length := by simp; omega
      have h := hgreedy i hi'
      have hget : (ys ++ [y])[i] = ys[i] := List.getElem_append_left hi
      have htake : (ys ++ [y]).take i = ys.take i := List.take_append_of_le_length (by omega)
      rw [hget, htake] at h
      exact h
    have hy_bound : y ≤ 2 * ys.sum + L := by
      have hi' : ys.length < (ys ++ [y]).length := by simp
      have h := hgreedy ys.length hi'
      have hget : (ys ++ [y])[ys.length] = y := by simp
      have htake : (ys ++ [y]).take ys.length = ys := by simp
      rw [hget, htake] at h
      exact h
    simp only [List.sum_append, List.sum_singleton] at hg1 hg2
    set T := ys.sum
    by_cases hc1 : g + L - 1 ≤ T - y
    · obtain ⟨x', hx1, hx2, cs', hlen', hcs', hsum'⟩ :=
        ih hpos_ys hgreedy_ys (g + y) (by omega) (by omega)
      refine ⟨x' - y, by omega, by omega, cs' ++ [-1], by simp [hlen'], ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hcs' c hc
        · exact Or.inl rfl
      · rw [zipWith_append_singleton cs' ys (-1) y hlen', ← hsum']
        omega
    · by_cases hc2 : y - T ≤ g
      · obtain ⟨x', hx1, hx2, cs', hlen', hcs', hsum'⟩ :=
          ih hpos_ys hgreedy_ys (g - y) (by omega) (by omega)
        refine ⟨x' + y, by omega, by omega, cs' ++ [1], by simp [hlen'], ?_, ?_⟩
        · intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hcs' c hc
          · exact Or.inr (Or.inr rfl)
        · rw [zipWith_append_singleton cs' ys 1 y hlen', ← hsum']
          omega
      · by_cases hc3 : -T ≤ g ∧ g + L - 1 ≤ T
        · obtain ⟨x', hx1, hx2, cs', hlen', hcs', hsum'⟩ :=
            ih hpos_ys hgreedy_ys g hc3.1 hc3.2
          refine ⟨x', hx1, hx2, cs' ++ [0], by simp [hlen'], ?_, ?_⟩
          · intro c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hcs' c hc
            · exact Or.inr (Or.inl rfl)
          · rw [zipWith_append_singleton cs' ys 0 y hlen', ← hsum']
            omega
        · by_cases hc4 : g ≤ T - y
          · refine ⟨T - y, by omega, by omega, List.replicate ys.length 1 ++ [-1], by simp, ?_, ?_⟩
            · intro c hc
              simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
              rcases hc with ⟨_, rfl⟩ | rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
            · rw [zipWith_append_singleton _ ys (-1) y (by simp), zipWith_replicate_ones]
              omega
          · by_cases hc5 : g < -T
            · refine ⟨-T, by omega, by omega, List.replicate ys.length (-1) ++ [0], by simp, ?_, ?_⟩
              · intro c hc
                simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                rcases hc with ⟨_, rfl⟩ | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · rw [zipWith_append_singleton _ ys 0 y (by simp), zipWith_replicate_neg_ones]
                omega
            · by_cases hc6 : g ≤ T
              · refine ⟨T, by omega, by omega, List.replicate ys.length 1 ++ [0], by simp, ?_, ?_⟩
                · intro c hc
                  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                  rcases hc with ⟨_, rfl⟩ | rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inl rfl)
                · rw [zipWith_append_singleton _ ys 0 y (by simp), zipWith_replicate_ones]
                  omega
              · refine ⟨y - T, by omega, by omega, List.replicate ys.length (-1) ++ [1], by simp, ?_, ?_⟩
                · intro c hc
                  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                  rcases hc with ⟨_, rfl⟩ | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                · rw [zipWith_append_singleton _ ys 1 y (by simp), zipWith_replicate_neg_ones]
                  omega

private lemma signedSums_finset_cover (L : ℤ) (hL : 1 ≤ L) :
    ∀ Y₀ : Finset ℤ,
      (∀ y ∈ Y₀, 0 < y ∧ y ≤ L) →
      ∀ g : ℤ, -(∑ y ∈ Y₀, y) ≤ g → g + L - 1 ≤ ∑ y ∈ Y₀, y →
        ∃ x : ℤ, g ≤ x ∧ x ≤ g + L - 1 ∧ x ∈ signedSums Y₀ := by
  intro Y₀
  induction Y₀ using Finset.induction_on with
  | empty =>
    intro _ g hg1 hg2
    simp only [Finset.sum_empty, neg_zero] at hg1 hg2
    exact ⟨0, by omega, by omega, fun _ => 0, (fun _ h => nomatch h), by simp⟩
  | @insert y s hy ih =>
    intro hbound g hg1 hg2
    have hs_bound : ∀ z ∈ s, 0 < z ∧ z ≤ L := fun z hz => hbound z (Finset.mem_insert_of_mem hz)
    have hy_pos : 0 < y := (hbound y (Finset.mem_insert_self y s)).1
    have hy_le : y ≤ L := (hbound y (Finset.mem_insert_self y s)).2
    have hT_nn : 0 ≤ ∑ z ∈ s, z := finset_sum_nonneg fun z hz => by
      have := (hs_bound z hz).1; omega
    rw [Finset.sum_insert hy] at hg1 hg2
    set T := ∑ z ∈ s, z
    have hmk : ∀ (c : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1) (x' : ℤ),
        x' ∈ signedSums s → c * y + x' ∈ signedSums (insert y s) := by
      intro c hc x' ⟨a, ha, hx'⟩
      refine ⟨fun z => if z = y then c else a z, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · simp [hc]
        · have hzy : z ≠ y := fun h => hy (h ▸ hzs)
          simp [hzy, ha z hzs]
      · rw [Finset.sum_insert hy]
        dsimp only
        rw [if_pos rfl, hx']
        congr 1
        apply Finset.sum_congr rfl
        intro z hzs
        have hzy : z ≠ y := fun h => hy (h ▸ hzs)
        simp [hzy]
    have hT_mem : T ∈ signedSums s :=
      ⟨fun _ => 1, fun _ _ => Or.inr (Or.inr rfl), by simp [T]⟩
    have hnegT_mem : -T ∈ signedSums s := by
      refine ⟨fun _ => -1, fun _ _ => Or.inl rfl, ?_⟩
      dsimp only [T]
      rw [finset_sum_neg]
      apply Finset.sum_congr rfl
      intro z _
      omega
    by_cases hc1 : g + L - 1 ≤ T - y
    · obtain ⟨x', hx1, hx2, hx'⟩ := ih hs_bound (g + y) (by omega) (by omega)
      refine ⟨(-1) * y + x', by omega, by omega, hmk (-1) (Or.inl rfl) x' hx'⟩
    · by_cases hc2 : y - T ≤ g
      · obtain ⟨x', hx1, hx2, hx'⟩ := ih hs_bound (g - y) (by omega) (by omega)
        refine ⟨1 * y + x', by omega, by omega, hmk 1 (Or.inr (Or.inr rfl)) x' hx'⟩
      · by_cases hc3 : -T ≤ g ∧ g + L - 1 ≤ T
        · obtain ⟨x', hx1, hx2, hx'⟩ := ih hs_bound g hc3.1 hc3.2
          refine ⟨0 * y + x', by omega, by omega, hmk 0 (Or.inr (Or.inl rfl)) x' hx'⟩
        · by_cases hc4 : g ≤ T - y
          · refine ⟨(-1) * y + T, by omega, by omega, hmk (-1) (Or.inl rfl) T hT_mem⟩
          · by_cases hc5 : g < -T
            · refine ⟨0 * y + (-T), by omega, by omega, hmk 0 (Or.inr (Or.inl rfl)) (-T) hnegT_mem⟩
            · by_cases hc6 : g ≤ T
              · refine ⟨0 * y + T, by omega, by omega, hmk 0 (Or.inr (Or.inl rfl)) T hT_mem⟩
              · refine ⟨1 * y + (-T), by omega, by omega,
                  hmk 1 (Or.inr (Or.inr rfl)) (-T) hnegT_mem⟩

private lemma signedSums_mono {Y₀ Y : Finset ℤ} (hsub : Y₀ ⊆ Y) {x : ℤ}
    (hx : x ∈ signedSums Y₀) : x ∈ signedSums Y := by
  rcases hx with ⟨a, ha, rfl⟩
  refine ⟨fun y => if y ∈ Y₀ then a y else 0, ?_, ?_⟩
  · intro y _
    by_cases hy : y ∈ Y₀
    · simp [hy, ha y hy]
    · simp [hy]
  · rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro y hy
      simp [hy]
    · intro y _ hy
      simp [hy]

private lemma blowupSet_card (B : ℕ) (S' : Finset ℤ) (hB : 1 ≤ B) :
    (blowupSet B S').card = B * S'.card := by
  unfold blowupSet
  have hdisj : Set.PairwiseDisjoint (S' : Set ℤ)
      (fun k => (Finset.Icc (1 : ℤ) (B : ℤ)).image fun r => 7 * (B : ℤ) * k + r) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, hr₂, heq⟩
    rw [Finset.mem_Icc] at hr₁ hr₂
    have hdiff : 7 * (B : ℤ) * (k₁ - k₂) = r₂ - r₁ := by
      rw [Int.mul_sub]; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : k₁ - k₂ ≤ -1 := by omega
      have hmul : 7 * (B : ℤ) * (k₁ - k₂) ≤ 7 * (B : ℤ) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hk (by omega)
      omega
    · have hk : 1 ≤ k₁ - k₂ := by omega
      have hmul : 7 * (B : ℤ) * 1 ≤ 7 * (B : ℤ) * (k₁ - k₂) :=
        Int.mul_le_mul_of_nonneg_left hk (by omega)
      omega
  rw [Finset.card_biUnion hdisj]
  have heach : ∀ k ∈ S',
      ((Finset.Icc (1 : ℤ) (B : ℤ)).image fun r => 7 * (B : ℤ) * k + r).card = B := by
    intro k _
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Int.card_Icc]
    omega
  rw [Finset.sum_congr rfl heach, Finset.sum_const]
  simp [Nat.mul_comm]

private lemma blowupSet_gap (B : ℕ) (S' : Finset ℤ) (m₀ : ℤ)
    (hB : 1 ≤ B) (hm₀ : m₀ ∉ threeDiff S') :
    ∀ x : ℤ, 7 * (B : ℤ) * m₀ - 4 * (B : ℤ) - 2 ≤ x →
      x ≤ 7 * (B : ℤ) * m₀ + 4 * (B : ℤ) + 2 →
      x ∉ threeDiff (blowupSet B S') := by
  intro x hx1 hx2 hxmem
  rcases hxmem with ⟨a₁, h₁, a₂, h₂, a₃, h₃, a₄, h₄, a₅, h₅, a₆, h₆, hx⟩
  have hparse : ∀ a ∈ blowupSet B S',
      ∃ k ∈ S', ∃ r : ℤ, 1 ≤ r ∧ r ≤ (B : ℤ) ∧ a = 7 * (B : ℤ) * k + r := by
    intro a ha
    unfold blowupSet at ha
    rcases Finset.mem_biUnion.mp ha with ⟨k, hk, ha'⟩
    rcases Finset.mem_image.mp ha' with ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc] at hr
    exact ⟨k, hk, r, hr.1, hr.2, rfl⟩
  obtain ⟨k₁, hk₁, r₁, hr₁a, hr₁b, rfl⟩ := hparse a₁ h₁
  obtain ⟨k₂, hk₂, r₂, hr₂a, hr₂b, rfl⟩ := hparse a₂ h₂
  obtain ⟨k₃, hk₃, r₃, hr₃a, hr₃b, rfl⟩ := hparse a₃ h₃
  obtain ⟨k₄, hk₄, r₄, hr₄a, hr₄b, rfl⟩ := hparse a₄ h₄
  obtain ⟨k₅, hk₅, r₅, hr₅a, hr₅b, rfl⟩ := hparse a₅ h₅
  obtain ⟨k₆, hk₆, r₆, hr₆a, hr₆b, rfl⟩ := hparse a₆ h₆
  set Δ : ℤ := k₁ + k₂ + k₃ - (k₄ + k₅ + k₆)
  have hΔ_mem : Δ ∈ threeDiff S' :=
    ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, k₄, hk₄, k₅, hk₅, k₆, hk₆, rfl⟩
  have hΔ_ne : Δ ≠ m₀ := fun h => hm₀ (h ▸ hΔ_mem)
  have hx_decomp : x = 7 * (B : ℤ) * Δ + (r₁ + r₂ + r₃ - (r₄ + r₅ + r₆)) := by
    rw [hx]
    dsimp only [Δ]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rcases lt_or_gt_of_ne hΔ_ne with hlt | hgt
  · have hle : Δ ≤ m₀ - 1 := by omega
    have hmul : 7 * (B : ℤ) * Δ ≤ 7 * (B : ℤ) * (m₀ - 1) :=
      Int.mul_le_mul_of_nonneg_left hle (by omega)
    have hrhs : 7 * (B : ℤ) * (m₀ - 1) = 7 * (B : ℤ) * m₀ - 7 * (B : ℤ) := by
      rw [Int.mul_sub, Int.mul_one]
    omega
  · have hge : m₀ + 1 ≤ Δ := by omega
    have hmul : 7 * (B : ℤ) * (m₀ + 1) ≤ 7 * (B : ℤ) * Δ :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    have hlhs : 7 * (B : ℤ) * (m₀ + 1) = 7 * (B : ℤ) * m₀ + 7 * (B : ℤ) := by
      rw [Int.mul_add, Int.mul_one]
    omega

end OMA.S_mo_480408

open OMA.S_mo_480408 in
theorem OMA.solution : type_of% @OMA.S_mo_480408.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Monotonicity and symmetry of 3S - 3S.
    intro S
    refine ⟨fun hS a ha b hb => sub_mem_threeDiff hS ha hb, ?_⟩
    intro z
    constructor
    · rintro ⟨a₁, h₁, a₂, h₂, a₃, h₃, a₄, h₄, a₅, h₅, a₆, h₆, hz⟩
      exact ⟨a₄, h₄, a₅, h₅, a₆, h₆, a₁, h₁, a₂, h₂, a₃, h₃, by omega⟩
    · rintro ⟨a₁, h₁, a₂, h₂, a₃, h₃, a₄, h₄, a₅, h₅, a₆, h₆, hz⟩
      exact ⟨a₄, h₄, a₅, h₅, a₆, h₆, a₁, h₁, a₂, h₂, a₃, h₃, by omega⟩
  · -- (1b) Arithmetic progression obstruction.
    intro S g L hg hL hgap a d r hd hdL hprog hlen
    have hr1 : 1 ≤ r := by
      by_cases hr0 : r = 0
      · subst hr0
        have : 3 * ((0 : ℤ) - 1) * d ≤ 0 := by omega
        omega
      · omega
    let q : ℤ := (g + d - 1) / d
    have hq_ge : g ≤ q * d := by
      have hmod := Int.emod_lt_of_pos (g + d - 1) (by omega : (0 : ℤ) < d)
      have hdiv := Int.mul_ediv_add_emod (g + d - 1) d
      rw [Int.mul_comm] at hdiv
      dsimp only [q]
      omega
    have hq_le : q * d ≤ g + d - 1 := by
      have hmod := Int.emod_nonneg (g + d - 1) (by omega : d ≠ 0)
      have hdiv := Int.mul_ediv_add_emod (g + d - 1) d
      rw [Int.mul_comm] at hdiv
      dsimp only [q]
      omega
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have hq_le_3 : q ≤ 3 * ((r : ℤ) - 1) := by
      have h1 : q * d ≤ 3 * ((r : ℤ) - 1) * d := by omega
      have h2 : (3 * ((r : ℤ) - 1) - q) * d ≥ 0 := by
        rw [Int.sub_mul]; omega
      by_contra hlt
      have hneg : 3 * ((r : ℤ) - 1) - q ≤ -1 := by omega
      have hprod : (3 * ((r : ℤ) - 1) - q) * d ≤ -1 * d :=
        Int.mul_le_mul_of_nonneg_right hneg (by omega)
      omega
    let qn : ℕ := q.toNat
    have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hqn_le : qn ≤ 3 * (r - 1) := by omega
    let q₁ : ℕ := min qn (r - 1)
    let q₂ : ℕ := min (qn - q₁) (r - 1)
    let q₃ : ℕ := qn - q₁ - q₂
    have hq1_lt : q₁ < r := by omega
    have hq2_lt : q₂ < r := by omega
    have hq3_lt : q₃ < r := by omega
    have hq_sum : q₁ + q₂ + q₃ = qn := by omega
    have hmem : q * d ∈ threeDiff S := by
      refine ⟨a + (q₁ : ℤ) * d, hprog q₁ hq1_lt,
        a + (q₂ : ℤ) * d, hprog q₂ hq2_lt,
        a + (q₃ : ℤ) * d, hprog q₃ hq3_lt,
        a + (0 : ℕ) * d, hprog 0 (by omega),
        a + (0 : ℕ) * d, hprog 0 (by omega),
        a + (0 : ℕ) * d, hprog 0 (by omega), ?_⟩
      have hsumZ : ((q₁ : ℤ) + (q₂ : ℤ) + (q₃ : ℤ)) = q := by omega
      have hmul : ((q₁ : ℤ) + (q₂ : ℤ) + (q₃ : ℤ)) * d =
          (q₁ : ℤ) * d + (q₂ : ℤ) * d + (q₃ : ℤ) * d := by
        rw [Int.add_mul, Int.add_mul]
      rw [← hsumZ, hmul]
      simp only [Nat.cast_zero, Int.zero_mul, Int.add_zero]
      omega
    exact hgap (q * d) hq_ge (by omega) hmem
  · -- (1c) Density / cardinality bounds for S ⊆ [1, N].
    intro S N g L hg hL hS hgap
    constructor
    · by_cases hne : S.Nonempty
      · have hdisj : Disjoint S (S.image (· + g)) := by
          rw [Finset.disjoint_left]
          intro x hxS hxIm
          rcases Finset.mem_image.mp hxIm with ⟨y, hyS, rfl⟩
          have hgmem : g ∈ threeDiff S := by
            have := sub_mem_threeDiff hne hxS hyS
            simpa only [add_sub_cancel_left] using this
          exact hgap g le_rfl (by omega) hgmem
        have hsub : S ∪ S.image (· + g) ⊆ Finset.Icc (1 : ℤ) ((N : ℤ) + g) := by
          intro x hx
          rw [Finset.mem_Icc]
          rcases Finset.mem_union.mp hx with hxS | hxIm
          · have := hS x hxS; omega
          · rcases Finset.mem_image.mp hxIm with ⟨y, hyS, rfl⟩
            have := hS y hyS; omega
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective S (fun _ _ h => by omega),
          Int.card_Icc] at hcard_le
        have hsimp : (N : ℤ) + g + 1 - 1 = (N : ℤ) + g := by omega
        rw [hsimp] at hcard_le
        have htoNat : (((N : ℤ) + g).toNat : ℤ) = (N : ℤ) + g :=
          Int.toNat_of_nonneg (by omega)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
        omega
    · intro s hs hbound
      have hne : S.Nonempty := ⟨s, hs⟩
      let I : Finset ℤ := Finset.Icc (s + g) (s + g + L - 1)
      have hdisj : Disjoint S I := by
        rw [Finset.disjoint_left]
        intro t htS htI
        rw [Finset.mem_Icc] at htI
        have hmem := sub_mem_threeDiff hne htS hs
        exact hgap (t - s) (by omega) (by omega) hmem
      have hsub : S ∪ I ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
        intro x hx
        rw [Finset.mem_Icc]
        rcases Finset.mem_union.mp hx with hxS | hxI
        · exact hS x hxS
        · rw [Finset.mem_Icc] at hxI
          have := hS s hs
          omega
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc] at hcard_le
      have hI_eq : s + g + L - 1 + 1 - (s + g) = L := by omega
      have hN_eq : (N : ℤ) + 1 - 1 = (N : ℤ) := by omega
      rw [hI_eq, hN_eq] at hcard_le
      have hI : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
      have hN : (((N : ℤ)).toNat : ℤ) = (N : ℤ) := Int.toNat_of_nonneg (by omega)
      omega
  · -- (2a) General scale-lifting construction for part (a).
    intro B S' m₀ hB hm₀
    exact ⟨blowupSet_card B S' hB, blowupSet_gap B S' m₀ hB hm₀⟩
  · -- (2b) Concrete thick instantiation inside [1, 49 B K].
    intro B K hB hK
    let S' : Finset ℤ := (Finset.range K).image fun j : ℕ => 7 * (j : ℤ)
    have h1_not : (1 : ℤ) ∉ threeDiff S' := by
      rintro ⟨a₁, h₁, a₂, h₂, a₃, h₃, a₄, h₄, a₅, h₅, a₆, h₆, heq⟩
      rcases Finset.mem_image.mp h₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨j₂, _, rfl⟩
      rcases Finset.mem_image.mp h₃ with ⟨j₃, _, rfl⟩
      rcases Finset.mem_image.mp h₄ with ⟨j₄, _, rfl⟩
      rcases Finset.mem_image.mp h₅ with ⟨j₅, _, rfl⟩
      rcases Finset.mem_image.mp h₆ with ⟨j₆, _, rfl⟩
      omega
    have hS'_card : S'.card = K := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    refine ⟨blowupSet B S', ?_, ?_, ?_⟩
    · intro s hs
      unfold blowupSet at hs
      rcases Finset.mem_biUnion.mp hs with ⟨k, hk, hs'⟩
      rcases Finset.mem_image.mp hs' with ⟨r, hr, rfl⟩
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hr
      have h49 : 7 * (B : ℤ) * (7 * (j : ℤ)) = 49 * (B : ℤ) * (j : ℤ) := by
        rw [← Int.mul_assoc, Int.mul_comm (7 * (B : ℤ)) 7, ← Int.mul_assoc]; rfl
      rw [h49]
      have hj_le : (j : ℤ) ≤ (K : ℤ) - 1 := by omega
      have hmul : 49 * (B : ℤ) * (j : ℤ) ≤ 49 * (B : ℤ) * ((K : ℤ) - 1) :=
        Int.mul_le_mul_of_nonneg_left hj_le (by omega)
      rw [Int.mul_sub, Int.mul_one] at hmul
      have hnn : 0 ≤ 49 * (B : ℤ) * (j : ℤ) := Int.mul_nonneg (by omega) (by omega)
      omega
    · rw [blowupSet_card B S' hB, hS'_card]
    · intro x hx1 hx2
      exact blowupSet_gap B S' 1 hB h1_not x (by omega) (by omega)
  · -- (3a) Greedy coverage theorem for signed subset sums.
    intro ys L hL hpos hgreedy g hg1 hg2
    exact greedy_list_cover L hL ys hpos hgreedy g hg1 hg2
  · -- (3b) Structural obstruction for signedSums Y.
    intro Y g L hg hL hgap
    set Y₀ := Y.filter (fun y => 0 < y ∧ y ≤ L)
    by_contra hge
    have hle : g + L - 1 ≤ ∑ y ∈ Y₀, y := by omega
    have hY0_bound : ∀ y ∈ Y₀, 0 < y ∧ y ≤ L := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have hsum_nn : 0 ≤ ∑ y ∈ Y₀, y := finset_sum_nonneg fun y hy => by
      have := (hY0_bound y hy).1; omega
    obtain ⟨x, hx1, hx2, hxmem⟩ :=
      signedSums_finset_cover L hL Y₀ hY0_bound g (by omega) hle
    exact hgap x hx1 hx2 (signedSums_mono (Finset.filter_subset _ Y) hxmem)
  · -- (4) Sharp multi-scale construction for part (b).
    intro Y₁ Y₂ L hL hY1 hY2
    dsimp only
    set T := ∑ y ∈ Y₁, y
    set D := 2 * T + L + 1
    have hT_nn : 0 ≤ T := finset_sum_nonneg fun y hy => hY1 y hy
    intro x hx1 hx2 ⟨a, ha, hx⟩
    have hsplit : Y₁ ∪ Y₂ = Y₁ ∪ (Y₂ \ Y₁) := (Finset.union_sdiff_self_eq_union).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff] at hx
    set r := ∑ y ∈ Y₁, a y * y
    set qsum := ∑ y ∈ Y₂ \ Y₁, a y * y
    have hr_le : r ≤ T := by
      apply finset_sum_le_sum
      intro y hy
      have hy_nn := hY1 y hy
      rcases ha y (Finset.mem_union_left Y₂ hy) with h | h | h <;> rw [h] <;> omega
    have hr_ge : -T ≤ r := by
      have hnegT : -T = ∑ y ∈ Y₁, (-y) := finset_sum_neg _
      rw [hnegT]
      apply finset_sum_le_sum
      intro y hy
      have hy_nn := hY1 y hy
      rcases ha y (Finset.mem_union_left Y₂ hy) with h | h | h <;> rw [h] <;> omega
    have hdvd : D ∣ qsum := by
      apply finset_dvd_sum
      intro y hy
      have hy2 : y ∈ Y₂ := (Finset.mem_sdiff.mp hy).1
      exact dvd_mul_of_dvd_right (hY2 y hy2) (a y)
    rcases hdvd with ⟨q, hq⟩
    have hD_pos : 0 < D := by omega
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · have hq1 : q ≤ -1 := by omega
      have hmul : D * q ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
      omega
    · omega
    · have hq1 : 1 ≤ q := by omega
      have hmul : D * 1 ≤ D * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
      omega
