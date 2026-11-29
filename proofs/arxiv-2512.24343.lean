import OMAStatements.S_arxiv_2512_24343

open Finset OMA.S_arxiv_2512_24343

namespace OMA.ChargePartitionProof

open Classical

private def toggle {α : Type*} [DecidableEq α] (i : α) (S : Finset α) :=
  if i ∈ S then S.erase i else insert i S

private theorem toggle_toggle {α : Type*} [DecidableEq α] (i : α) (S : Finset α) :
    toggle i (toggle i S) = S := by
  by_cases h : i ∈ S
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

private theorem toggle_injective {α : Type*} [DecidableEq α] (i : α) :
    Function.Injective (toggle i) :=
  Function.LeftInverse.injective (toggle_toggle i)

private theorem toggle_subset {α : Type*} [DecidableEq α] {i : α} {S A : Finset α}
    (hi : i ∈ A) (hS : S ⊆ A) : toggle i S ⊆ A := by
  by_cases h : i ∈ S
  · simpa [toggle, h] using (erase_subset i S).trans hS
  · rw [toggle, if_neg h]
    exact insert_subset hi hS

private theorem toggle_even {α : Type*} [DecidableEq α] (i : α) (S : Finset α) :
    Even (toggle i S).card ↔ Odd S.card := by
  by_cases h : i ∈ S
  · have hc : 0 < S.card := card_pos.mpr ⟨i, h⟩
    rw [toggle, if_pos h, card_erase_of_mem h, Nat.even_iff, Nat.odd_iff]
    omega
  · rw [toggle, if_neg h, card_insert_of_notMem h, Nat.even_iff, Nat.odd_iff]
    omega

private theorem toggle_odd {α : Type*} [DecidableEq α] (i : α) (S : Finset α) :
    Odd (toggle i S).card ↔ Even S.card := by
  simpa [toggle_toggle] using (toggle_even i (toggle i S)).symm

private theorem count_le {α : Type*} {s : Finset α} {p q : α → Prop}
    (h : ∀ x ∈ s, p x → q x) : count s p ≤ count s q := by
  unfold count
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩)

private theorem count_eq {α : Type*} {s : Finset α} {p q : α → Prop}
    (h : ∀ x ∈ s, p x ↔ q x) : count s p = count s q :=
  le_antisymm (count_le fun x hx => (h x hx).mp) (count_le fun x hx => (h x hx).mpr)

private theorem count_zero {α : Type*} {s : Finset α} {p : α → Prop}
    (h : ∀ x ∈ s, ¬ p x) : count s p = 0 := by
  rw [count_eq (q := fun _ => False) (fun x hx => iff_false_intro (h x hx))]
  simp [count]

private theorem count_toggle_le {α : Type*} [DecidableEq α] {A : Finset α}
    (i : α) {p q : Finset α → Prop}
    (hi : i ∈ A) (h : ∀ S ⊆ A, p S → q (toggle i S)) :
    count A.powerset p ≤ count A.powerset q := by
  unfold count
  exact_mod_cast card_le_card_of_injOn (toggle i) (by
    intro S hS
    have hS' := mem_filter.mp (show S ∈ A.powerset.filter p from hS)
    exact mem_filter.mpr ⟨mem_powerset.mpr (toggle_subset hi (mem_powerset.mp hS'.1)),
      h S (mem_powerset.mp hS'.1) hS'.2⟩) (toggle_injective i).injOn

private theorem count_disj {α : Type*} {s : Finset α} {p q : α → Prop}
    (h : ∀ x ∈ s, ¬ (p x ∧ q x)) :
    count s (fun x => p x ∨ q x) = count s p + count s q := by
  unfold count
  have hu : s.filter (fun x => p x ∨ q x) = s.filter p ∪ s.filter q := by
    ext x
    simp only [mem_filter, mem_union]
    tauto
  have hd : Disjoint (s.filter p) (s.filter q) := disjoint_left.mpr fun x hp hq =>
    h x (mem_filter.mp hp).1 ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  norm_cast
  convert (congrArg Finset.card hu).trans (card_union_of_disjoint hd) using 1
  congr 1
  ext x
  simp

private theorem count_element {α : Type*} {s : Finset α} {x : α} (hx : x ∈ s) :
    count s (fun y => y = x) = 1 := by
  unfold count
  have he : s.filter (fun y => y = x) = {x} := by
    ext y
    simp [and_iff_right_of_imp (fun e : y = x => e.symm ▸ hx)]
  simp [he]

private theorem one_difference {α : Type*} [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) :
    count A.powerset (fun S => Odd S.card) -
      count A.powerset (fun S => S.Nonempty ∧ Even S.card) = 1 := by
  obtain ⟨i, hi⟩ := hA
  have h₁ := count_toggle_le i hi (p := fun S => Odd S.card) (q := fun S => Even S.card)
    (fun S _ hS => (toggle_even i S).mpr hS)
  have h₂ := count_toggle_le i hi (q := fun S => Odd S.card) (p := fun S => Even S.card)
    (fun S _ hS => (toggle_odd i S).mpr hS)
  have h₃ : count A.powerset (fun S => Even S.card) =
      count A.powerset (fun S => S.Nonempty ∧ Even S.card) + 1 := by
    rw [← count_element (x := ∅) (s := A.powerset) (by simp)]
    rw [← count_disj (fun S _ h => h.1.1.ne_empty h.2)]
    apply count_eq
    intro S _
    by_cases h : S = ∅
    · simp [h]
    · simp [h, Finset.nonempty_iff_ne_empty]
  omega

private theorem support_mem {n : ℕ} {a : Box n} {i : Fin n} :
    i ∈ supports a ↔ 0 < a i := by
  simp [supports]

private theorem lower_le {n : ℕ} (a : Box n) (S : Finset (Fin n)) :
    lower a S ≤ a := fun _ => Nat.sub_le ..

private theorem admissible_up {n : ℕ} {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hT : T ⊆ supports a) (hF : admissible D a S) : admissible D a T := by
  refine ⟨fun i hi => support_mem.mp (hT hi), hD hF.2 ?_⟩
  intro i
  by_cases hi : i ∈ S
  · simp [lower, hi, hST hi]
  · simp [lower, hi]

private theorem admissible_of_mem {n : ℕ} {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) (ha : a ∈ D) {S : Finset (Fin n)} (hS : S ⊆ supports a) :
    admissible D a S :=
  ⟨fun _ hi => support_mem.mp (hS hi), hD ha (lower_le a S)⟩

private theorem admissible_odd {n : ℕ} {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) {S : Finset (Fin n)} (hS : S ⊆ supports a)
    (hn : S.Nonempty) (h : ∀ i ∈ S, admissible D a (S.erase i)) :
    admissible D a S := by
  obtain ⟨i, hi⟩ := hn
  exact admissible_up hD (erase_subset i S) hS (h i hi)

private theorem first_extra_le {n : ℕ} (hn : 4 ≤ n) {D : Finset (Box n)}
    {a : Box n} (hD : IsPartition D) :
    count (supports a).powerset
        (fun S => S.card + 1 = n ∧ ∀ i ∈ S, admissible D a (S.erase i)) ≤
      count (supports a).powerset (fun S => S.card + 1 = n ∧ admissible D a S) := by
  apply count_le
  intro S hS h
  exact ⟨h.1, admissible_odd hD (mem_powerset.mp hS) (card_pos.mp (by omega : 0 < S.card)) h.2⟩

private theorem firstOrder_empty {n : ℕ} (hn : 4 ≤ n) (D : Finset (Box n)) :
    firstOrder D 0 = 0 := by
  have h : supports (0 : Box n) = ∅ := by ext i; simp [support_mem]
  unfold firstOrder
  rw [h]
  dsimp only
  repeat rw [count_zero (s := (∅ : Finset (Fin n)).powerset) (by
    intro S hS
    have he : S = ∅ := by simpa using (mem_powerset.mp hS)
    subst S
    simp [show 1 ≠ n by omega, Nat.odd_iff])]
  omega

private theorem firstOrder_accepted {n : ℕ} (hn : 4 ≤ n) {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) (ha : (supports a).Nonempty)
    (h : ∀ i ∈ supports a, admissible D a {i}) :
    firstOrder D a = 1 := by
  have hp : ∀ {S}, S ⊆ supports a → S.Nonempty → admissible D a S := by
    intro S hS ⟨i, hi⟩
    exact admissible_up hD (singleton_subset_iff.mpr hi) hS (h i (hS hi))
  have hs : ∀ {S}, S ⊆ supports a → 1 < S.card →
      ∀ i ∈ S, admissible D a (S.erase i) := by
    intro S hS hc i hi
    apply hp ((erase_subset i S).trans hS)
    rw [← card_pos, card_erase_of_mem hi]
    omega
  unfold firstOrder
  dsimp only
  have hodd : count (supports a).powerset
      (fun S => Odd S.card ∧
        if S.card = 1 then admissible D a S else ∀ i ∈ S, admissible D a (S.erase i)) =
      count (supports a).powerset (fun S => Odd S.card) := by
    apply count_eq
    intro S hS
    refine ⟨And.left, fun hO => ⟨hO, ?_⟩⟩
    have hC : 0 < S.card := by rw [Nat.odd_iff] at hO; omega
    split
    · exact hp (mem_powerset.mp hS) (card_pos.mp hC)
    · exact hs (mem_powerset.mp hS) (by omega)
  have heven : count (supports a).powerset
      (fun S => S.Nonempty ∧ Even S.card ∧ admissible D a S) =
      count (supports a).powerset (fun S => S.Nonempty ∧ Even S.card) := by
    apply count_eq
    intro S hS
    exact ⟨fun hE => ⟨hE.1, hE.2.1⟩,
      fun hE => ⟨hE.1, hE.2, hp (mem_powerset.mp hS) hE.1⟩⟩
  have htop : count (supports a).powerset
      (fun S => S.card + 1 = n ∧ ∀ i ∈ S, admissible D a (S.erase i)) =
      count (supports a).powerset (fun S => S.card + 1 = n ∧ admissible D a S) := by
    apply le_antisymm (first_extra_le hn hD)
    apply count_le
    intro S hS hS'
    exact ⟨hS'.1, hs (mem_powerset.mp hS) (by omega)⟩
  rw [hodd, heven, ← htop, one_difference ha]
  omega

private theorem firstOrder_missing {n : ℕ} (hn : 4 ≤ n) {D : Finset (Box n)}
    {a : Box n} (hD : IsPartition D) {i : Fin n} (hi : i ∈ supports a)
    (hbad : ¬ admissible D a {i}) : firstOrder D a ≤ 0 := by
  have hm := count_toggle_le i hi
    (p := fun S => Odd S.card ∧
      (if S.card = 1 then admissible D a S else ∀ j ∈ S, admissible D a (S.erase j)))
    (q := fun S => S.Nonempty ∧ Even S.card ∧ admissible D a S)
    (fun S hS ⟨hO, hA⟩ => by
      have ht := toggle_subset hi hS
      have hE := (toggle_even i S).mpr hO
      have hc : 0 < S.card := by rw [Nat.odd_iff] at hO; omega
      by_cases hmem : i ∈ S
      · have hne : S.card ≠ 1 := by
          intro h1
          obtain ⟨j, rfl⟩ := card_eq_one.mp h1
          have : i = j := by simpa using hmem
          subst j
          apply hbad
          simpa using hA
        rw [toggle, if_pos hmem] at hE ⊢
        rw [if_neg hne] at hA
        exact ⟨card_pos.mp (by rw [card_erase_of_mem hmem]; omega), hE, hA i hmem⟩
      · rw [toggle, if_neg hmem] at hE ht ⊢
        have hf : admissible D a S := by
          split at hA
          · exact hA
          · exact admissible_odd hD hS (card_pos.mp hc) hA
        exact ⟨⟨i, mem_insert_self i S⟩, hE, admissible_up hD (subset_insert i S) ht hf⟩)
  have htop := first_extra_le hn (a := a) hD
  unfold firstOrder
  dsimp only
  omega

private theorem cube_down {n : ℕ} {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hT : cube D a T) : cube D a S := by
  apply hD hT
  intro i
  by_cases hi : i ∈ S
  · simp [raise, hi, hST hi]
  · simp [raise, hi]

private theorem card_le_top {n : ℕ} (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using card_le_card (subset_univ S)

private theorem exists_outside {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    ∃ i, i ∉ S := by
  by_contra! h
  simp [eq_univ_of_forall h] at hS

private theorem facet_eq {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hs : S.card + 1 = n) (hi : i ∉ S) : S = Finset.univ.erase i := by
  apply eq_of_subset_of_card_le
  · intro j hj
    simp [show j ≠ i from fun e => hi (e ▸ hj)]
  · rw [card_erase_of_mem (mem_univ i)]
    simp only [card_univ, Fintype.card_fin]
    omega

private theorem full_cube {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) (hall : ∀ i : Fin n, cube D a (Finset.univ.erase i)) :
    nextOrder D a = 0 := by
  let U : Finset (Fin n) := Finset.univ
  have hc : ∀ {S : Finset (Fin n)}, S.card < n → cube D a S := by
    intro S hS
    obtain ⟨i, hi⟩ := exists_outside hS
    apply cube_down hD _ (hall i)
    intro j hj
    simp [show j ≠ i from fun e => hi (e ▸ hj)]
  have hs : ∀ i : Fin n, cube D a {i} := fun i => hc (by simp; omega)
  have heq := one_difference (A := U) (show U.Nonempty from
    ⟨⟨0, by omega⟩, mem_univ _⟩)
  have hov : count U.powerset (fun S => Odd S.card) =
      count U.powerset (fun S => Odd S.card ∧ S.card + 1 < n) +
      count U.powerset (fun S => S.card + 1 = n) := by
    rw [← count_disj (fun S _ h => (Nat.ne_of_lt h.1.2) h.2)]
    apply count_eq
    intro S _
    have hb := card_le_top S
    rw [Nat.even_iff] at he
    simp only [Nat.odd_iff]
    omega
  have hev : count U.powerset (fun S => S.Nonempty ∧ Even S.card) =
      count U.powerset (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n) + 1 := by
    rw [← count_element (x := U) (s := U.powerset) (mem_powerset.mpr (Subset.refl _))]
    rw [← count_disj (fun S _ h => by simpa [h.2, U] using h.1.2.2)]
    apply count_eq
    intro S _
    have hcard : U.card = n := by simp [U]
    constructor
    · intro h
      by_cases hS : S = U
      · exact Or.inr hS
      · refine Or.inl ⟨h.1, h.2, ?_⟩
        calc
          S.card < U.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hS⟩)
          _ = n := hcard
    · rintro (h | rfl)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨⟨⟨0, by omega⟩, mem_univ _⟩, by simpa [hcard]⟩
  have hf : count U.powerset (fun S => S.card + 1 = n ∧ cube D a S) =
      count U.powerset (fun S => S.card + 1 = n) :=
    count_eq fun S _ => ⟨And.left, fun h => ⟨h, hc (by omega)⟩⟩
  have ho : count U.powerset
      (fun S => Odd S.card ∧ S.card + 1 < n ∧ ∀ i ∉ S, cube D a (insert i S)) =
      count U.powerset (fun S => Odd S.card ∧ S.card + 1 < n) :=
    count_eq fun S _ => ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, fun i hi => hc (by simpa [card_insert_of_notMem hi] using h.2)⟩⟩
  have hsing : count U.powerset (fun S => S.card = 1 ∧ ∀ i ∉ S, cube D a (insert i S)) =
      count U.powerset (fun S => S.card = 1 ∧ cube D a S) := by
    apply count_eq
    intro S _
    constructor
    · intro h
      exact ⟨h.1, hc (by omega)⟩
    · intro h
      exact ⟨h.1, fun i hi => hc (by rw [card_insert_of_notMem hi, h.1]; omega)⟩
  have hpos : count U.powerset (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S) =
      count U.powerset (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n) :=
    count_eq fun S _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2, hc h.2.2⟩⟩
  unfold nextOrder
  dsimp only
  change _ + _ + _ - _ - _ - (if ∀ i : Fin n, cube D a {i} then 2 else 0) = 0
  rw [if_pos hs]
  change count U.powerset _ + count U.powerset _ + count U.powerset _ -
    count U.powerset _ - count U.powerset _ - 2 = 0
  rw [hf, ho, hsing, hpos]
  omega

private theorem count_nonneg {α : Type*} (s : Finset α) (p : α → Prop) :
    0 ≤ count s p := by unfold count; positivity

private theorem one_le_count {α : Type*} {s : Finset α} {p : α → Prop}
    (x : α) (hx : x ∈ s) (hp : p x) : 1 ≤ count s p := by
  rw [← count_element hx]
  exact count_le (by rintro _ _ rfl; exact hp)

private theorem small_cube {n : ℕ} (hn : 4 ≤ n) {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) {i : Fin n} (hi : ¬ cube D a {i}) :
    nextOrder D a ≤ 0 ∧ (nextOrder D a = 0 ↔ ∀ j : Fin n, ¬ cube D a {j}) := by
  let U : Finset (Fin n) := Finset.univ
  have hno : ∀ S : Finset (Fin n), S.card < n → ¬ (∀ j ∉ S, cube D a (insert j S)) := by
    intro S hS h
    apply hi
    by_cases hiS : i ∈ S
    · obtain ⟨j, hj⟩ := exists_outside hS
      exact cube_down hD (singleton_subset_iff.mpr (mem_insert_of_mem hiS)) (h j hj)
    · exact cube_down hD (singleton_subset_iff.mpr (mem_insert_self i S)) (h i hiS)
  have hO : count U.powerset
      (fun S => Odd S.card ∧ S.card + 1 < n ∧ ∀ j ∉ S, cube D a (insert j S)) = 0 :=
    count_zero fun S _ h => hno S (by omega : S.card < n) h.2.2
  have hU : count U.powerset (fun S => S.card = 1 ∧ ∀ j ∉ S, cube D a (insert j S)) = 0 :=
    count_zero fun S _ h => hno S (by omega : S.card < n) h.2
  have hif : ¬ ∀ j : Fin n, cube D a {j} := fun h => hi (h i)
  have hcalc : nextOrder D a =
      count U.powerset (fun S => S.card + 1 = n ∧ cube D a S) -
      count U.powerset (fun S => S.card = 1 ∧ cube D a S) -
      count U.powerset (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S) := by
    unfold nextOrder
    dsimp only
    change count U.powerset _ + count U.powerset _ + count U.powerset _ -
      count U.powerset _ - count U.powerset _ -
      (if ∀ j : Fin n, cube D a {j} then 2 else 0) = _
    rw [hO, hU, if_neg hif]
    omega
  by_cases hf : ∃ S : Finset (Fin n), S.card + 1 = n ∧ cube D a S
  · obtain ⟨S, hS, hCS⟩ := hf
    have hiS : i ∉ S := fun h => hi (cube_down hD (singleton_subset_iff.mpr h) hCS)
    have hcount : count U.powerset (fun T => T.card + 1 = n ∧ cube D a T) ≤ 1 := by
      rw [← count_element (x := U.erase i) (s := U.powerset) (mem_powerset.mpr (subset_univ _))]
      apply count_le
      intro T _ hT
      exact facet_eq hT.1 (fun h => hi (cube_down hD (singleton_subset_iff.mpr h) hT.2))
    have hv : 2 ≤ count U.powerset (fun S => S.card = 1 ∧ cube D a S) := by
      unfold count
      norm_cast
      apply le_trans (b := S.card) (by omega)
      apply card_le_card_of_injOn (fun j => {j})
      · intro j hj
        have hcj := cube_down hD (singleton_subset_iff.mpr (show j ∈ S from hj)) hCS
        simp only [SetLike.mem_coe, mem_filter, mem_powerset, card_singleton, true_and]
        exact ⟨subset_univ _, hcj⟩
      · intro j _ k _ h
        simpa using h
    have hge := count_nonneg U.powerset
      (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S)
    have hlt : nextOrder D a < 0 := by rw [hcalc]; omega
    apply And.intro hlt.le
    have hex : ∃ j, cube D a {j} := by
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < S.card)
      exact ⟨j, cube_down hD (singleton_subset_iff.mpr hj) hCS⟩
    have hne : ¬ ∀ j : Fin n, ¬ cube D a {j} := fun h => hex.elim fun j hj => h j hj
    simp [ne_of_lt hlt, hne]
  · have hz : count U.powerset (fun T => T.card + 1 = n ∧ cube D a T) = 0 :=
      count_zero fun T _ h => hf ⟨T, h⟩
    by_cases hv : ∀ j : Fin n, ¬ cube D a {j}
    · have hzero : ∀ T : Finset (Fin n), T.Nonempty → ¬ cube D a T := by
        rintro T ⟨j, hj⟩ hT
        exact hv j (cube_down hD (singleton_subset_iff.mpr hj) hT)
      rw [hcalc, hz,
        count_zero (s := U.powerset) (p := fun S => S.card = 1 ∧ cube D a S)
          (fun T _ h => hzero T (card_pos.mp (by omega : 0 < T.card)) h.2),
        count_zero (s := U.powerset)
          (p := fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S)
          (fun T _ h => hzero T h.1 h.2.2.2)]
      simp [hv]
    · obtain ⟨j, hj⟩ := not_forall.mp hv
      have hV := one_le_count ({j} : Finset (Fin n))
        (s := U.powerset) (p := fun S => S.card = 1 ∧ cube D a S)
        (mem_powerset.mpr (subset_univ _)) (by simp [Classical.not_not.mp hj])
      have hge := count_nonneg U.powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S)
      have hlt : nextOrder D a < 0 := by rw [hcalc, hz]; omega
      exact ⟨hlt.le, by simp [ne_of_lt hlt, hv]⟩

private theorem partial_cube {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} {a : Box n} (hD : IsPartition D)
    (hv : ∀ i : Fin n, cube D a {i}) {i : Fin n}
    (hi : ¬ cube D a (Finset.univ.erase i)) :
    nextOrder D a < 0 := by
  let U : Finset (Fin n) := Finset.univ
  let F := fun S : Finset (Fin n) => S.card + 1 = n ∧ cube D a S
  let O := fun S : Finset (Fin n) =>
    Odd S.card ∧ S.card + 1 < n ∧ ∀ j ∉ S, cube D a (insert j S)
  let E := fun S : Finset (Fin n) => Even S.card ∧ S.card < n ∧ cube D a S
  let P := fun S : Finset (Fin n) => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ cube D a S
  have hsum := count_toggle_le i (mem_univ i)
    (p := fun S => F S ∨ O S) (q := E) (fun S _ hs => by
      rcases hs with hF | hO
      · have him : i ∈ S := by
          by_contra hin
          exact hi ((facet_eq hF.1 hin) ▸ hF.2)
        have hodd : Odd S.card := by
          rw [Nat.even_iff] at he
          rw [Nat.odd_iff]
          have := hF.1
          omega
        refine ⟨(toggle_even i S).mpr hodd, ?_, ?_⟩
        · rw [toggle, if_pos him, card_erase_of_mem him]
          have := hF.1
          omega
        · rw [toggle, if_pos him]
          exact cube_down hD (erase_subset i S) hF.2
      · refine ⟨(toggle_even i S).mpr hO.1, ?_, ?_⟩
        · have hS := hO.2.1
          by_cases him : i ∈ S
          · rw [toggle, if_pos him, card_erase_of_mem him]
            omega
          · rw [toggle, if_neg him, card_insert_of_notMem him]
            exact hS
        · by_cases him : i ∈ S
          · rw [toggle, if_pos him]
            obtain ⟨j, hj⟩ := exists_outside (show S.card < n from by have := hO.2.1; omega)
            exact cube_down hD ((erase_subset i S).trans (subset_insert j S)) (hO.2.2 j hj)
          · rw [toggle, if_neg him]
            exact hO.2.2 i him)
  have hfO : count U.powerset (fun S => F S ∨ O S) =
      count U.powerset F + count U.powerset O :=
    count_disj fun _ _ h => (Nat.ne_of_lt h.2.2.1) h.1.1
  have hEP : count U.powerset E = count U.powerset P + 1 := by
    rw [← count_element (x := ∅) (s := U.powerset) (by simp)]
    rw [← count_disj (fun S _ h => h.1.1.ne_empty h.2)]
    apply count_eq
    intro S _
    by_cases hS : S = ∅
    · subst S
      have hz : cube D a ∅ := cube_down hD (empty_subset _) (hv i)
      simp [E, hz, show 0 < n by omega]
    · simp [P, E, hS, Finset.nonempty_iff_ne_empty]
  have hUV : count U.powerset (fun S => S.card = 1 ∧ ∀ j ∉ S, cube D a (insert j S)) ≤
      count U.powerset (fun S => S.card = 1 ∧ cube D a S) := by
    apply count_le
    intro S _ h
    obtain ⟨j, rfl⟩ := card_eq_one.mp h.1
    exact ⟨h.1, hv j⟩
  change count U.powerset (fun S => F S ∨ O S) ≤ count U.powerset E at hsum
  rw [hfO, hEP] at hsum
  unfold nextOrder
  dsimp only
  change count U.powerset F + count U.powerset O + count U.powerset _ -
    count U.powerset _ - count U.powerset P -
      (if ∀ j : Fin n, cube D a {j} then 2 else 0) < 0
  rw [if_pos hv]
  omega

private theorem nextOrder_bounds {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} {a : Box n} (hD : IsPartition D) :
    nextOrder D a ≤ 0 ∧ (nextOrder D a = 0 ↔
      (∀ j : Fin n, ¬ cube D a {j}) ∨ ∀ j : Fin n, cube D a (Finset.univ.erase j)) := by
  by_cases hv : ∀ j : Fin n, cube D a {j}
  · by_cases hf : ∀ j : Fin n, cube D a (Finset.univ.erase j)
    · simp [full_cube hn he hD hf, hf]
    · obtain ⟨i, hi⟩ := not_forall.mp hf
      have hlt := partial_cube hn he hD hv hi
      have hne : ¬ ∀ j : Fin n, ¬ cube D a {j} := fun h => h i (hv i)
      exact ⟨hlt.le, by simp [ne_of_lt hlt, hf, hne]⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hv
    have hnfac : ¬ ∀ j : Fin n, cube D a (Finset.univ.erase j) := by
      intro h
      let j : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by by_cases hi0 : i = ⟨0, by omega⟩ <;> simp [j, hi0]
      exact hi (cube_down hD (singleton_subset_iff.mpr (by simp [hij])) (h j))
    simpa [hnfac] using small_cube hn hD hi

private theorem baseOrder_bounds {n : ℕ} (hn : 4 ≤ n) {D : Finset (Box n)} {a : Box n}
    (hD : IsPartition D) :
    (if a = 0 then 1 else 0 : ℤ) + firstOrder D a ≤ 1 ∧
    ((if a = 0 then 1 else 0 : ℤ) + firstOrder D a = 1 ↔ a ∈ D ∨ Addable D a) := by
  by_cases hz : a = 0
  · subst a
    rw [firstOrder_empty hn]
    simp only [if_true, add_zero, le_refl, true_and, true_iff]
    by_cases hm : (0 : Box n) ∈ D
    · exact Or.inl hm
    · exact Or.inr ⟨hm, fun _ h => by simp at h⟩
  · have hS : (supports a).Nonempty := by
      by_contra! h
      apply hz
      ext i
      have hi : i ∉ supports a := by simp [h]
      rw [support_mem] at hi
      exact Nat.eq_zero_of_not_pos hi
    simp only [if_neg hz, zero_add]
    by_cases h : ∀ i ∈ supports a, admissible D a {i}
    · rw [firstOrder_accepted hn hD hS h]
      simp only [le_refl, true_and, true_iff]
      by_cases hm : a ∈ D
      · exact Or.inl hm
      · exact Or.inr ⟨hm, fun i hi => (h i (support_mem.mpr hi)).2⟩
    · push Not at h
      obtain ⟨i, hi, hbad⟩ := h
      have hl := firstOrder_missing hn hD hi hbad
      refine ⟨by omega, ?_⟩
      have hOr : ¬(a ∈ D ∨ Addable D a) := by
        rintro (hm | hm)
        · exact hbad (admissible_of_mem hD hm (singleton_subset_iff.mpr hi))
        · apply hbad
          refine ⟨?_, hm.2 i (support_mem.mp hi)⟩
          intro j hj
          have he : j = i := by simpa using hj
          simpa [he] using support_mem.mp hi
      have hn1 : firstOrder D a ≠ 1 := by omega
      simp [hn1, hOr]

private theorem diagonalShift_zero {n : ℕ} (a : Box n) : diagonalShift a 0 = a := by
  ext i
  simp [diagonalShift]

private theorem translate_mono {n : ℕ} (a : Box n) {s t : ℕ} (h : s ≤ t) :
    diagonalShift a s ≤ diagonalShift a t := by intro i; exact Nat.add_le_add_left h _

private theorem base_le_raise {n : ℕ} (a : Box n) (S : Finset (Fin n)) :
    a ≤ raise a S := by intro i; exact Nat.le_add_right ..

private theorem raise_le_translate {n : ℕ} (a : Box n) (t : ℕ) (S : Finset (Fin n)) :
    raise (diagonalShift a t) S ≤ diagonalShift a (t + 1) := by
  intro i
  by_cases hi : i ∈ S <;> simp [raise, diagonalShift, hi, Nat.add_assoc]

private theorem lower_translate {n : ℕ} (a : Box n) (t : ℕ) (i : Fin n) :
    lower (diagonalShift a (t + 1)) {i} =
      raise (diagonalShift a t) (Finset.univ.erase i) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [lower, raise, diagonalShift]
  · simp [lower, raise, diagonalShift, hj, Nat.add_assoc]

private theorem nextOrder_absent {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} {a : Box n} (hD : IsPartition D) (h : a ∉ D) :
    nextOrder D a = 0 :=
  (nextOrder_bounds hn he hD).2.mpr (Or.inl fun i hi =>
    h (hD hi (base_le_raise a {i})))

private theorem nextOrder_inside {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} (hD : IsPartition D) (a : Box n) (t : ℕ)
    (h : diagonalShift a (t + 1) ∈ D) :
    nextOrder D (diagonalShift a t) = 0 :=
  (nextOrder_bounds hn he hD).2.mpr (Or.inr fun i =>
    hD h (raise_le_translate a t (Finset.univ.erase i)))

private theorem no_addable_after_absent {n : ℕ} (hn : 4 ≤ n)
    {D : Finset (Box n)} (hD : IsPartition D) (a : Box n) (t : ℕ)
    (h : diagonalShift a t ∉ D) : ¬ Addable D (diagonalShift a (t + 1)) := by
  intro ha
  let i : Fin n := ⟨0, by omega⟩
  have hm := ha.2 i (by simp [diagonalShift])
  rw [lower_translate] at hm
  exact h (hD hm (base_le_raise (diagonalShift a t) (Finset.univ.erase i)))

private theorem no_removable_before_inside {n : ℕ} (hn : 4 ≤ n)
    {D : Finset (Box n)} (hD : IsPartition D) (a : Box n) (t : ℕ)
    (h : diagonalShift a (t + 1) ∈ D) : ¬ Removable D (diagonalShift a t) := by
  intro hr
  let i : Fin n := ⟨0, by omega⟩
  exact hr.2 i (hD h (raise_le_translate a t {i}))

private theorem nextOrder_boundary {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {D : Finset (Box n)} (hD : IsPartition D) (a : Box n) (t : ℕ)
    (hm : diagonalShift a t ∈ D) (hk : diagonalShift a (t + 1) ∉ D) :
    nextOrder D (diagonalShift a t) = 0 ↔
      Removable D (diagonalShift a t) ∨ Addable D (diagonalShift a (t + 1)) := by
  rw [(nextOrder_bounds hn he hD).2]
  unfold Removable Addable
  simp only [hm, hk, not_false_eq_true, true_and]
  have hp : ∀ i : Fin n, 0 < diagonalShift a (t + 1) i := fun i => by simp [diagonalShift]
  simp only [hp, forall_const, lower_translate, cube]

private theorem charge_bounds :
    ∀ (n : ℕ), Even n → 4 ≤ n →
      ∀ (D : Finset (Box n)), IsPartition D →
        ∀ (a : Box n), (∃ i, a i = 0) →
          poleOrder D a ≤ 1 ∧
            (poleOrder D a = 1 ↔
             ∃ t : ℕ, Addable D (diagonalShift a t) ∨ Removable D (diagonalShift a t)) := by
  intro n he hn D hD a _
  let M := D.sup (fun b => ∑ i, b i)
  have hm : diagonalShift a (M + 1) ∉ D := by
    intro h
    let i : Fin n := ⟨0, by omega⟩
    have hs : ∑ j, diagonalShift a (M + 1) j ≤ M := Finset.le_sup (f := fun b => ∑ j, b j) h
    have hi : diagonalShift a (M + 1) i ≤ ∑ j, diagonalShift a (M + 1) j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    change a i + (M + 1) ≤ ∑ j, diagonalShift a (M + 1) j at hi
    omega
  let hex : ∃ t : ℕ, diagonalShift a t ∉ D := ⟨M + 1, hm⟩
  let k := Nat.find hex
  have hkmax : k ≤ M + 1 := Nat.find_min' hex hm
  have hkout : diagonalShift a k ∉ D := Nat.find_spec hex
  have hOut : ∀ t, k ≤ t → diagonalShift a t ∉ D := fun t ht h =>
    hkout (hD h (translate_mono a ht))
  have hIn : ∀ t, t < k → diagonalShift a t ∈ D := by
    intro t ht
    by_contra hm'
    have := Nat.find_min' hex hm'
    omega
  have hBase := baseOrder_bounds hn (a := a) hD
  by_cases hk0 : k = 0
  · have hEmpty (t : ℕ) : diagonalShift a t ∉ D := hOut t (by omega)
    have hEmpty0 : a ∉ D := by simpa only [diagonalShift_zero] using hEmpty 0
    have hSum : ∑ t ∈ range (M+1), nextOrder D (diagonalShift a t) = 0 :=
      sum_eq_zero fun t _ => nextOrder_absent hn he hD (hEmpty t)
    have hPole : poleOrder D a = (if a = 0 then 1 else 0 : ℤ) + firstOrder D a := by
      unfold poleOrder
      rw [show D.sup (fun b => ∑ i, b i) = M from rfl, hSum, add_zero]
    rw [hPole]
    refine ⟨hBase.1, hBase.2.trans ?_⟩
    constructor
    · rintro (ha | ha)
      · exact (hEmpty0 ha).elim
      · exact ⟨0, Or.inl (by simpa only [diagonalShift_zero] using ha)⟩
    · rintro ⟨t, ha | ha⟩
      · cases t with
        | zero => exact Or.inr (by simpa only [diagonalShift_zero] using ha)
        | succ t => exact (no_addable_after_absent hn hD a t (hEmpty t) ha).elim
      · exact (hEmpty t ha.1).elim
  · let p := k - 1
    have hk : k = p + 1 := by dsimp [p]; omega
    have hPrev : diagonalShift a p ∈ D := hIn p (by omega)
    have ha : a ∈ D := by simpa only [diagonalShift_zero] using hIn 0 (by omega)
    have hSum : ∑ t ∈ range (M+1), nextOrder D (diagonalShift a t) =
        nextOrder D (diagonalShift a p) := by
      apply sum_eq_single p
      · intro t _ hne
        by_cases ht : t < p
        · exact nextOrder_inside hn he hD a t (hIn (t+1) (by omega))
        · exact nextOrder_absent hn he hD (hOut t (by omega))
      · intro h
        exact (h (mem_range.mpr (by omega))).elim
    have hPole : poleOrder D a = 1 + nextOrder D (diagonalShift a p) := by
      unfold poleOrder
      rw [show D.sup (fun b => ∑ i, b i) = M from rfl, hSum, hBase.2.mpr (Or.inl ha)]
    rw [hPole]
    have hW := (nextOrder_bounds hn he (a := diagonalShift a p) hD).1
    refine ⟨by omega, ?_⟩
    have hEq : (1 + nextOrder D (diagonalShift a p) = 1) ↔
        nextOrder D (diagonalShift a p) = 0 := by omega
    rw [hEq, nextOrder_boundary hn he hD a p hPrev (hOut (p + 1) (by omega))]
    constructor
    · rintro (hr | ha')
      · exact ⟨p, Or.inr hr⟩
      · exact ⟨p+1, Or.inl ha'⟩
    · rintro ⟨t, hab | hr⟩
      · have htk : k ≤ t := Nat.le_of_not_gt fun h => hab.1 (hIn t h)
        have hkt : t ≤ k := by
          by_contra! ht
          obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact no_addable_after_absent hn hD a u (hOut u (by omega)) hab
        have ht : t = p + 1 := by omega
        exact Or.inr (ht ▸ hab)
      · have htk : t < k := Nat.lt_of_not_ge fun h => hOut t h hr.1
        have hpt : p ≤ t := by
          by_contra! ht
          exact no_removable_before_inside hn hD a t (hIn (t+1) (by omega)) hr
        have ht : t = p := by omega
        exact Or.inl (ht ▸ hr)

end OMA.ChargePartitionProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24343.main :=
  OMA.ChargePartitionProof.charge_bounds
