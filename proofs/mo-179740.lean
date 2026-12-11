import OMAStatements.S_mo_179740

namespace OMA.P_mo_179740

open OMA.S_mo_179740

/-! ### Section 1: Distributive `Finset.sup` Helpers and Factor-Splitting Isomorphism -/

private lemma inf_finset_sup {L : Type} [DistribLattice L] [BoundedOrder L] {α : Type}
    (s : Finset α) (x : L) (f : α → L) :
    x ⊓ s.sup f = s.sup (fun i => x ⊓ f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sup_cons, inf_sup_left, ih]

private lemma finset_sup_inf {L : Type} [DistribLattice L] [BoundedOrder L] {α : Type}
    (s : Finset α) (f : α → L) (x : L) :
    s.sup f ⊓ x = s.sup (fun i => f i ⊓ x) := by
  rw [inf_comm, inf_finset_sup]
  refine Finset.sup_congr rfl fun i _ => inf_comm x (f i)

private lemma distrib_factor_splitting {L : Type} [DistribLattice L] [BoundedOrder L]
    {k : ℕ} (c : Fin k → L) (hc : IsOrthogonalDecomp c) :
    (∀ x : L, Finset.univ.sup (fun i => x ⊓ c i) = x) ∧
    (∀ y : Fin k → L, (∀ i, y i ≤ c i) →
      ∀ j, (Finset.univ.sup y) ⊓ c j = y j) := by
  constructor
  · intro x
    rw [← inf_finset_sup, hc.1, inf_top_eq]
  · intro y hy j
    rw [finset_sup_inf]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        exact inf_le_left
      · have hle : y i ⊓ c j ≤ c i ⊓ c j := inf_le_inf_right (c j) (hy i)
        rw [hc.2 i j hij] at hle
        exact le_trans hle bot_le
    · have hle : y j ⊓ c j ≤ Finset.univ.sup (fun i => y i ⊓ c j) :=
        Finset.le_sup (f := fun i => y i ⊓ c j) (Finset.mem_univ j)
      rwa [inf_eq_left.mpr (hy j)] at hle

/-! ### Section 2: Existence and Permutation-Uniqueness of Factor-Indecomposable Decompositions -/

private def lowerSet {L : Type} [Lattice L] [Fintype L] [DecidableEq L] (x : L) : Finset L :=
  Finset.univ.filter (fun y : L => y ⊓ x = y)

private lemma mem_lowerSet {L : Type} [Lattice L] [Fintype L] [DecidableEq L] {x y : L} :
    y ∈ lowerSet x ↔ y ≤ x := by
  simp [lowerSet, inf_eq_left]

private lemma lower_card_lt_of_lt {L : Type} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] {a b : L} (hab : a < b) :
    (lowerSet a).card < (lowerSet b).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, mem_lowerSet.mpr (le_refl b), ?_⟩
    intro hb
    exact (lt_iff_le_not_ge.mp hab).2 (mem_lowerSet.mp hb)
  · intro y hy
    exact mem_lowerSet.mpr (le_trans (mem_lowerSet.mp hy) (lt_iff_le_not_ge.mp hab).1)

private lemma factor_decomp_finset_exists {L : Type} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] :
    ∀ (n : ℕ) (x : L),
      (lowerSet x).card = n →
      S_mo_179740.IsComplemented x →
      ∃ S : Finset L,
        S.sup id = x ∧
        (∀ a ∈ S, S_mo_179740.IsComplemented a ∧ IsFactorIndecomposable a) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ⊓ b = ⊥) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard hcomp
    by_cases hxbot : x = ⊥
    · refine ⟨∅, ?_, ?_, ?_⟩
      · simp [hxbot]
      · intro a ha
        exact absurd ha (Finset.notMem_empty a)
      · intro a ha
        exact absurd ha (Finset.notMem_empty a)
    · by_cases hindec : IsFactorIndecomposable x
      · refine ⟨{x}, ?_, ?_, ?_⟩
        · simp
        · intro a ha
          rw [Finset.mem_singleton.mp ha]
          exact ⟨hcomp, hindec⟩
        · intro a ha b hb hab
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd rfl hab
      · have hsplit : ∃ b c : L, b ⊔ c = x ∧ b ⊓ c = ⊥ ∧ b ≠ ⊥ ∧ c ≠ ⊥ := by
          classical
          by_contra hno
          apply hindec
          refine ⟨hxbot, fun b c hbc hinf => ?_⟩
          by_contra hne
          have hb : b ≠ ⊥ := fun hb0 => hne (Or.inl hb0)
          have hc : c ≠ ⊥ := fun hc0 => hne (Or.inr hc0)
          exact hno ⟨b, c, hbc, hinf, hb, hc⟩
        rcases hsplit with ⟨b, c, hsup, hinf, hb0, hc0⟩
        rcases hcomp with ⟨x', hxinf, hxsup⟩
        have hbx : b ≤ x := hsup ▸ le_sup_left
        have hcx : c ≤ x := hsup ▸ le_sup_right
        have hb_lt : b < x := by
          refine lt_iff_le_not_ge.mpr ⟨hbx, fun hxb => ?_⟩
          have hc_le : c ≤ b := le_trans hcx hxb
          have hc_bot : c ≤ ⊥ := by
            rw [← hinf]
            exact le_inf hc_le (le_refl c)
          exact hc0 (le_antisymm hc_bot bot_le)
        have hc_lt : c < x := by
          refine lt_iff_le_not_ge.mpr ⟨hcx, fun hxc => ?_⟩
          have hb_le : b ≤ c := le_trans hbx hxc
          have hb_bot : b ≤ ⊥ := by
            rw [← hinf]
            exact le_inf (le_refl b) hb_le
          exact hb0 (le_antisymm hb_bot bot_le)
        have hb_comp : S_mo_179740.IsComplemented b := by
          refine ⟨c ⊔ x', ?_, ?_⟩
          · rw [inf_sup_left, hinf, bot_sup_eq]
            have hle : b ⊓ x' ≤ x ⊓ x' := inf_le_inf_right x' hbx
            rw [hxinf] at hle
            exact le_antisymm hle bot_le
          · rw [← sup_assoc, hsup, hxsup]
        have hc_comp : S_mo_179740.IsComplemented c := by
          refine ⟨b ⊔ x', ?_, ?_⟩
          · rw [inf_sup_left, inf_comm c b, hinf, bot_sup_eq]
            have hle : c ⊓ x' ≤ x ⊓ x' := inf_le_inf_right x' hcx
            rw [hxinf] at hle
            exact le_antisymm hle bot_le
          · rw [← sup_assoc, sup_comm c b, hsup, hxsup]
        have hb_card : (lowerSet b).card < n := by
          rw [← hcard]
          exact lower_card_lt_of_lt hb_lt
        have hc_card : (lowerSet c).card < n := by
          rw [← hcard]
          exact lower_card_lt_of_lt hc_lt
        rcases ih _ hb_card b rfl hb_comp with ⟨Sb, hSb_sup, hSb_ind, hSb_orth⟩
        rcases ih _ hc_card c rfl hc_comp with ⟨Sc, hSc_sup, hSc_ind, hSc_orth⟩
        refine ⟨Sb ∪ Sc, ?_, ?_, ?_⟩
        · rw [Finset.sup_union, hSb_sup, hSc_sup, hsup]
        · intro a ha
          rcases Finset.mem_union.mp ha with ha' | ha'
          · exact hSb_ind a ha'
          · exact hSc_ind a ha'
        · intro u hu v hv huv
          rcases Finset.mem_union.mp hu with hu' | hu' <;>
            rcases Finset.mem_union.mp hv with hv' | hv'
          · exact hSb_orth u hu' v hv' huv
          · have hub : u ≤ b := hSb_sup ▸ Finset.le_sup (f := id) hu'
            have hvc : v ≤ c := hSc_sup ▸ Finset.le_sup (f := id) hv'
            have hle : u ⊓ v ≤ b ⊓ c := inf_le_inf hub hvc
            rw [hinf] at hle
            exact le_antisymm hle bot_le
          · have huc : u ≤ c := hSc_sup ▸ Finset.le_sup (f := id) hu'
            have hvb : v ≤ b := hSb_sup ▸ Finset.le_sup (f := id) hv'
            have hle : u ⊓ v ≤ c ⊓ b := inf_le_inf huc hvb
            rw [inf_comm c b, hinf] at hle
            exact le_antisymm hle bot_le
          · exact hSc_orth u hu' v hv' huv

private lemma factor_decomp_exists {L : Type} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] :
    ∃ (k : ℕ) (a : Fin k → L),
      IsOrthogonalDecomp a ∧
      ∀ i, S_mo_179740.IsComplemented (a i) ∧ IsFactorIndecomposable (a i) := by
  have htop_comp : S_mo_179740.IsComplemented (⊤ : L) := ⟨⊥, inf_bot_eq ⊤, top_sup_eq ⊥⟩
  rcases factor_decomp_finset_exists (lowerSet (⊤ : L)).card
    ⊤ rfl htop_comp with ⟨S, hS_sup, hS_ind, hS_orth⟩
  let l : List L := S.toList
  let a : Fin l.length → L := fun i => l.get i
  have hmem_l : ∀ i : Fin l.length, a i ∈ S := fun i =>
    Finset.mem_toList.mp (List.get_mem l i)
  refine ⟨l.length, a, ⟨?_, ?_⟩, ?_⟩
  · apply le_antisymm le_top
    rw [← hS_sup]
    refine Finset.sup_le fun x hx => ?_
    rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hx) with ⟨i, hi⟩
    rw [← hi]
    exact Finset.le_sup (f := a) (Finset.mem_univ i)
  · intro i j hij
    have hne : a i ≠ a j := by
      intro heq
      exact hij ((List.nodup_iff_injective_get.mp S.nodup_toList) heq)
    exact hS_orth (a i) (hmem_l i) (a j) (hmem_l j) hne
  · intro i
    exact hS_ind (a i) (hmem_l i)

private lemma factor_indec_le_some_orth {L : Type} [DistribLattice L] [BoundedOrder L]
    {m : ℕ} {x : L} {b : Fin m → L}
    (hx : IsFactorIndecomposable x)
    (hb : IsOrthogonalDecomp b) :
    ∃ j : Fin m, x ≤ b j := by
  have haux : ∀ (S : Finset (Fin m)),
      S.sup (fun j => x ⊓ b j) = x → ∃ j ∈ S, x ⊓ b j = x := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro h
      exfalso
      exact hx.1 h.symm
    | cons j s hj ih =>
      intro hsup
      rw [Finset.sup_cons] at hsup
      have hinf : (x ⊓ b j) ⊓ s.sup (fun j' => x ⊓ b j') = ⊥ := by
        rw [inf_finset_sup]
        apply le_antisymm _ bot_le
        refine Finset.sup_le fun j' hj' => ?_
        have hne : j ≠ j' := fun heq => hj (heq ▸ hj')
        have hle : (x ⊓ b j) ⊓ (x ⊓ b j') ≤ b j ⊓ b j' :=
          inf_le_inf inf_le_right inf_le_right
        rw [hb.2 j j' hne] at hle
        exact hle
      rcases hx.2 (x ⊓ b j) (s.sup (fun j' => x ⊓ b j')) hsup hinf with h1 | h2
      · rw [h1, bot_sup_eq] at hsup
        rcases ih hsup with ⟨j', hj', heq⟩
        exact ⟨j', Finset.mem_cons_of_mem hj', heq⟩
      · rw [h2, sup_bot_eq] at hsup
        exact ⟨j, Finset.mem_cons_self j s, hsup⟩
  have huniv : Finset.univ.sup (fun j => x ⊓ b j) = x := by
    rw [← inf_finset_sup, hb.1, inf_top_eq]
  rcases haux Finset.univ huniv with ⟨j, _, heq⟩
  exact ⟨j, inf_eq_left.mp heq⟩

private lemma factor_decomp_unique {L : Type} [DistribLattice L] [BoundedOrder L]
    {k m : ℕ} (a : Fin k → L) (b : Fin m → L)
    (ha : IsOrthogonalDecomp a) (ha_ind : ∀ i, IsFactorIndecomposable (a i))
    (hb : IsOrthogonalDecomp b) (hb_ind : ∀ j, IsFactorIndecomposable (b j)) :
    ∃ e : Fin k ≃ Fin m, ∀ i, b (e i) = a i := by
  classical
  have hmatch_ab : ∀ i : Fin k, ∃ j : Fin m, b j = a i := by
    intro i
    rcases factor_indec_le_some_orth (ha_ind i) hb with ⟨j, hij⟩
    rcases factor_indec_le_some_orth (hb_ind j) ha with ⟨i', hji'⟩
    have hii' : i = i' := by
      by_contra hne
      have hle : a i ≤ a i ⊓ a i' := le_inf (le_refl (a i)) (le_trans hij hji')
      rw [ha.2 i i' hne] at hle
      exact (ha_ind i).1 (le_antisymm hle bot_le)
    subst hii'
    exact ⟨j, le_antisymm hji' hij⟩
  have hmatch_ba : ∀ j : Fin m, ∃ i : Fin k, a i = b j := by
    intro j
    rcases factor_indec_le_some_orth (hb_ind j) ha with ⟨i, hji⟩
    rcases factor_indec_le_some_orth (ha_ind i) hb with ⟨j', hij'⟩
    have hjj' : j = j' := by
      by_contra hne
      have hle : b j ≤ b j ⊓ b j' := le_inf (le_refl (b j)) (le_trans hji hij')
      rw [hb.2 j j' hne] at hle
      exact (hb_ind j).1 (le_antisymm hle bot_le)
    subst hjj'
    exact ⟨i, le_antisymm hij' hji⟩
  let toFun : Fin k → Fin m := fun i => Classical.choose (hmatch_ab i)
  let invFun : Fin m → Fin k := fun j => Classical.choose (hmatch_ba j)
  have hto : ∀ i, b (toFun i) = a i := fun i => Classical.choose_spec (hmatch_ab i)
  have hinv : ∀ j, a (invFun j) = b j := fun j => Classical.choose_spec (hmatch_ba j)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, hto⟩
  · intro i
    have heq : a (invFun (toFun i)) = a i := (hinv (toFun i)).trans (hto i)
    by_contra hne
    have hbot : a i = ⊥ := by
      have h := ha.2 (invFun (toFun i)) i hne
      rw [heq, inf_idem] at h
      exact h
    exact (ha_ind i).1 hbot
  · intro j
    have heq : b (toFun (invFun j)) = b j := (hto (invFun j)).trans (hinv j)
    by_contra hne
    have hbot : b j = ⊥ := by
      have h := hb.2 (toFun (invFun j)) j hne
      rw [heq, inf_idem] at h
      exact h
    exact (hb_ind j).1 hbot

/-! ### Section 3: Birkhoff Uniqueness of Irredundant Join-Irreducible Decompositions -/

private lemma joinIrred_le_finset_sup {L : Type} [DistribLattice L] [BoundedOrder L]
    {a : L} (ha : IsJoinIrred a) :
    ∀ (S : Finset L), a ≤ S.sup id → ∃ b ∈ S, a ≤ b := by
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    intro h
    exfalso
    exact ha.1 (le_antisymm h bot_le)
  | cons b s hb ih =>
    intro hle
    rw [Finset.sup_cons] at hle
    have heq : (a ⊓ b) ⊔ (a ⊓ s.sup id) = a := by
      rw [← inf_sup_left]
      exact inf_eq_left.mpr hle
    rcases ha.2 (a ⊓ b) (a ⊓ s.sup id) heq with h1 | h2
    · exact ⟨b, Finset.mem_cons_self b s, inf_eq_left.mp h1.symm⟩
    · rcases ih (inf_eq_left.mp h2.symm) with ⟨c, hc, hac⟩
      exact ⟨c, Finset.mem_cons_of_mem hc, hac⟩

private lemma join_irred_finset_exists {L : Type} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] :
    ∀ (n : ℕ) (x : L),
      (lowerSet x).card = n →
      ∃ S : Finset L, (∀ a ∈ S, IsJoinIrred a) ∧ S.sup id = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard
    by_cases hxbot : x = ⊥
    · refine ⟨∅, ?_, ?_⟩
      · intro a ha
        exact absurd ha (Finset.notMem_empty a)
      · simp [hxbot]
    · by_cases hirr : IsJoinIrred x
      · refine ⟨{x}, ?_, by simp⟩
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact hirr
      · have hsplit : ∃ b c : L, b ⊔ c = x ∧ b ≠ x ∧ c ≠ x := by
          classical
          by_contra hno
          apply hirr
          refine ⟨hxbot, fun b c hbc => ?_⟩
          by_contra hne
          have hb : b ≠ x := fun h => hne (Or.inl h.symm)
          have hc : c ≠ x := fun h => hne (Or.inr h.symm)
          exact hno ⟨b, c, hbc, hb, hc⟩
        rcases hsplit with ⟨b, c, hsup, hbx, hcx⟩
        have hb_lt : b < x := lt_of_le_of_ne (hsup ▸ le_sup_left) hbx
        have hc_lt : c < x := lt_of_le_of_ne (hsup ▸ le_sup_right) hcx
        have hb_card : (lowerSet b).card < n := by
          rw [← hcard]
          exact lower_card_lt_of_lt hb_lt
        have hc_card : (lowerSet c).card < n := by
          rw [← hcard]
          exact lower_card_lt_of_lt hc_lt
        rcases ih _ hb_card b rfl with ⟨Sb, hSb_irr, hSb_sup⟩
        rcases ih _ hc_card c rfl with ⟨Sc, hSc_irr, hSc_sup⟩
        refine ⟨Sb ∪ Sc, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_union.mp ha with ha' | ha'
          · exact hSb_irr a ha'
          · exact hSc_irr a ha'
        · rw [Finset.sup_union, hSb_sup, hSc_sup, hsup]

private lemma trim_to_irred {L : Type} [Lattice L] [BoundedOrder L] [DecidableEq L]
    (x : L) :
    ∀ (m : ℕ) (S : Finset L),
      S.card = m → (∀ a ∈ S, IsJoinIrred a) → S.sup id = x →
      ∃ T : Finset L, IsIrredJoinDecomp x T := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hS_irr hS_sup
    by_cases hirred : ∀ a ∈ S, (S.erase a).sup id ≠ x
    · exact ⟨S, hS_irr, hS_sup, hirred⟩
    · have hex : ∃ a ∈ S, (S.erase a).sup id = x := by
        classical
        by_contra hno
        apply hirred
        intro a ha heq
        exact hno ⟨a, ha, heq⟩
      rcases hex with ⟨a, ha, herase_sup⟩
      have hcard_lt : (S.erase a).card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem ha
      refine ih _ hcard_lt (S.erase a) rfl ?_ herase_sup
      intro b hb
      exact hS_irr b (Finset.mem_of_mem_erase hb)

private lemma irredJoinDecomp_exists {L : Type} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] (x : L) :
    ∃ S : Finset L, IsIrredJoinDecomp x S := by
  rcases join_irred_finset_exists (lowerSet x).card x rfl with ⟨S, hS_irr, hS_sup⟩
  exact trim_to_irred x S.card S rfl hS_irr hS_sup

private lemma irredJoinDecomp_subset {L : Type} [DistribLattice L] [BoundedOrder L]
    [DecidableEq L] {x : L} {S T : Finset L}
    (hS : IsIrredJoinDecomp x S) (hT : IsIrredJoinDecomp x T) :
    S ⊆ T := by
  intro a ha
  have ha_le : a ≤ T.sup id := by
    rw [hT.2.1, ← hS.2.1]
    exact Finset.le_sup (f := id) ha
  rcases joinIrred_le_finset_sup (hS.1 a ha) T ha_le with ⟨b, hbT, hab⟩
  have hb_le : b ≤ S.sup id := by
    rw [hS.2.1, ← hT.2.1]
    exact Finset.le_sup (f := id) hbT
  rcases joinIrred_le_finset_sup (hT.1 b hbT) S hb_le with ⟨a', ha'S, hba'⟩
  have haa' : a = a' := by
    by_contra hne
    have ha'_mem : a' ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, ha'S⟩
    have herase_eq : (S.erase a).sup id = x := by
      apply le_antisymm
      · rw [← hS.2.1]
        exact Finset.sup_mono (Finset.erase_subset a S)
      · rw [← hS.2.1]
        refine Finset.sup_le fun u hu => ?_
        by_cases hua : u = a
        · subst hua
          exact le_trans (le_trans hab hba') (Finset.le_sup (f := id) ha'_mem)
        · exact Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨hua, hu⟩)
    exact hS.2.2 a ha herase_eq
  subst haa'
  have : a = b := le_antisymm hab hba'
  rwa [this]

private lemma irredJoinDecomp_unique {L : Type} [DistribLattice L] [BoundedOrder L]
    [DecidableEq L] {x : L} {S T : Finset L}
    (hS : IsIrredJoinDecomp x S) (hT : IsIrredJoinDecomp x T) :
    S = T :=
  Finset.Subset.antisymm (irredJoinDecomp_subset hS hT) (irredJoinDecomp_subset hT hS)

/-! ### Section 4: Modular Non-Distributive Counterexample `DiamondM3` -/

private lemma diamondM3_modular : IsModularLattice DiamondM3 := by
  intro a b c h
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact False.elim h

private lemma diamondM3_not_distrib :
    DiamondM3.e1 ⊓ (DiamondM3.e2 ⊔ DiamondM3.e3) ≠
      (DiamondM3.e1 ⊓ DiamondM3.e2) ⊔ (DiamondM3.e1 ⊓ DiamondM3.e3) := by
  decide

private lemma diamondM3_e_props (x : DiamondM3)
    (hx : x = .e1 ∨ x = .e2 ∨ x = .e3) :
    S_mo_179740.IsComplemented x ∧ IsFactorIndecomposable x := by
  rcases hx with rfl | rfl | rfl
  · refine ⟨⟨.e2, rfl, rfl⟩, by decide, fun b c hsup hinf => ?_⟩
    cases b <;> cases c <;>
      first | exact Or.inl rfl | exact Or.inr rfl
            | exact absurd hsup (by decide) | exact absurd hinf (by decide)
  · refine ⟨⟨.e1, rfl, rfl⟩, by decide, fun b c hsup hinf => ?_⟩
    cases b <;> cases c <;>
      first | exact Or.inl rfl | exact Or.inr rfl
            | exact absurd hsup (by decide) | exact absurd hinf (by decide)
  · refine ⟨⟨.e1, rfl, rfl⟩, by decide, fun b c hsup hinf => ?_⟩
    cases b <;> cases c <;>
      first | exact Or.inl rfl | exact Or.inr rfl
            | exact absurd hsup (by decide) | exact absurd hinf (by decide)

private lemma diamondM3_non_unique_decomp :
    ∃ a b : Fin 2 → DiamondM3,
      IsOrthogonalDecomp a ∧
        (∀ i, S_mo_179740.IsComplemented (a i) ∧ IsFactorIndecomposable (a i)) ∧
      IsOrthogonalDecomp b ∧
        (∀ j, S_mo_179740.IsComplemented (b j) ∧ IsFactorIndecomposable (b j)) ∧
      ¬ ∃ e : Fin 2 ≃ Fin 2, ∀ i, b (e i) = a i := by
  let a : Fin 2 → DiamondM3 := fun i => if i = 0 then .e1 else .e2
  let b : Fin 2 → DiamondM3 := fun i => if i = 0 then .e1 else .e3
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [huniv]
      simp [Finset.sup_insert, Finset.sup_singleton, a]
      rfl
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  · intro i
    match i with
    | ⟨0, _⟩ => exact diamondM3_e_props .e1 (Or.inl rfl)
    | ⟨1, _⟩ => exact diamondM3_e_props .e2 (Or.inr (Or.inl rfl))
  · refine ⟨?_, ?_⟩
    · rw [huniv]
      simp [Finset.sup_insert, Finset.sup_singleton, b]
      rfl
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  · intro j
    match j with
    | ⟨0, _⟩ => exact diamondM3_e_props .e1 (Or.inl rfl)
    | ⟨1, _⟩ => exact diamondM3_e_props .e3 (Or.inr (Or.inr rfl))
  · rintro ⟨e, he⟩
    have h1 : b (e 1) = DiamondM3.e2 := he 1
    have he1 : e 1 = 0 ∨ e 1 = 1 := by
      have hlt := (e 1).isLt
      rcases (by omega : (e 1).val = 0 ∨ (e 1).val = 1) with h0 | h0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h0)
    rcases he1 with h | h
    · rw [h] at h1
      exact absurd h1 (by decide)
    · rw [h] at h1
      exact absurd h1 (by decide)

end OMA.P_mo_179740

open OMA.S_mo_179740 OMA.P_mo_179740

theorem OMA.solution : type_of% @OMA.S_mo_179740.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ k c hc
    exact distrib_factor_splitting c hc
  · intro L _ _ _ _
    exact ⟨factor_decomp_exists, fun a b ha hai hb hbi =>
      factor_decomp_unique a b ha hai hb hbi⟩
  · intro L _ _ _ _ x
    exact ⟨irredJoinDecomp_exists x, fun S T hS hT =>
      irredJoinDecomp_unique hS hT⟩
  · exact ⟨diamondM3_modular, diamondM3_not_distrib, diamondM3_non_unique_decomp⟩
