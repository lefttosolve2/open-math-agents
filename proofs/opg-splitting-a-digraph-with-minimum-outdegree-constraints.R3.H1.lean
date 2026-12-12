import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3

namespace ThomassenSplit

open Classical

private noncomputable def outNbrs {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => D.Adj v w)

private theorem mem_outNbrs {V : Type*} [Fintype V] {D : Digraph V} {v w : V} :
    w ∈ outNbrs D v ↔ D.Adj v w := by
  simp [outNbrs]

private noncomputable def inNbrs {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.Adj u v)

private theorem card_subtype_ne_lt {V : Type*} [Fintype V] (v0 : V) :
    Fintype.card {x : V // x ≠ v0} < Fintype.card V := by
  have heq : (Finset.univ : Finset {x : V // x ≠ v0}).card = (Finset.univ.erase v0).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y _; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro x hx
      obtain ⟨hxne, _⟩ := Finset.mem_erase.mp hx
      exact ⟨⟨x, hxne⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, heq, ← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ v0)

private def IsGoodSplit {V : Type*} (D : Digraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ (∃ x : V, x ∉ A) ∧
    (∀ v ∈ A, ∃ w ∈ A, D.Adj v w) ∧
    (∀ v : V, v ∉ A → ∃ w : V, w ∉ A ∧ D.Adj v w)

private theorem isGoodSplit_of_compl {V : Type*} [Fintype V] {D : Digraph V} {A B : Finset V}
    (hBeq : B = Aᶜ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAd : ∀ v ∈ A, ∃ w ∈ A, D.Adj v w) (hBd : ∀ v ∈ B, ∃ w ∈ B, D.Adj v w) :
    IsGoodSplit D A := by
  obtain ⟨x, hx⟩ := hB
  refine ⟨hA, ⟨x, Finset.mem_compl.mp (hBeq ▸ hx)⟩, hAd, ?_⟩
  intro v hv
  obtain ⟨w, hw, hvw⟩ := hBd v (hBeq ▸ Finset.mem_compl.mpr hv)
  exact ⟨w, Finset.mem_compl.mp (hBeq ▸ hw), hvw⟩

private theorem extend_disjoint {V : Type*} [Fintype V] (D : Digraph V)
    (hmin : ∀ v : V, ∃ w : V, D.Adj v w) :
    ∀ k : ℕ, ∀ A B : Finset V,
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ v ∈ A, ∃ w ∈ A, D.Adj v w) →
      (∀ v ∈ B, ∃ w ∈ B, D.Adj v w) →
      (A ∪ B)ᶜ.card ≤ k →
      ∃ S : Finset V, IsGoodSplit D S := by
  intro k
  induction k with
  | zero =>
    intro A B hdisj hA hB hAd hBd hrem
    have hrem0 : (A ∪ B)ᶜ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    have hBeq : B = Aᶜ := by
      ext x
      rw [Finset.mem_compl]
      constructor
      · intro hxB hxA
        exact Finset.disjoint_left.mp hdisj hxA hxB
      · intro hxA
        by_contra hxB
        have hxmem : x ∈ (A ∪ B)ᶜ := by simp [hxA, hxB]
        rw [hrem0] at hxmem
        exact Finset.notMem_empty x hxmem
    exact ⟨A, isGoodSplit_of_compl hBeq hA hB hAd hBd⟩
  | succ k ih =>
    intro A B hdisj hA hB hAd hBd hrem
    set R := (A ∪ B)ᶜ
    by_cases hR : R.Nonempty
    · by_cases hRA : ∃ v ∈ R, ∃ w ∈ A, D.Adj v w
      · obtain ⟨v, hvR, w, hwA, hvw⟩ := hRA
        have hvA : v ∉ A := by
          intro h; exact (Finset.mem_compl.mp hvR) (Finset.mem_union_left B h)
        have hvB : v ∉ B := by
          intro h; exact (Finset.mem_compl.mp hvR) (Finset.mem_union_right A h)
        have hdisj' : Disjoint (insert v A) B := Finset.disjoint_insert_left.mpr ⟨hvB, hdisj⟩
        have hAd' : ∀ x ∈ insert v A, ∃ y ∈ insert v A, D.Adj x y := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact ⟨w, Finset.mem_insert_of_mem hwA, hvw⟩
          · obtain ⟨y, hyA, hxy⟩ := hAd x hxA
            exact ⟨y, Finset.mem_insert_of_mem hyA, hxy⟩
        have hR' : (insert v A ∪ B)ᶜ = R.erase v := by
          ext x
          simp [R]
        have hcard' : (insert v A ∪ B)ᶜ.card ≤ k := by
          rw [hR', Finset.card_erase_of_mem hvR]
          omega
        exact ih (insert v A) B hdisj' (Finset.insert_nonempty v A) hB hAd' hBd hcard'
      · by_cases hRB : ∃ v ∈ R, ∃ w ∈ B, D.Adj v w
        · obtain ⟨v, hvR, w, hwB, hvw⟩ := hRB
          have hvA : v ∉ A := by
            intro h; exact (Finset.mem_compl.mp hvR) (Finset.mem_union_left B h)
          have hdisj' : Disjoint A (insert v B) := Finset.disjoint_insert_right.mpr ⟨hvA, hdisj⟩
          have hBd' : ∀ x ∈ insert v B, ∃ y ∈ insert v B, D.Adj x y := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact ⟨w, Finset.mem_insert_of_mem hwB, hvw⟩
            · obtain ⟨y, hyB, hxy⟩ := hBd x hxB
              exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩
          have hR' : (A ∪ insert v B)ᶜ = R.erase v := by
            ext x
            simp [R]
          have hcard' : (A ∪ insert v B)ᶜ.card ≤ k := by
            rw [hR', Finset.card_erase_of_mem hvR]
            omega
          exact ih A (insert v B) hdisj' hA (Finset.insert_nonempty v B) hAd hBd' hcard'
        · push Not at hRA hRB
          have hAR_eq : B = (A ∪ R)ᶜ := by
            ext x
            have hdj : ¬ (x ∈ A ∧ x ∈ B) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj h1 h2
            simp only [R, Finset.mem_compl, Finset.mem_union]
            tauto
          refine ⟨A ∪ R, isGoodSplit_of_compl hAR_eq (hA.mono Finset.subset_union_left) hB ?_ hBd⟩
          intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxR
          · obtain ⟨w, hwA, hxw⟩ := hAd x hxA
            exact ⟨w, Finset.mem_union_left R hwA, hxw⟩
          · obtain ⟨w, hxw⟩ := hmin x
            have hwR : w ∈ R := by
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (hwA | hwB)
              · exact hRA x hxR w hwA hxw
              · exact hRB x hxR w hwB hxw
            exact ⟨w, Finset.mem_union_right A hwR, hxw⟩
    · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      have hBeq : B = Aᶜ := by
        ext x
        rw [Finset.mem_compl]
        constructor
        · intro hxB hxA
          exact Finset.disjoint_left.mp hdisj hxA hxB
        · intro hxA
          by_contra hxB
          have hxmem : x ∈ R := by simp [R, hxA, hxB]
          rw [hR0] at hxmem
          exact Finset.notMem_empty x hxmem
      exact ⟨A, isGoodSplit_of_compl hBeq hA hB hAd hBd⟩

private theorem sum_inNbrs_eq_sum_outNbrs {V : Type*} [Fintype V] (D : Digraph V) :
    ∑ v : V, (inNbrs D v).card = ∑ u : V, (outNbrs D u).card := by
  simp only [inNbrs, outNbrs, Finset.card_filter]
  exact Finset.sum_comm

private theorem inNbrs_cycle_of_dominated {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v)
    (hno2 : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (hdom : ∀ u v, D.Adj u v → ∃ w, D.Adj w u ∧ D.Adj w v)
    {v : V} (hne : (inNbrs D v).Nonempty) :
    3 ≤ (inNbrs D v).card ∧
      ((inNbrs D v).card = 3 → ∀ x ∈ inNbrs D v, ∃ y ∈ inNbrs D v, D.Adj x y) := by
  have hin : ∀ u ∈ inNbrs D v, ∃ w ∈ inNbrs D v, D.Adj w u := by
    intro u hu
    have huv : D.Adj u v := (Finset.mem_filter.mp hu).2
    obtain ⟨w, hwu, hwv⟩ := hdom u v huv
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩, hwu⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc, hca⟩ := hin a ha
  obtain ⟨b, hb, hbc⟩ := hin c hc
  have hca_ne : c ≠ a := fun h => hloop a (h ▸ hca)
  have hbc_ne : b ≠ c := fun h => hloop c (h ▸ hbc)
  have hba_ne : b ≠ a := fun h => hno2 c a hca (h ▸ hbc)
  have hsub : ({a, b, c} : Finset V) ⊆ inNbrs D v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc_ne]
    · simp [hba_ne.symm, hca_ne.symm]
  have hge3 : 3 ≤ (inNbrs D v).card := hcard3 ▸ Finset.card_le_card hsub
  refine ⟨hge3, fun heq3 => ?_⟩
  have hEq : ({a, b, c} : Finset V) = inNbrs D v :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨w, hw, hwb⟩ := hin b hb
  rw [← hEq] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  have hab : D.Adj a b := by
    rcases hw with hwa | hwb' | hwc
    · exact hwa ▸ hwb
    · exact (hloop b (hwb' ▸ hwb)).elim
    · exact (hno2 b c hbc (hwc ▸ hwb)).elim
  intro x hx
  rw [← hEq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨b, hb, hab⟩
  · exact ⟨c, hc, hbc⟩
  · exact ⟨a, ha, hca⟩

private theorem thomassen_split :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (D : Digraph V),
        (∀ v, ¬ D.Adj v v) →
        (∀ v, 3 ≤ (outNbrs D v).card) →
        ∃ A : Finset V, IsGoodSplit D A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_v =>
    intro V _ hne hcardV D hloop hout
    suffices h_edge : ∀ e : ℕ, ∀ (D : Digraph V),
        (∀ v, ¬ D.Adj v v) →
        (∀ v, 3 ≤ (outNbrs D v).card) →
        ∑ v : V, (outNbrs D v).card = e →
        ∃ A : Finset V, IsGoodSplit D A from
      h_edge (∑ v : V, (outNbrs D v).card) D hloop hout rfl
    intro e
    induction e using Nat.strong_induction_on with
    | h e ih_e =>
      intro D hloop hout hedge
      have hmin1 : ∀ v : V, ∃ w : V, D.Adj v w := by
        intro v
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hout v))
        exact ⟨w, (Finset.mem_filter.mp hw).2⟩
      -- Step 1: reduce to 3-out-regular digraphs
      by_cases hgt3 : ∃ u : V, 3 < (outNbrs D u).card
      · obtain ⟨u0, hu0⟩ := hgt3
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (outNbrs D u0).card)
        have hu0w0 : D.Adj u0 w0 := (Finset.mem_filter.mp hw0).2
        let D' : Digraph V := ⟨fun x y => D.Adj x y ∧ ¬ (x = u0 ∧ y = w0)⟩
        have hloop' : ∀ v, ¬ D'.Adj v v := fun v hv => hloop v hv.1
        have hout_eq_other : ∀ v : V, v ≠ u0 → outNbrs D' v = outNbrs D v := by
          intro v hvu
          ext y
          simp [outNbrs, D', hvu]
        have hout_eq_u0 : outNbrs D' u0 = (outNbrs D u0).erase w0 := by
          ext y
          simp only [outNbrs, D', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          tauto
        have hout' : ∀ v, 3 ≤ (outNbrs D' v).card := by
          intro v
          by_cases hvu : v = u0
          · subst hvu
            rw [hout_eq_u0, Finset.card_erase_of_mem hw0]
            omega
          · rw [hout_eq_other v hvu]
            exact hout v
        have hedge' : ∑ v : V, (outNbrs D' v).card < e := by
          rw [← hedge]
          apply Finset.sum_lt_sum
          · intro v _
            by_cases hvu : v = u0
            · subst hvu
              rw [hout_eq_u0]
              exact Finset.card_erase_le
            · rw [hout_eq_other v hvu]
          · refine ⟨u0, Finset.mem_univ u0, ?_⟩
            rw [hout_eq_u0]
            exact Finset.card_erase_lt_of_mem hw0
        obtain ⟨A, hA_ne, hAc_ne, hA_d, hAc_d⟩ :=
          ih_e (∑ v : V, (outNbrs D' v).card) hedge' D' hloop' hout' rfl
        exact ⟨A, hA_ne, hAc_ne,
          fun v hv => let ⟨w, hw, hvw⟩ := hA_d v hv; ⟨w, hw, hvw.1⟩,
          fun v hv => let ⟨w, hw, hvw⟩ := hAc_d v hv; ⟨w, hw, hvw.1⟩⟩
      push Not at hgt3
      have hreg : ∀ v : V, (outNbrs D v).card = 3 := fun v => le_antisymm (hgt3 v) (hout v)
      have hcardV_ge4 : 4 ≤ Fintype.card V := by
        obtain ⟨v0⟩ := hne
        have hsub : insert v0 (outNbrs D v0) ⊆ Finset.univ := Finset.subset_univ _
        have hv0_not : v0 ∉ outNbrs D v0 := by simp [outNbrs, hloop v0]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv0_not, hreg v0, Finset.card_univ] at hle
        exact hle
      -- Step 2: eliminate 2-cycles
      by_cases h2cyc : ∃ u v : V, D.Adj u v ∧ D.Adj v u
      · obtain ⟨u, v, huv, hvu⟩ := h2cyc
        have huv_ne : u ≠ v := fun h => hloop u (h ▸ huv)
        let A : Finset V := {u, v}
        have hA_card : A.card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
        have hAc_ne : Aᶜ.Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_compl, hA_card]
          omega
        obtain ⟨x0, hx0⟩ := hAc_ne
        refine ⟨A, Finset.insert_nonempty u {v}, ⟨x0, Finset.mem_compl.mp hx0⟩, ?_, ?_⟩
        · intro x hx
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨v, by simp [A], huv⟩
          · exact ⟨u, by simp [A], hvu⟩
        · intro x _
          have hsub : outNbrs D x ⊆ (outNbrs D x ∩ A) ∪ (outNbrs D x ∩ Aᶜ) := by
            intro y hy
            by_cases hyA : y ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_compl.mpr hyA⟩)
          have hle1 : (outNbrs D x).card ≤ (outNbrs D x ∩ A).card + (outNbrs D x ∩ Aᶜ).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hle2 : (outNbrs D x ∩ A).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hA_card)
          have hpos : 0 < (outNbrs D x ∩ Aᶜ).card := by
            rw [hreg x] at hle1
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          obtain ⟨hw_out, hw_Ac⟩ := Finset.mem_inter.mp hw
          exact ⟨w, Finset.mem_compl.mp hw_Ac, (Finset.mem_filter.mp hw_out).2⟩
      push Not at h2cyc
      -- Step 3: eliminate vertices of in-degree 0
      by_cases h0in : ∃ v0 : V, ¬ (inNbrs D v0).Nonempty
      · obtain ⟨v0, hv0⟩ := h0in
        have hno_in : ∀ u : V, ¬ D.Adj u v0 := by
          intro u hu
          exact hv0 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        let V' := {x : V // x ≠ v0}
        have hne' : Nonempty V' := by
          obtain ⟨w, hvw⟩ := hmin1 v0
          exact ⟨⟨w, fun h => hloop v0 (h ▸ hvw)⟩⟩
        have hcard' : Fintype.card V' < n := by
          rw [← hcardV]
          exact card_subtype_ne_lt v0
        let D' : Digraph V' := ⟨fun x y => D.Adj x.1 y.1⟩
        have hloop' : ∀ x : V', ¬ D'.Adj x x := fun x => hloop x.1
        have hout' : ∀ x : V', 3 ≤ (outNbrs D' x).card := by
          intro x
          have hcard_eq : (outNbrs D' x).card = (outNbrs D x.1).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
            · intro y hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, (Finset.mem_filter.mp hy).2⟩
            · intro y1 _ y2 _ h; exact Subtype.ext h
            · intro w hw
              have hxw : D.Adj x.1 w := (Finset.mem_filter.mp hw).2
              have hwv0 : w ≠ v0 := fun h => hno_in x.1 (h ▸ hxw)
              exact ⟨⟨w, hwv0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩, rfl⟩
          rw [hcard_eq, hreg x.1]
        obtain ⟨A', hA'_ne, ⟨x'0, hx'0⟩, hA'_d, hA'c_d⟩ :=
          ih_v (Fintype.card V') hcard' V' rfl D' hloop' hout'
        let B' : Finset V' := Finset.univ.filter (fun y => y ∉ A')
        let S1 : Finset V := A'.image Subtype.val
        let S2 : Finset V := B'.image Subtype.val
        have hB'_ne : B'.Nonempty := ⟨x'0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'0⟩⟩
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨a2, ha2, heq⟩ := Finset.mem_image.mp hx2
          have : a1 = a2 := Subtype.ext heq.symm
          subst this
          exact (Finset.mem_filter.mp ha2).2 ha1
        refine extend_disjoint D hmin1 (S1 ∪ S2)ᶜ.card S1 S2 hdisj
          (hA'_ne.image Subtype.val) (hB'_ne.image Subtype.val) ?_ ?_ le_rfl
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, hab⟩ := hA'_d a ha
          exact ⟨b.1, Finset.mem_image_of_mem Subtype.val hb, hab⟩
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, hab⟩ := hA'c_d a (Finset.mem_filter.mp ha).2
          exact ⟨b.1, Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩), hab⟩
      push Not at h0in
      -- Step 4: contract any non-dominated edge u -> v
      by_cases hndom : ∃ u v : V, D.Adj u v ∧ ∀ w : V, ¬ (D.Adj w u ∧ D.Adj w v)
      · obtain ⟨u, v, huv, hnodom⟩ := hndom
        have huv_ne : u ≠ v := fun h => hloop u (h ▸ huv)
        have hvu_not : ¬ D.Adj v u := h2cyc u v huv
        let V' := {x : V // x ≠ v}
        let u' : V' := ⟨u, huv_ne⟩
        have hne' : Nonempty V' := ⟨u'⟩
        have hcard' : Fintype.card V' < n := by
          rw [← hcardV]
          exact card_subtype_ne_lt v
        let D' : Digraph V' :=
          ⟨fun x y => if x = u' then D.Adj v y.1
            else if y = u' then D.Adj x.1 u ∨ D.Adj x.1 v
            else D.Adj x.1 y.1⟩
        have hloop' : ∀ x : V', ¬ D'.Adj x x := by
          intro x
          change ¬ (if x = u' then D.Adj v x.1
            else if x = u' then D.Adj x.1 u ∨ D.Adj x.1 v
            else D.Adj x.1 x.1)
          split_ifs with hxu
          · subst hxu; exact hvu_not
          · exact hloop x.1
        have hout' : ∀ x : V', 3 ≤ (outNbrs D' x).card := by
          intro x
          by_cases hxu : x = u'
          · subst hxu
            have hcard_eq : (outNbrs D' u').card = (outNbrs D v).card := by
              refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
              · intro y hy
                have hadj : D.Adj v y.1 := by
                  have h := mem_outNbrs.mp hy
                  simpa [D'] using h
                exact mem_outNbrs.mpr hadj
              · intro y1 _ y2 _ h; exact Subtype.ext h
              · intro w hw
                have hvw : D.Adj v w := mem_outNbrs.mp hw
                have hwv : w ≠ v := fun h => hloop v (h ▸ hvw)
                exact ⟨⟨w, hwv⟩, mem_outNbrs.mpr (by simpa [D'] using hvw), rfl⟩
            rw [hcard_eq, hreg v]
          · let f : V → V' := fun w => if hw : w = v then u' else ⟨w, hw⟩
            have hinj : Set.InjOn f (outNbrs D x.1) := by
              intro w1 hw1 w2 hw2 heq
              have h1 : D.Adj x.1 w1 := mem_outNbrs.mp hw1
              have h2 : D.Adj x.1 w2 := mem_outNbrs.mp hw2
              by_cases h1v : w1 = v <;> by_cases h2v : w2 = v
              · exact h1v.trans h2v.symm
              · simp only [f, dif_pos h1v, dif_neg h2v] at heq
                have hw2u : w2 = u := congrArg Subtype.val heq.symm
                exact (hnodom x.1 ⟨hw2u ▸ h2, h1v ▸ h1⟩).elim
              · simp only [f, dif_neg h1v, dif_pos h2v] at heq
                have hw1u : w1 = u := congrArg Subtype.val heq
                exact (hnodom x.1 ⟨hw1u ▸ h1, h2v ▸ h2⟩).elim
              · simp only [f, dif_neg h1v, dif_neg h2v] at heq
                exact congrArg Subtype.val heq
            have hsub : (outNbrs D x.1).image f ⊆ outNbrs D' x := by
              intro y hy
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
              have hxw : D.Adj x.1 w := mem_outNbrs.mp hw
              refine mem_outNbrs.mpr ?_
              change if x = u' then D.Adj v (f w).1
                else if f w = u' then D.Adj x.1 u ∨ D.Adj x.1 v
                else D.Adj x.1 (f w).1
              rw [if_neg hxu]
              by_cases hwv : w = v
              · simp [f, hwv]
                exact Or.inr (hwv ▸ hxw)
              · simp only [f, dif_neg hwv]
                split_ifs with hwu
                · left
                  have : w = u := congrArg Subtype.val hwu
                  exact this ▸ hxw
                · exact hxw
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, hreg x.1] at hle
            exact hle
        obtain ⟨A0, hA0_ne, ⟨x0, hx0⟩, hA0_d, hA0c_d⟩ :=
          ih_v (Fintype.card V') hcard' V' rfl D' hloop' hout'
        -- WLOG u' ∈ A'
        have hex_A' : ∃ A' : Finset V', u' ∈ A' ∧ IsGoodSplit D' A' := by
          by_cases huA : u' ∈ A0
          · exact ⟨A0, huA, hA0_ne, ⟨x0, hx0⟩, hA0_d, hA0c_d⟩
          · let B0 : Finset V' := Finset.univ.filter (fun y => y ∉ A0)
            obtain ⟨a0, ha0⟩ := hA0_ne
            refine ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
              ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩,
              ⟨a0, by simp [B0, ha0]⟩, ?_, ?_⟩
            · intro y hy
              obtain ⟨z, hz, hyz⟩ := hA0c_d y (Finset.mem_filter.mp hy).2
              exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, hyz⟩
            · intro y hy
              have hyA0 : y ∈ A0 := by
                by_contra h
                exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              obtain ⟨z, hz, hyz⟩ := hA0_d y hyA0
              exact ⟨z, by simp [B0, hz], hyz⟩
        obtain ⟨A', hu'A', _, ⟨x'c, hx'c⟩, hA'_d, hA'c_d⟩ := hex_A'
        let A : Finset V := insert v (A'.image Subtype.val)
        have hmem_A_iff : ∀ x : V, x ∉ A ↔ ∃ x' : V', x' ∉ A' ∧ x'.1 = x := by
          intro x
          simp only [A, Finset.mem_insert, Finset.mem_image, not_or]
          constructor
          · rintro ⟨hxv, hnot⟩
            refine ⟨⟨x, hxv⟩, fun hmem => hnot ⟨⟨x, hxv⟩, hmem, rfl⟩, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            refine ⟨y.2, ?_⟩
            rintro ⟨z, hz, hzy⟩
            have : z = y := Subtype.ext hzy
            exact hy (this ▸ hz)
        refine ⟨A, Finset.insert_nonempty v _, ⟨x'c.1, (hmem_A_iff x'c.1).mpr ⟨x'c, hx'c, rfl⟩⟩, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx_im
          · rw [hxv]
            obtain ⟨y, hyA', huy⟩ := hA'_d u' hu'A'
            have hvy : D.Adj v y.1 := by simpa [D'] using huy
            exact ⟨y.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hyA'), hvy⟩
          · obtain ⟨x', hx'A', rfl⟩ := Finset.mem_image.mp hx_im
            by_cases hxu : x' = u'
            · subst hxu
              exact ⟨v, Finset.mem_insert_self v _, huv⟩
            · obtain ⟨y, hyA', hxy⟩ := hA'_d x' hx'A'
              change if x' = u' then D.Adj v y.1
                else if y = u' then D.Adj x'.1 u ∨ D.Adj x'.1 v
                else D.Adj x'.1 y.1 at hxy
              rw [if_neg hxu] at hxy
              by_cases hyu : y = u'
              · rw [if_pos hyu] at hxy
                rcases hxy with hxu_adj | hxv_adj
                · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu'A'), hxu_adj⟩
                · exact ⟨v, Finset.mem_insert_self v _, hxv_adj⟩
              · rw [if_neg hyu] at hxy
                exact ⟨y.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hyA'), hxy⟩
        · intro x hx
          obtain ⟨x', hx'not, rfl⟩ := (hmem_A_iff x).mp hx
          have hxu : x' ≠ u' := fun h => hx'not (h ▸ hu'A')
          obtain ⟨y, hynot, hxy⟩ := hA'c_d x' hx'not
          have hyu : y ≠ u' := fun h => hynot (h ▸ hu'A')
          change if x' = u' then D.Adj v y.1
            else if y = u' then D.Adj x'.1 u ∨ D.Adj x'.1 v
            else D.Adj x'.1 y.1 at hxy
          rw [if_neg hxu, if_neg hyu] at hxy
          exact ⟨y.1, (hmem_A_iff y.1).mpr ⟨y, hynot, rfl⟩, hxy⟩
      push Not at hndom
      have hdom : ∀ u v : V, D.Adj u v → ∃ w : V, D.Adj w u ∧ D.Adj w v := hndom
      -- Step 5: every vertex has in-degree exactly 3 and its in-neighborhood has internal delta^+ >= 1
      have hin_ge3 : ∀ v : V, 3 ≤ (inNbrs D v).card := fun v =>
        (inNbrs_cycle_of_dominated D hloop h2cyc hdom (h0in v)).1
      have hin_sum : ∑ v : V, (inNbrs D v).card = ∑ _v : V, 3 := by
        rw [sum_inNbrs_eq_sum_outNbrs]
        exact Finset.sum_congr rfl (fun v _ => hreg v)
      have hin_eq3 : ∀ v : V, (inNbrs D v).card = 3 := by
        intro v
        have hle := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset V))
          (f := fun _ => 3) (g := fun w => (inNbrs D w).card) (fun w _ => hin_ge3 w)
        exact (hle.mp hin_sum.symm v (Finset.mem_univ v)).symm
      have hin_out : ∀ v : V, ∀ x ∈ inNbrs D v, ∃ y ∈ inNbrs D v, D.Adj x y := fun v =>
        (inNbrs_cycle_of_dominated D hloop h2cyc hdom (h0in v)).2 (hin_eq3 v)
      -- Step 6: finish via I(v0) and either its complement or I(y) for a sink y of I(v0)^c
      obtain ⟨v0⟩ := hne
      let A0 : Finset V := inNbrs D v0
      have hv0_not : v0 ∉ A0 := by simp [A0, inNbrs, hloop v0]
      by_cases hcompl : ∀ y : V, y ∉ A0 → ∃ w : V, w ∉ A0 ∧ D.Adj y w
      · exact ⟨A0, h0in v0, ⟨v0, hv0_not⟩, hin_out v0, hcompl⟩
      · push Not at hcompl
        obtain ⟨y, _, hy_no⟩ := hcompl
        have hsub : outNbrs D y ⊆ A0 := by
          intro w hw
          by_contra hwA0
          exact hy_no w hwA0 (Finset.mem_filter.mp hw).2
        have hEq : outNbrs D y = A0 :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hreg y, hin_eq3 v0])
        have hdisj : Disjoint A0 (inNbrs D y) := by
          rw [Finset.disjoint_left]
          intro z hzA0 hzy
          rw [← hEq] at hzA0
          exact h2cyc y z (Finset.mem_filter.mp hzA0).2 (Finset.mem_filter.mp hzy).2
        exact extend_disjoint D hmin1 (A0 ∪ inNbrs D y)ᶜ.card A0 (inNbrs D y)
          hdisj (h0in v0) (h0in y) (hin_out v0) (hin_out y) le_rfl

end ThomassenSplit

theorem OMA.solution : OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3.H1 := by
  intro V _ _ _ D _ hloop hout
  have hout' : ∀ v : V, 3 ≤ (ThomassenSplit.outNbrs D v).card := by
    intro v
    have heq : ThomassenSplit.outNbrs D v = Finset.univ.filter (fun w => D.Adj v w) := by
      ext w
      simp [ThomassenSplit.outNbrs]
    rw [heq]
    exact hout v
  obtain ⟨A, hA_ne, ⟨x0, hx0⟩, hA_d, hAc_d⟩ :=
    ThomassenSplit.thomassen_split (Fintype.card V) V rfl D hloop hout'
  refine ⟨A, hA_ne, ⟨x0, Finset.mem_compl.mpr hx0⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, hvw⟩ := hA_d v hv
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩
  · intro v hv
    obtain ⟨w, hw, hvw⟩ := hAc_d v (Finset.mem_compl.mp hv)
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw, hvw⟩⟩
