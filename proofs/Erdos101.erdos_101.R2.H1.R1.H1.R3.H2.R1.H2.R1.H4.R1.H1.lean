import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H4.R1
-- Credit: @joffewilliam
-- Following the counting outlined in the reduction: each point on a listed line is hit by four
-- ordered anchor pairs and each pair hits at most two such points, so there are at most |B|² / 2
-- of them; the 12 ordered point pairs of the listed lines are distinct.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutAnchorFour

/-- A secant of `B` carries at most two points of `W \ B`. -/
lemma secant (W B : Finset ℝ²) (h5 : NonCollinearFor 5 (W : Set ℝ²)) (hBW : B ⊆ W)
    (a b : ℝ²) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((W \ B).filter fun p => p ∈ line[ℝ, a, b]).card ≤ 2 := by
  have hZ : (W.filter fun p => p ∈ line[ℝ, a, b]).card ≤ 4 := by
    by_contra hc
    obtain ⟨U, hU, hU5⟩ := Finset.exists_subset_card_eq
      (show 5 ≤ (W.filter fun p => p ∈ line[ℝ, a, b]).card by omega)
    apply h5 (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset _ _)))
      U.finite_toSet (by simpa using hU5)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
    have hpl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.1 (hU hp)).2
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hpl
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  set T := (W \ B).filter fun p => p ∈ line[ℝ, a, b] with hT
  have haT : a ∉ T := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 ha
  have hbT : b ∉ T := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hb
  have hsub : insert a (insert b T) ⊆ W.filter fun p => p ∈ line[ℝ, a, b] := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | hx
    · rw [h]
      exact Finset.mem_filter.2 ⟨hBW ha, left_mem_affineSpan_pair ℝ _ _⟩
    rcases Finset.mem_insert.1 hx with h | hx
    · rw [h]
      exact Finset.mem_filter.2 ⟨hBW hb, right_mem_affineSpan_pair ℝ _ _⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, h2⟩
  have hcard : (insert a (insert b T)).card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hbT]
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, haT⟩
  have := Finset.card_le_card hsub
  omega

end OMA.ScoutAnchorFour

open OMA.ScoutAnchorFour in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro W B h5 hBW A _ h4 hpair hA
  set Z : Finset ℝ² := W.filter fun p => ∃ L ∈ A, p ∈ L with hZdef
  set N : ℝ² → Finset (ℝ² × ℝ²) := fun p => B.offDiag.filter fun z =>
    p ∈ W \ B ∧ p ∈ line[ℝ, z.1, z.2] with hNdef
  have hfour : ∀ p ∈ Z, 4 ≤ (N p).card := by
    intro p hp
    obtain ⟨_, L, hL, hpL⟩ := Finset.mem_filter.1 hp
    obtain ⟨_, _, _, p₁, h1, p₂, h2, p₃, h3, p₄, h4', hc4, l1, l2, l3, l4,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄, hQB, hQ16,
      _, m1, n1, _, m2, n2, _, m3, n3, _, m4, n4⟩ := hA L hL
    set l : List ℝ² := [a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄] with hl
    have hlV : l.toFinset
        = ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) := by
      simp [hl]
    have hnd : l.Nodup := by
      have h : l.toFinset.card = l.length := by
        rw [hlV, hQ16]
        rfl
      exact Multiset.toFinset_card_eq_card_iff_nodup.1 h
    have ne : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j] :=
      fun i j hi hj h e => h (hnd.getElem_inj_iff.1 e)
    have mk : ∀ a b c d q : ℝ², a ∈ B → b ∈ B → c ∈ B → d ∈ B → a ≠ b → c ≠ d → a ≠ c →
        a ≠ d → b ≠ c → q ∈ W \ B → q ∈ line[ℝ, a, b] → q ∈ line[ℝ, c, d] → 4 ≤ (N q).card := by
      intro a b c d q ha hb hc hd hab hcd hac had hbc hq hqab hqcd
      have hsub : ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²)) ⊆ N q := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Finset.mem_filter.2 ?_
        rcases hz with h | h | h | h <;> subst h
        · exact ⟨Finset.mem_offDiag.2 ⟨ha, hb, hab⟩, hq, hqab⟩
        · refine ⟨Finset.mem_offDiag.2 ⟨hb, ha, hab.symm⟩, hq, ?_⟩
          show q ∈ line[ℝ, b, a]
          rw [Set.pair_comm]
          exact hqab
        · exact ⟨Finset.mem_offDiag.2 ⟨hc, hd, hcd⟩, hq, hqcd⟩
        · refine ⟨Finset.mem_offDiag.2 ⟨hd, hc, hcd.symm⟩, hq, ?_⟩
          show q ∈ line[ℝ, d, c]
          rw [Set.pair_comm]
          exact hqcd
      have hcard : ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²)).card = 4 := by
        have e1 : (a, b) ∉ ({(b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²)) := by
          simp [hab, hac, had]
        have e2 : (b, a) ∉ ({(c, d), (d, c)} : Finset (ℝ² × ℝ²)) := by
          simp [hbc, hac]
        have e3 : (c, d) ∉ ({(d, c)} : Finset (ℝ² × ℝ²)) := by
          simp [hcd]
        rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
          Finset.card_insert_of_notMem e3, Finset.card_singleton]
      rw [← hcard]
      exact Finset.card_le_card hsub
    have hmem : p ∈ ({p₁, p₂, p₃, p₄} : Finset ℝ²) := by
      have hsub : ({p₁, p₂, p₃, p₄} : Finset ℝ²) ⊆ W.filter fun q => q ∈ L := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
        exact ⟨⟨(Finset.mem_sdiff.1 h1).1, l1⟩, ⟨(Finset.mem_sdiff.1 h2).1, l2⟩,
          ⟨(Finset.mem_sdiff.1 h3).1, l3⟩, ⟨(Finset.mem_sdiff.1 h4').1, l4⟩⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h4 L hL, hc4])
      rw [heq]
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, hpL⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h]
    · exact mk a₁ b₁ c₁ d₁ p₁ (hQB (by simp)) (hQB (by simp)) (hQB (by simp)) (hQB (by simp))
        (ne 0 1 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 2 3 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 0 2 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 0 3 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 1 2 (by simp [hl]) (by simp [hl]) (by omega)) h1 m1 n1
    · exact mk a₂ b₂ c₂ d₂ p₂ (hQB (by simp)) (hQB (by simp)) (hQB (by simp)) (hQB (by simp))
        (ne 4 5 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 6 7 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 4 6 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 4 7 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 5 6 (by simp [hl]) (by simp [hl]) (by omega)) h2 m2 n2
    · exact mk a₃ b₃ c₃ d₃ p₃ (hQB (by simp)) (hQB (by simp)) (hQB (by simp)) (hQB (by simp))
        (ne 8 9 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 10 11 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 8 10 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 8 11 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 9 10 (by simp [hl]) (by simp [hl]) (by omega)) h3 m3 n3
    · exact mk a₄ b₄ c₄ d₄ p₄ (hQB (by simp)) (hQB (by simp)) (hQB (by simp)) (hQB (by simp))
        (ne 12 13 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 14 15 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 12 14 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 12 15 (by simp [hl]) (by simp [hl]) (by omega))
        (ne 13 14 (by simp [hl]) (by simp [hl]) (by omega)) h4' m4 n4
  have htwo : ∀ z ∈ B.offDiag, (Z.filter fun p => z ∈ N p).card ≤ 2 := by
    intro z hz
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hz
    refine le_trans (Finset.card_le_card ?_) (secant W B h5 hBW z.1 z.2 ha hb hab)
    intro p hp
    obtain ⟨_, hpN⟩ := Finset.mem_filter.1 hp
    obtain ⟨_, hpW, hline⟩ := Finset.mem_filter.1 hpN
    exact Finset.mem_filter.2 ⟨hpW, hline⟩
  have hN_sub : ∀ p, N p ⊆ B.offDiag := fun p => Finset.filter_subset _ _
  have hswap : ∑ p ∈ Z, (N p).card
      = ∑ z ∈ B.offDiag, (Z.filter fun p => z ∈ N p).card := by
    have e : ∀ p ∈ Z, (N p).card = ∑ z ∈ B.offDiag, if z ∈ N p then 1 else 0 := by
      intro p _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (hN_sub p)]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
  have hoff : B.offDiag.card ≤ B.card ^ 2 := by
    rw [Finset.offDiag_card, sq]
    exact Nat.sub_le _ _
  have hZ : 2 * Z.card ≤ B.card ^ 2 := by
    have h1 : Z.card * 4 ≤ ∑ p ∈ Z, (N p).card := by
      have := Finset.sum_le_sum hfour
      rwa [Finset.sum_const, smul_eq_mul] at this
    have h2 : ∑ z ∈ B.offDiag, (Z.filter fun p => z ∈ N p).card ≤ B.offDiag.card * 2 := by
      have := Finset.sum_le_sum htwo
      rwa [Finset.sum_const, smul_eq_mul] at this
    omega
  have hpairs : A.card * 12 ≤ Z.card * Z.card := by
    set P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
      fun L => (W.filter fun p => p ∈ L).offDiag with hPdef
    have h12 : ∀ L ∈ A, (P L).card = 12 := by
      intro L hL
      simp only [hPdef, Finset.offDiag_card, h4 L hL]
    have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
      intro L₁ h1 L₂ h2 hne
      refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
      obtain ⟨x1, y1, ne1⟩ := Finset.mem_offDiag.1 hz1
      obtain ⟨x2, y2, _⟩ := Finset.mem_offDiag.1 hz2
      have h := Finset.card_le_one.1 (hpair L₁ h1 L₂ h2 hne)
      exact ne1 (h z.1 (Finset.mem_inter.2 ⟨x1, x2⟩) z.2 (Finset.mem_inter.2 ⟨y1, y2⟩))
    have hsub : A.biUnion P ⊆ Z ×ˢ Z := by
      intro z hz
      obtain ⟨L, hL, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨x, y, _⟩ := Finset.mem_offDiag.1 hz
      obtain ⟨xW, xL⟩ := Finset.mem_filter.1 x
      obtain ⟨yW, yL⟩ := Finset.mem_filter.1 y
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨xW, L, hL, xL⟩,
        Finset.mem_filter.2 ⟨yW, L, hL, yL⟩⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_biUnion hdisj, Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul,
      Finset.card_product] at h
  have key : 48 * A.card ≤ B.card ^ 4 := by
    have h := Nat.mul_le_mul hZ hZ
    have e1 : B.card ^ 2 * B.card ^ 2 = B.card ^ 4 := by ring
    have e2 : 2 * Z.card * (2 * Z.card) = 4 * (Z.card * Z.card) := by ring
    rw [e1, e2] at h
    omega
  exact_mod_cast key
