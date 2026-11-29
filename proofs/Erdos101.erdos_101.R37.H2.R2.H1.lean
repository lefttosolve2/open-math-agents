import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2

-- Step Erdos101.erdos_101.R37.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R37.H2.R2
-- Credit: @tarnhold

/-! Ordered four-block extraction in a linear four-uniform hypergraph with vertical fiber cap 4. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R2.H1 := by
  intro ρ hρ
  by_cases hρ_big : (1 : ℝ) / 12 < ρ
  · refine ⟨1, ?_⟩
    intro V I S A E x hSge _ hE hlin hAcard
    exfalso
    have hdisj : (A : Set I).PairwiseDisjoint (fun i => (E i).offDiag) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
      obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
      exact hij (hlin i hi j hj pq.1 hp1 pq.2 hq1 hpq hp2 hq2)
    have hsub : A.biUnion (fun i => (E i).offDiag) ⊆ S.offDiag := by
      intro pq hpq
      obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp hpq
      obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
      exact Finset.mem_offDiag.mpr ⟨(hE i hi).1 hp, (hE i hi).1 hq, hne⟩
    have h12 : 12 * A.card ≤ S.card * S.card := by
      calc
        12 * A.card = ∑ _i ∈ A, 12 := by simp [mul_comm]
        _ = ∑ i ∈ A, ((E i).offDiag).card := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.offDiag_card, (hE i hi).2]
        _ = (A.biUnion (fun i => (E i).offDiag)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ S.offDiag.card := Finset.card_le_card hsub
        _ = S.card * S.card - S.card := S.offDiag_card
        _ ≤ S.card * S.card := Nat.sub_le _ _
    have h12r : 12 * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have h' : ((12 * A.card : ℕ) : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by exact_mod_cast h12
      push_cast at h'
      linarith [sq (S.card : ℝ)]
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSge
      positivity
    nlinarith
  · push Not at hρ_big
    let K : ℕ := Nat.ceil (2 / ρ)
    have hKge : 2 / ρ ≤ (K : ℝ) := Nat.le_ceil _
    have hKpos : 0 < K := by
      have h1 : (24 : ℝ) ≤ 2 / ρ := by
        rw [le_div_iff₀ hρ]
        linarith
      have h2 : (24 : ℝ) ≤ (K : ℝ) := h1.trans hKge
      have h3 : 24 ≤ K := by exact_mod_cast h2
      omega
    have hKle : (K : ℝ) ≤ 3 / ρ := by
      have h1 : (K : ℝ) < 2 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
      have h3 : 2 / ρ + 1 / ρ = 3 / ρ := by ring
      linarith
    let N : ℕ := max 1 (max (Nat.ceil (32 / ρ)) (16 * K))
    refine ⟨N, ?_⟩
    intro V I S A E x hSge hcap hE hlin hAcard
    let n : ℕ := S.card
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < N) hSge
    have hn_ge_32 : 32 / ρ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (32 / ρ) ≤ n := (le_trans (le_max_left _ _) (le_max_right 1 _)).trans hSge
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn_ge_16K : 16 * K ≤ n := (le_trans (le_max_right _ _) (le_max_right 1 _)).trans hSge
    let C : ℝ → ℕ := fun r => (S.filter (fun p => x p < r)).card
    have hC_mono : ∀ r1 r2 : ℝ, r1 ≤ r2 → C r1 ≤ C r2 := by
      intro r1 r2 hr
      exact Finset.card_le_card (fun p hp => by
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpS, lt_of_lt_of_le hlt hr⟩)
    have hC_lt : ∀ p ∈ S, C (x p) < n := by
      intro p hp
      have hss : S.filter (fun q => x q < x p) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        rw [← heq] at hp
        exact lt_irrefl (x p) (Finset.mem_filter.mp hp).2
      exact Finset.card_lt_card hss
    let blk : V → Fin K := fun p =>
      if h : p ∈ S then ⟨(C (x p) * K) / n, by
        have hlt : C (x p) * K < n * K := Nat.mul_lt_mul_of_pos_right (hC_lt p h) hKpos
        exact Nat.div_lt_of_lt_mul hlt⟩
      else ⟨0, hKpos⟩
    let block : Fin K → Finset V := fun c => S.filter (fun p => blk p = c)
    have hblk_lt : ∀ c1 c2 : Fin K, c1 < c2 → ∀ p ∈ block c1, ∀ q ∈ block c2, x p < x q := by
      intro c1 c2 hc p hp q hq
      obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS, hqc⟩ := Finset.mem_filter.mp hq
      have hpv : (C (x p) * K) / n = c1.val := by
        have := congrArg Fin.val hpc
        simpa [blk, hpS] using this
      have hqv : (C (x q) * K) / n = c2.val := by
        have := congrArg Fin.val hqc
        simpa [blk, hqS] using this
      by_contra! hge
      have hCle : C (x q) ≤ C (x p) := hC_mono (x q) (x p) hge
      have hdiv : (C (x q) * K) / n ≤ (C (x p) * K) / n :=
        Nat.div_le_div_right (Nat.mul_le_mul_right K hCle)
      have hcval : c1.val < c2.val := hc
      omega
    have hblock_card : ∀ c : Fin K, (block c).card ≤ n / K + 4 := by
      intro c
      by_cases hne : (block c).Nonempty
      · obtain ⟨pmin, hpmin, hmin⟩ := Finset.exists_min_image (block c) x hne
        obtain ⟨pmax, hpmax, hmax⟩ := Finset.exists_max_image (block c) x hne
        have hpminS := (Finset.mem_filter.mp hpmin).1
        have hpmaxS := (Finset.mem_filter.mp hpmax).1
        have hmin_div : (C (x pmin) * K) / n = c.val := by
          have := congrArg Fin.val (Finset.mem_filter.mp hpmin).2
          simpa [blk, hpminS] using this
        have hmax_div : (C (x pmax) * K) / n = c.val := by
          have := congrArg Fin.val (Finset.mem_filter.mp hpmax).2
          simpa [blk, hpmaxS] using this
        have hlo : c.val * n ≤ C (x pmin) * K := by
          have := Nat.mul_div_le (C (x pmin) * K) n
          rw [hmin_div, mul_comm] at this
          exact this
        have hhi : C (x pmax) * K < (c.val + 1) * n := by
          have h1 : (C (x pmax) * K) / n < c.val + 1 := by omega
          exact Nat.lt_mul_of_div_lt h1 hn_pos
        have hdiff_mul : (C (x pmax) - C (x pmin)) * K < n := by
          have hCle : C (x pmin) ≤ C (x pmax) := hC_mono _ _ (hmax pmin hpmin)
          have hsub : (C (x pmax) - C (x pmin)) * K + C (x pmin) * K = C (x pmax) * K := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hCle]
          have hcn : (c.val + 1) * n = c.val * n + n := by ring
          omega
        have hdiff_le : C (x pmax) - C (x pmin) ≤ n / K := by
          have h1 : C (x pmax) - C (x pmin) ≤ n / K :=
            (Nat.le_div_iff_mul_le hKpos).mpr (Nat.le_of_lt hdiff_mul)
          exact h1
        let B_lt : Finset V := (block c).filter (fun p => x p < x pmax)
        let B_eq : Finset V := (block c).filter (fun p => x p = x pmax)
        have hsplit : block c ⊆ B_lt ∪ B_eq := by
          intro p hp
          have hle := hmax p hp
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, heq⟩)
        have hlt_sub : B_lt ⊆ S.filter (fun p => x p < x pmax) \ S.filter (fun p => x p < x pmin) := by
          intro p hp
          obtain ⟨hpb, hlt⟩ := Finset.mem_filter.mp hp
          have hpS := (Finset.mem_filter.mp hpb).1
          have hge := hmin p hpb
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hlt⟩, ?_⟩
          intro hbad
          have := (Finset.mem_filter.mp hbad).2
          linarith
        have hsub_sub : S.filter (fun p => x p < x pmin) ⊆ S.filter (fun p => x p < x pmax) := by
          intro p hp
          obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpS, lt_of_lt_of_le hlt (hmax pmin hpmin)⟩
        have hBlt_card : B_lt.card ≤ C (x pmax) - C (x pmin) := by
          have h1 := Finset.card_le_card hlt_sub
          rw [Finset.card_sdiff_of_subset hsub_sub] at h1
          exact h1
        have hBeq_card : B_eq.card ≤ 4 := by
          have hsub_eq : B_eq ⊆ S.filter (fun p => x p = x pmax) := by
            intro p hp
            obtain ⟨hpb, heq⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpb).1, heq⟩
          exact (Finset.card_le_card hsub_eq).trans (hcap (x pmax))
        have htot : (block c).card ≤ B_lt.card + B_eq.card :=
          (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    let Bad : Finset I := A.filter (fun i =>
      ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q)
    let Good : Finset I := A \ Bad
    have hBad_card : 2 * Bad.card ≤ ∑ c : Fin K, ((block c).card * (block c).card) := by
      let pairOf : I → Finset (V × V) := fun i =>
        (E i).offDiag.filter (fun pq => blk pq.1 = blk pq.2)
      have hp_ge2 : ∀ i ∈ Bad, 2 ≤ (pairOf i).card := by
        intro i hi
        obtain ⟨_, p, hp, q, hq, hpq, hblk⟩ := Finset.mem_filter.mp hi
        have h1 : (p, q) ∈ pairOf i :=
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, hblk⟩
        have h2 : (q, p) ∈ pairOf i :=
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq, hp, hpq.symm⟩, hblk.symm⟩
        have hne : (p, q) ≠ (q, p) := fun h => hpq (Prod.mk.inj h).1
        have hsub : ({(p, q), (q, p)} : Finset (V × V)) ⊆ pairOf i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · rw [Finset.mem_singleton.mp hx']; exact h2
        calc
          2 = ({(p, q), (q, p)} : Finset (V × V)).card := (Finset.card_pair hne).symm
          _ ≤ (pairOf i).card := Finset.card_le_card hsub
      have hdisj : (Bad : Set I).PairwiseDisjoint pairOf := by
        intro i hi j hj hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro pq h1 h2
        obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1
        obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h2).1
        exact hij (hlin i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          pq.1 hp1 pq.2 hq1 hpq hp2 hq2)
      have hsub_u : Bad.biUnion pairOf ⊆ Finset.univ.biUnion (fun c : Fin K => (block c) ×ˢ (block c)) := by
        intro pq hpq
        obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp hpq
        obtain ⟨hoff, hblk⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hp, hq, _⟩ := Finset.mem_offDiag.mp hoff
        have hiA := (Finset.mem_filter.mp hi).1
        refine Finset.mem_biUnion.mpr ⟨blk pq.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨(hE i hiA).1 hp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hE i hiA).1 hq, hblk.symm⟩
      calc
        2 * Bad.card = ∑ _i ∈ Bad, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Bad, (pairOf i).card := Finset.sum_le_sum hp_ge2
        _ = (Bad.biUnion pairOf).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ.biUnion (fun c : Fin K => (block c) ×ˢ (block c))).card := Finset.card_le_card hsub_u
        _ ≤ ∑ c : Fin K, ((block c) ×ˢ (block c)).card := Finset.card_biUnion_le
        _ = ∑ c : Fin K, (block c).card * (block c).card := by
          refine Finset.sum_congr rfl fun c _ => Finset.card_product _ _
    have hBad_real : (Bad.card : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
      have hsum_le : ∑ c : Fin K, (block c).card * (block c).card ≤ K * ((n / K + 4) * (n / K + 4)) := by
        calc
          ∑ c : Fin K, (block c).card * (block c).card
              ≤ ∑ _c : Fin K, (n / K + 4) * (n / K + 4) :=
                Finset.sum_le_sum fun c _ => Nat.mul_le_mul (hblock_card c) (hblock_card c)
          _ = K * ((n / K + 4) * (n / K + 4)) := by simp
      have h2B_nat : 2 * Bad.card ≤ K * ((n / K + 4) * (n / K + 4)) := hBad_card.trans hsum_le
      have h2B_real : 2 * (Bad.card : ℝ) ≤ (K : ℝ) * (((n / K : ℕ) : ℝ) + 4) ^ 2 := by
        have h' : ((2 * Bad.card : ℕ) : ℝ) ≤ ((K * ((n / K + 4) * (n / K + 4)) : ℕ) : ℝ) := by
          exact_mod_cast h2B_nat
        push_cast at h'
        nlinarith
      have hdiv_le : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
        have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
        rw [le_div_iff₀ hKr]
        exact_mod_cast Nat.div_mul_le_self n K
      have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      have hsq_le : (((n / K : ℕ) : ℝ) + 4) ^ 2 ≤ ((n : ℝ) / (K : ℝ) + 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hexp : (K : ℝ) * ((n : ℝ) / (K : ℝ) + 4) ^ 2 = (n : ℝ) ^ 2 / (K : ℝ) + 8 * (n : ℝ) + 16 * (K : ℝ) := by
        field_simp
        ring
      have hterm1 : (n : ℝ) ^ 2 / (K : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hKr_pos]
        have h1 : (2 : ℝ) ≤ (K : ℝ) * ρ := (div_le_iff₀ hρ).mp hKge
        nlinarith [sq_nonneg (n : ℝ)]
      have hterm2 : 8 * (n : ℝ) ≤ (ρ / 4) * (n : ℝ) ^ 2 := by
        have h1 : 32 ≤ (n : ℝ) * ρ := (div_le_iff₀ hρ).mp hn_ge_32
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hterm3 : 16 * (K : ℝ) ≤ (ρ / 4) * (n : ℝ) ^ 2 := by
        have h1 : 16 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_16K
        nlinarith [hterm2, show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hmul_le : (K : ℝ) * (((n / K : ℕ) : ℝ) + 4) ^ 2 ≤ (K : ℝ) * ((n : ℝ) / (K : ℝ) + 4) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hKr_pos.le
      linarith
    have hGood_real : (ρ / 2) * (n : ℝ) ^ 2 ≤ (Good.card : ℝ) := by
      have hsplit : Good.card + Bad.card = A.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
      have hsplit_r : (Good.card : ℝ) + (Bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
      linarith
    let Tuple := Fin 4 → Fin K
    have hGood_tuple : ∀ i ∈ Good, ∃ c : Tuple, StrictMono c ∧ ∀ k : Fin 4, ∃ p ∈ block (c k), p ∈ E i := by
      intro i hi
      obtain ⟨hiA, hinotB⟩ := Finset.mem_sdiff.mp hi
      have hblkinj : Set.InjOn blk (E i : Set V) := by
        intro p hp q hq heq
        by_contra hne
        exact hinotB (Finset.mem_filter.mpr ⟨hiA, p, hp, q, hq, hne, heq⟩)
      let Cset : Finset (Fin K) := (E i).image blk
      have hCcard : Cset.card = 4 := by
        rw [Finset.card_image_of_injOn hblkinj, (hE i hiA).2]
      let cList : List (Fin K) := Cset.sort (· ≤ ·)
      have hcLen : cList.length = 4 := by rw [Finset.length_sort, hCcard]
      have hcSorted : cList.Pairwise (· < ·) := by
        have hpw := Finset.pairwise_sort Cset (· ≤ ·)
        have hnd := Cset.sort_nodup (· ≤ ·)
        rw [List.pairwise_iff_getElem] at hpw ⊢
        intro i1 i2 h1 h2 hlt
        have hle := hpw i1 i2 h1 h2 hlt
        have hne : cList[i1] ≠ cList[i2] := fun h => (ne_of_lt hlt) ((hnd.getElem_inj_iff).mp h)
        exact lt_of_le_of_ne hle hne
      let c : Tuple := fun k => cList[k.val]'(by omega)
      refine ⟨c, ?_, ?_⟩
      · intro k1 k2 hk
        exact List.pairwise_iff_getElem.mp hcSorted k1.val k2.val (by omega) (by omega) hk
      · intro k
        have hmem : c k ∈ Cset := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        obtain ⟨p, hpE, hpb⟩ := Finset.mem_image.mp hmem
        exact ⟨p, Finset.mem_filter.mpr ⟨(hE i hiA).1 hpE, hpb⟩, hpE⟩
    let GoodTuples : Finset Tuple := Finset.univ.filter (fun c : Tuple => StrictMono c)
    let bucket : Tuple → Finset I := fun c =>
      Good.filter (fun i => ∀ k : Fin 4, ∃ p ∈ block (c k), p ∈ E i)
    have hcov : Good ⊆ GoodTuples.biUnion bucket := by
      intro i hi
      obtain ⟨c, hcmono, hchit⟩ := hGood_tuple i hi
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmono⟩,
        Finset.mem_filter.mpr ⟨hi, hchit⟩⟩
    have hGT_ne : GoodTuples.Nonempty := by
      have hG_pos : 0 < Good.card := by
        have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hpos : (0 : ℝ) < (Good.card : ℝ) := lt_of_lt_of_le (by positivity) hGood_real
        exact_mod_cast hpos
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hG_pos
      obtain ⟨c0, hc0mono, _⟩ := hGood_tuple i0 hi0
      exact ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0mono⟩⟩
    obtain ⟨c0, hc0GT, hc0max⟩ := Finset.exists_max_image GoodTuples (fun c => (bucket c).card) hGT_ne
    have hGT_card : GoodTuples.card ≤ K ^ 4 := by
      calc
        GoodTuples.card ≤ (Finset.univ : Finset Tuple).card := Finset.card_filter_le _ _
        _ = K ^ 4 := by simp [Tuple]
    have hGood_le_mul : Good.card ≤ K ^ 4 * (bucket c0).card := by
      calc
        Good.card ≤ (GoodTuples.biUnion bucket).card := Finset.card_le_card hcov
        _ ≤ ∑ c ∈ GoodTuples, (bucket c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ GoodTuples, (bucket c0).card := Finset.sum_le_sum fun c hc => hc0max c hc
        _ = GoodTuples.card * (bucket c0).card := by simp
        _ ≤ K ^ 4 * (bucket c0).card := Nat.mul_le_mul_right _ hGT_card
    have hc0mono : StrictMono c0 := (Finset.mem_filter.mp hc0GT).2
    refine ⟨fun k => block (c0 k), fun k => Finset.filter_subset _ S, ?_, bucket c0, ?_, ?_⟩
    · intro k1 k2 hk p hp q hq
      exact hblk_lt (c0 k1) (c0 k2) (hc0mono hk) p hp q hq
    · have hmul_r : (Good.card : ℝ) ≤ (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) := by
        have h' : (Good.card : ℝ) ≤ ((K ^ 4 * (bucket c0).card : ℕ) : ℝ) := by exact_mod_cast hGood_le_mul
        push_cast at h'
        exact h'
      have hK4_le : (K : ℝ) ^ 4 ≤ (3 / ρ) ^ 4 := pow_le_pow_left₀ (by positivity) hKle 4
      have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := by
        have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
        positivity
      have hbucket_ge : (ρ / 2) * (n : ℝ) ^ 2 / (3 / ρ) ^ 4 ≤ ((bucket c0).card : ℝ) := by
        have h1 : (ρ / 2) * (n : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) := hGood_real.trans hmul_r
        have h2 : (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) ≤ (3 / ρ) ^ 4 * ((bucket c0).card : ℝ) :=
          mul_le_mul_of_nonneg_right hK4_le (Nat.cast_nonneg _)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hconst : (ρ ^ 5 / 512) * (n : ℝ) ^ 2 ≤ (ρ / 2) * (n : ℝ) ^ 2 / (3 / ρ) ^ 4 := by
        have hsim : (ρ / 2) * (n : ℝ) ^ 2 / (3 / ρ) ^ 4 = (ρ ^ 5 / 162) * (n : ℝ) ^ 2 := by
          field_simp
          ring
        rw [hsim]
        have hnn : 0 ≤ ρ ^ 5 * (n : ℝ) ^ 2 := by positivity
        nlinarith
      exact hconst.trans hbucket_ge
    · intro e he
      obtain ⟨heG, hehit⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_sdiff.mp heG).1, hehit⟩
