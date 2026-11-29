import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R12.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R12.H2.R1.H3.R1
-- Credit: @tarnhold

/-! Ordered four-block extraction and minimum-degree core peeling for linear 4-uniform hypergraphs. -/

open scoped Classical

private lemma peel_four_partite {α β : Type} [DecidableEq α] (B : β → Finset α) (t : ℝ) (ht : 0 ≤ t) :
    ∀ n : ℕ, ∀ (A : Fin 4 → Finset α) (V : Finset β),
      (∑ i : Fin 4, (A i).card) = n →
      (∀ p ∈ V, ∀ i : Fin 4, ∃ a ∈ A i, a ∈ B p) →
      ∃ (A' : Fin 4 → Finset α) (V' : Finset β),
        (∀ i : Fin 4, A' i ⊆ A i) ∧ V' ⊆ V ∧
        (∀ p ∈ V', ∀ i : Fin 4, ∃ a ∈ A' i, a ∈ B p) ∧
        (V.card : ℝ) - (V'.card : ℝ) ≤
          t * ((∑ i : Fin 4, ((A i).card : ℝ)) - (∑ i : Fin 4, ((A' i).card : ℝ))) ∧
        (∀ i : Fin 4, ∀ a ∈ A' i, t ≤ ((V'.filter (fun p => a ∈ B p)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A V hsum htrans
    by_cases hall : ∀ i : Fin 4, ∀ a ∈ A i, t ≤ ((V.filter (fun p => a ∈ B p)).card : ℝ)
    · exact ⟨A, V, fun _ => Finset.Subset.refl _, Finset.Subset.refl _, htrans, by simp, hall⟩
    · push Not at hall
      obtain ⟨i0, a0, ha0A, ha0deg⟩ := hall
      let A1 : Fin 4 → Finset α := fun i => if i = i0 then (A i).erase a0 else A i
      let V1 : Finset β := V.filter (fun p => a0 ∉ B p)
      have hA1_sub : ∀ i : Fin 4, A1 i ⊆ A i := by
        intro i; dsimp [A1]; split_ifs
        · exact Finset.erase_subset _ _
        · exact Finset.Subset.refl _
      have hsum1 : (∑ i : Fin 4, (A1 i).card) + 1 = ∑ i : Fin 4, (A i).card := by
        have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => (A1 i).card) (Finset.mem_univ i0)
        have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => (A i).card) (Finset.mem_univ i0)
        have heq_rest : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase i0, (A1 i).card =
            ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase i0, (A i).card := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [A1, hne]
        have hA1_i0 : (A1 i0).card + 1 = (A i0).card := by
          simp only [A1, ↓reduceIte]
          exact Finset.card_erase_add_one ha0A
        omega
      have hlt : ∑ i : Fin 4, (A1 i).card < n := by omega
      have htrans1 : ∀ p ∈ V1, ∀ i : Fin 4, ∃ a ∈ A1 i, a ∈ B p := by
        intro p hp i
        obtain ⟨hpV, hpa0⟩ := Finset.mem_filter.mp hp
        obtain ⟨a, haAi, haBp⟩ := htrans p hpV i
        refine ⟨a, ?_, haBp⟩
        dsimp [A1]
        split_ifs with hi
        · subst hi
          exact Finset.mem_erase.mpr ⟨fun heq => hpa0 (heq ▸ haBp), haAi⟩
        · exact haAi
      obtain ⟨A', V', hA'1, hV'1, htrans', hloss, hmindeg⟩ :=
        ih (∑ i : Fin 4, (A1 i).card) hlt A1 V1 rfl htrans1
      refine ⟨A', V', fun i => (hA'1 i).trans (hA1_sub i), hV'1.trans (Finset.filter_subset _ V),
        htrans', ?_, hmindeg⟩
      have hsplit_V : (V.filter (fun p => a0 ∈ B p)).card + V1.card = V.card :=
        Finset.card_filter_add_card_filter_not (s := V) (p := fun p => a0 ∈ B p)
      have hsplit_Vr : ((V.filter (fun p => a0 ∈ B p)).card : ℝ) + (V1.card : ℝ) = (V.card : ℝ) := by
        exact_mod_cast hsplit_V
      have hsum1_r : (∑ i : Fin 4, ((A1 i).card : ℝ)) + 1 = ∑ i : Fin 4, ((A i).card : ℝ) := by
        have h' : ((∑ i : Fin 4, (A1 i).card : ℕ) : ℝ) + 1 = ((∑ i : Fin 4, (A i).card : ℕ) : ℝ) := by
          exact_mod_cast hsum1
        simpa using h'
      nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.H2 := by
  intro η hη _
  let K : ℕ := Nat.ceil (4 / η) + 1
  have hKpos : 0 < K := by dsimp [K]; omega
  have hKge : 4 / η ≤ (K : ℝ) := by
    have h1 : (Nat.ceil (4 / η) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ K)
    exact (Nat.le_ceil _).trans h1
  let δ : ℝ := η / (4 * (K : ℝ) ^ 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, 4 * K, ?_⟩
  intro α β _ L P key B hLge hkeyinj hPcard hB hlin
  let n : ℕ := L.card
  have hn_pos : 0 < n := by omega
  let C : ℝ → ℕ := fun r => (L.filter (fun a => key a < r)).card
  have hC_mono : ∀ r1 r2 : ℝ, r1 ≤ r2 → C r1 ≤ C r2 := by
    intro r1 r2 hr
    exact Finset.card_le_card (fun a ha => by
      obtain ⟨haL, hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haL, lt_of_lt_of_le hlt hr⟩)
  have hC_lt : ∀ a ∈ L, C (key a) < n := by
    intro a ha
    have hss : L.filter (fun b => key b < key a) ⊂ L := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      rw [← heq] at ha
      exact lt_irrefl (key a) (Finset.mem_filter.mp ha).2
    exact Finset.card_lt_card hss
  let blk : α → Fin K := fun a =>
    if h : a ∈ L then ⟨(C (key a) * K) / n, by
      have hlt : C (key a) * K < n * K := Nat.mul_lt_mul_of_pos_right (hC_lt a h) hKpos
      exact Nat.div_lt_of_lt_mul hlt⟩
    else ⟨0, hKpos⟩
  let block : Fin K → Finset α := fun c => L.filter (fun a => blk a = c)
  have hblk_lt : ∀ c1 c2 : Fin K, c1 < c2 → ∀ a ∈ block c1, ∀ b ∈ block c2, key a < key b := by
    intro c1 c2 hc a ha b hb
    obtain ⟨haL, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbL, hbc⟩ := Finset.mem_filter.mp hb
    have hav : (C (key a) * K) / n = c1.val := by
      have := congrArg Fin.val hac; simpa [blk, haL] using this
    have hbv : (C (key b) * K) / n = c2.val := by
      have := congrArg Fin.val hbc; simpa [blk, hbL] using this
    by_contra! hge
    have hCle : C (key b) ≤ C (key a) := hC_mono (key b) (key a) hge
    have hdiv : (C (key b) * K) / n ≤ (C (key a) * K) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right K hCle)
    have hcval : c1.val < c2.val := hc
    omega
  have hblock_card : ∀ c : Fin K, (block c).card ≤ n / K + 1 := by
    intro c
    by_cases hne : (block c).Nonempty
    · obtain ⟨amin, hamin, hmin⟩ := Finset.exists_min_image (block c) key hne
      obtain ⟨amax, hamax, hmax⟩ := Finset.exists_max_image (block c) key hne
      have haminL := (Finset.mem_filter.mp hamin).1
      have hamaxL := (Finset.mem_filter.mp hamax).1
      have hmin_div : (C (key amin) * K) / n = c.val := by
        have := congrArg Fin.val (Finset.mem_filter.mp hamin).2
        simpa [blk, haminL] using this
      have hmax_div : (C (key amax) * K) / n = c.val := by
        have := congrArg Fin.val (Finset.mem_filter.mp hamax).2
        simpa [blk, hamaxL] using this
      have hlo : c.val * n ≤ C (key amin) * K := by
        have := Nat.mul_div_le (C (key amin) * K) n
        rw [hmin_div, mul_comm] at this
        exact this
      have hhi : C (key amax) * K < (c.val + 1) * n := by
        have h1 : (C (key amax) * K) / n < c.val + 1 := by omega
        exact Nat.lt_mul_of_div_lt h1 hn_pos
      have hdiff_mul : (C (key amax) - C (key amin)) * K < n := by
        have hCle : C (key amin) ≤ C (key amax) := hC_mono _ _ (hmax amin hamin)
        have hsub : (C (key amax) - C (key amin)) * K + C (key amin) * K = C (key amax) * K := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hCle]
        have hcn : (c.val + 1) * n = c.val * n + n := by ring
        omega
      have hdiff_le : C (key amax) - C (key amin) ≤ n / K :=
        (Nat.le_div_iff_mul_le hKpos).mpr (Nat.le_of_lt hdiff_mul)
      have hsub_lt : (block c).erase amax ⊆
          L.filter (fun a => key a < key amax) \ L.filter (fun a => key a < key amin) := by
        intro a ha
        obtain ⟨hane, hab⟩ := Finset.mem_erase.mp ha
        have haL := (Finset.mem_filter.mp hab).1
        have hle := hmax a hab
        have hlt : key a < key amax := lt_of_le_of_ne hle (fun heq => hane (hkeyinj haL hamaxL heq))
        have hge := hmin a hab
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haL, hlt⟩, ?_⟩
        intro hbad
        have := (Finset.mem_filter.mp hbad).2
        linarith
      have hsub_sub : L.filter (fun a => key a < key amin) ⊆ L.filter (fun a => key a < key amax) := by
        intro a ha
        obtain ⟨haL, hlt⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haL, lt_of_lt_of_le hlt (hmax amin hamin)⟩
      have herase_le : ((block c).erase amax).card ≤ C (key amax) - C (key amin) := by
        have h1 := Finset.card_le_card hsub_lt
        rw [Finset.card_sdiff_of_subset hsub_sub] at h1
        exact h1
      have herase_add : ((block c).erase amax).card + 1 = (block c).card :=
        Finset.card_erase_add_one hamax
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let Bad : Finset β := P.filter (fun p =>
    ∃ a ∈ B p, ∃ b ∈ B p, a ≠ b ∧ blk a = blk b)
  let Good : Finset β := P \ Bad
  have hBad_card : 2 * Bad.card ≤ ∑ c : Fin K, ((block c).card * (block c).card) := by
    let pairOf : β → Finset (α × α) := fun p =>
      (B p).offDiag.filter (fun ab => blk ab.1 = blk ab.2)
    have hp_ge2 : ∀ p ∈ Bad, 2 ≤ (pairOf p).card := by
      intro p hp
      obtain ⟨_, a, ha, b, hb, hab, hblk⟩ := Finset.mem_filter.mp hp
      have h1 : (a, b) ∈ pairOf p :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, hblk⟩
      have h2 : (b, a) ∈ pairOf p :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, hblk.symm⟩
      have hne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
      have hsub : ({(a, b), (b, a)} : Finset (α × α)) ⊆ pairOf p := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · rw [Finset.mem_singleton.mp hx']; exact h2
      calc
        2 = ({(a, b), (b, a)} : Finset (α × α)).card := (Finset.card_pair hne).symm
        _ ≤ (pairOf p).card := Finset.card_le_card hsub
    have hdisj : (Bad : Set β).PairwiseDisjoint pairOf := by
      intro p1 hp1 p2 hp2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ab h1 h2
      obtain ⟨ha1, hb1, hab⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1
      obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h2).1
      have hsub : ({ab.1, ab.2} : Finset α) ⊆ B p1 ∩ B p2 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨ha1, ha2⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
      have h2 : 2 ≤ (B p1 ∩ B p2).card := by
        calc
          2 = ({ab.1, ab.2} : Finset α).card := (Finset.card_pair hab).symm
          _ ≤ (B p1 ∩ B p2).card := Finset.card_le_card hsub
      exact hne (hlin p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 h2)
    have hsub_u : Bad.biUnion pairOf ⊆ Finset.univ.biUnion (fun c : Fin K => (block c) ×ˢ (block c)) := by
      intro ab hab
      obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp hab
      obtain ⟨hoff, hblk⟩ := Finset.mem_filter.mp hmem
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hoff
      have hpP := (Finset.mem_filter.mp hp).1
      refine Finset.mem_biUnion.mpr ⟨blk ab.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨(hB p hpP).1 ha, rfl⟩
      · exact Finset.mem_filter.mpr ⟨(hB p hpP).1 hb, hblk.symm⟩
    calc
      2 * Bad.card = ∑ _p ∈ Bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Bad, (pairOf p).card := Finset.sum_le_sum hp_ge2
      _ = (Bad.biUnion pairOf).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.biUnion (fun c : Fin K => (block c) ×ˢ (block c))).card := Finset.card_le_card hsub_u
      _ ≤ ∑ c : Fin K, ((block c) ×ˢ (block c)).card := Finset.card_biUnion_le
      _ = ∑ c : Fin K, (block c).card * (block c).card := by
        refine Finset.sum_congr rfl fun c _ => Finset.card_product _ _
  have hBad_real : (Bad.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have hblk_sq : ∀ c : Fin K, (block c).card * (block c).card ≤ (n / K + 1) * (n / K + 1) :=
      fun c => Nat.mul_le_mul (hblock_card c) (hblock_card c)
    have h2B_nat : 2 * Bad.card ≤ K * ((n / K + 1) * (n / K + 1)) := by
      calc
        2 * Bad.card ≤ ∑ c : Fin K, (block c).card * (block c).card := hBad_card
        _ ≤ ∑ _c : Fin K, (n / K + 1) * (n / K + 1) := Finset.sum_le_sum fun c _ => hblk_sq c
        _ = K * ((n / K + 1) * (n / K + 1)) := by simp
    have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 4 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLge
      linarith
    have hdiv_le : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hKr]
      exact_mod_cast Nat.div_mul_le_self n K
    have hsum_le : ((n / K : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) / (K : ℝ)) := by
      have : (n : ℝ) / (4 * (K : ℝ)) ≤ (n : ℝ) / (K : ℝ) := by
        apply div_le_div_of_nonneg_left hnr.le hKr
        linarith
      linarith
    have h2B_r : 2 * (Bad.card : ℝ) ≤ (K : ℝ) * (((n / K : ℕ) : ℝ) + 1) ^ 2 := by
      have h' : ((2 * Bad.card : ℕ) : ℝ) ≤ ((K * ((n / K + 1) * (n / K + 1)) : ℕ) : ℝ) := by
        exact_mod_cast h2B_nat
      push_cast at h'
      nlinarith
    have hsq : (((n / K : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * ((n : ℝ) / (K : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    have hmul : (K : ℝ) * (((n / K : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 / (K : ℝ) := by
      have h1 : (K : ℝ) * (((n / K : ℕ) : ℝ) + 1) ^ 2 ≤ (K : ℝ) * (2 * ((n : ℝ) / (K : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hKr.le
      have h2 : (K : ℝ) * (2 * ((n : ℝ) / (K : ℝ))) ^ 2 = 4 * (n : ℝ) ^ 2 / (K : ℝ) := by
        field_simp; ring
      linarith
    have h4K : 4 * (n : ℝ) ^ 2 / (K : ℝ) ≤ η * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hKr]
      have h1 : 4 ≤ (K : ℝ) * η := (div_le_iff₀ hη).mp hKge
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hGood_real : (η / 2) * (n : ℝ) ^ 2 ≤ (Good.card : ℝ) := by
    have hsplit : Good.card + Bad.card = P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
    have hsplit_r : (Good.card : ℝ) + (Bad.card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsplit
    linarith
  let Tuple := Fin 4 → Fin K
  have hGood_tuple : ∀ p ∈ Good, ∃ c : Tuple, StrictMono c ∧ ∀ k : Fin 4, ∃ a ∈ block (c k), a ∈ B p := by
    intro p hp
    obtain ⟨hpP, hpnotB⟩ := Finset.mem_sdiff.mp hp
    have hblkinj : Set.InjOn blk (B p : Set α) := by
      intro a ha b hb heq
      by_contra hne
      exact hpnotB (Finset.mem_filter.mpr ⟨hpP, a, ha, b, hb, hne, heq⟩)
    let Cset : Finset (Fin K) := (B p).image blk
    have hCcard : Cset.card = 4 := by
      rw [Finset.card_image_of_injOn hblkinj, (hB p hpP).2]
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
      obtain ⟨a, haB, hab⟩ := Finset.mem_image.mp hmem
      exact ⟨a, Finset.mem_filter.mpr ⟨(hB p hpP).1 haB, hab⟩, haB⟩
  let GoodTuples : Finset Tuple := Finset.univ.filter (fun c : Tuple => StrictMono c)
  let bucket : Tuple → Finset β := fun c =>
    Good.filter (fun p => ∀ k : Fin 4, ∃ a ∈ block (c k), a ∈ B p)
  have hcov : Good ⊆ GoodTuples.biUnion bucket := by
    intro p hp
    obtain ⟨c, hcmono, hchit⟩ := hGood_tuple p hp
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmono⟩,
      Finset.mem_filter.mpr ⟨hp, hchit⟩⟩
  have hGT_ne : GoodTuples.Nonempty := by
    have hG_pos : 0 < Good.card := by
      have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hpos : (0 : ℝ) < (Good.card : ℝ) := lt_of_lt_of_le (by positivity) hGood_real
      exact_mod_cast hpos
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hG_pos
    obtain ⟨c0, hc0mono, _⟩ := hGood_tuple p0 hp0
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
      _ = GoodTuples.card * (bucket c0).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K ^ 4 * (bucket c0).card := Nat.mul_le_mul_right _ hGT_card
  have hbucket_real : (2 * δ) * (n : ℝ) ^ 2 ≤ ((bucket c0).card : ℝ) := by
    have hmul_r : (Good.card : ℝ) ≤ (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) := by
      have h' : (Good.card : ℝ) ≤ ((K ^ 4 * (bucket c0).card : ℕ) : ℝ) := by exact_mod_cast hGood_le_mul
      push_cast at h'
      exact h'
    have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := by
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      positivity
    have h1 : (η / 2) * (n : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) := hGood_real.trans hmul_r
    have h2 : (K : ℝ) ^ 4 * (2 * δ * (n : ℝ) ^ 2) = (η / 2) * (n : ℝ) ^ 2 := by
      dsimp [δ]; field_simp; ring
    have h3 : (K : ℝ) ^ 4 * (2 * δ * (n : ℝ) ^ 2) ≤ (K : ℝ) ^ 4 * ((bucket c0).card : ℝ) := by linarith
    exact le_of_mul_le_mul_left h3 hK4_pos
  have hc0mono : StrictMono c0 := (Finset.mem_filter.mp hc0GT).2
  let A0 : Fin 4 → Finset α := fun i => block (c0 i)
  have hA0_disj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A0 := by
    intro i _ j _ hij
    dsimp only [Function.onFun, A0]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    exact hij (hc0mono.injective (h1.symm.trans h2))
  have hA0_sum_le : ∑ i : Fin 4, (A0 i).card ≤ n := by
    have hsub : (Finset.univ : Finset (Fin 4)).biUnion A0 ⊆ L := by
      intro a ha
      obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp hai).1
    rw [← Finset.card_biUnion hA0_disj]
    exact Finset.card_le_card hsub
  let t : ℝ := δ * (n : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨A', V', hA'sub, hV'sub, htrans', hloss, hmindeg⟩ :=
    peel_four_partite B t ht (∑ i : Fin 4, (A0 i).card) A0 (bucket c0) rfl
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hV'_pos : (0 : ℝ) < (V'.card : ℝ) := by
    have hsum_r : ∑ i : Fin 4, ((A0 i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA0_sum_le
    have hsum'_nn : (0 : ℝ) ≤ ∑ i : Fin 4, ((A' i).card : ℝ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    have h1 : t * ((∑ i : Fin 4, ((A0 i).card : ℝ)) - ∑ i : Fin 4, ((A' i).card : ℝ)) ≤ t * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : t * (n : ℝ) = δ * (n : ℝ) ^ 2 := by dsimp [t]; ring
    have h3 : δ * (n : ℝ) ^ 2 ≤ (V'.card : ℝ) := by linarith
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    exact lt_of_lt_of_le (by positivity) h3
  have hV'_ne : V'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hV'_pos)
  refine ⟨A', V', hV'sub.trans ((Finset.filter_subset _ Good).trans Finset.sdiff_subset), hV'_ne,
    fun i => (hA'sub i).trans (Finset.filter_subset _ L), ?_, htrans', hmindeg⟩
  intro i j hij a ha b hb
  exact hblk_lt (c0 i) (c0 j) (hc0mono hij) a (hA'sub i ha) b (hA'sub j hb)
