import FormalConjectures.ErdosProblems.«272»

namespace OMA.E272
open Finset

def APSet (X : Finset ℕ) : Prop :=
  ∃ a d : ℕ, ∃ I : ℕ → Prop, (∀ n m, I n → m ≤ n → I m) ∧ I 0 ∧ ∀ x, x ∈ X ↔ ∃ n, I n ∧ x = a + n * d

def runPart (S : Finset ℕ) (z d : ℕ) : Finset ℕ :=
  S.filter fun x => x % d = z % d ∧ ∀ y ∈ Icc (min z x) (max z x), y % d = z % d → y ∈ S

lemma mem_runPart {S : Finset ℕ} {z d x : ℕ} :
    x ∈ runPart S z d ↔ x ∈ S ∧ x % d = z % d ∧ ∀ y, min z x ≤ y → y ≤ max z x → y % d = z % d → y ∈ S := by
  simp only [runPart, mem_filter, mem_Icc, and_imp]

lemma triple_unique {S T : Finset ℕ} (hAP : APSet (S ∩ T)) {z u v : ℕ} (hzu : z ≠ u)
    (hadj : ∀ w ∈ S, ¬ (min z u < w ∧ w < max z u)) (hvS : v ∈ S) (hvR : v ∉ runPart S z (max z u - min z u))
    (hz : z ∈ S ∩ T) (hu : u ∈ S ∩ T) (hv : v ∈ S ∩ T) : False := by
  obtain ⟨a, d, I, hI, _, hX⟩ := hAP
  obtain ⟨i, hIi, hzi⟩ := (hX z).1 hz; obtain ⟨j, hIj, huj⟩ := (hX u).1 hu; obtain ⟨h, hIh, hvh⟩ := (hX v).1 hv
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => hzu (by simp [hzi, huj, h0])
  have hadj' (n : ℕ) (hn : I n) : ¬ (min z u < a + n * d ∧ a + n * d < max z u) :=
    hadj _ (mem_of_mem_inter_left ((hX _).2 ⟨n, hn, rfl⟩))
  have hgap : max z u - min z u = d := by
    have step {p q : ℕ} (hpq : p < q) (hIq : I q) {x y : ℕ} (hx : x = a + p * d) (hy : y = a + q * d)
        (hxy : ∀ n, I n → ¬ (min x y < a + n * d ∧ a + n * d < max x y)) : max x y - min x y = d := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hpq
      have hy' : y = x + t * d + d := by rw [hx, hy, ht]; ring
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [Nat.zero_mul] at hy'; omega
      · exfalso; have hw : a + (p + 1) * d = x + d := by rw [hx]; ring
        have := Nat.le_mul_of_pos_left d ht0
        exact hxy (p + 1) (hI q (p + 1) hIq (by omega)) ⟨by rw [hw]; omega, by rw [hw]; omega⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact step hij hIj hzi huj hadj'
    · exact (hzu (hzi.trans huj.symm)).elim
    · rw [max_comm, min_comm]; exact step hij hIi huj hzi fun n hn => by rw [min_comm, max_comm]; exact hadj' n hn
  rw [hgap] at hvR; apply hvR; rw [mem_runPart]
  refine ⟨hvS, by rw [hzi, hvh, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right], fun y hy1 hy2 hy3 => ?_⟩
  have hay : a ≤ y := by
    have : a ≤ z := by rw [hzi]; exact Nat.le_add_right _ _
    have : a ≤ v := by rw [hvh]; exact Nat.le_add_right _ _
    omega
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hay).1 (by rw [hy3, hzi, Nat.add_mul_mod_self_right] : a % d = y % d)
  have hyn : y = a + n * d := by rw [Nat.mul_comm n d]; omega
  refine mem_of_mem_inter_left ((hX y).2 ⟨n, ?_, hyn⟩)
  rcases le_total i h with hih | hih
  · have : z ≤ v := by rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
    exact hI h n hIh (Nat.le_of_mul_le_mul_right (by omega : n * d ≤ h * d) hd)
  · have : v ≤ z := by rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
    exact hI i n hIi (Nat.le_of_mul_le_mul_right (by omega : n * d ≤ i * d) hd)

lemma sum_bound8 (N : ℕ) : ∑ e ∈ range N, (N / (e + 1) + 1) ^ 2 ≤ 8 * N ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  obtain ⟨D, rfl⟩ : ∃ D, N = D + 1 := ⟨N - 1, by omega⟩
  have hsq : ∀ k, (k + 1) * (∑ d ∈ range (k + 1), ((D + 1) / (d + 1)) ^ 2) + (D + 1) ^ 2 ≤ 2 * (k + 1) * (D + 1) ^ 2 := fun k => by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [sum_range_succ]
      have hq := Nat.mul_div_le (D + 1) (k + 1 + 1)
      generalize ∑ d ∈ range (k + 1), ((D + 1) / (d + 1)) ^ 2 = F at ih ⊢
      generalize (D + 1) / (k + 1 + 1) = q at hq ⊢
      exact Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_le_mul_left (k + 1 + 1) ih, Nat.pow_le_pow_left hq 2, Nat.zero_le ((k + 1 + 1) * q ^ 2)]) (Nat.succ_pos k)
  have h2 : ∑ e ∈ range (D + 1), ((D + 1) / (e + 1) + 1) ^ 2 ≤ 4 * ∑ e ∈ range (D + 1), ((D + 1) / (e + 1)) ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun e he => ?_
    have hq : 1 ≤ (D + 1) / (e + 1) := (Nat.one_le_div_iff (Nat.succ_pos e)).2 (by have := mem_range.1 he; omega)
    generalize (D + 1) / (e + 1) = q at hq ⊢; nlinarith [Nat.mul_le_mul_right q hq]
  have h4 := Nat.le_of_mul_le_mul_left (by nlinarith [hsq D] : (D + 1) * ∑ e ∈ range (D + 1), ((D + 1) / (e + 1)) ^ 2 ≤ (D + 1) * (2 * (D + 1) ^ 2)) (Nat.succ_pos D)
  omega

lemma family_bound (N : ℕ) (hN : 1 ≤ N) (A : Finset (Finset ℕ)) (hA : Erdos272.IsArithInterSet N A) :
    A.card ≤ 20 * N ^ 2 := by
  obtain ⟨hpow, hpair⟩ := hA
  have hsubA : ∀ S ∈ A, S ⊆ Icc 1 N := fun _ hS => mem_powerset.1 (hpow hS)
  have hAP : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → APSet (S ∩ T) := fun S hS T hT hST => by
    obtain ⟨l, hl, a, d, _, hX⟩ := hpair (mem_coe.2 hS) (mem_coe.2 hT) hST
    refine ⟨a, d, fun n => (n : ℕ∞) < l, fun _ _ hn hmn => lt_of_le_of_lt (by exact_mod_cast hmn) hn, by exact_mod_cast hl, fun x => ?_⟩
    change x ∈ (SetLike.coe (S ∩ T) : Set ℕ) ↔ _; rw [hX]; simp only [smul_eq_mul, Set.mem_ofPred_eq, eq_comm, exists_prop]
  have hmeet : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → ∃ x, x ∈ S ∧ x ∈ T := fun S hS T hT hST => by
    obtain ⟨a, _, _, _, hI0, hX⟩ := hAP S hS T hT hST
    have ha := (hX a).2 ⟨0, hI0, by simp⟩; exact ⟨a, mem_of_mem_inter_left ha, mem_of_mem_inter_right ha⟩
  rcases eq_empty_or_nonempty A with rfl | hAne
  · simp
  obtain ⟨K, hKA, hKmin⟩ := exists_min_image A card hAne
  have hKN : K.card ≤ N := by have h := card_le_card (hsubA K hKA); rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  have hch : ∀ S : Finset ℕ, ∃ z u : ℕ, S ∈ A → S ≠ K → 2 ≤ S.card →
      z ∈ S ∧ z ∈ K ∧ u ∈ S ∧ z ≠ u ∧ ∀ w ∈ S, ¬ (min z u < w ∧ w < max z u) := fun S => by
    by_cases h : S ∈ A ∧ S ≠ K ∧ 2 ≤ S.card
    · obtain ⟨hS, hSK, h2⟩ := h; obtain ⟨a, haS, haK⟩ := hmeet S hS K hKA hSK
      have hne : (S.erase a).Nonempty := card_pos.1 (by rw [card_erase_of_mem haS]; omega)
      obtain ⟨u, hu, hmin⟩ := exists_min_image (S.erase a) (fun x => max a x - min a x) hne
      obtain ⟨hua, huS⟩ := mem_erase.1 hu
      exact ⟨a, u, fun _ _ _ => ⟨haS, haK, huS, hua.symm, fun w hw hbtw => by
        have := hmin w (mem_erase.2 ⟨fun h' => by rw [h'] at hbtw; omega, hw⟩); omega⟩⟩
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose z u hzu using hch
  let D (S : Finset ℕ) := max (z S) (u S) - min (z S) (u S)
  let R (S : Finset ℕ) := S \ runPart S (z S) (D S)
  have hPS (S : Finset ℕ) : runPart S (z S) (D S) ⊆ S := filter_subset ..
  have hbasic : ∀ S ∈ A, S ≠ K → 2 ≤ S.card →
      z S ∈ S ∧ z S ∈ K ∧ u S ∈ S ∧ 1 ≤ D S ∧ D S ≤ N ∧ z S ≤ u S + D S ∧ u S ≤ z S + D S := fun S hS hSK h2 => by
    obtain ⟨h1, h2', h3, h4, _⟩ := hzu S hS hSK h2
    have := mem_Icc.1 (hsubA S hS h1); have := mem_Icc.1 (hsubA S hS h3)
    refine ⟨h1, h2', h3, ?_, ?_, ?_, ?_⟩ <;> dsimp [D] <;> omega
  have huniq : ∀ S ∈ A, S ≠ K → 2 ≤ S.card → ∀ T ∈ A, T ≠ S → ∀ v ∈ R S, ¬ (z S ∈ T ∧ u S ∈ T ∧ v ∈ T) :=
    fun S hS hSK h2 T hT hTS v hv ⟨hzT, huT, hvT⟩ => by
      obtain ⟨h1, _, h3, h4, h5⟩ := hzu S hS hSK h2; rw [mem_sdiff] at hv
      exact triple_unique (hAP S hS T hT hTS.symm) h4 h5 hv.1 hv.2 (mem_inter.2 ⟨h1, hzT⟩) (mem_inter.2 ⟨h3, huT⟩) (mem_inter.2 ⟨hv.1, hvT⟩)
  let A0 := A.filter fun S => S.card ≤ 1
  let A1 := A.filter fun S => S ≠ K ∧ 2 ≤ S.card ∧ R S = ∅
  let AI := A.filter fun S => S ≠ K ∧ 2 ≤ S.card ∧ R S ≠ ∅ ∧ S.card ≤ 4 * (R S).card
  let AII := A.filter fun S => S ≠ K ∧ 2 ≤ S.card ∧ R S ≠ ∅ ∧ 4 * (R S).card < S.card
  have hcover : A ⊆ insert K (A0 ∪ (A1 ∪ (AI ∪ AII))) := fun S hS => by
    by_cases h1 : S = K; · exact mem_insert.2 (Or.inl h1)
    refine mem_insert_of_mem ?_
    by_cases h2 : S.card ≤ 1; · exact mem_union_left _ (mem_filter.2 ⟨hS, h2⟩)
    refine mem_union_right _ ?_
    by_cases h3 : R S = ∅; · exact mem_union_left _ (mem_filter.2 ⟨hS, h1, by omega, h3⟩)
    refine mem_union_right _ ?_
    by_cases h4 : S.card ≤ 4 * (R S).card
    · exact mem_union_left _ (mem_filter.2 ⟨hS, h1, by omega, h3, h4⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hS, h1, by omega, h3, by omega⟩)
  have c0 : A0.card ≤ N + 1 := by
    have hsub : A0 ⊆ insert ∅ ((Icc 1 N).image fun x => ({x} : Finset ℕ)) := fun S hS => by
      obtain ⟨hSA, hsm⟩ := mem_filter.1 hS
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [card_eq_zero.1 h0]; exact mem_insert_self _ _
      · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : S.card = 1)
        exact mem_insert_of_mem (mem_image.2 ⟨x, hsubA S hSA (hx ▸ mem_singleton_self x), hx.symm⟩)
    exact (card_le_card hsub).trans ((card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans_eq (by rw [Nat.card_Icc]; simp)))
  have c1 : A1.card ≤ 8 * N ^ 2 := by
    have hlohi : ∀ S : Finset ℕ, ∃ lo hi : ℕ, S ∈ A1 → lo ∈ S ∧ hi ∈ S ∧ ∀ x ∈ S, lo ≤ x ∧ x ≤ hi := fun S => by
      by_cases hS : S ∈ A1
      · have hne : S.Nonempty := card_pos.1 (by have := (mem_filter.1 hS).2.2.1; omega)
        exact ⟨S.min' hne, S.max' hne, fun _ => ⟨S.min'_mem hne, S.max'_mem hne, fun x hx => ⟨S.min'_le x hx, S.le_max' x hx⟩⟩⟩
      · exact ⟨0, 0, fun h => absurd h hS⟩
    choose lo hi hlh using hlohi
    have hall {S} (hRe : R S = ∅) {y} (hy : y ∈ S) : y ∈ runPart S (z S) (D S) :=
      by_contra fun hny => notMem_empty y (hRe ▸ mem_sdiff.2 ⟨hy, hny⟩)
    have hcong {S} (hS : S ∈ A1) {x x'} (hx : x ∈ S) (hx' : x' ∈ S) : x % D S = x' % D S := by
      have hRe := (mem_filter.1 hS).2.2.2
      rw [(mem_runPart.1 (hall hRe hx)).2.1, (mem_runPart.1 (hall hRe hx')).2.1]
    have hconv {S} (hS : S ∈ A1) {x x'} (hx : x ∈ S) (hx' : x' ∈ S) {y} (h1 : x ≤ y) (h2 : y ≤ x') (h3 : y % D S = x % D S) : y ∈ S := by
      have hRe := (mem_filter.1 hS).2.2.2
      obtain ⟨_, e1, f1⟩ := mem_runPart.1 (hall hRe hx); obtain ⟨_, _, f2⟩ := mem_runPart.1 (hall hRe hx')
      rcases le_total (z S) y with hzy | hyz
      · exact f2 y (by omega) (by omega) (h3.trans e1)
      · exact f1 y (by omega) (by omega) (h3.trans e1)
    let U := (range N).biUnion fun e => ({e} : Finset ℕ) ×ˢ (range (N / (e + 1) + 1) ×ˢ range (N / (e + 1) + 1))
    have hmaps : ∀ S ∈ A1, (D S - 1, lo S / D S, hi S / D S) ∈ U := fun S hS => by
      obtain ⟨hSA, hSK, h2, _⟩ := mem_filter.1 hS; obtain ⟨_, _, _, hd1, hd2, _⟩ := hbasic S hSA hSK h2
      obtain ⟨hlo, hhi, _⟩ := hlh S hS; have e1 : D S - 1 + 1 = D S := by omega
      exact mem_biUnion.2 ⟨D S - 1, mem_range.2 (by omega), mem_product.2 ⟨mem_singleton_self _, mem_product.2 ⟨
        mem_range.2 (by rw [e1]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (hsubA S hSA hlo)).2)),
        mem_range.2 (by rw [e1]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (hsubA S hSA hhi)).2))⟩⟩⟩
    have hinj : Set.InjOn (fun S => (D S - 1, lo S / D S, hi S / D S)) (A1 : Set (Finset ℕ)) := fun S hS T hT hcode => by
      have hS' := mem_coe.1 hS; have hT' := mem_coe.1 hT; by_contra hne
      obtain ⟨hSA, hSK, h2S, _⟩ := mem_filter.1 hS'; obtain ⟨hTA, hTK, h2T, _⟩ := mem_filter.1 hT'
      have ⟨h1, h2', h3'⟩ : D S - 1 = D T - 1 ∧ lo S / D S = lo T / D T ∧ hi S / D S = hi T / D T := by simpa using hcode
      have hdd : D S = D T := by have := (hbasic S hSA hSK h2S).2.2.2.1; have := (hbasic T hTA hTK h2T).2.2.2.1; omega
      obtain ⟨x, hxS, hxT⟩ := hmeet S hSA T hTA hne
      obtain ⟨hloS, hhiS, hbS⟩ := hlh S hS'; obtain ⟨hloT, hhiT, hbT⟩ := hlh T hT'
      have h2 : lo S / D S = lo T / D S := by rwa [← hdd] at h2'
      have h3 : hi S / D S = hi T / D S := by rwa [← hdd] at h3'
      have m1 : lo S % D S = lo T % D S := by rw [hcong hS' hloS hxS, hdd, hcong hT' hxT hloT]
      have m2 : hi S % D S = hi T % D S := by rw [hcong hS' hhiS hxS, hdd, hcong hT' hxT hhiT]
      have hll : lo S = lo T := by have e1 := Nat.div_add_mod (lo S) (D S); have e2 := Nat.div_add_mod (lo T) (D S); rw [h2, m1] at e1; omega
      have hhh : hi S = hi T := by have e1 := Nat.div_add_mod (hi S) (D S); have e2 := Nat.div_add_mod (hi T) (D S); rw [h3, m2] at e1; omega
      exact hne (Subset.antisymm (fun w hw => hconv hT' hloT hhiT (hll ▸ (hbS w hw).1) (hhh ▸ (hbS w hw).2) (by rw [← hdd, ← hll]; exact hcong hS' hw hloS))
        (fun w hw => hconv hS' hloS hhiS (hll.symm ▸ (hbT w hw).1) (hhh.symm ▸ (hbT w hw).2) (by rw [hdd, hll]; exact hcong hT' hw hloT)))
    exact ((card_le_card_of_injOn _ (fun S hS => mem_coe.2 (hmaps S (mem_coe.1 hS))) hinj).trans card_biUnion_le).trans
      ((sum_congr rfl fun e _ => by rw [card_product, card_product, card_singleton, card_range, one_mul, sq]).le.trans (sum_bound8 N))
  have cI : AI.card ≤ 4 * (N * N) := by
    rcases eq_empty_or_nonempty AI with hE | ⟨S0, hS0⟩
    · rw [hE]; simp
    have hk : 0 < K.card := by obtain ⟨hSA, hSK, h2, _⟩ := mem_filter.1 hS0; exact card_pos.2 ⟨_, (hbasic S0 hSA hSK h2).2.1⟩
    have hdisj : Set.PairwiseDisjoint (AI : Set (Finset ℕ)) fun S => (R S).image fun v => (z S, u S, v) := fun S hS T hT hST =>
      disjoint_left.2 fun t ht ht' => by
        obtain ⟨v, hv, hvt⟩ := mem_image.1 ht; obtain ⟨v', hv', hvt'⟩ := mem_image.1 ht'
        have ⟨h1, h2, h3⟩ : z T = z S ∧ u T = u S ∧ v' = v := by simpa using hvt'.trans hvt.symm
        obtain ⟨hSA, hSK, h2S, _⟩ := mem_filter.1 (mem_coe.1 hS); obtain ⟨hTA, hTK, h2T, _⟩ := mem_filter.1 (mem_coe.1 hT)
        have hbT := hbasic T hTA hTK h2T
        exact huniq S hSA hSK h2S T hTA hST.symm v hv ⟨h1 ▸ hbT.1, h2 ▸ hbT.2.2.1, sdiff_subset (h3 ▸ hv')⟩
    have hsub : AI.biUnion (fun S => (R S).image fun v => (z S, u S, v)) ⊆ K ×ˢ (Icc 1 N ×ˢ Icc 1 N) := fun t ht => by
      obtain ⟨S, hS, htS⟩ := mem_biUnion.1 ht; obtain ⟨v, hv, rfl⟩ := mem_image.1 htS
      obtain ⟨hSA, hSK, h2, _⟩ := mem_filter.1 hS; have hb := hbasic S hSA hSK h2
      exact mem_product.2 ⟨hb.2.1, mem_product.2 ⟨hsubA S hSA hb.2.2.1, hsubA S hSA (sdiff_subset hv)⟩⟩
    have h1 : ∑ S ∈ AI, (R S).card ≤ K.card * (N * N) := by
      have hc : (AI.biUnion fun S => (R S).image fun v => (z S, u S, v)).card = ∑ S ∈ AI, (R S).card := by
        rw [card_biUnion hdisj]; exact sum_congr rfl fun _ _ => card_image_of_injective _ fun _ _ h => congrArg (fun p => p.2.2) h
      rw [← hc]; exact (card_le_card hsub).trans_eq (by rw [card_product, card_product, Nat.card_Icc]; simp)
    have h2 := card_nsmul_le_sum AI (fun S => 4 * (R S).card) K.card fun S hS => by
      obtain ⟨hSA, _, _, _, h4⟩ := mem_filter.1 hS; exact (hKmin S hSA).trans h4
    rw [smul_eq_mul, ← mul_sum] at h2
    exact Nat.le_of_mul_le_mul_right (h2.trans ((Nat.mul_le_mul_left 4 h1).trans_eq (by ring))) hk
  have cII : AII.card ≤ 5 * (N * N) := by
    have hvch : ∀ S : Finset ℕ, ∃ v : ℕ, R S ≠ ∅ → v ∈ R S := fun S => by
      by_cases h : R S = ∅; · exact ⟨0, fun h' => absurd h h'⟩
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 h; exact ⟨v, fun _ => hv⟩
    choose v hv using hvch
    let q := 2 * N / K.card
    have hDq {S} (hS : S ∈ AII) : D S ≤ q := by
      obtain ⟨hSA, hSK, h2, hRne, h4⟩ := mem_filter.1 hS; obtain ⟨_, hzK, _, hD1, _, _⟩ := hbasic S hSA hSK h2
      have hkpos : 0 < K.card := card_pos.2 ⟨_, hzK⟩
      have hr : 1 ≤ (R S).card := card_pos.2 (nonempty_iff_ne_empty.2 hRne)
      have hcardRP : (R S).card + (runPart S (z S) (D S)).card = S.card := card_sdiff_add_card_eq_card (hPS S)
      have hPle : (runPart S (z S) (D S)).card ≤ N / D S + 1 := by
        have h := card_le_card_of_injOn (· / D S) (s := runPart S (z S) (D S)) (t := range (N / D S + 1))
          (fun x hx => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (hsubA S hSA (hPS S (mem_coe.1 hx)))).2))))
          (fun x hx y hy hxy => by
            have e1 := Nat.div_add_mod x (D S); have e2 := Nat.div_add_mod y (D S); have hxy' : x / D S = y / D S := hxy
            rw [(mem_runPart.1 (mem_coe.1 hx)).2.1, hxy'] at e1; rw [(mem_runPart.1 (mem_coe.1 hy)).2.1] at e2; omega)
        rwa [card_range] at h
      have hmul : ((runPart S (z S) (D S)).card - 1) * D S ≤ N :=
        (Nat.mul_le_mul_right _ (by omega : (runPart S (z S) (D S)).card - 1 ≤ N / D S)).trans (Nat.div_mul_le_self N (D S))
      have hkS := hKmin S hSA
      refine (Nat.le_div_iff_mul_le hkpos).2 ?_
      calc D S * K.card ≤ D S * (2 * ((runPart S (z S) (D S)).card - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (((runPart S (z S) (D S)).card - 1) * D S) := by ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hmul
    have hmaps : ∀ S ∈ AII, (z S, u S + q - z S, v S) ∈ K ×ˢ (range (2 * q + 1) ×ˢ Icc 1 N) := fun S hS => by
      obtain ⟨hSA, hSK, h2, hRne, _⟩ := mem_filter.1 hS; obtain ⟨_, hzK, _, _, _, h1, h2'⟩ := hbasic S hSA hSK h2
      have := hDq hS
      exact mem_product.2 ⟨hzK, mem_product.2 ⟨mem_range.2 (show u S + q - z S < 2 * q + 1 by omega), hsubA S hSA (sdiff_subset (hv S hRne))⟩⟩
    have hinj : Set.InjOn (fun S => (z S, u S + q - z S, v S)) (AII : Set (Finset ℕ)) := fun S hS T hT he => by
      have hS' := mem_coe.1 hS; have hT' := mem_coe.1 hT; by_contra hne
      obtain ⟨hSA, hSK, h2S, hRneS, _⟩ := mem_filter.1 hS'; obtain ⟨hTA, hTK, h2T, hRneT, _⟩ := mem_filter.1 hT'
      have hbS := hbasic S hSA hSK h2S; have hbT := hbasic T hTA hTK h2T
      have h1 : z S = z T := congrArg Prod.fst he
      have h2 : u S + q - z S = u T + q - z T := congrArg (fun p => p.2.1) he
      have h3 : v S = v T := congrArg (fun p => p.2.2) he
      have hu : u S = u T := by have := hDq hS'; have := hDq hT'; omega
      exact huniq S hSA hSK h2S T hTA (Ne.symm hne) (v S) (hv S hRneS) ⟨h1 ▸ hbT.1, hu ▸ hbT.2.2.1, h3 ▸ sdiff_subset (hv T hRneT)⟩
    have hcard : AII.card ≤ K.card * ((2 * q + 1) * N) :=
      (card_le_card_of_injOn _ (fun S hS => mem_coe.2 (hmaps S (mem_coe.1 hS))) hinj).trans_eq (by rw [card_product, card_product, card_range, Nat.card_Icc]; simp)
    have hq : K.card * (2 * q + 1) ≤ 5 * N := by
      have : K.card * q ≤ 2 * N := Nat.mul_div_le (2 * N) K.card
      have : K.card * (2 * q + 1) = 2 * (K.card * q) + K.card := by ring
      omega
    calc AII.card ≤ K.card * (2 * q + 1) * N := by linarith
      _ ≤ 5 * N * N := Nat.mul_le_mul_right N hq
      _ = 5 * (N * N) := by ring
  have t1 := card_le_card hcover; have t2 := card_insert_le K (A0 ∪ (A1 ∪ (AI ∪ AII)))
  have t3 := card_union_le A0 (A1 ∪ (AI ∪ AII)); have t4 := card_union_le A1 (AI ∪ AII); have t5 := card_union_le AI AII
  have hNN : N ≤ N * N := Nat.le_mul_self N; rw [sq] at c1 ⊢; omega

end OMA.E272

theorem OMA.solution : type_of% @Erdos272.erdos_272.variants.isBigO_sq := by
  refine Asymptotics.IsBigO.of_bound 20 (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hle : Erdos272.maxArithInterCard N ≤ 20 * N ^ 2 := csSup_le ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, Finset.card_empty⟩
    (by rintro _ ⟨A, hA, rfl⟩; exact OMA.E272.family_bound N hN A hA)
  simpa [Real.norm_of_nonneg] using (show (Erdos272.maxArithInterCard N : ℝ) ≤ 20 * (N : ℝ) ^ 2 by exact_mod_cast hle)
