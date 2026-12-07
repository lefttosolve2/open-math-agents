import FormalConjectures.ErdosProblems.«541»

open Finset Pointwise

variable {p : ℕ} [hp : Fact p.Prime] (f : Fin p → ZMod p)

private def e541S (W : Finset (Fin p)) (k : ℕ) : Finset (ZMod p) :=
  {x | ∃ I ⊆ W, #I ≤ k ∧ ∑ i ∈ I, f i = x}

private lemma e541U (S : Finset (ZMod p)) (h : p ≤ #S) : S = univ :=
  eq_univ_of_card _ (by have := card_le_univ S; rw [ZMod.card] at this ⊢; omega)

private lemma e541P (k : ℕ) : ∀ W : Finset (Fin p), (∀ i ∈ W, f i ≠ 0) → (∀ y, #{i ∈ W | f i = y} ≤ k) →
    min p (#W + 1) ≤ #(e541S f W k) ∧ (p ≤ #W → ∃ I ⊆ W, I.Nonempty ∧ #I ≤ k ∧ ∑ i ∈ I, f i = 0) := by
  induction k with
  | zero =>
    intro W _ h
    obtain rfl : W = ∅ := eq_empty_of_forall_notMem fun i hi => filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 (h (f i)))) hi rfl
    exact ⟨(min_le_right _ _).trans (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, ∅, by simp⟩⟩), fun h => absurd h (by simp [hp.out.ne_zero])⟩
  | succ k ih =>
    intro W h0 h
    obtain ⟨A, hA, hi, hAW⟩ := exists_subset_injOn_image_eq_of_surjOn (W : Set (Fin p)) (W.image f) (by rw [coe_image]; exact Set.surjOn_image f _)
    have hA : A ⊆ W := by exact_mod_cast hA
    have h' y : #{i ∈ W \ A | f i = y} ≤ k := by
      by_cases hy : y ∈ A.image f
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
        have := card_le_card (show {i ∈ W \ A | f i = f j} ⊆ {i ∈ W | f i = f j}.erase j from fun i hi => by
          simp only [mem_filter, mem_sdiff, mem_erase] at hi ⊢; exact ⟨fun e => hi.1.2 (e ▸ hj), hi.1.1, hi.2⟩)
        rw [card_erase_of_mem (by simp [hA hj])] at this; have := h (f j); omega
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi e => hy (hAW ▸ mem_image.2 ⟨i, (mem_sdiff.1 hi).1, e⟩))]; omega
    have h1 := (ih (W \ A) (fun i hi => h0 i (mem_sdiff.1 hi).1) h').1
    have hc : #(A.image f) = #A := card_image_of_injOn hi
    have := card_sdiff_of_subset hA; have := card_le_card hA; have : #(W.image f) = #A := hAW ▸ hc
    have hS : (e541S f (W \ A) k).Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, ∅, by simp⟩⟩
    have step {x} (hx : x ∈ A.image f + e541S f (W \ A) k) : ∃ I ⊆ W, I.Nonempty ∧ #I ≤ k + 1 ∧ ∑ i ∈ I, f i = x := by
      obtain ⟨b, hb, s, hs, rfl⟩ := mem_add.1 hx; obtain ⟨I, hI, hk, rfl⟩ := (mem_filter.1 hs).2
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hb; have hjI : j ∉ I := fun h => (mem_sdiff.1 (hI h)).2 hj
      exact ⟨insert j I, insert_subset (hA hj) (hI.trans sdiff_subset), insert_nonempty _ _, by rw [card_insert_of_notMem hjI]; omega, sum_insert hjI⟩
    refine ⟨le_trans ?_ (card_le_card (s := insert 0 (A.image f) + e541S f (W \ A) k) fun x hx => ?_), fun hpW => ?_⟩
    · have := ZMod.cauchy_davenport hp.out (insert_nonempty 0 (A.image f)) hS
      rw [card_insert_of_notMem (by simp; exact fun i hi => h0 i (hA hi)), hc] at this; omega
    · obtain ⟨b, hb, s, hs, rfl⟩ := mem_add.1 hx
      rcases mem_insert.1 hb with rfl | hb
      · obtain ⟨I, hI, hk, rfl⟩ := (mem_filter.1 hs).2; exact mem_filter.2 ⟨mem_univ _, I, hI.trans sdiff_subset, by omega, by simp⟩
      · obtain ⟨I, a1, -, a3, a4⟩ := step (add_mem_add hb hs); exact mem_filter.2 ⟨mem_univ _, I, a1, a3, a4⟩
    · have hAne : (A.image f).Nonempty := card_pos.1 (by have := card_pos.2 ((card_pos.1 (by have := hp.out.pos; omega : 0 < #W)).image f); omega)
      have := ZMod.cauchy_davenport hp.out hAne hS; have := hAne.card_pos
      exact step (e541U (A.image f + e541S f (W \ A) k) (by omega) ▸ mem_univ 0)

private lemma e541E {r : ℕ} (H : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, f i = 0 → #S = r) (i₀ : Fin p)
    (k : ℕ) (hk : k + r < p) (h0 : ∀ i ≠ i₀, f i ≠ 0) (h : ∀ y, #{i ∈ univ.erase i₀ | f i = y} ≤ k) : False := by
  have h1 := (e541P f k (univ.erase i₀) (fun i hi => h0 i (ne_of_mem_erase hi)) h).1
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  obtain ⟨I, hI, hIk, e⟩ := (mem_filter.1 (e541U (e541S f (univ.erase i₀) k) (by omega) ▸ mem_univ (∑ i, f i))).2
  have := H Iᶜ (ne_empty_of_mem (mem_compl.2 fun h => (mem_erase.1 (hI h)).1 rfl))
    (by have := sum_compl_add_sum I f; rw [e] at this; simpa using this)
  rw [card_compl, Fintype.card_fin] at this; omega

private lemma e541M1 {r : ℕ} (H : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, f i = 0 → #S = r)
    (h0 : ∀ i, f i ≠ 0) (hm : ∀ y, #{j | f j = y} ≤ #{j | f j = 1}) : ∃ q, ∀ i, f i = 1 ∨ f i = q := by
  have p2 := hp.out.two_le; have po := hp.out.eq_two_or_odd
  obtain ⟨I, -, hI, hIk, hI0⟩ := (e541P f _ univ (fun i _ => h0 i) hm).2 (by simp)
  have hr := H I hI.ne_empty hI0; have r0 := hI.card_pos
  have r1 : r ≠ 1 := fun e => let ⟨a, ha⟩ := card_eq_one.1 (hr.trans e); h0 a (by simpa [ha] using hI0)
  set F : Finset (Fin p) := {j | f j = 1} with hF
  have hl : p + 1 ≤ #F + r := by_contra fun hc => by
    obtain ⟨i₀, hi₀⟩ : F.Nonempty := card_pos.1 (by omega)
    refine e541E f H i₀ (p - r - 1) (by omega) (fun i _ => h0 i) fun y => ?_
    by_cases hy : y = 1
    · have := card_le_card (show {i ∈ univ.erase i₀ | f i = y} ⊆ F.erase i₀ from fun i hi => by simp_all [F])
      rw [card_erase_of_mem hi₀] at this; omega
    · have := card_le_card (filter_subset_filter (fun i => f i = y) (subset_univ (univ.erase i₀)))
      have := hm y; have h3 := card_le_univ (({j | f j = y} : Finset (Fin p)) ∪ F)
      rw [card_union_of_disjoint (disjoint_filter.2 fun j _ e1 e2 => hy (e1.symm.trans e2)), Fintype.card_fin, ← hF] at h3; omega
  let v (i : Fin p) : ℕ := (f i).val
  have vc i : ((v i : ℕ) : ZMod p) = f i := ZMod.natCast_zmod_val _
  have v0 i (hi : f i ≠ 1) : 2 ≤ v i := by
    have a := vc i; have : v i ≠ 0 := fun e => h0 i (by simpa [e] using a.symm)
    have : v i ≠ 1 := fun e => hi (by simpa [e] using a.symm); omega
  have key (U : Finset (Fin p)) (hU : ∀ i ∈ U, f i ≠ 1) (hne : U.Nonempty) (h1 : p ≤ #F + ∑ i ∈ U, v i) (h2 : ∑ i ∈ U, v i ≤ p) :
      ∑ i ∈ U, v i + r = #U + p := by
    obtain ⟨J, hJF, hJc⟩ := exists_subset_card_eq (n := p - ∑ i ∈ U, v i) (s := F) (by omega)
    have hd : Disjoint U J := disjoint_left.2 fun i hi hj => hU i hi (mem_filter.1 (hJF hj)).2
    have := H (U ∪ J) (fun h => hne.ne_empty (union_eq_empty.1 h).1) (by
      rw [sum_union hd, sum_congr rfl fun i hi => (mem_filter.1 (hJF hi)).2, ← sum_congr rfl fun i _ => vc i, ← Nat.cast_sum]
      simp only [sum_const, nsmul_eq_mul, mul_one, hJc]; rw [← Nat.cast_add, Nat.add_sub_cancel' h2, ZMod.natCast_self])
    rw [card_union_of_disjoint hd] at this; omega
  set T : Finset (Fin p) := {j | ¬ f j = 1}
  have mT {j} : j ∈ T ↔ f j ≠ 1 := by simp [T]
  have hT : #F + #T = p := by simpa [F, T] using card_filter_add_card_filter_not (s := (univ : Finset (Fin p))) (fun j => f j = 1)
  by_cases hs : ∃ i₁, f i₁ ≠ 1 ∧ p ≤ #F + v i₁
  · obtain ⟨i₁, h1, h2⟩ := hs
    have A i (hi : f i ≠ 1) (h : p ≤ #F + v i) : v i + r = 1 + p := by
      simpa using key {i} (by simpa using hi) (by simp) (by simpa using h) (by simpa using (ZMod.val_lt (f i)).le)
    refine ⟨((p + 1 - r : ℕ) : ZMod p), fun i => or_iff_not_imp_left.2 fun hi => ?_⟩
    have : v i + r = 1 + p := if h : p ≤ #F + v i then A i hi h else by
      have hne : i₁ ≠ i := fun e => h (e ▸ h2); have := A i₁ h1 h2; have := v0 i hi
      by_cases h3 : v i₁ + v i ≤ p
      · have := key {i₁, i} (by simp [h1, hi]) (by simp) (by rw [sum_pair hne]; omega) (by rw [sum_pair hne]; exact h3)
        rw [sum_pair hne, card_pair hne] at this; omega
      · omega
    rw [← vc i]; congr 1; omega
  · push Not at hs; refine ⟨0, fun i => .inl (by_contra fun hi => ?_)⟩
    obtain ⟨i₀, hi₀, hmx⟩ := exists_max_image T v ⟨i, mT.2 hi⟩
    obtain ⟨V, hV, hVm⟩ := exists_max_image (T.powerset.filter fun V => i₀ ∈ V ∧ #F + ∑ j ∈ V, v j < p) card
      ⟨{i₀}, by simpa using ⟨hi₀, hs i₀ (mT.1 hi₀)⟩⟩
    simp only [mem_filter, mem_powerset] at hV hVm; obtain ⟨hVT, hiV, hVs⟩ := hV
    have t2 W (hW : W ⊆ T) : 2 * #W ≤ ∑ j ∈ W, v j := by
      simpa [mul_comm] using card_nsmul_le_sum W v 2 fun j hj => v0 j (mT.1 (hW hj))
    have := t2 V hVT; have := v0 i₀ (mT.1 hi₀)
    obtain ⟨i₁, hi₁, hi₁V⟩ := exists_mem_notMem_of_card_lt_card (by omega : #V < #T)
    have c1 : p ≤ #F + (v i₁ + ∑ j ∈ V, v j) := by_contra fun hc => by
      have := hVm (insert i₁ V) ⟨insert_subset hi₁ hVT, mem_insert_of_mem hiV, by rw [sum_insert hi₁V]; omega⟩
      rw [card_insert_of_notMem hi₁V] at this; omega
    have hUT : insert i₁ V ⊆ T := insert_subset hi₁ hVT; have := hs i₁ (mT.1 hi₁)
    have c3 := key (insert i₁ V) (fun j hj => mT.1 (hUT hj)) (insert_nonempty _ _)
      (by rw [sum_insert hi₁V]; omega) (by rw [sum_insert hi₁V]; omega)
    rw [sum_insert hi₁V, card_insert_of_notMem hi₁V] at c3
    obtain ⟨i₂, hi₂, hi₂U⟩ := exists_mem_notMem_of_card_lt_card (by rw [card_insert_of_notMem hi₁V]; omega : #(insert i₁ V) < #T)
    have := v0 i₂ (mT.1 hi₂); have := hmx i₂ hi₂; have := add_sum_erase V v hiV
    have d3 := t2 (V.erase i₀) ((erase_subset _ _).trans hVT); rw [card_erase_of_mem hiV] at d3
    have d4 : p < v i₂ + (v i₁ + ∑ j ∈ V, v j) := by_contra fun hc => by
      have := key (insert i₂ (insert i₁ V)) (fun j hj => mT.1 (insert_subset hi₂ hUT hj)) (insert_nonempty _ _)
        (by rw [sum_insert hi₂U, sum_insert hi₁V]; omega) (by rw [sum_insert hi₂U, sum_insert hi₁V]; omega)
      rw [sum_insert hi₂U, sum_insert hi₁V, card_insert_of_notMem hi₂U, card_insert_of_notMem hi₁V] at this; omega
    have : 0 < #V := card_pos.2 ⟨i₀, hiV⟩; omega

theorem OMA.solution : type_of% @Erdos541.erdos_541.variants.large_primes :=
  Filter.Eventually.of_forall fun p hp a ⟨r, H⟩ => by
    haveI := Fact.mk hp
    suffices ∃ x y, ∀ i, a i = x ∨ a i = y by
      obtain ⟨x, y, h⟩ := this
      exact (Set.ncard_le_ncard (Set.range_subset_iff.2 fun i => by simpa using h i) (Set.toFinite {x, y})).trans
        ((Set.ncard_insert_le x {y}).trans (by simp))
    have p2 := hp.two_le
    by_cases hz : ∃ z, a z = 0
    · obtain ⟨z, hz⟩ := hz; obtain rfl : 1 = r := H {z} (by simp) (by simpa)
      have h0 i (hi : i ≠ z) : a i ≠ 0 := fun e => by
        have := H {i, z} (by simp) (by simp [sum_pair hi, e, hz]); rw [card_pair hi] at this; omega
      by_contra hc; push Not at hc
      refine e541E a H z (p - 2) (by omega) h0 fun y => ?_
      obtain ⟨i, hi0, hiy⟩ := hc 0 y
      have := card_le_card (show {j ∈ univ.erase z | a j = y} ⊆ (univ.erase z).erase i from fun j hj => by
        simp at hj ⊢; exact ⟨fun e => hiy (e ▸ hj.2), hj.1⟩)
      rw [card_erase_of_mem (by simp; exact fun e => hi0 (e ▸ hz)), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this; omega
    · push Not at hz
      obtain ⟨c, -, hc⟩ := exists_max_image (univ : Finset (ZMod p)) (fun y => #{j | a j = y}) ⟨0, mem_univ _⟩
      have c0 : c ≠ 0 := fun e => by
        have := hc (a ⟨0, hp.pos⟩) (mem_univ _); rw [e, card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => hz j)] at this
        exact filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) (mem_univ _) rfl
      obtain ⟨q, hq⟩ := e541M1 (fun i => c⁻¹ * a i) (r := r)
        (fun S hS h => H S hS (by rw [← mul_sum] at h; simpa [c0] using h))
        (fun i => mul_ne_zero (inv_ne_zero c0) (hz i)) fun y => by simpa [inv_mul_eq_iff_eq_mul₀ c0] using hc (c * y) (mem_univ _)
      exact ⟨c, c * q, fun i => (hq i).imp (fun h => by simpa using (inv_mul_eq_iff_eq_mul₀ c0).1 h) (inv_mul_eq_iff_eq_mul₀ c0).1⟩
