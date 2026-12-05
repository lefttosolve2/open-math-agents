import OMAStatements.S_arxiv_1810_07326
import Mathlib

namespace OMAaux
open OMA.S_arxiv_1810_07326 Finsupp

noncomputable def del (j : ℕ) (Δ : Finset (ℕ →₀ ℕ)) : Finset (ℕ →₀ ℕ) :=
  Δ.filter (fun m => m j = 0)

noncomputable def lnk (j : ℕ) (Δ : Finset (ℕ →₀ ℕ)) : Finset (ℕ →₀ ℕ) :=
  Δ.preimage (fun m => m + single j 1) ((add_left_injective (single j 1)).injOn)

lemma mem_lnk {j : ℕ} {Δ : Finset (ℕ →₀ ℕ)} {m : ℕ →₀ ℕ} :
    m ∈ lnk j Δ ↔ m + single j 1 ∈ Δ := by
  simp [lnk]

lemma del_multi {j : ℕ} {Δ : Finset (ℕ →₀ ℕ)} (h : IsMulticomplex Δ) :
    IsMulticomplex (del j Δ) := by
  intro m hm m' hle
  simp only [del, Finset.mem_filter] at hm ⊢
  refine ⟨h m hm.1 m' hle, ?_⟩
  have := hle j
  omega

lemma lnk_multi {j : ℕ} {Δ : Finset (ℕ →₀ ℕ)} (h : IsMulticomplex Δ) :
    IsMulticomplex (lnk j Δ) := by
  intro m hm m' hle
  rw [mem_lnk] at hm ⊢
  exact h _ hm _ (add_le_add hle le_rfl)

lemma lnk_subset {j : ℕ} {Δ : Finset (ℕ →₀ ℕ)} (h : IsMulticomplex Δ) : lnk j Δ ⊆ Δ := by
  intro m hm
  rw [mem_lnk] at hm
  exact h _ hm _ le_self_add

lemma card_link_aux (j : ℕ) (Δ : Finset (ℕ →₀ ℕ)) (q : ℕ → Prop) [DecidablePred q] :
    (Δ.filter (fun m => m j ≠ 0 ∧ q (degree m))).card
      = ((lnk j Δ).filter (fun m => q (degree m + 1))).card := by
  refine Finset.card_bij' (fun m _ => m - single j 1) (fun m _ => m + single j 1) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, mem_lnk] at hm ⊢
    have hle : single j 1 ≤ m := by
      rw [single_le_iff]; omega
    have hdeg : degree m = degree (m - single j 1) + 1 := by
      conv_lhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, degree_single]
    rw [tsub_add_cancel_of_le hle]
    refine ⟨hm.1, ?_⟩
    rw [← hdeg]; exact hm.2.2
  · intro m hm
    simp only [Finset.mem_filter, mem_lnk] at hm ⊢
    refine ⟨hm.1, by simp, ?_⟩
    rw [map_add, degree_single]; exact hm.2
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hle : single j 1 ≤ m := by
      rw [single_le_iff]; omega
    exact tsub_add_cancel_of_le hle
  · intro m hm
    exact add_tsub_cancel_right m _

lemma fVector_succ_split (j : ℕ) (Δ : Finset (ℕ →₀ ℕ)) (i : ℕ) :
    fVector Δ (i + 1) = fVector (del j Δ) (i + 1) + fVector (lnk j Δ) i := by
  unfold fVector
  have h1 := Finset.card_filter_add_card_filter_not (s := Δ.filter fun m => m.degree = i + 1)
    (fun m => m j = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 := card_link_aux j Δ (fun d => d = i + 1)
  have h3 : (Δ.filter fun m => m.degree = i + 1 ∧ ¬ m j = 0)
      = (Δ.filter fun m => m j ≠ 0 ∧ m.degree = i + 1) := by
    apply Finset.filter_congr; intro m _; tauto
  have h4 : ((lnk j Δ).filter fun m => m.degree + 1 = i + 1)
      = ((lnk j Δ).filter fun m => m.degree = i) := by
    apply Finset.filter_congr; intro m _; omega
  have h5 : (Δ.filter fun m => m.degree = i + 1 ∧ m j = 0)
      = ((del j Δ).filter fun m => m.degree = i + 1) := by
    rw [del, Finset.filter_filter]
    apply Finset.filter_congr; intro m _; tauto
  rw [h3, h2, h4, h5] at h1
  omega

lemma card_split (j : ℕ) (Δ : Finset (ℕ →₀ ℕ)) :
    Δ.card = (del j Δ).card + (lnk j Δ).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Δ) (fun m => m j = 0)
  have h2 := card_link_aux j Δ (fun _ => True)
  simp only [and_true, Finset.filter_true_of_mem, implies_true] at h2
  have h3 : (Δ.filter fun m => ¬ m j = 0) = (Δ.filter fun m => m j ≠ 0) := rfl
  rw [h3, h2] at h1
  rw [del]; omega

lemma fVector_mono {Δ Δ' : Finset (ℕ →₀ ℕ)} (h : Δ ⊆ Δ') (i : ℕ) :
    fVector Δ i ≤ fVector Δ' i :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma macaulay_special : ∀ (N : ℕ) (Δ : Finset (ℕ →₀ ℕ)), Δ.card ≤ N → IsMulticomplex Δ →
    ∀ i, fVector Δ i ≤ i → fVector Δ (i + 1) ≤ fVector Δ i := by
  intro N
  induction N with
  | zero =>
    intro Δ hc _ i _
    have : Δ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    subst this
    simp [fVector]
  | succ N ih =>
    intro Δ hc hΔ i hi
    by_cases hall : ∀ m ∈ Δ, m = 0
    · have : fVector Δ (i + 1) = 0 := by
        unfold fVector
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hd
        rw [hall m hm] at hd
        simp at hd
      omega
    · push Not at hall
      obtain ⟨m, hm, hm0⟩ := hall
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm0 (Finsupp.ext hcon)
      have hx : single j 1 ∈ Δ := hΔ m hm _ (by rw [single_le_iff]; omega)
      have h0 : (0 : ℕ →₀ ℕ) ∈ Δ := hΔ m hm _ (by simp)
      have hd0 : (0 : ℕ →₀ ℕ) ∈ del j Δ := by simp [del, h0]
      have hl0 : (0 : ℕ →₀ ℕ) ∈ lnk j Δ := by rw [mem_lnk]; simpa using hx
      have hcs := card_split j Δ
      have hdpos : 0 < (del j Δ).card := Finset.card_pos.mpr ⟨_, hd0⟩
      have hlpos : 0 < (lnk j Δ).card := Finset.card_pos.mpr ⟨_, hl0⟩
      have ihd := ih (del j Δ) (by omega) (del_multi hΔ)
      have ihl := ih (lnk j Δ) (by omega) (lnk_multi hΔ)
      have hsub := lnk_subset (j := j) hΔ
      cases i with
      | zero =>
        have : 0 < fVector Δ 0 := by
          unfold fVector
          exact Finset.card_pos.mpr ⟨0, by simp [h0]⟩
        omega
      | succ i =>
        have e1 := fVector_succ_split j Δ i
        have e2 := fVector_succ_split j Δ (i + 1)
        have m1 := fVector_mono hsub (i + 1)
        have a1 := ihd (i + 1)
        have a2 := ihl i
        have a3 := ihd i
        by_cases hc2 : fVector (lnk j Δ) i ≤ i
        · have := a2 hc2
          have := a1 (by omega)
          omega
        · have hz : fVector (del j Δ) (i + 1) = 0 := by omega
          have := a1 (by omega)
          omega


lemma sum_fVector_le (Δ : Finset (ℕ →₀ ℕ)) (k : ℕ) :
    ∑ i ∈ Finset.range k, fVector Δ i ≤ Δ.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun m : ℕ →₀ ℕ => degree m)
    (s := Δ.filter (fun m => degree m < k)) (t := Finset.range k) (by
      intro m hm
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm
      simpa using hm.2)
  calc ∑ i ∈ Finset.range k, fVector Δ i = (Δ.filter (fun m => degree m < k)).card := by
        rw [h]
        apply Finset.sum_congr rfl
        intro b hb
        unfold fVector
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro m _
        simp only [Finset.mem_range] at hb
        constructor
        · intro h; exact ⟨by omega, h⟩
        · intro h; exact h.2
    _ ≤ Δ.card := Finset.card_le_card (Finset.filter_subset _ _)

lemma anti_from {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) {i : ℕ} (hi : fVector Δ i ≤ i) :
    ∀ j, i ≤ j → fVector Δ j ≤ fVector Δ i ∧ fVector Δ (j + 1) ≤ fVector Δ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨le_rfl, macaulay_special _ Δ le_rfl hΔ i hi⟩
  | succ j hj ih =>
    refine ⟨ih.2.trans ih.1, ?_⟩
    apply macaulay_special _ Δ le_rfl hΔ
    omega

lemma anti_from' {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) {i : ℕ} (hi : fVector Δ i ≤ i) :
    ∀ a b, i ≤ a → a ≤ b → fVector Δ b ≤ fVector Δ a := by
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact ((anti_from hΔ hi b (ha.trans hb)).2).trans ih

lemma oseq_facts {n : ℕ} {h : ℕ → ℕ} (ho : IsOSequence n h) :
    (∀ i, h i ≤ n) ∧ h n = 0 ∧ (∀ a b, Nat.sqrt (2 * n) ≤ a → a ≤ b → h b ≤ h a) ∧
      (∀ j, Nat.sqrt (2 * n) ≤ j → h j ≤ Nat.sqrt (2 * n)) := by
  obtain ⟨Δ, hne, hΔ, hcard, hf⟩ := ho
  have hfun : h = fVector Δ := funext hf
  subst hfun
  have hsum : ∀ k, ∑ i ∈ Finset.range k, fVector Δ i ≤ n := fun k => hcard ▸ sum_fVector_le Δ k
  have hex : ∃ i, i ≤ Nat.sqrt (2 * n) ∧ fVector Δ i ≤ i := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k, k ≤ Nat.sqrt (2 * n) + 1 →
        k * (k + 1) ≤ 2 * ∑ i ∈ Finset.range k, fVector Δ i := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have := ih (by omega)
        have := hcon k (by omega)
        nlinarith
    have h1 := key (Nat.sqrt (2 * n) + 1) le_rfl
    have h2 := hsum (Nat.sqrt (2 * n) + 1)
    have h3 := Nat.lt_succ_sqrt (2 * n)
    simp only [Nat.succ_eq_add_one] at h3
    nlinarith
  obtain ⟨i0, hi0s, hi0⟩ := hex
  have hz : ∃ i, i ≤ n ∧ fVector Δ i = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i ∈ Finset.range (n + 1), 1 ≤ ∑ i ∈ Finset.range (n + 1), fVector Δ i :=
      Finset.sum_le_sum (fun i hi => by
        have := hcon i (by simp only [Finset.mem_range] at hi; omega)
        omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    have := hsum (n + 1)
    omega
  obtain ⟨i1, hi1n, hi1⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [← hcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
  · have := (anti_from hΔ (i := i1) (by omega) n hi1n).1; omega
  · intro a b ha hab; exact anti_from' hΔ hi0 a b (by omega) hab
  · intro j hj; have := (anti_from hΔ hi0 j (by omega)).1; omega

noncomputable def thr (h : ℕ → ℕ) (s v : ℕ) : ℕ := sInf {j : ℕ | s ≤ j ∧ h j ≤ v}

noncomputable def enc (n : ℕ) (h : ℕ → ℕ) :
    (Fin (Nat.sqrt (2 * n)) → Fin (n + 1)) × (Fin (Nat.sqrt (2 * n)) → Fin (n + 1)) :=
  (fun i => ⟨min (h i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
   fun v => ⟨min (thr h (Nat.sqrt (2 * n)) v) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)

lemma enc_le {n : ℕ} {h h' : ℕ → ℕ} (ho : IsOSequence n h) (ho' : IsOSequence n h')
    (he : enc n h = enc n h') : ∀ j, h' j ≤ h j := by
  obtain ⟨b1, z1, a1, c1⟩ := oseq_facts ho
  obtain ⟨b2, z2, a2, c2⟩ := oseq_facts ho'
  have hsn : Nat.sqrt (2 * n) ≤ n := by
    have : Nat.sqrt (2 * n) < n + 1 := by rw [Nat.sqrt_lt']; nlinarith
    omega
  intro j
  rcases lt_or_ge j (Nat.sqrt (2 * n)) with hj | hj
  · have e := congrArg (fun e => (e.1 ⟨j, hj⟩).val) he
    simp only [enc] at e
    have := b1 j
    have := b2 j
    omega
  · by_cases hv : h j < Nat.sqrt (2 * n)
    · have e := congrArg (fun e => (e.2 ⟨h j, hv⟩).val) he
      simp only [enc] at e
      have m1 : n ∈ {x : ℕ | Nat.sqrt (2 * n) ≤ x ∧ h x ≤ h j} := ⟨hsn, by omega⟩
      have m1' : j ∈ {x : ℕ | Nat.sqrt (2 * n) ≤ x ∧ h x ≤ h j} := ⟨hj, le_rfl⟩
      have m2 : n ∈ {x : ℕ | Nat.sqrt (2 * n) ≤ x ∧ h' x ≤ h j} := ⟨hsn, by omega⟩
      have t1 : thr h (Nat.sqrt (2 * n)) (h j) ≤ n := Nat.sInf_le m1
      have t1' : thr h (Nat.sqrt (2 * n)) (h j) ≤ j := Nat.sInf_le m1'
      have t2 : thr h' (Nat.sqrt (2 * n)) (h j) ≤ n := Nat.sInf_le m2
      have t2' : thr h' (Nat.sqrt (2 * n)) (h j) ∈
          {x : ℕ | Nat.sqrt (2 * n) ≤ x ∧ h' x ≤ h j} := Nat.sInf_mem ⟨n, m2⟩
      have e2 : thr h (Nat.sqrt (2 * n)) (h j) = thr h' (Nat.sqrt (2 * n)) (h j) := by omega
      have := a2 _ j t2'.1 (by omega)
      exact this.trans t2'.2
    · have := c2 j hj
      omega

lemma enc_injOn (n : ℕ) : Set.InjOn (enc n) {h : ℕ → ℕ | IsOSequence n h} := by
  intro h ho h' ho' he
  funext j
  exact le_antisymm (enc_le ho' ho he.symm j) (enc_le ho ho' he j)

lemma oseq_finite (n : ℕ) : {h : ℕ → ℕ | IsOSequence n h}.Finite :=
  Set.Finite.of_injOn (Set.mapsTo_univ _ _) (enc_injOn n) Set.finite_univ

lemma L_le (n : ℕ) : L n ≤ (n + 1) ^ (2 * Nat.sqrt (2 * n)) := by
  have h := Set.ncard_le_ncard_of_injOn (enc n) (fun _ _ => Set.mem_univ _) (enc_injOn n)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  unfold L
  calc _ ≤ _ := h
    _ = _ := by ring

noncomputable def mon (i j : ℕ) : ℕ →₀ ℕ := single 0 i + single j 1

lemma degree_mon (i j : ℕ) : degree (mon i j) = i + 1 := by
  simp [mon, degree_single]

lemma mon_inj {i j i' j' : ℕ} (h : mon i j = mon i' j') : i = i' ∧ j = j' := by
  have hd := congrArg degree h
  rw [degree_mon, degree_mon] at hd
  have hi : i = i' := by omega
  subst hi
  have h2 : single j 1 = single j' 1 := add_left_cancel h
  exact ⟨rfl, Finsupp.single_left_injective one_ne_zero h2⟩

lemma le_mon {i j : ℕ} {m' : ℕ →₀ ℕ} (h : m' ≤ mon i j) :
    m' = 0 ∨ ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ m' = mon i' j' := by
  have hx : ∀ x, m' x ≤ (if 0 = x then i else 0) + (if j = x then 1 else 0) := by
    intro x
    have := h x
    simpa [mon, Finsupp.single_apply] using this
  by_cases hc : j ≠ 0 ∧ m' j ≠ 0
  · obtain ⟨hj0, hmj⟩ := hc
    right
    refine ⟨m' 0, j, ?_, le_rfl, ?_⟩
    · have := hx 0
      simp only [if_true, if_neg hj0] at this
      omega
    · ext x
      have hxx := hx x
      have h0 := hx j
      simp only [mon, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hx0 : 0 = x
      · subst hx0
        simp [hj0]
      · by_cases hxj : j = x
        · subst hxj
          simp only [if_neg hx0, if_true] at h0 ⊢
          omega
        · simp only [if_neg hx0, if_neg hxj] at hxx ⊢
          omega
  · have hsup : m' = single 0 (m' 0) := by
      ext x
      have hxx := hx x
      simp only [Finsupp.single_apply]
      by_cases hx0 : 0 = x
      · subst hx0
        simp
      · simp only [if_neg hx0] at hxx ⊢
        by_cases hxj : j = x
        · subst hxj
          by_contra hne
          exact hc ⟨fun h' => hx0 h'.symm, hne⟩
        · simp only [if_neg hxj] at hxx
          omega
    by_cases hm0 : m' 0 = 0
    · left
      rw [hsup, hm0]
      simp
    · right
      refine ⟨m' 0 - 1, 0, ?_, Nat.zero_le _, ?_⟩
      · have h0 := hx 0
        simp only [if_true] at h0
        by_cases hj0 : j = 0
        · simp only [if_pos hj0] at h0
          omega
        · simp only [if_neg hj0] at h0
          omega
      · rw [mon, ← single_add]
        conv_lhs => rw [hsup]
        congr 1
        omega

noncomputable def star (g : ℕ → ℕ) (K : ℕ) : Finset (ℕ →₀ ℕ) :=
  insert 0 (((Finset.range K).sigma (fun i => Finset.range (g i))).image (fun p => mon p.1 p.2))

lemma mem_star {g : ℕ → ℕ} {K : ℕ} (hK : ∀ i, K ≤ i → g i = 0) {m : ℕ →₀ ℕ} :
    m ∈ star g K ↔ m = 0 ∨ ∃ i j, j < g i ∧ m = mon i j := by
  simp only [star, Finset.mem_insert, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
    Sigma.exists]
  constructor
  · rintro (h | ⟨i, j, ⟨_, hj⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hj, rfl⟩
  · rintro (h | ⟨i, j, hj, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨i, j, ⟨?_, hj⟩, rfl⟩
      by_contra hc
      have := hK i (by omega)
      omega

lemma star_multi {g : ℕ → ℕ} {K : ℕ} (hK : ∀ i, K ≤ i → g i = 0)
    (hanti : ∀ a b, a ≤ b → g b ≤ g a) : IsMulticomplex (star g K) := by
  intro m hm m' hle
  rw [mem_star hK] at hm ⊢
  rcases hm with rfl | ⟨i, j, hj, rfl⟩
  · left
    exact le_antisymm hle (by simp)
  · rcases le_mon hle with h0 | ⟨i', j', hi', hj', rfl⟩
    · exact Or.inl h0
    · exact Or.inr ⟨i', j', by have := hanti i' i hi'; omega, rfl⟩

lemma star_fVector_zero (g : ℕ → ℕ) (K : ℕ) : fVector (star g K) 0 = 1 := by
  unfold fVector
  have : (star g K).filter (fun m => degree m = 0) = {0} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton, degree_eq_zero_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨by simp [star], rfl⟩
  rw [this]
  simp

lemma star_fVector_succ {g : ℕ → ℕ} {K : ℕ} (hK : ∀ i, K ≤ i → g i = 0) (d : ℕ) :
    fVector (star g K) (d + 1) = g d := by
  unfold fVector
  have : (star g K).filter (fun m => degree m = d + 1)
      = (Finset.range (g d)).image (fun j => mon d j) := by
    ext m
    simp only [Finset.mem_filter, mem_star hK, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h0 | ⟨i, j, hj, rfl⟩, hd⟩
      · subst h0
        simp at hd
      · rw [degree_mon] at hd
        have : i = d := by omega
        subst this
        exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Or.inr ⟨d, j, hj, rfl⟩, degree_mon d j⟩
  rw [this, Finset.card_image_of_injective _ (fun j j' h => (mon_inj h).2), Finset.card_range]

lemma star_card (g : ℕ → ℕ) (K : ℕ) : (star g K).card = 1 + ∑ i ∈ Finset.range K, g i := by
  unfold star
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_sigma]
  · simp only [Finset.card_range]
    ring
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨rfl, rfl⟩ := mon_inj h
    rfl
  · simp only [Finset.mem_image, not_exists, not_and]
    intro p _ h
    have := congrArg degree h
    rw [degree_mon] at this
    simp at this

lemma star_oseq {g : ℕ → ℕ} {K : ℕ} (hK : ∀ i, K ≤ i → g i = 0)
    (hanti : ∀ a b, a ≤ b → g b ≤ g a) {n : ℕ} (hn : 1 + ∑ i ∈ Finset.range K, g i = n) :
    IsOSequence n (fun d => if d = 0 then 1 else g (d - 1)) := by
  refine ⟨star g K, ⟨0, by simp [star]⟩, star_multi hK hanti, by rw [star_card, hn], ?_⟩
  intro i
  cases i with
  | zero => simp [star_fVector_zero]
  | succ d => simp [star_fVector_succ hK]


def gT (k n : ℕ) (T : Finset ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then n - 1 - ∑ t ∈ Finset.range k, (2 * (k - 1 - t) + if t ∈ T then 1 else 0)
  else if i ≤ k then 2 * (k - i) + (if (i - 1) ∈ T then 1 else 0) else 0

lemma gT_sum_le (k : ℕ) (T : Finset ℕ) :
    ∑ t ∈ Finset.range k, (2 * (k - 1 - t) + if t ∈ T then 1 else 0) ≤ k * (2 * k - 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.range k)
    (fun t => 2 * (k - 1 - t) + if t ∈ T then 1 else 0) (2 * k - 1) (by
      intro t ht
      simp only [Finset.mem_range] at ht
      split_ifs <;> omega)
  simpa using h

lemma gT_oseq {k n : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k * k + k ≤ n) (T : Finset ℕ) :
    IsOSequence n (fun d => if d = 0 then 1 else gT k n T (d - 1)) := by
  have hS := gT_sum_le k T
  have hkk : k * (2 * k - 1) + (2 * k - 1) + 1 ≤ n := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [this]
    nlinarith
  have hstep : ∀ a, gT k n T (a + 1) ≤ gT k n T a := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [gT, zero_add, if_true, if_neg one_ne_zero, if_pos hk1]
      split_ifs <;> omega
    · simp only [gT, if_neg (Nat.succ_ne_zero a), if_neg (Nat.pos_iff_ne_zero.mp ha)]
      split_ifs <;> omega
  apply star_oseq (K := k + 1)
  · intro i hi
    simp only [gT]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih => exact (hstep b).trans ih
  · rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range k, gT k n T (i + 1)
        = ∑ t ∈ Finset.range k, (2 * (k - 1 - t) + if t ∈ T then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp only [gT, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      rw [if_pos (by omega)]
      have : k - (i + 1) = k - 1 - i := by omega
      rw [this]
    have h2 : gT k n T 0
        = n - 1 - ∑ t ∈ Finset.range k, (2 * (k - 1 - t) + if t ∈ T then 1 else 0) := by
      simp [gT]
    rw [h1, h2]
    omega

lemma gT_succ {k n : ℕ} (T : Finset ℕ) {t : ℕ} (ht : t < k) :
    gT k n T (t + 1) = 2 * (k - (t + 1)) + (if t ∈ T then 1 else 0) := by
  simp only [gT, if_neg (Nat.succ_ne_zero t), Nat.add_sub_cancel]
  rw [if_pos (by omega)]

lemma gT_inj {k n : ℕ} {T T' : Finset ℕ} (hT : T ⊆ Finset.range k) (hT' : T' ⊆ Finset.range k)
    (h : (fun d => if d = 0 then 1 else gT k n T (d - 1))
      = (fun d => if d = 0 then 1 else gT k n T' (d - 1))) : T = T' := by
  ext t
  by_cases ht : t < k
  · have e := congrFun h (t + 2)
    have e2 : t + 2 - 1 = t + 1 := by omega
    simp only [if_neg (by omega : t + 2 ≠ 0), e2, gT_succ T ht, gT_succ T' ht] at e
    have e3 : (if t ∈ T then 1 else 0) = (if t ∈ T' then 1 else 0) := Nat.add_left_cancel e
    by_cases h1 : t ∈ T <;> by_cases h2 : t ∈ T' <;> simp [h1, h2] at e3 ⊢
  · constructor
    · intro h1
      have := hT h1
      simp only [Finset.mem_range] at this
      omega
    · intro h1
      have := hT' h1
      simp only [Finset.mem_range] at this
      omega

lemma L_ge (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k * k + k ≤ n) : 2 ^ k ≤ L n := by
  have hsub : (fun T : Finset ℕ => (fun d => if d = 0 then 1 else gT k n T (d - 1))) ''
      (↑(Finset.range k).powerset : Set (Finset ℕ)) ⊆ {h : ℕ → ℕ | IsOSequence n h} := by
    rintro h ⟨T, _, rfl⟩
    exact gT_oseq hk1 hkn T
  have hinj : Set.InjOn (fun T : Finset ℕ => (fun d => if d = 0 then 1 else gT k n T (d - 1)))
      (↑(Finset.range k).powerset : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hT hT'
    exact gT_inj hT hT' h
  have hle := Set.ncard_le_ncard hsub (oseq_finite n)
  rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powerset,
    Finset.card_range] at hle
  exact hle

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326.main := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 4, 8, by positivity, by norm_num, ?_⟩
  intro n hn
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have hk1 : 1 ≤ Nat.sqrt (n / 3) := Nat.sqrt_pos.mpr (by omega)
    have hkk : Nat.sqrt (n / 3) * Nat.sqrt (n / 3) ≤ n / 3 := Nat.sqrt_le (n / 3)
    have hkk' : n / 3 < (Nat.sqrt (n / 3) + 1) * (Nat.sqrt (n / 3) + 1) :=
      Nat.lt_succ_sqrt (n / 3)
    generalize Nat.sqrt (n / 3) = k at hk1 hkk hkk'
    have h3 : 3 * (k * k) ≤ n := by omega
    have h16 : n ≤ 16 * (k * k) := by
      have : n < 3 * ((k + 1) * (k + 1)) := by omega
      nlinarith
    have hL := OMAaux.L_ge n k hk1 (by nlinarith)
    have hsq : Real.sqrt n ≤ 4 * k := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (n:ℝ) ≤ 16 * ((k:ℝ) * k) := by exact_mod_cast h16
      nlinarith
    calc Real.exp (Real.log 2 / 4 * Real.sqrt n) ≤ Real.exp ((k:ℝ) * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = (2:ℝ) ^ k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ (OMA.S_arxiv_1810_07326.L n : ℝ) := by exact_mod_cast hL
  · have hL := OMAaux.L_le n
    have hsR : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
      have a := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
      have b : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        push_cast
        nlinarith [Real.sq_sqrt hnR]
      exact a.trans b
    generalize Nat.sqrt (2 * n) = s at hL hsR
    have h1 : (n + 1) ^ (2 * s) ≤ n ^ (4 * s) := by
      calc (n + 1) ^ (2 * s) ≤ (n ^ 2) ^ (2 * s) := Nat.pow_le_pow_left (by nlinarith) _
        _ = n ^ (4 * s) := by rw [← pow_mul]; congr 1; ring
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc (OMA.S_arxiv_1810_07326.L n : ℝ) ≤ ((n ^ (4 * s) : ℕ) : ℝ) := by exact_mod_cast hL.trans h1
      _ = Real.exp (((4 * s : ℕ) : ℝ) * Real.log n) := by
          rw [Real.exp_nat_mul, Real.exp_log hn0]
          push_cast
          rfl
      _ ≤ Real.exp (8 * Real.sqrt n * Real.log n) := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hsR hlogn]
