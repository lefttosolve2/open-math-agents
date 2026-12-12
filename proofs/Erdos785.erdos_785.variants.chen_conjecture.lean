import FormalConjectures.ErdosProblems.«785»

/-! Formal proof of Chen's conjecture on additive complements (Zhang 2026). -/

namespace E785

open Filter Finset Erdos785
open scoped Classical

noncomputable def initial (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (· ∈ A)

@[simp] lemma mem_initial {A : Set ℕ} {x a : ℕ} : a ∈ initial A x ↔ a ∈ A ∧ a ≤ x := by
  simp [initial, and_comm]

lemma initial_card {A : Set ℕ} (h0 : 0 ∉ A) (x : ℕ) : (initial A x).card = counting A x := by
  rw [← Set.ncard_coe_finset, counting]
  congr 1; ext a
  simp only [mem_coe, mem_initial, Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun ⟨ha, hl⟩ => ⟨ha, Nat.pos_of_ne_zero fun h => h0 (h ▸ ha), hl⟩, fun h => ⟨h.1, h.2.2⟩⟩

lemma initial_mono (A : Set ℕ) {x y : ℕ} (h : x ≤ y) : initial A x ⊆ initial A y :=
  fun _ ha => mem_initial.mpr ⟨(mem_initial.mp ha).1, (mem_initial.mp ha).2.trans h⟩

lemma initial_large {A : Set ℕ} (hA : A.Infinite) (k : ℕ) :
    ∃ N, ∀ x ≥ N, k ≤ (initial A x).card := by
  obtain ⟨s, hs, hk⟩ := hA.exists_subset_card_eq k
  exact ⟨s.sup id, fun x hx => hk ▸ card_le_card fun a ha => mem_initial.mpr ⟨hs ha, (le_sup (f := id) ha).trans hx⟩⟩

noncomputable def overflow (A B : Set ℕ) (X : ℕ) : Finset (ℕ × ℕ) :=
  (range (X + 1) ×ˢ range (X + 1)).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ B ∧ X < p.1 + p.2)

@[simp] lemma mem_overflow {A B : Set ℕ} {X a b : ℕ} :
    (a, b) ∈ overflow A B X ↔ a ≤ X ∧ b ≤ X ∧ a ∈ A ∧ b ∈ B ∧ X < a + b := by
  simp [overflow, and_assoc]

lemma overflow_swap (A B : Set ℕ) (X : ℕ) : (overflow B A X).card = (overflow A B X).card := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)
  all_goals rintro ⟨a, b⟩ h; simpa [mem_overflow, Nat.add_comm, and_comm, and_left_comm, and_assoc] using h

lemma limsup_bound (A B : Set ℕ)
    (h : limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop < ((3 / 2 : ℝ) : EReal)) :
    ∃ κ : ℝ, 1 < κ ∧ κ < 3 / 2 ∧ ∀ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) ≤ κ * x := by
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hc2' : c < 3 / 2 := EReal.coe_lt_coe_iff.mp hc2
  have hk : (5 / 4 : ℝ) ≤ max c (5 / 4) := le_max_right _ _
  refine ⟨max c (5 / 4), by linarith, max_lt hc2' (by norm_num), ?_⟩
  have hlt : limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop <
      ((max c (5 / 4) : ℝ) : EReal) := lt_of_lt_of_le hc1 (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1] with x hx hx1
  have hx' : (counting A x * counting B x : ℝ) / (x : ℝ) < max c (5 / 4) := EReal.coe_lt_coe_iff.mp hx
  exact ((div_lt_iff₀ (by exact_mod_cast hx1 : (0 : ℝ) < x)).mp hx').le

noncomputable def fr_rep (A B : Set ℕ) (n : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)).card

lemma fr_identity (A B : Set ℕ) (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) (X : ℕ) :
    counting A X * counting B X = ∑ n ∈ range (X + 1), fr_rep A B n + (overflow A B X).card := by
  have hbox : counting A X * counting B X =
      ((range (X + 1) ×ˢ range (X + 1)).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ B)).card := by
    rw [← initial_card hA0, ← initial_card hB0, initial, initial, filter_product, card_product]
  have hsplit := card_filter_add_card_filter_not
    (s := (range (X + 1) ×ˢ range (X + 1)).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ B))
    (fun p : ℕ × ℕ => p.1 + p.2 ≤ X)
  rw [filter_filter, filter_filter] at hsplit
  have hR : ((range (X + 1) ×ˢ range (X + 1)).filter (fun p : ℕ × ℕ => (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 + p.2 ≤ X)).card =
      ∑ n ∈ range (X + 1), fr_rep A B n := by
    rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) (t := range (X + 1))]
    · refine sum_congr rfl fun n hn => ?_
      unfold fr_rep; congr 1; ext p
      simp only [mem_filter, mem_product, mem_range] at hn ⊢
      exact ⟨fun ⟨⟨⟨_, _⟩, ⟨ha, hb⟩, _⟩, heq⟩ => ⟨⟨by omega, by omega⟩, ha, hb, heq⟩,
             fun ⟨⟨_, _⟩, ha, hb, heq⟩ => ⟨⟨⟨by omega, by omega⟩, ⟨ha, hb⟩, by omega⟩, heq⟩⟩
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hp ⊢
      omega
  have hT : ((range (X + 1) ×ˢ range (X + 1)).filter (fun p : ℕ × ℕ => (p.1 ∈ A ∧ p.2 ∈ B) ∧ ¬ p.1 + p.2 ≤ X)) =
      overflow A B X := by
    ext p; simp only [overflow, mem_filter, not_le, and_assoc]
  rw [hR, hT] at hsplit; rw [hbox, ← hsplit]

lemma fr_eventually_const (P : ℕ → ℕ) (hP : Monotone P) (M : ℕ) (hM : ∀ X, P X ≤ M) :
    ∃ X₁, ∀ X, X₁ ≤ X → P X = P X₁ := by
  by_contra hcon0
  have hcon : ∀ X₁, ∃ X, X₁ ≤ X ∧ P X ≠ P X₁ := fun X₁ => by
    by_contra h; exact hcon0 ⟨X₁, fun X hX => by by_contra h'; exact h ⟨X, hX, h'⟩⟩
  have key : ∀ k, ∃ X, k ≤ P X := fun k => by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨X, hX⟩ := ih; obtain ⟨X', hXX', hne⟩ := hcon X; have := hP hXX'; exact ⟨X', by omega⟩
  obtain ⟨X, hX⟩ := key (M + 1); have := hM X; omega

abbrev UniqueFrom (A B : Set ℕ) (n₀ : ℕ) :=
  ∀ n, n₀ ≤ n → ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n

lemma bounded_excess (A B : Set ℕ) (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) (hAB : IsAdditiveComplement A B)
    (hnot : ¬ Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop) :
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧ UniqueFrom A B n₀) ∧
    ∃ K : ℕ, ∃ᶠ X : ℕ in atTop, counting A X * counting B X ≤ X + K ∧ (overflow A B X).card ≤ K := by
  have hb : ∃ b : ℝ, ∃ᶠ X : ℕ in atTop, (counting A X * counting B X : ℝ) - X < b := by
    by_contra hcon; apply hnot; rw [tendsto_atTop]; intro b
    have h1 : ¬ ∃ᶠ X : ℕ in atTop, (counting A X * counting B X : ℝ) - X < b := fun h => hcon ⟨b, h⟩
    rw [not_frequently] at h1
    filter_upwards [h1] with X hX; exact not_lt.mp hX
  obtain ⟨b, hb⟩ := hb
  obtain ⟨K₁, hfreq⟩ : ∃ K₁ : ℕ, ∃ᶠ X : ℕ in atTop, counting A X * counting B X ≤ X + K₁ := by
    refine ⟨⌈b⌉₊, hb.mono fun X hX => ?_⟩
    have h2 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have h3 : ((counting A X * counting B X : ℕ) : ℝ) < ((X + ⌈b⌉₊ : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.cast_lt.mp h3).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hAB
  have hrN : ∀ n, N ≤ n → 1 ≤ fr_rep A B n := fun n hn => by
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hN n hn)
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ha, hb, hab⟩⟩
  have hid := fr_identity A B hA0 hB0
  have hsub (X M : ℕ) : ∑ n ∈ Ico M (X + 1), fr_rep A B n ≤ ∑ n ∈ range (X + 1), fr_rep A B n :=
    sum_le_sum_of_subset fun n hn => mem_range.mpr (mem_Ico.mp hn).2
  let P (X : ℕ) := ∑ n ∈ Ico N (X + 1), (fr_rep A B n - 1)
  have hPmono : Monotone P := fun _ _ h => sum_le_sum_of_subset (Ico_subset_Ico_right (by omega))
  have hsumIco (X : ℕ) : ∑ n ∈ Ico N (X + 1), fr_rep A B n = P X + (X + 1 - N) := by
    have h1 : ∀ n ∈ Ico N (X + 1), fr_rep A B n = (fr_rep A B n - 1) + 1 := fun n hn => by
      have := hrN n (mem_Ico.mp hn).1; omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hPfreq : ∃ᶠ X in atTop, P X ≤ K₁ + N := hfreq.mono fun X hX => by
    have h1 := hid X; have h2 := hsub X N; have h3 := hsumIco X; omega
  have hPbdd (X : ℕ) : P X ≤ K₁ + N := by
    obtain ⟨Y, hY, hXY⟩ := (hPfreq.and_eventually (eventually_ge_atTop X)).exists
    exact (hPmono hXY).trans hY
  obtain ⟨X₁, hconst⟩ := fr_eventually_const P hPmono (K₁ + N) hPbdd
  have hr1 (n : ℕ) (hn1 : X₁ + 1 ≤ n) (hn2 : N ≤ n) : fr_rep A B n = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e1 := hconst (m + 1) (by omega); have e2 := hconst m (by omega)
    have e3 : P (m + 1) = P m + (fr_rep A B (m + 1) - 1) := by dsimp [P]; rw [sum_Ico_succ_top (by omega)]
    have e4 := hrN (m + 1) hn2; omega
  refine ⟨⟨max (X₁ + 1) N, by omega, fun n hn => ?_⟩, K₁ + max (X₁ + 1) N, hfreq.mono fun X hX => ⟨by omega, ?_⟩⟩
  · have h1 : fr_rep A B n = 1 := hr1 n (by omega) (by omega)
    unfold fr_rep at h1
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    have hmem := mem_singleton_self p
    rw [← hp, mem_filter] at hmem
    refine ⟨p, hmem.2, fun q ⟨hqa, hqb, hqs⟩ => ?_⟩
    exact mem_singleton.mp (hp ▸ mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hqa, hqb, hqs⟩)
  · have h1 := hid X; have h2 := hsub X (max (X₁ + 1) N)
    have h3 : ∑ n ∈ Ico (max (X₁ + 1) N) (X + 1), fr_rep A B n = X + 1 - max (X₁ + 1) N := by
      rw [sum_congr rfl fun n hn => hr1 n (le_trans (le_max_left _ _) (mem_Ico.mp hn).1)
        (le_trans (le_max_right _ _) (mem_Ico.mp hn).1), sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega

lemma gt_unique {A B : Set ℕ} {n₀ : ℕ} (hr : UniqueFrom A B n₀)
    {a b a' b' : ℕ} (ha : a ∈ A) (hb : b ∈ B) (ha' : a' ∈ A) (hb' : b' ∈ B)
    (hsum : a + b = a' + b') (hn : n₀ ≤ a + b) : a = a' ∧ b = b' := by
  obtain ⟨p, -, hp⟩ := hr (a + b) hn
  have h3 := (hp (a, b) ⟨ha, hb, rfl⟩).trans (hp (a', b') ⟨ha', hb', hsum.symm⟩).symm
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

noncomputable def gt_cnt (A B : Set ℕ) (x k : ℕ) : ℕ :=
  ((initial A x).filter (fun a => x ≤ k + a ∧ k + a - x ∈ B)).card

lemma gt_cnt_le_one {A B : Set ℕ} {n₀ : ℕ} (hr : UniqueFrom A B n₀) {x k : ℕ} (hk : x + n₀ ≤ k) :
    gt_cnt A B x k ≤ 1 := by
  rw [gt_cnt, card_le_one]
  intro a ha a' ha'
  rw [mem_filter, mem_initial] at ha ha'
  exact (gt_unique hr ha.1.1 ha'.2.2 ha'.1.1 ha.2.2 (by omega) (by omega)).1

lemma gt_key {A B : Set ℕ} {n₀ : ℕ} (hr : UniqueFrom A B n₀) {x y : ℕ} (hcons : ∀ a ∈ A, x < a → y ≤ a)
    {n : ℕ} (hn : x + n₀ ≤ n) (hny : n < y) :
    ∑ a ∈ initial A x, gt_cnt A B x (n - a) = (initial A x).card := by
  unfold gt_cnt; simp only [card_filter]
  rw [Finset.sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun a' ha' => ?_
  rw [mem_initial] at ha'
  obtain ⟨⟨p1, p2⟩, ⟨hp1, hp2, hsum⟩, huniq⟩ := hr (n - x + a') (by omega)
  have hp1x : p1 ≤ x := by by_contra h; have := hcons p1 hp1 (by omega); omega
  rw [sum_eq_single p1]
  · rw [if_pos ⟨by omega, by rw [show n - p1 + a' - x = p2 by omega]; exact hp2⟩]
  · intro a ha hne
    rw [mem_initial] at ha; rw [if_neg]; rintro ⟨_, h2⟩
    exact hne (congrArg Prod.fst (huniq (a, n - a + a' - x) ⟨ha.1, h2, by omega⟩))
  · exact fun h => absurd (mem_initial.2 ⟨hp1, hp1x⟩) h

lemma gt_cnt_eq_one {A B : Set ℕ} {n₀ : ℕ} (hr : UniqueFrom A B n₀)
    {x y : ℕ} (hxA : x ∈ A) (hcons : ∀ a ∈ A, x < a → y ≤ a) (hy : 3 * x + n₀ ≤ y) :
    ∀ j k : ℕ, n₀ ≤ k → k + j + 1 = 2 * x + n₀ → gt_cnt A B x k = 1 := fun j => by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k hk hkj
    have hxS : x ∈ initial A x := mem_initial.2 ⟨hxA, le_rfl⟩
    have hkey := gt_key hr hcons (n := k + x) (by omega) (by omega)
    rw [← add_sum_erase _ _ hxS, show k + x - x = k by omega] at hkey
    have hcard : (initial A x).card = ((initial A x).erase x).card + 1 := by
      rw [card_erase_of_mem hxS]; have := card_pos.2 ⟨x, hxS⟩; omega
    by_cases hcase : x + n₀ ≤ k
    · have hle := gt_cnt_le_one hr hcase
      have hsum : ∑ a ∈ (initial A x).erase x, gt_cnt A B x (k + x - a) ≤ ((initial A x).erase x).card := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun a ha => gt_cnt_le_one hr (by have := (mem_initial.1 (mem_of_mem_erase ha)).2; omega)
      omega
    · have hsum : ∑ a ∈ (initial A x).erase x, gt_cnt A B x (k + x - a) = ((initial A x).erase x).card := by
        rw [card_eq_sum_ones]; refine sum_congr rfl fun a ha => ?_
        have := (mem_initial.1 (mem_of_mem_erase ha)).2
        have := ne_of_mem_erase ha
        exact ih (j - (x - a)) (by omega) (k + x - a) (by omega) (by omega)
      omega

lemma gap_transfer {A B : Set ℕ} {n₀ x y : ℕ} (hr : UniqueFrom A B n₀)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x < y) (hcons : ∀ a ∈ A, x < a → y ≤ a) (hy : 3 * x + n₀ ≤ y) :
    ∀ b ∈ B, b < y - x + n₀ ∨ y + x + n₀ - 1 < b := by
  intro b hb; by_contra hcon
  have hone := gt_cnt_eq_one hr hxA hcons hy (2 * x + n₀ - 1 - (b + x - y)) (b + x - y) (by omega) (by omega)
  obtain ⟨a', ha'⟩ := card_pos.1 (show 0 < gt_cnt A B x (b + x - y) by omega)
  rw [mem_filter, mem_initial] at ha'
  have := gt_unique hr ha'.1.1 hb hyA ha'.2.2 (by omega) (by omega)
  omega

lemma unique_swap {A B : Set ℕ} {n₀ : ℕ} (h : UniqueFrom A B n₀) : UniqueFrom B A n₀ := fun n hn => by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hs⟩, hu⟩ := h n hn
  exact ⟨(b, a), ⟨hb, ha, by simpa [Nat.add_comm] using hs⟩, fun ⟨d, c⟩ ⟨hd, hc, he⟩ =>
    congrArg Prod.swap (hu (c, d) ⟨hc, hd, by simpa [Nat.add_comm] using he⟩)⟩

noncomputable def pairAt (A B : Set ℕ) (n : ℕ) : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n then h.choose else (0, 0)

lemma pairAt_spec {A B : Set ℕ} {n₀ n : ℕ} (h : UniqueFrom A B n₀) (hn : n₀ ≤ n) :
    (pairAt A B n).1 ∈ A ∧ (pairAt A B n).2 ∈ B ∧ (pairAt A B n).1 + (pairAt A B n).2 = n := by
  rw [pairAt, dif_pos (h n hn).exists]; exact (h n hn).exists.choose_spec

lemma rectangle_cover {A B : Set ℕ} {n₀ z u v : ℕ} (h : UniqueFrom A B n₀)
    (hw : ∀ n, n₀ ≤ n → n < z → (pairAt A B n).1 ≤ u ∧ (pairAt A B n).2 ≤ v) :
    z ≤ (initial A u).card * (initial B v).card + n₀ := by
  have hh : (Ico n₀ z).card ≤ (initial A u ×ˢ initial B v).card := by
    apply card_le_card_of_injOn (pairAt A B)
    · intro n hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp hn
      obtain ⟨ha, hb, -⟩ := pairAt_spec h hl; obtain ⟨hu, hv⟩ := hw n hl hu
      exact mem_product.mpr ⟨mem_initial.mpr ⟨ha, hu⟩, mem_initial.mpr ⟨hb, hv⟩⟩
    · intro i hi j hj he
      have h₁ := (pairAt_spec h (mem_Ico.mp hi).1).2.2
      have h₂ := (pairAt_spec h (mem_Ico.mp hj).1).2.2
      rw [he, h₂] at h₁; exact h₁.symm
  simp only [Nat.card_Ico, card_product] at hh; omega

lemma tail_count {A B : Set ℕ} {X w b : ℕ} (hw : w ≤ X) (hb : b ∈ initial B X) (hcover : X ≤ w + b) :
    (initial A X).card ≤ (initial A w).card + (overflow A B X).card := by
  have hs := card_sdiff_add_card_eq_card (initial_mono A hw)
  have hinj : (initial A X \ initial A w).card ≤ (overflow A B X).card := by
    apply card_le_card_of_injOn (fun a => (a, b))
    · intro a ha
      obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hA, haX⟩ := mem_initial.mp hi
      have hw' : w < a := by by_contra! hc; exact ho (mem_initial.mpr ⟨hA, hc⟩)
      exact mem_overflow.mpr ⟨haX, (mem_initial.mp hb).2, hA, (mem_initial.mp hb).1, by omega⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he
  omega

lemma integer_bound {A B : Set ℕ} (ha : 0 ∉ A) (hb : 0 ∉ B) {κ : ℝ} (hk : κ < 3 / 2)
    (hc : ∀ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) ≤ κ * x) :
    ∃ D N : ℕ, 0 < D ∧ ∀ x ≥ N, 2 * D * ((initial A x).card * (initial B x).card) + x ≤ 3 * D * x := by
  have hpos : 0 < 3 - 2 * κ := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / (3 - 2 * κ))
  have hq' := (div_lt_iff₀ hpos).mp hq
  have hD : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero, zero_mul] at hq'; exact absurd hq' (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨q, N, hD, fun x hx => ?_⟩
  rw [initial_card ha, initial_card hb]
  have hh := mul_le_mul_of_nonneg_left (hN x hx) (show 0 ≤ 2 * (q : ℝ) by positivity)
  have hh' := mul_le_mul_of_nonneg_right hq'.le (show (0 : ℝ) ≤ x by positivity)
  exact_mod_cast (show 2 * (q : ℝ) * (counting A x * counting B x : ℝ) + x ≤ 3 * q * x by nlinarith only [hh, hh'])

def HasGap (A : Set ℕ) (n₀ L : ℕ) : Prop :=
  ∃ x y, L ≤ x ∧ x ∈ A ∧ y ∈ A ∧ x < y ∧ (∀ a ∈ A, x < a → y ≤ a) ∧ 3 * x + n₀ ≤ y

lemma trimmed_rectangle {D K n₀ X w m n a b : ℕ}
    (hX : 64 * D * n₀ + 16 * K + 64 ≤ X) (hhalf : X ≤ 2 * w + 1)
    (hm : 32 * D * K ≤ m) (hn : 32 * D * K ≤ n) (hlo : X ≤ m * n + n₀) (hhi : m * n ≤ X + K)
    (ha : a ≤ m) (hma : m ≤ a + K) (hnb : n ≤ b + K) (hcap : 2 * D * (a * b) + w ≤ 3 * D * w) :
    2 * X + n₀ < 3 * w := by
  by_contra! he
  have htrim : X ≤ a * b + K * (m + n) + n₀ := by
    nlinarith only [hlo, Nat.mul_le_mul_right n hma, Nat.mul_le_mul_left a hnb, Nat.mul_le_mul_right K ha]
  have hem := (Nat.mul_le_mul_left m hn).trans hhi
  have hen := (Nat.mul_le_mul_right n hm).trans hhi
  nlinarith only [Nat.mul_le_mul_left (2 * D) htrim, Nat.mul_le_mul_left D he, hcap, hem, hen, hhalf, hX]

lemma gap_from_max {A B : Set ℕ} (hA : A.Infinite) {X x L n₀ K : ℕ}
    (hL : L ≤ x) (hx : x ∈ initial A X) (hmax : ∀ a ∈ initial A X, a ≤ x)
    (hshort : x ≤ X / 2) (hT : (overflow B A X).card ≤ K)
    (htrim : ∀ w, X / 2 ≤ w → w ≤ X → (initial A X).card ≤ (initial A w).card + K →
      (initial B X).card ≤ (initial B w).card + K → 2 * X + n₀ < 3 * w) :
    HasGap A n₀ L := by
  have hm : initial A X ⊆ initial A (X - x) := fun a ha =>
    mem_initial.mpr ⟨(mem_initial.mp ha).1, (hmax a ha).trans (by omega)⟩
  have hb := tail_count (A := B) (Nat.sub_le X x) hx (by omega)
  have hc := htrim (X - x) (by omega) (Nat.sub_le X x) ((card_le_card hm).trans (Nat.le_add_right _ _)) (by omega)
  have hex : ∃ y, y ∈ A ∧ X < y := hA.exists_gt X
  obtain ⟨hy, hXy⟩ := Nat.find_spec hex
  refine ⟨x, Nat.find hex, hL, (mem_initial.mp hx).1, hy, by omega, fun a ha hxa => ?_, by omega⟩
  apply Nat.find_min' hex
  exact ⟨ha, by by_contra! he; exact (Nat.not_le_of_gt hxa) (hmax a (mem_initial.mpr ⟨ha, he⟩))⟩

lemma large_gap {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) {n₀ D N K : ℕ}
    (hr : UniqueFrom A B n₀) (hc : ∀ x ≥ N, 2 * D * ((initial A x).card * (initial B x).card) + x ≤ 3 * D * x)
    (hsample : ∃ᶠ X : ℕ in atTop, (initial A X).card * (initial B X).card ≤ X + K ∧ (overflow A B X).card ≤ K) (L : ℕ) :
    HasGap A n₀ L ∨ HasGap B n₀ L := by
  obtain ⟨c, hcA, hcL⟩ := hA.exists_gt L
  obtain ⟨d, hdB, hdL⟩ := hB.exists_gt L
  obtain ⟨M, hM⟩ := initial_large hA (32 * D * K)
  obtain ⟨M', hM'⟩ := initial_large hB (32 * D * K)
  obtain ⟨X, hX, hprod, hT⟩ := frequently_atTop.1 hsample (c + d + M + M' + 2 * N + (64 * D * n₀ + 16 * K + 64))
  have hlo := rectangle_cover (z := X) (u := X) (v := X) hr fun z hz hzX => by
    have := (pairAt_spec hr hz).2.2; omega
  have trim : ∀ w, X / 2 ≤ w → w ≤ X → (initial A X).card ≤ (initial A w).card + K →
      (initial B X).card ≤ (initial B w).card + K → 2 * X + n₀ < 3 * w := fun w hw hwX ha hb =>
    trimmed_rectangle (by omega) (by omega) (hM X (by omega)) (hM' X (by omega))
      hlo hprod (card_le_card (initial_mono A hwX)) ha hb (hc w (by omega))
  have hcI : c ∈ initial A X := mem_initial.mpr ⟨hcA, by omega⟩
  have hdI : d ∈ initial B X := mem_initial.mpr ⟨hdB, by omega⟩
  let x := (initial A X).max' ⟨c, hcI⟩
  let u := (initial B X).max' ⟨d, hdI⟩
  have hx : x ∈ initial A X := max'_mem _ _
  have hu : u ∈ initial B X := max'_mem _ _
  have hmax : ∀ a ∈ initial A X, a ≤ x := fun a h => le_max' _ a h
  have humax : ∀ b ∈ initial B X, b ≤ u := fun b h => le_max' _ b h
  have hT' : (overflow B A X).card ≤ K := by rwa [overflow_swap]
  by_cases hshort : x ≤ X / 2
  · exact Or.inl (gap_from_max hA (hcL.le.trans (hmax c hcI)) hx hmax hshort hT' trim)
  by_cases hshort' : u ≤ X / 2
  · exact Or.inr (gap_from_max hB (hdL.le.trans (humax d hdI)) hu humax hshort' hT fun w hl hh hb ha => trim w hl hh ha hb)
  have ha := tail_count (A := A) (Nat.div_le_self X 2) hu (by omega)
  have hb := tail_count (A := B) (Nat.div_le_self X 2) hx (by omega)
  have hh := trim (X / 2) le_rfl (Nat.div_le_self X 2) (by omega) (by omega)
  omega

lemma rule_out_gap {A B : Set ℕ} {D n₀ N L : ℕ} (hD : 0 < D) (hn : 1 ≤ n₀) (hr : UniqueFrom A B n₀)
    (hc : ∀ z ≥ N, 2 * D * ((initial A z).card * (initial B z).card) + z ≤ 3 * D * z)
    (hL₁ : 2 * n₀ ≤ L) (hL₂ : N ≤ L) (hL₃ : 16 * D * n₀ + 1 ≤ L)
    (hbig : ∀ x ≥ L, 32 * D * n₀ ≤ (initial A x).card) (hgap : HasGap A n₀ L) : False := by
  obtain ⟨x, y, hL, hx, hy, hxy, hcons, hlong⟩ := hgap
  have hg := gap_transfer hr hx hy hxy hcons hlong
  have h₁ : (initial A x).card + (initial A x).card ≤ (initial A (y + x)).card + 2 * n₀ := by
    let core := (initial A x).filter (fun a => n₀ ≤ a ∧ a + n₀ ≤ x)
    let fresh := initial A (y + x) \ initial A x
    have hboundary : initial A x ⊆ core ∪ (range n₀ ∪ Ioc (x - n₀) x) := fun a ha => by
      obtain ⟨haA, hat⟩ := mem_initial.mp ha
      by_cases hsmall : a < n₀
      · exact mem_union_right _ (mem_union_left _ (mem_range.mpr hsmall))
      by_cases hlarge : a + n₀ ≤ x
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, by omega, hlarge⟩)
      exact mem_union_right _ (mem_union_right _ (mem_Ioc.mpr ⟨by omega, hat⟩))
    have hcard := (card_le_card hboundary).trans (card_union_le _ _)
    have hedge : (range n₀ ∪ Ioc (x - n₀) x).card ≤ 2 * n₀ := by
      have := card_union_le (range n₀) (Ioc (x - n₀) x)
      simp only [card_range, Nat.card_Ioc] at this
      have hn₀x : n₀ ≤ x := by omega
      omega
    let f := fun a => pairAt A B (y + x - a)
    have hrep (a : ℕ) (ha : a ∈ core) : (f a).1 ∈ A ∧ (f a).2 ∈ B ∧ (f a).1 + (f a).2 + a = y + x ∧ y ≤ (f a).1 := by
      obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp ha
      have hat := (mem_initial.mp hi).2
      have ⟨hA, hB, hsum⟩ := pairAt_spec hr (n := y + x - a) (by omega)
      change (f a).1 + (f a).2 = y + x - a at hsum
      refine ⟨hA, hB, by omega, hcons (f a).1 hA ?_⟩
      rcases hg (f a).2 hB with h | h <;> omega
    have hmatch : core.card ≤ fresh.card := by
      apply card_le_card_of_injOn (fun a => (f a).1)
      · intro a ha
        change (f a).1 ∈ fresh
        obtain ⟨hi, _, _⟩ := mem_filter.mp ha
        have hat := (mem_initial.mp hi).2
        obtain ⟨hA, -, hsum, hnew⟩ := hrep a ha
        exact Finset.mem_sdiff.mpr ⟨mem_initial.mpr ⟨hA, by omega⟩, fun hi => by have := (mem_initial.mp hi).2; omega⟩
      · intro a ha c hc he
        change (f a).1 = (f c).1 at he
        obtain ⟨haI, _, _⟩ := mem_filter.mp ha
        obtain ⟨hcI, _, _⟩ := mem_filter.mp hc
        have hat := (mem_initial.mp haI).2
        have hct := (mem_initial.mp hcI).2
        obtain ⟨-, hb, hsum, -⟩ := hrep a ha
        obtain ⟨-, hd, hsum', -⟩ := hrep c hc
        have eq : (a, (f a).2) = (c, (f c).2) := (hr (a + (f a).2) (by omega)).unique
          ⟨(mem_initial.mp haI).1, hb, rfl⟩
          ⟨(mem_initial.mp hcI).1, hd, by change c + (f c).2 = a + (f a).2; omega⟩
        exact congrArg Prod.fst eq
    have hsplit := card_sdiff_add_card_eq_card (initial_mono A (show x ≤ y + x by omega))
    change fresh.card + (initial A x).card = (initial A (y + x)).card at hsplit
    omega
  have h₂ : y ≤ (initial A x).card * (initial B (y + x)).card + n₀ := rectangle_cover hr fun n hl hu => by
    obtain ⟨hA, -, hs⟩ := pairAt_spec hr hl
    exact ⟨by by_contra! he; have := hcons _ hA he; omega, by omega⟩
  have hcap := hc (y + x) (by omega)
  have hab : (initial A (y + x)).card * (initial B (y + x)).card ≤ 2 * (y + x) := by
    refine Nat.le_of_mul_le_mul_left ?_ hD; nlinarith only [hcap, Nat.zero_le (D * (y + x)), Nat.zero_le (y + x)]
  have hma := card_le_card (initial_mono A (show x ≤ y + x by omega))
  have hsmall := (Nat.mul_le_mul_right (initial B (y + x)).card ((hbig x hL).trans hma)).trans hab
  have hl : 2 * ((initial A x).card * (initial B (y + x)).card) ≤
      (initial A (y + x)).card * (initial B (y + x)).card + 2 * n₀ * (initial B (y + x)).card := by
    nlinarith only [Nat.mul_le_mul_right (initial B (y + x)).card h₁]
  nlinarith only [Nat.mul_le_mul_left (2 * D) hl, Nat.mul_le_mul_left (4 * D) h₂,
    Nat.mul_le_mul_left D (show 3 * x ≤ y by omega), hcap, hsmall, hL₃.trans hL, Nat.zero_le y]

theorem main : ∀ (A B : Set ℕ), A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsAdditiveComplement A B →
    limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop < ((3 / 2 : ℝ) : EReal) →
    Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop := by
  intro A B hA hB hA0 hB0 hAB hlim
  by_contra hnot
  obtain ⟨κ, -, hk, hκ⟩ := limsup_bound A B hlim
  obtain ⟨D, N, hD, hc⟩ := integer_bound hA0 hB0 hk hκ
  obtain ⟨⟨n₀, hn, hr⟩, K, hfreq⟩ := bounded_excess A B hA0 hB0 hAB hnot
  have hs : ∃ᶠ X : ℕ in atTop, (initial A X).card * (initial B X).card ≤ X + K ∧ (overflow A B X).card ≤ K :=
    hfreq.mono fun X h => by rw [initial_card hA0, initial_card hB0]; exact h
  obtain ⟨P, hP⟩ := initial_large hA (32 * D * n₀)
  obtain ⟨Q, hQ⟩ := initial_large hB (32 * D * n₀)
  let L := N + P + Q + 2 * n₀ + (16 * D * n₀ + 1)
  rcases large_gap hA hB hr hc hs L with h | h
  · exact rule_out_gap hD hn hr hc (by omega) (by omega) (by omega) (fun x hx => hP x (by omega)) h
  · exact rule_out_gap hD hn (unique_swap hr)
      (fun z hz => by rw [Nat.mul_comm (initial B z).card (initial A z).card]; exact hc z hz)
      (by omega) (by omega) (by omega) (fun x hx => hQ x (by omega)) h

end E785

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.chen_conjecture := E785.main
