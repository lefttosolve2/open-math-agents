import FormalConjectures.ErdosProblems.«792»

namespace Erdos792S
open Finset

private def S (t M : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter fun a => (a * t / M) % 3 = 1

private lemma shift3 (t M j a : ℕ) (hM : 0 < M) (h3 : 3 ∣ a) :
    (a * (t + j * M) / M) % 3 = (a * t / M) % 3 := by
  obtain ⟨c, rfl⟩ := h3
  rw [show 3 * c * (t + j * M) = 3 * c * t + 3 * (c * j) * M by ring, Nat.add_mul_div_right _ _ hM]; omega

private lemma card_split (t M : ℕ) (A : Finset ℕ) :
    (S t M A).card = (S t M (A.filter (3 ∣ ·))).card + (S t M (A.filter (¬ 3 ∣ ·))).card := by
  have h := card_filter_add_card_filter_not (s := S t M A) (3 ∣ ·)
  have e (p : ℕ → Prop) [DecidablePred p] : (S t M A).filter p = S t M (A.filter p) := by ext a; simp [S]; tauto
  rw [e, e] at h; exact h.symm

private lemma sum_A0 (t M : ℕ) (hM : 0 < M) (A0 : Finset ℕ) (h : ∀ a ∈ A0, ¬ 3 ∣ a) :
    (S t M A0).card + (S (t + M) M A0).card + (S (t + 2 * M) M A0).card = A0.card := by
  unfold S; rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  refine sum_congr rfl fun a ha => ?_
  have := h a ha
  rw [show a * (t + M) = a * t + a * M by ring, show a * (t + 2 * M) = a * t + (2 * a) * M by ring,
    Nat.add_mul_div_right _ _ hM, Nat.add_mul_div_right _ _ hM]
  split_ifs <;> omega

private lemma lift (t M : ℕ) (hM : 0 < M) (A : Finset ℕ) :
    (∃ t', 3 * (S t M (A.filter (3 ∣ ·))).card + (A.filter (¬ 3 ∣ ·)).card ≤ 3 * (S t' M A).card) ∧
    (3 * (S t M (A.filter (¬ 3 ∣ ·))).card ≠ (A.filter (¬ 3 ∣ ·)).card →
      ∃ t', 3 * (S t M (A.filter (3 ∣ ·))).card + (A.filter (¬ 3 ∣ ·)).card + 1 ≤ 3 * (S t' M A).card) := by
  have h0 := card_split t M A; have h1 := card_split (t + M) M A; have h2 := card_split (t + 2 * M) M A
  have sh (j : ℕ) : S (t + j * M) M (A.filter (3 ∣ ·)) = S t M (A.filter (3 ∣ ·)) :=
    filter_congr fun a ha => by rw [shift3 t M j a hM (mem_filter.1 ha).2]
  have e1 := sh 1; rw [one_mul] at e1; rw [e1] at h1; rw [sh 2] at h2
  have hs := sum_A0 t M hM (A.filter (¬ 3 ∣ ·)) fun _ ha => (mem_filter.1 ha).2
  constructor
  · by_contra hc; push Not at hc; have := hc t; have := hc (t + M); have := hc (t + 2 * M); omega
  · intro hne; by_contra hc; push Not at hc; have := hc t; have := hc (t + M); have := hc (t + 2 * M); omega

private lemma fl_left (a k W : ℕ) (ha : 0 < a) (haW : a < W) (hk : 0 < k) (hnd : ¬ W ∣ a * k) :
    a * (k * W - 1) / (W * W) = a * k / W := by
  have hW : 0 < W := by omega
  have hdm := Nat.div_add_mod (a * k) W; have hr := Nat.mod_lt (a * k) hW
  have hr0 : a * k % W ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  generalize a * k / W = q at hdm; generalize a * k % W = r at hdm hr hr0
  have h1 : 1 ≤ k * W := Nat.mul_pos hk hW
  have e : a * (k * W - 1) + a = q * (W * W) + r * W := by
    have : a * (k * W - 1) + a = a * k * W := by
      calc _ = a * (k * W - 1 + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel h1]; ring
    rw [this, ← hdm]; ring
  have := Nat.le_mul_of_pos_left W (show 0 < r by omega)
  have := Nat.mul_lt_mul_of_pos_right hr hW
  exact Nat.div_eq_of_lt_le (by omega) (by have : (q + 1) * (W * W) = q * (W * W) + W * W := (by ring); omega)

private lemma base_double (A : Finset ℕ) (v : ℕ) (hv : 0 < v) (h3 : 3 ∣ v)
    (hA1 : A.filter (3 ∣ ·) = {v, 2 * v}) (hA0 : (A.filter (¬ 3 ∣ ·)).Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ t M, 0 < M ∧ A.card + 2 ≤ 3 * (S t M A).card := by
  have hsplit := card_filter_add_card_filter_not (s := A) (3 ∣ ·)
  have hc2 : (A.filter (3 ∣ ·)).card = 2 := by rw [hA1]; exact card_pair (by omega)
  have hn0 : 0 < (A.filter (¬ 3 ∣ ·)).card := card_pos.2 hA0
  have hvA1 : v ∈ A.filter (3 ∣ ·) := by simp [hA1]
  have h2vA1 : 2 * v ∈ A.filter (3 ∣ ·) := by simp [hA1]
  let W := (A.filter (¬ 3 ∣ ·)).max' hA0
  have hWmem : W ∈ A.filter (¬ 3 ∣ ·) := max'_mem _ hA0
  have hWmax (a : ℕ) (ha : a ∈ A.filter (¬ 3 ∣ ·)) : a ≤ W := le_max' _ a ha
  have hW3 : ¬ 3 ∣ W := (mem_filter.1 hWmem).2
  rcases lt_or_gt_of_ne (show W ≠ 2 * v from fun h => hW3 (h ▸ h3.mul_left 2)) with hlt | hgt
  · have hsel0 : (S 1 (2 * v) (A.filter (¬ 3 ∣ ·))).card = 0 := card_eq_zero.2 <|
      filter_eq_empty_iff.2 fun a ha => by have := hWmax a ha; rw [mul_one, Nat.div_eq_of_lt (by omega)]; norm_num
    have hsel1 : 1 ≤ (S 1 (2 * v) (A.filter (3 ∣ ·))).card :=
      card_pos.2 ⟨2 * v, mem_filter.2 ⟨h2vA1, by rw [mul_one, Nat.div_self (by omega)]⟩⟩
    obtain ⟨t', ht'⟩ := (lift 1 (2 * v) (by omega) A).2 (by omega)
    exact ⟨t', 2 * v, by omega, by omega⟩
  · have hW0 : 0 < W := by omega
    have hex : ∃ i, W < 2 * v * 3 ^ i := ⟨W, (Nat.lt_pow_self (by norm_num)).trans_le (Nat.le_mul_of_pos_left _ (by omega))⟩
    set i := Nat.find hex
    have hilo : W < 2 * v * 3 ^ i := Nat.find_spec hex
    have hi0 : i ≠ 0 := fun h => by rw [h] at hilo; simp at hilo; omega
    obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hihi : 2 * v * 3 ^ i ≤ 3 * W := by
      have hm : ¬ W < 2 * v * 3 ^ i' := Nat.find_min hex (by omega)
      rw [hi', pow_succ]; have : 2 * v * (3 ^ i' * 3) = 3 * (2 * v * 3 ^ i') := (by ring); omega
    have hk3 : 3 ∣ 3 ^ i := dvd_pow_self 3 hi0
    have hcop3 : (3 ^ i).Coprime W := (Nat.prime_three.coprime_iff_not_dvd.2 hW3).pow_left i
    obtain ⟨j, hj⟩ : ∃ j, (j * W) % 3 = 1 := by rcases (by omega : W % 3 = 1 ∨ W % 3 = 2) with h | h <;> [exact ⟨1, by omega⟩; exact ⟨2, by omega⟩]
    generalize 3 ^ i = k at hilo hihi hk3 hcop3
    have hk1m : (k + j * W) % 3 = 1 := by omega
    have hk1p : 0 < k + j * W := by omega
    have hcop : (k + j * W).Coprime W := (Nat.coprime_add_mul_right_left k W j).2 hcop3
    have hnd (a : ℕ) (ha : 0 < a) (haW : a < W) : ¬ W ∣ a * (k + j * W) := fun hd => by
      have := Nat.le_of_dvd ha (hcop.symm.dvd_of_dvd_mul_right hd); omega
    obtain ⟨b, hbA1, hbW, hbsel⟩ : ∃ b ∈ A.filter (3 ∣ ·), b < W ∧ (b * (k + j * W) / W) % 3 = 1 := by
      have hlo : W < 2 * (v * k) := by rwa [← mul_assoc]
      have hhi : 2 * (v * k) < 3 * W := by
        by_contra! h; have heq : 2 * v * k = 3 * W := by rw [← mul_assoc] at h; omega
        have hd : W ∣ (2 * v) * k := ⟨3, by rw [heq]; ring⟩
        have := Nat.le_of_dvd (by omega) (hcop3.symm.dvd_of_dvd_mul_right hd); omega
      by_cases hc : 2 * (v * k) < 2 * W
      · refine ⟨2 * v, h2vA1, hgt, ?_⟩
        rw [shift3 k W j (2 * v) hW0 (h3.mul_left 2), show 2 * v * k / W = 1 from Nat.div_eq_of_lt_le (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)]
      · refine ⟨v, hvA1, by omega, ?_⟩
        rw [shift3 k W j v hW0 h3, show v * k / W = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
    have hbpos := hpos b (mem_filter.1 hbA1).1
    have hA1P1 : 1 ≤ (S (k + j * W) W (A.filter (3 ∣ ·))).card := card_pos.2 ⟨b, mem_filter.2 ⟨hbA1, hbsel⟩⟩
    have hA1P2 : 1 ≤ (S ((k + j * W) * W - 1) (W * W) (A.filter (3 ∣ ·))).card :=
      card_pos.2 ⟨b, mem_filter.2 ⟨hbA1, by rw [fl_left b (k + j * W) W hbpos hbW hk1p (hnd b hbpos hbW)]; exact hbsel⟩⟩
    have hWnot : W ∉ S ((k + j * W) * W - 1) (W * W) (A.filter (¬ 3 ∣ ·)) := fun h => by
      have h1 := (mem_filter.1 h).2
      rw [Nat.mul_div_mul_left _ _ hW0] at h1
      obtain ⟨k', hk'⟩ : ∃ k', k + j * W = k' + 1 := ⟨k + j * W - 1, by omega⟩
      rw [hk'] at h1
      have hd : ((k' + 1) * W - 1) / W = k' := Nat.div_eq_of_lt_le (by have : (k' + 1) * W = k' * W + W := (by ring); omega)
        (by have : (k' + 1) * W = k' * W + W := (by ring); omega)
      rw [hd] at h1; omega
    have hA0eq : S (k + j * W) W (A.filter (¬ 3 ∣ ·)) = insert W (S ((k + j * W) * W - 1) (W * W) (A.filter (¬ 3 ∣ ·))) := by
      have memS {t M a} {B : Finset ℕ} : a ∈ S t M B ↔ a ∈ B ∧ (a * t / M) % 3 = 1 := mem_filter
      ext a; simp only [memS, mem_insert]; constructor
      · rintro ⟨ha0, hsel⟩; by_cases haW : a = W
        · exact Or.inl haW
        · have := hWmax a ha0; have hp := hpos a (mem_filter.1 ha0).1
          exact Or.inr ⟨ha0, by rw [fl_left a (k + j * W) W hp (by omega) hk1p (hnd a hp (by omega))]; exact hsel⟩
      · rintro (rfl | ⟨ha0, hsel⟩)
        · exact ⟨hWmem, by rw [Nat.mul_div_cancel_left _ hW0]; exact hk1m⟩
        · by_cases haW : a = W
          · subst haW; exact (hWnot (memS.2 ⟨ha0, hsel⟩)).elim
          · have := hWmax a ha0; have hp := hpos a (mem_filter.1 ha0).1
            exact ⟨ha0, by rw [← fl_left a (k + j * W) W hp (by omega) hk1p (hnd a hp (by omega))]; exact hsel⟩
    have hceq : (S (k + j * W) W (A.filter (¬ 3 ∣ ·))).card = (S ((k + j * W) * W - 1) (W * W) (A.filter (¬ 3 ∣ ·))).card + 1 := by
      rw [hA0eq, card_insert_of_notMem hWnot]
    by_cases hbal : 3 * (S (k + j * W) W (A.filter (¬ 3 ∣ ·))).card = (A.filter (¬ 3 ∣ ·)).card
    · obtain ⟨t', ht'⟩ := (lift ((k + j * W) * W - 1) (W * W) (Nat.mul_pos hW0 hW0) A).2 (by omega)
      exact ⟨t', W * W, Nat.mul_pos hW0 hW0, by omega⟩
    · obtain ⟨t', ht'⟩ := (lift (k + j * W) W hW0 A).2 hbal
      exact ⟨t', W, hW0, by omega⟩

private lemma core : ∀ N : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a ∧ a ≤ N) → 3 ≤ A.card →
    ∃ t M, 0 < M ∧ A.card + 2 ≤ 3 * (S t M A).card := fun N => by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A hA hcard
    have hsplit := card_filter_add_card_filter_not (s := A) (3 ∣ ·)
    have hpos : ∀ a ∈ A, 0 < a := fun a ha => (hA a ha).1
    by_cases h3 : 3 ≤ (A.filter (3 ∣ ·)).card
    · let A' := (range (N + 1)).filter fun b => 3 * b ∈ A
      have himg : A'.image (3 * ·) = A.filter (3 ∣ ·) := by
        ext a; simp only [A', mem_image, mem_filter, mem_range]; constructor
        · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact ⟨hb, dvd_mul_right 3 b⟩
        · rintro ⟨ha, b, rfl⟩; have := (hA _ ha).2; exact ⟨b, ⟨by omega, ha⟩, rfl⟩
      have hcardA' : A'.card = (A.filter (3 ∣ ·)).card := by rw [← himg, card_image_of_injective _ fun _ _ h => by simpa using h]
      have hNpos : 0 < N := by obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < A.card); have := hA a ha; omega
      obtain ⟨t, M, hM, hle⟩ := ih (N / 3) (Nat.div_lt_self hNpos (by norm_num)) A'
        (fun b hb => by simp only [A', mem_filter, mem_range] at hb; have := hA _ hb.2; omega) (by omega)
      have hsc : (S t (3 * M) (A.filter (3 ∣ ·))).card = (S t M A').card := by
        rw [← himg]; unfold S; rw [filter_image, card_image_of_injective _ fun _ _ h => by simpa using h]
        congr 1; exact filter_congr fun b _ => by rw [mul_assoc, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 3)]
      obtain ⟨t', ht'⟩ := (lift t (3 * M) (by omega) A).1
      exact ⟨t', 3 * M, by omega, by omega⟩
    · rcases (by omega : (A.filter (3 ∣ ·)).card = 0 ∨ (A.filter (3 ∣ ·)).card = 1 ∨ (A.filter (3 ∣ ·)).card = 2) with h0 | h1 | h2
      · have hs := sum_A0 0 1 (by norm_num) (A.filter (¬ 3 ∣ ·)) fun _ ha => (mem_filter.1 ha).2
        simp only [zero_add, mul_one] at hs
        have hz : (S 0 1 (A.filter (¬ 3 ∣ ·))).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ => by simp)
        have s1 := card_split 1 1 A; have s2 := card_split 2 1 A
        by_contra hc; push Not at hc; have := hc 1 1 (by norm_num); have := hc 2 1 (by norm_num); omega
      · obtain ⟨u, hu⟩ := card_eq_one.1 h1
        have huA1 : u ∈ A.filter (3 ∣ ·) := by simp [hu]
        have hu0 := hpos u (mem_filter.1 huA1).1
        have hsel : 1 ≤ (S 1 u (A.filter (3 ∣ ·))).card := card_pos.2 ⟨u, mem_filter.2 ⟨huA1, by rw [mul_one, Nat.div_self hu0]⟩⟩
        obtain ⟨t', ht'⟩ := (lift 1 u hu0 A).1; exact ⟨t', u, hu0, by omega⟩
      · obtain ⟨x, y, hxy, hA1⟩ := card_eq_two.1 h2
        have two_case : ∀ u u', u < u' → A.filter (3 ∣ ·) = {u, u'} → ∃ t M, 0 < M ∧ A.card + 2 ≤ 3 * (S t M A).card := fun u u' hlt hEq => by
          have huA1 : u ∈ A.filter (3 ∣ ·) := by simp [hEq]
          have hu0 := hpos u (mem_filter.1 huA1).1
          by_cases hy : u' = 2 * u
          · subst hy; exact base_double A u hu0 (mem_filter.1 huA1).2 hEq (card_pos.1 (by omega)) hpos
          · have hq := Nat.div_add_mod u' u; have hr := Nat.mod_lt u' hu0; have hq1 : 1 ≤ u' / u := Nat.div_pos hlt.le hu0
            generalize u' / u = q at hq hq1; generalize u' % u = r at hq hr
            obtain ⟨t, M, hM, hsx, hsy⟩ : ∃ t M, 0 < M ∧ (u * t / M) % 3 = 1 ∧ (u' * t / M) % 3 = 1 := by
              rcases (by omega : q % 3 = 1 ∨ q % 3 = 0 ∨ q % 3 = 2) with h | h | h
              · refine ⟨1, u, hu0, by rw [mul_one, Nat.div_self hu0], ?_⟩
                rw [mul_one, show u' / u = q from Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul, mul_comm q u]; omega)]; exact h
              · refine ⟨q + 1, u', by omega, ?_, by rw [Nat.mul_div_cancel_left _ (by omega : 0 < u')]; omega⟩
                have : u * (q + 1) = u * q + u := by ring
                rw [show u * (q + 1) / u' = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
              · have : u * 2 ≤ u * q := Nat.mul_le_mul_left u (by omega)
                refine ⟨q + 2, u', by omega, ?_, by rw [Nat.mul_div_cancel_left _ (by omega : 0 < u')]; omega⟩
                have : u * (q + 2) = u * q + 2 * u := by ring
                rw [show u * (q + 2) / u' = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
            have hfull : S t M (A.filter (3 ∣ ·)) = A.filter (3 ∣ ·) := filter_eq_self.2 fun a ha => by
              rw [hEq] at ha; simp at ha; rcases ha with rfl | rfl <;> assumption
            obtain ⟨t', ht'⟩ := (lift t M hM A).1; rw [hfull] at ht'; exact ⟨t', M, hM, by omega⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact two_case x y hlt hA1
        · exact two_case y x hgt (by rw [hA1, pair_comm])

end Erdos792S

theorem OMA.solution : type_of% @Erdos792.erdos_792.variants.bourgain := by
  open Erdos792S Finset in
  intro A hpos hcard
  have hinj : Set.InjOn Int.toNat (A : Set ℤ) := fun a ha b hb hab => by
    rw [← Int.toNat_of_nonneg (hpos a ha).le, ← Int.toNat_of_nonneg (hpos b hb).le, hab]
  obtain ⟨N, hN⟩ := exists_nat_subset_range (A.image Int.toNat)
  have hcard' : (A.image Int.toNat).card = A.card := card_image_of_injOn hinj
  obtain ⟨t, M, hM, hle⟩ := core N (A.image Int.toNat) (fun a' ha' => by
    have := mem_range.1 (hN ha'); obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'; have := hpos a ha; omega) (by omega)
  refine ⟨A.filter fun a : ℤ => (a.toNat * t / M) % 3 = 1, filter_subset _ _, ?_, ?_⟩
  · rw [IsSumFree, Set.disjoint_left]
    rintro _ ⟨x, hx, y, hy, rfl⟩ hz
    have hx' := mem_filter.1 (mem_coe.1 hx); have hy' := mem_filter.1 (mem_coe.1 hy); have hz' := mem_filter.1 (mem_coe.1 hz)
    have hadd : (x + y).toNat = x.toNat + y.toNat := Int.toNat_add (hpos x hx'.1).le (hpos y hy'.1).le
    have := hz'.2; rw [hadd, add_mul, Nat.add_div hM] at this; split_ifs at this <;> omega
  · have hfe : (S t M (A.image Int.toNat)).card = (A.filter fun a : ℤ => (a.toNat * t / M) % 3 = 1).card := by
      unfold S; rw [filter_image]; exact card_image_of_injOn (hinj.mono fun _ ha => (mem_filter.1 (mem_coe.1 ha)).1)
    omega
