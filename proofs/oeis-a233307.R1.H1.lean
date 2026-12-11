import OMAReductions.R_oeis_a233307_R1
-- Proof originally written by @MELBKIMT (closed unmerged PR #202914, 2026-12-06); resubmitted unchanged.

namespace OMA_oeis_a233307_R1_H1

open Finset

/-! ### Part 1: Fast GMP `pow2` and bit-packed polynomial arithmetic -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => acc * b
        | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_eq : ∀ fuel b e acc : ℕ,
    e < 2 ^ fuel → powNatGo fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      rw [powNatGo_eq fuel (b * b) (e / 2) _ he2]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hr : e % 2 < 2 := Nat.mod_lt e (by decide)
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  unfold pow2
  rw [powNatGo_eq 25 2 e 1 he, one_mul]

private def lane (W V n : ℕ) : ℕ :=
  (V / pow2 (W * n)) % pow2 W

private def Packed (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ n ∈ Finset.range N, f n * 2 ^ (W * n) ∧ ∀ n < N, f n < 2 ^ W

private lemma sum_lt_pow_of_lt (W : ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i < 2 ^ W) → ∑ i ∈ Finset.range k, f i * 2 ^ (W * i) < 2 ^ (W * k)
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_lt_pow_of_lt W f k (fun i hi => hf i (by omega))
    have hk : f k ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have hmul : f k * 2 ^ (W * k) ≤ (2 ^ W - 1) * 2 ^ (W * k) := Nat.mul_le_mul_right _ hk
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [← pow_add, show W * (k + 1) = W + W * k by ring]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
    have hsub : (2 ^ W - 1) * 2 ^ (W * k) + 2 ^ (W * k) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma packed_lane (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (n : ℕ) (hn : n < N) (hW : W < 2 ^ 25) (hWn : W * n < 2 ^ 25) :
    lane W V n = f n := by
  rcases hP with ⟨rfl, hlt⟩
  unfold lane
  rw [pow2_eq (W * n) hWn, pow2_eq W hW]
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range n, f i * 2 ^ (W * i)) +
      (f n * 2 ^ (W * n) +
       (∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)) * 2 ^ (W * (n + 1))) := by
    have hN : N = n + 1 + (N - (n + 1)) := by omega
    conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show W * (n + 1 + j) = W * j + W * (n + 1) by ring]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)
  set hi := ∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * n) := sum_lt_pow_of_lt W f n (fun i hi' => hlt i (by omega))
  have hpos : 0 < 2 ^ (W * n) := Nat.pow_pos (by decide)
  have hpow1 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
    rw [← pow_add, show W * (n + 1) = W + W * n by ring]
  have hcomb : f n * 2 ^ (W * n) + hi * 2 ^ (W * (n + 1)) = (f n + hi * 2 ^ W) * 2 ^ (W * n) := by
    rw [hpow1]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt n hn)]

private lemma packed_add_shift (W N s : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (hs : 1 ≤ s)
    (hbnd : ∀ n < N, f n + (if s ≤ n then f (n - s) else 0) < 2 ^ W) :
    Packed W N (fun n => f n + if s ≤ n then f (n - s) else 0)
      ((V + V * 2 ^ (W * s)) % 2 ^ (W * N)) := by
  refine ⟨?_, hbnd⟩
  rcases hP with ⟨rfl, _⟩
  set f' : ℕ → ℕ := fun n => f n + if s ≤ n then f (n - s) else 0
  have hmain : (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) +
      (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) * 2 ^ (W * s) =
      (∑ n ∈ Finset.range N, f' n * 2 ^ (W * n)) +
      (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
    rw [Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) * 2 ^ (W * s) =
        ∑ i ∈ Finset.range N, f i * 2 ^ (W * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show W * (i + s) = W * i + W * s by ring]
    rw [hmul]
    have hcut : Finset.range N = Finset.range (N - s) ∪ Finset.Ico (N - s) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - s)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
    conv_lhs => arg 2; rw [hcut, Finset.sum_union hdisj]
    have hhigh : ∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s)) =
        (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_assoc, ← pow_add, show W * (j + s) = W * (j + s - N) + W * N by
        have : j + s - N + N = j + s := by omega
        calc W * (j + s) = W * (j + s - N + N) := by rw [this]
          _ = W * (j + s - N) + W * N := Nat.mul_add _ _ _]
    rw [hhigh, ← add_assoc]
    congr 1
    have hlow' : ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) =
        ∑ n ∈ Finset.range N, (if s ≤ n then f (n - s) else 0) * 2 ^ (W * n) := by
      have hIco : ∑ n ∈ Finset.Ico s N, f (n - s) * 2 ^ (W * n) =
          ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) := by
        refine Finset.sum_nbij' (fun n => n - s) (fun i => i + s) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn
          have : n - s + s = n := by omega
          rw [this]
      rw [← hIco]
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hlow', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f']
    ring
  rw [hmain, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sum_lt_pow_of_lt W f' N hbnd)]

/-! ### Part 2: Exact partition recurrences and simple upper bounds -/

private def qSet (M n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private lemma qSet_zero (n : ℕ) : (qSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl
      simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [qSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma qSet_succ (M n : ℕ) :
    (qSet (M + 1) n).card = (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := qSet (M + 1) n)
    (p := fun π => M + 1 ∉ π.parts)).symm
  rw [hpart]
  have h1 : (qSet (M + 1) n).filter (fun π => M + 1 ∉ π.parts) = qSet M n := by
    ext π
    simp only [qSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hle⟩, hnot⟩
      refine ⟨hd, fun x hx => ?_⟩
      have := hle x hx
      have hne : x ≠ M + 1 := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hd, hle⟩
      refine ⟨⟨hd, fun x hx => by have := hle x hx; omega⟩, ?_⟩
      intro hmem
      have := hle (M + 1) hmem
      omega
  rw [h1]
  congr 1
  by_cases hle : M + 1 ≤ n
  · rw [if_pos hle]
    refine Finset.card_bij
      (fun π hπ => by
        have hmem : M + 1 ∈ π.parts := by
          simp only [Finset.mem_filter, not_not] at hπ
          exact hπ.2
        exact Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle ⟨π, hmem⟩)
      ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
        true_and] at hπ ⊢
      have hnd : (π.parts.erase (M + 1)).Nodup := hπ.1.1.erase _
      refine ⟨hnd, fun x hx => ?_⟩
      have hx_orig : x ∈ π.parts := Multiset.mem_of_mem_erase hx
      have hx_le : x ≤ M + 1 := hπ.1.2 x hx_orig
      have hx_ne : x ≠ M + 1 := by
        intro hEq
        subst hEq
        have hcnt := Multiset.nodup_iff_count_le_one.mp hπ.1.1 (M + 1)
        have hcnt_erase : (π.parts.erase (M + 1)).count (M + 1) = π.parts.count (M + 1) - 1 :=
          Multiset.count_erase_self _ _
        have hpos : 0 < (π.parts.erase (M + 1)).count (M + 1) := Multiset.count_pos.mpr hx
        omega
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h := congrArg (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm heq
      simp only [Equiv.symm_apply_apply, Subtype.mk.injEq] at h
      exact h
    · intro π' hπ'
      simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      set res := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm π'
      refine ⟨res.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
          true_and]
        have hparts : res.1.parts = (M + 1) ::ₘ π'.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        have hnot : M + 1 ∉ π'.parts := by
          intro hmem
          have := hπ'.2 (M + 1) hmem
          omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hparts, Multiset.nodup_cons]
          exact ⟨hnot, hπ'.1⟩
        · intro x hx
          rw [hparts, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · have := hπ'.2 x hx'; omega
        · rw [hparts]; simp
      · exact (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).apply_symm_apply π'
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_not] at hπ
    have := Nat.Partition.le_of_mem_parts hπ.2
    omega

private lemma qSet_eq_distincts (M n : ℕ) (h : n ≤ M) :
    (qSet M n).card = (Nat.Partition.distincts n).card := by
  congr 1
  ext π
  simp only [qSet, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

private lemma finset_sum_ge_tri : ∀ (k : ℕ) (s : Finset ℕ),
    s.card = k → (∀ x ∈ s, 1 ≤ x) → k * (k + 1) ≤ 2 * s.sum id
  | 0, s, hcard, _ => by simp
  | k + 1, s, hcard, hpos => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hm_ge : k + 1 ≤ m := by
      have hc := Finset.card_le_card hsub
      simp only [Nat.card_Icc, hcard] at hc
      omega
    set s' := s.erase m
    have hs'_card : s'.card = k := by
      have := Finset.card_erase_add_one hm_mem
      change s'.card + 1 = s.card at this
      omega
    have ih := finset_sum_ge_tri k s' hs'_card (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have hsum : s.sum id = s'.sum id + m := by
      rw [← Finset.sum_erase_add s id hm_mem]
      rfl
    rw [hsum]
    nlinarith

private lemma qSet_card_lt (M n : ℕ) (hn : n ≤ 1000) : (qSet M n).card < 2 ^ 450 := by
  have hle_dist : (qSet M n).card ≤ (Nat.Partition.distincts n).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hinj : (Nat.Partition.distincts n).card ≤
      ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card := by
    refine Finset.card_le_card_of_injOn (fun π => π.parts.toFinset) ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Multiset.mem_toFinset] at hx
        exact Finset.mem_Icc.mpr ⟨π.parts_pos hx, le_trans (Nat.Partition.le_of_mem_parts hx) hn⟩
      · have htri := finset_sum_ge_tri π.parts.toFinset.card π.parts.toFinset rfl (fun x hx => by
          rw [Multiset.mem_toFinset] at hx; exact π.parts_pos hx)
        have hsum_eq : π.parts.toFinset.sum id = n := by
          have : π.parts.toFinset.val = π.parts := Multiset.dedup_eq_self.mpr hπ
          change (π.parts.toFinset.val.map id).sum = n
          rw [this, Multiset.map_id, π.parts_sum]
        rw [hsum_eq] at htri
        by_contra hgt
        have h45 : 45 ≤ π.parts.toFinset.card := by omega
        have : 45 * 46 ≤ π.parts.toFinset.card * (π.parts.toFinset.card + 1) :=
          Nat.mul_le_mul h45 (by omega)
        omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ₁ hπ₂
      dsimp only at heq
      ext
      have h1 : π₁.parts.toFinset.val = π₁.parts := Multiset.dedup_eq_self.mpr hπ₁
      have h2 : π₂.parts.toFinset.val = π₂.parts := Multiset.dedup_eq_self.mpr hπ₂
      rw [← h1, ← h2, heq]
  have hpow_card : ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card ≤
      ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
    have hunion : (Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44) =
        (Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨s.card, by omega, hsub, rfl⟩
      · rintro ⟨k, hk, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    rw [hunion]
    calc ((Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k)).card
        ≤ ∑ k ∈ Finset.range 45, ((Finset.Icc 1 1000).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Nat.card_Icc]
  have hchoose_le : ∀ k < 45, Nat.choose 1000 k ≤ 2 ^ 440 := by
    intro k hk
    have hch : Nat.choose 1000 k ≤ 1000 ^ k := by
      have h1 : k.factorial * Nat.choose 1000 k = Nat.descFactorial 1000 k :=
        (Nat.descFactorial_eq_factorial_mul_choose 1000 k).symm
      have h2 : Nat.descFactorial 1000 k ≤ 1000 ^ k := Nat.descFactorial_le_pow 1000 k
      have h3 : Nat.choose 1000 k ≤ k.factorial * Nat.choose 1000 k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      exact le_trans h3 (h1 ▸ h2)
    calc Nat.choose 1000 k ≤ 1000 ^ k := hch
      _ ≤ 1024 ^ k := Nat.pow_le_pow_left (by decide) k
      _ ≤ 1024 ^ 44 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ 440 := by
          rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_mul]
  have hsum_le : ∑ k ∈ Finset.range 45, Nat.choose 1000 k ≤ 45 * 2 ^ 440 := by
    calc ∑ k ∈ Finset.range 45, Nat.choose 1000 k
        ≤ ∑ _k ∈ Finset.range 45, 2 ^ 440 := Finset.sum_le_sum fun k hk => hchoose_le k (Finset.mem_range.mp hk)
      _ = 45 * 2 ^ 440 := by simp
  have hlt_pow : 45 * 2 ^ 440 < 2 ^ 450 := by
    have : 2 ^ 450 = 1024 * 2 ^ 440 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
    have hpos : 0 < 2 ^ 440 := Nat.pow_pos (by decide)
    omega
  omega

private def pSet (M n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private def pCap (M c n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => (∀ x ∈ π.parts, x ≤ M) ∧ π.parts.count M < c)

private lemma pSet_zero (n : ℕ) : (pSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl; simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [pSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma pCap_card_lt (M c n : ℕ) (hn : n < 400) : (pCap M c n).card < 2 ^ 400 := by
  have hle1 : (pCap M c n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pCap M c n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 400 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma pSet_card_lt (M n : ℕ) (hn : n < 400) : (pSet M n).card < 2 ^ 400 := by
  have hle1 : (pSet M n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pSet M n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 400 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma pCap_one (M n : ℕ) : pCap (M + 1) 1 n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hcnt⟩ x hx
    have hle' := hle x hx
    have hne : x ≠ M + 1 := by
      intro hEq; subst hEq
      have := Multiset.count_pos.mpr hx
      omega
    omega
  · intro hle
    refine ⟨fun x hx => by have := hle x hx; omega, ?_⟩
    have hnot : M + 1 ∉ π.parts := fun hmem => by have := hle (M + 1) hmem; omega
    rw [Multiset.count_eq_zero_of_notMem hnot]
    decide

private lemma pCap_eq_pSet (M c n : ℕ) (hM : 1 ≤ M) (hc : n < c * M) :
    pCap M c n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  have hle : π.parts.count M * M ≤ π.parts.sum := by
    have hsub : Multiset.replicate (π.parts.count M) M ≤ π.parts :=
      Multiset.le_iff_count.mpr fun a => by
        by_cases ha : a = M
        · subst ha; simp
        · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate (π.parts.count M) M).sum ≤ π.parts.sum := by
      conv_rhs => rw [ht, Multiset.sum_add]
      exact Nat.le_add_right _ _
    simpa [Multiset.sum_replicate] using hsum
  rw [π.parts_sum] at hle
  by_contra hge
  have : c * M ≤ π.parts.count M * M := Nat.mul_le_mul_right M (by omega)
  omega

private lemma pCap_double (M c n : ℕ) (hM : 1 ≤ M) (hc : 1 ≤ c) :
    (pCap M (2 * c) n).card =
      (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := pCap M (2 * c) n)
    (p := fun π => π.parts.count M < c)).symm
  rw [hpart]
  have h1 : (pCap M (2 * c) n).filter (fun π => π.parts.count M < c) = pCap M c n := by
    ext π
    simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hle, _⟩, hlt⟩; exact ⟨hle, hlt⟩
    · rintro ⟨hle, hlt⟩; exact ⟨⟨hle, by omega⟩, hlt⟩
  rw [h1]
  congr 1
  by_cases hle : c * M ≤ n
  · rw [if_pos hle]
    have hsub_mem : ∀ π ∈ (pCap M (2 * c) n).filter (fun π => ¬ π.parts.count M < c),
        Multiset.replicate c M ≤ π.parts := by
      intro π hπ
      simp only [Finset.mem_filter, not_lt] at hπ
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    refine Finset.card_bij
      (fun π hπ =>
        (⟨π.parts - Multiset.replicate c M,
          fun hx => π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
          by
            have hadd := Multiset.sub_add_cancel (hsub_mem π hπ)
            have hsum := congrArg Multiset.sum hadd
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
            omega⟩ : Nat.Partition (n - c * M)))
      ?_ ?_ ?_
    · intro π hπ
      have hπ' := hπ
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hπ' ⊢
      refine ⟨fun x hx => hπ'.1.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), ?_⟩
      rw [Multiset.count_sub, Multiset.count_replicate_self]
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1' := congrArg Nat.Partition.parts heq
      dsimp only at h1'
      ext
      have := congrArg (· + Multiset.replicate c M) h1'
      rw [Multiset.sub_add_cancel (hsub_mem π₁ hπ₁),
          Multiset.sub_add_cancel (hsub_mem π₂ hπ₂)] at this
      rw [this]
    · intro π' hπ'
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨⟨π'.parts + Multiset.replicate c M,
        fun hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact π'.parts_pos hx1
          · rw [Multiset.mem_replicate] at hx2; omega,
        by simp [π'.parts_sum, hle]⟩, ?_, ?_⟩
      · simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        refine ⟨⟨fun x hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact hπ'.1 x hx1
          · rw [Multiset.mem_replicate] at hx2; omega, ?_⟩, ?_⟩
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
      · ext
        simp
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_lt] at hπ
    have hsub : Multiset.replicate c M ≤ π.parts := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate c M).sum ≤ π.parts.sum := by
      rw [ht, Multiset.sum_add]; exact Nat.le_add_right _ _
    simp only [Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
    omega

private lemma pSet_eq_univ (M n : ℕ) (h : n ≤ M) :
    (pSet M n).card = Fintype.card (Nat.Partition n) := by
  have : pSet M n = Finset.univ := by
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x hx
    exact le_trans (Nat.Partition.le_of_mem_parts hx) h
  rw [this, Finset.card_univ]

/-! ### Part 3: Pure-GMP DP runners for `q(0..1000)` and `p(0..399)` -/

private def runQGo (modQ stepMul : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | len + 1, sh, V =>
    let V' := (V + V * sh) % modQ
    runQGo modQ stepMul len (sh * stepMul) V'

private def runQBlocks (modQ stepMul step100 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | b + 1, sh, V =>
    let V' := runQGo modQ stepMul 100 sh V
    runQBlocks modQ stepMul step100 b (sh * step100) V'

private lemma runQGo_sound (modQ stepMul : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + len) n).card) (runQGo modQ stepMul len sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runQGo
    have hbnd : ∀ n < 1001, (qSet M n).card + (if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) < 2 ^ 450 := by
      intro n hn
      rw [← qSet_succ M n]
      exact qSet_card_lt (M + 1) n (by omega)
    have hP1 := packed_add_shift 450 1001 (M + 1) (fun n => (qSet M n).card) V hP (by omega) hbnd
    have hfun : (fun n => (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) =
        (fun n => (qSet (M + 1) n).card) := by
      funext n; exact (qSet_succ M n).symm
    rw [hfun, ← hsh, ← hmod] at hP1
    have hsh' : sh * stepMul = 2 ^ (450 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 450 * (M + 1) + 450 = 450 * (M + 1 + 1) by ring]
    have hres := runQGo_sound modQ stepMul hmod hstep len (M + 1) (sh * stepMul) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runQBlocks_sound (modQ stepMul step100 : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) (h100 : step100 = 2 ^ (450 * 100)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + b * 100) n).card) (runQBlocks modQ stepMul step100 b sh V)
  | 0, M, _, V, _, hP => by simpa [runQBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runQBlocks
    have hP1 := runQGo_sound modQ stepMul hmod hstep 100 M sh V hsh hP
    have hsh' : sh * step100 = 2 ^ (450 * (M + 100 + 1)) := by
      rw [hsh, h100, ← pow_add, show 450 * (M + 1) + 450 * 100 = 450 * (M + 100 + 1) by ring]
    have hres := runQBlocks_sound modQ stepMul step100 hmod hstep h100 b (M + 100) (sh * step100) _ hsh' hP1
    rwa [show M + 100 + b * 100 = M + (b + 1) * 100 by omega] at hres

private def runPCap (modP M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | steps + 1, c, sh, V =>
    if Nat.blt 399 (c * M) then V
    else
      let V' := (V + V * sh) % modP
      runPCap modP M steps (2 * c) (sh * sh) V'

private def runPRange (modP stepP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | len + 1, M, sh, V =>
    let V' := runPCap modP (M + 1) 9 1 sh V
    runPRange modP stepP len (M + 1) (sh * stepP) V'

private def runPBlocks (modP stepP step100 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | b + 1, M, sh, V =>
    let V' := runPRange modP stepP 100 M sh V
    runPBlocks modP stepP step100 b (M + 100) (sh * step100) V'

private lemma runPCap_sound (modP M : ℕ) (hmod : modP = 2 ^ (400 * 400)) (hM : 1 ≤ M) :
    ∀ steps c sh V : ℕ,
      1 ≤ c →
      399 < 2 ^ steps * c * M →
      sh = 2 ^ (400 * (c * M)) →
      Packed 400 400 (fun n => (pCap M c n).card) V →
      Packed 400 400 (fun n => (pSet M n).card) (runPCap modP M steps c sh V)
  | 0, c, _, V, _, hlt, _, hP => by
    have hlt' : 399 < c * M := by simpa using hlt
    refine ⟨?_, ?_⟩
    · rw [hP.1]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_range] at hn
      dsimp only
      rw [pCap_eq_pSet M c n hM (by omega)]
    · intro n hn
      dsimp only
      rw [← pCap_eq_pSet M c n hM (by omega)]
      exact hP.2 n hn
  | steps + 1, c, sh, V, hc, hlt, hsh, hP => by
    unfold runPCap
    split_ifs with hstop
    · have hlt' : 399 < c * M := Nat.blt_eq.mp hstop
      refine ⟨?_, ?_⟩
      · rw [hP.1]
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_range] at hn
        dsimp only
        rw [pCap_eq_pSet M c n hM (by omega)]
      · intro n hn
        dsimp only
        rw [← pCap_eq_pSet M c n hM (by omega)]
        exact hP.2 n hn
    · have hbnd : ∀ n < 400, (pCap M c n).card + (if c * M ≤ n then (pCap M c (n - c * M)).card else 0) < 2 ^ 400 := by
        intro n hn
        rw [← pCap_double M c n hM hc]
        exact pCap_card_lt M (2 * c) n hn
      have hP1 := packed_add_shift 400 400 (c * M) (fun n => (pCap M c n).card) V hP (by nlinarith) hbnd
      have hfun : (fun n => (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0) =
          (fun n => (pCap M (2 * c) n).card) := by
        funext n; exact (pCap_double M c n hM hc).symm
      rw [hfun, ← hsh, ← hmod] at hP1
      have hsh' : sh * sh = 2 ^ (400 * (2 * c * M)) := by
        rw [hsh, ← pow_add]; congr 1; ring
      have hlt2 : 399 < 2 ^ steps * (2 * c) * M := by
        have : 2 ^ (steps + 1) * c * M = 2 ^ steps * (2 * c) * M := by ring
        omega
      exact runPCap_sound modP M hmod hM steps (2 * c) (sh * sh) _ (by omega) hlt2 hsh' hP1

private lemma runPRange_sound (modP stepP : ℕ) (hmod : modP = 2 ^ (400 * 400))
    (hstep : stepP = 2 ^ 400) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (400 * (M + 1)) →
      Packed 400 400 (fun n => (pSet M n).card) V →
      Packed 400 400 (fun n => (pSet (M + len) n).card) (runPRange modP stepP len M sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runPRange
    have hP0 : Packed 400 400 (fun n => (pCap (M + 1) 1 n).card) V := by
      have hfun : (fun n => (pCap (M + 1) 1 n).card) = (fun n => (pSet M n).card) := by
        funext n; rw [pCap_one]
      rwa [hfun]
    have hlt512 : 399 < 2 ^ 9 * 1 * (M + 1) := by
      have : 2 ^ 9 = 512 := by decide
      omega
    have hP1 := runPCap_sound modP (M + 1) hmod (by omega) 9 1 sh V (by decide) hlt512 (by simpa using hsh) hP0
    have hsh' : sh * stepP = 2 ^ (400 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 400 * (M + 1) + 400 = 400 * (M + 1 + 1) by ring]
    have hres := runPRange_sound modP stepP hmod hstep len (M + 1) (sh * stepP) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runPBlocks_sound (modP stepP step100 : ℕ) (hmod : modP = 2 ^ (400 * 400))
    (hstep : stepP = 2 ^ 400) (h100 : step100 = 2 ^ (400 * 100)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (400 * (M + 1)) →
      Packed 400 400 (fun n => (pSet M n).card) V →
      Packed 400 400 (fun n => (pSet (M + b * 100) n).card) (runPBlocks modP stepP step100 b M sh V)
  | 0, M, _, V, _, hP => by simpa [runPBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runPBlocks
    have hP1 := runPRange_sound modP stepP hmod hstep 100 M sh V hsh hP
    have hsh' : sh * step100 = 2 ^ (400 * (M + 100 + 1)) := by
      rw [hsh, h100, ← pow_add, show 400 * (M + 1) + 400 * 100 = 400 * (M + 100 + 1) by ring]
    have hres := runPBlocks_sound modP stepP step100 hmod hstep h100 b (M + 100) (sh * step100) _ hsh' hP1
    rwa [show M + 100 + b * 100 = M + (b + 1) * 100 by omega] at hres

/-! ### Part 4: Radix-4 `powMod` and Pocklington primality certificate verifier -/

private def primes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma exists_dvd_primes97 : ∀ m : ℕ, 2 ≤ m → m ≤ 100 → ∃ q ∈ primes97, q ∣ m := by
  decide

private def isPrime10000 (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 10000 &&
  primes97.all (fun q => Nat.beq p q || Nat.beq (p % q) 0 == false)

private lemma isPrime10000_sound (p : ℕ) (h : isPrime10000 p = true) : p.Prime := by
  unfold isPrime10000 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨hp2, hp10000⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, ?_⟩
  intro m hm2 hmsqrt hmdvd
  have hmsq : m * m ≤ p := Nat.le_sqrt.mp hmsqrt
  have hm100 : m ≤ 100 := by
    by_contra hgt
    have hm101 : 101 ≤ m := by omega
    have : 101 * 101 ≤ m * m := Nat.mul_le_mul hm101 hm101
    omega
  obtain ⟨q, hqmem, hqdvd⟩ := exists_dvd_primes97 m hm2 hm100
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
  have hqlt : q < p := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
    omega
  have hqp : q ∣ p := hqdvd.trans hmdvd
  rcases hall q hqmem with rfl | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hqp)

private def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let b2 := (b * b) % m
      let acc' :=
        match e % 4 with
        | 0 => acc
        | 1 => (acc * b) % m
        | 2 => (acc * b2) % m
        | _ => (acc * ((b2 * b) % m)) % m
      powModGo m fuel ((b2 * b2) % m) (e / 4) acc'

private def powMod (b e m : ℕ) : ℕ :=
  powModGo m 120 (b % m) e (1 % m)

private lemma powModGo_eq (m : ℕ) : ∀ fuel b e acc : ℕ,
    e < 4 ^ fuel → powModGo m fuel b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModGo]
  | fuel + 1, b, e, acc, he => by
    unfold powModGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he4 : e / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := pow_succ 4 fuel
        omega
      rw [powModGo_eq m fuel _ (e / 4) _ he4]
      have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
      have hr : e % 4 < 4 := Nat.mod_lt e (by decide)
      have hb4_base : ((b * b % m) * (b * b % m) % m) % m = (b ^ 4) % m := by
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        ring_nf
      have hb4 : ((b * b % m) * (b * b % m) % m) ^ (e / 4) % m = (b ^ (4 * (e / 4))) % m := by
        rw [Nat.pow_mod, hb4_base, ← Nat.pow_mod, ← pow_mul]
      have hstep : ∀ c : ℕ, ((acc * c % m) * (((b * b % m) * (b * b % m)) % m) ^ (e / 4)) % m =
          (acc * c * b ^ (4 * (e / 4))) % m := by
        intro c
        rw [Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod, Nat.mul_assoc]
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h
      · simp only [h]
        rw [Nat.mul_mod, hb4, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hstep b]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring_nf
      · simp only [h]
        rw [hstep (b * b % m)]
        rw [Nat.mul_mod (acc * (b * b % m)), Nat.mul_mod acc, Nat.mod_mod, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
      · simp only [h]
        rw [hstep ((b * b % m) * b % m)]
        have h3 : ((b * b % m) * b % m) % m = (b ^ 3) % m := by
          rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; ring_nf
        rw [Nat.mul_mod (acc * _), Nat.mul_mod acc, h3, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma powMod_eq (b e m : ℕ) (he : e < 4 ^ 120) :
    powMod b e m = (b ^ e) % m := by
  have hlt : powMod b e m < m ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      unfold powMod
      have hgo : ∀ fuel b e acc, acc < m → powModGo m fuel b e acc < m := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ hacc; exact hacc
        | succ fuel ih =>
          intro b e acc hacc
          unfold powModGo
          cases Nat.beq e 0
          · dsimp only
            apply ih
            split <;> first | exact hacc | exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
          · exact hacc
      exact hgo 120 _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  have hmod : powMod b e m % m = (b ^ e) % m := by
    unfold powMod
    rw [powModGo_eq m 120 (b % m) e (1 % m) he]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]
  rcases hlt with h | rfl
  · rwa [Nat.mod_eq_of_lt h] at hmod
  · simpa using hmod

private lemma pocklington_prime (P F a : ℕ) (hP2 : 2 ≤ P) (hF1 : 1 ≤ F)
    (hFsq : P < F * F) (hFdvd : F ∣ P - 1)
    (hfermat : (a ^ (P - 1)) % P = 1)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ F → Nat.gcd ((a ^ ((P - 1) / r)) % P - 1) P = 1 ∧
      1 ≤ (a ^ ((P - 1) / r)) % P) :
    P.Prime := by
  by_contra hnp
  set q := P.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  have hqltF : q < F := by nlinarith
  have : Fact q.Prime := ⟨hqp⟩
  set x : ZMod q := (a : ZMod q)
  set d := orderOf x
  have hx_pow : x ^ (P - 1) = 1 := by
    have hq_mod : (a ^ (P - 1)) % q = 1 % q := by
      have := Nat.mod_mod_of_dvd (a ^ (P - 1)) hqdvd
      rw [hfermat] at this
      exact this.symm
    have hcast : ((a ^ (P - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hq_mod
    simpa [x] using hcast
  have hd_dvd_Pm1 : d ∣ P - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hx_ne : x ≠ 0 := by
    intro hx0
    have : (0 : ZMod q) ^ (P - 1) = 1 := by rw [← hx0, hx_pow]
    rw [zero_pow (by omega : P - 1 ≠ 0)] at this
    exact zero_ne_one this
  have hd_dvd_qm1 : d ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hF_dvd_d : F ∣ d := by
    have hd_pos : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_dvd_iff] at hd_dvd_qm1
      have := hqp.two_le
      omega
    rw [← Nat.factorization_le_iff_dvd (by omega) hd_pos]
    intro r
    by_cases hrF : r ∣ F
    · by_cases hrp : r.Prime
      · by_contra hlt
        have hlt' : d.factorization r < F.factorization r := by omega
        have hFm : F.factorization r ≤ (P - 1).factorization r :=
          (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hFdvd r
        have hd_dvd_div : d ∣ (P - 1) / r := by
          have hr_dvd_Pm1 : r ∣ P - 1 := dvd_trans hrF hFdvd
          have hdiv_ne : (P - 1) / r ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hr_dvd_Pm1
            exact Nat.div_ne_zero_iff.mpr ⟨hrp.ne_zero, this⟩
          rw [← Nat.factorization_le_iff_dvd hd_pos hdiv_ne]
          intro s
          have hfac_div : ((P - 1) / r).factorization s =
              (P - 1).factorization s - if s = r then 1 else 0 := by
            rw [Nat.factorization_div hr_dvd_Pm1, Finsupp.tsub_apply, hrp.factorization]
            by_cases hs : s = r
            · subst hs; simp
            · simp [hs]
          rw [hfac_div]
          have hds := (Nat.factorization_le_iff_dvd hd_pos (by omega)).mpr hd_dvd_Pm1 s
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [hs, hds]
        have hx_div : x ^ ((P - 1) / r) = 1 := by
          obtain ⟨k, hk⟩ := hd_dvd_div
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        obtain ⟨hgcd, hge1⟩ := hcop r hrp hrF
        set v := (a ^ ((P - 1) / r)) % P
        have hv_mod : v % q = 1 % q := by
          have hvq : (v : ZMod q) = ((1 : ℕ) : ZMod q) := by
            have h1 : (v : ZMod q) = ((a ^ ((P - 1) / r) : ℕ) : ZMod q) := by
              rw [ZMod.natCast_eq_natCast_iff']
              exact Nat.mod_mod_of_dvd (a ^ ((P - 1) / r)) hqdvd
            rw [h1]; simpa [x] using hx_div
          exact (ZMod.natCast_eq_natCast_iff' v 1 q).mp hvq
        have hq_dvd_v1 : q ∣ v - 1 := (Nat.modEq_iff_dvd' hge1).mp hv_mod.symm
        have hq_dvd_gcd : q ∣ Nat.gcd (v - 1) P := Nat.dvd_gcd hq_dvd_v1 hqdvd
        rw [hgcd] at hq_dvd_gcd
        have := Nat.le_of_dvd (by decide) hq_dvd_gcd
        have := hqp.two_le
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime F hrp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hrF]
  have hF_le : F ≤ q - 1 := by
    have := Nat.le_of_dvd (by have := hqp.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_qm1)
    exact this
  omega

private inductive PockCert : Type
  | s : PockCert
  | n (a : ℕ) (fs : List (ℕ × ℕ × PockCert)) : PockCert

private def prodF : List (ℕ × ℕ × PockCert) → ℕ
  | [] => 1
  | (r, e, _) :: rest => r ^ e * prodF rest

private def checkCert : ℕ → ℕ → PockCert → Bool
  | 0, _, _ => false
  | _ + 1, P, .s => isPrime10000 P
  | fuel + 1, P, .n a fs =>
    match fs with
    | [] => false
    | (r0, e0, c0) :: rest =>
      let F := prodF fs
      if Nat.ble 2 P && Nat.blt P (F * F) && Nat.blt P (pow2 240) && Nat.beq ((P - 1) % F) 0 then
        let u := powMod a ((P - 1) / F) P
        let t0 := powMod u (F / r0) P
        Nat.ble 1 e0 && Nat.ble 1 t0 && Nat.beq (Nat.gcd (t0 - 1) P) 1 &&
        Nat.beq (powMod t0 r0 P) 1 &&
        checkCert fuel r0 c0 &&
        rest.all (fun (r, e, c) =>
          let t := powMod u (F / r) P
          Nat.ble 1 e && Nat.ble 1 t && Nat.beq (Nat.gcd (t - 1) P) 1 && checkCert fuel r c)
      else false

private lemma prime_dvd_prodF : ∀ (fs : List (ℕ × ℕ × PockCert)) (p : ℕ),
    p.Prime → (∀ x ∈ fs, x.1.Prime) → p ∣ prodF fs → ∃ x ∈ fs, x.1 = p
  | [], p, hp, _, hd => by
    simp [prodF] at hd
    exact (hp.ne_one hd).elim
  | (r, e, c) :: rest, p, hp, hall, hd => by
    simp only [prodF] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hpr : p ∣ r := hp.dvd_of_dvd_pow h1
      have hrp : r.Prime := hall (r, e, c) (by simp)
      have heq : r = p := ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
      exact ⟨(r, e, c), by simp, heq⟩
    · obtain ⟨x, hxmem, hxeq⟩ := prime_dvd_prodF rest p hp (fun y hy => hall y (by simp [hy])) h2
      exact ⟨x, by simp [hxmem], hxeq⟩

private lemma prodF_pos : ∀ fs : List (ℕ × ℕ × PockCert),
    (∀ x ∈ fs, x.1.Prime) → 1 ≤ prodF fs
  | [], _ => by simp [prodF]
  | (r, e, c) :: rest, hall => by
    simp only [prodF]
    have hr : 1 ≤ r ^ e := Nat.one_le_pow e r (hall (r, e, c) (by simp)).pos
    have hrest : 1 ≤ prodF rest := prodF_pos rest (fun y hy => hall y (by simp [hy]))
    exact Nat.mul_le_mul hr hrest

private lemma powMod_u_eq (P F a r : ℕ) (hP2 : 2 ≤ P) (hFdvd : F ∣ P - 1) (hrdvd : r ∣ F)
    (hPlt : P < 4 ^ 120) :
    powMod (powMod a ((P - 1) / F) P) (F / r) P = (a ^ ((P - 1) / r)) % P := by
  have h1 : (P - 1) / F < 4 ^ 120 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h2 : F / r < 4 ^ 120 := by
    have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [powMod_eq _ _ P h2, powMod_eq _ _ P h1, ← Nat.pow_mod, ← pow_mul]
  have hexp : (P - 1) / F * (F / r) = (P - 1) / r := by
    obtain ⟨m, hm⟩ := hFdvd
    obtain ⟨k, hk⟩ := hrdvd
    by_cases hF0 : F = 0
    · subst hF0; simp at hm; simp [hm]
    · have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hk; exact hF0 hk
      have h1' : (P - 1) / F = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hF0)]
      have h2' : F / r = k := by rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr0)]
      have h3' : (P - 1) / r = k * m := by
        rw [hm, hk, mul_assoc, Nat.mul_div_cancel_left (k * m) (Nat.pos_of_ne_zero hr0)]
      rw [h1', h2', h3', mul_comm]
  rw [hexp]

private lemma checkCert_sound : ∀ (fuel : ℕ) (P : ℕ) (c : PockCert), checkCert fuel P c = true → P.Prime
  | 0, _, _, h => by simp [checkCert] at h
  | _ + 1, P, .s, h => isPrime10000_sound P h
  | _ + 1, P, .n a [], h => by simp [checkCert] at h
  | fuel + 1, P, .n a ((r0, e0, c0) :: rest), h => by
    unfold checkCert at h
    dsimp only at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcond
      obtain ⟨⟨⟨hP2, hFsq⟩, hPlt0⟩, hFmod⟩ := hcond
      have hPlt : P < 4 ^ 120 := by
        have hpow : pow2 240 = 4 ^ 120 := by
          rw [pow2_eq 240 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        omega
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨he0, ht0_ge1⟩, ht0_gcd⟩, hferm_raw⟩, hc0⟩, hrest⟩ := h
      set fs := (r0, e0, c0) :: rest
      set F := prodF fs
      have hFdvd : F ∣ P - 1 := Nat.dvd_of_mod_eq_zero hFmod
      have hr0_prime : r0.Prime := checkCert_sound fuel r0 c0 hc0
      have hall_prime : ∀ x ∈ fs, x.1.Prime := by
        intro x hx
        simp only [fs, List.mem_cons] at hx
        rcases hx with rfl | hxm
        · exact hr0_prime
        · have hxok := hrest x hxm
          rcases x with ⟨rx, ex, cx⟩
          exact checkCert_sound fuel rx cx hxok.2
      have hFpos : 1 ≤ F := prodF_pos fs hall_prime
      have hr0_dvd_F : r0 ∣ F := by
        simp only [F, fs, prodF]
        exact dvd_mul_of_dvd_left (dvd_pow_self r0 (by omega)) _
      have hr0_lt : r0 < 4 ^ 120 := by
        have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
        have := Nat.le_of_dvd (by omega) hr0_dvd_F
        omega
      have ht0_eq : powMod (powMod a ((P - 1) / F) P) (F / r0) P = (a ^ ((P - 1) / r0)) % P :=
        powMod_u_eq P F a r0 hP2 hFdvd hr0_dvd_F hPlt
      have hferm : (a ^ (P - 1)) % P = 1 := by
        rw [powMod_eq _ _ P hr0_lt, ht0_eq, ← Nat.pow_mod, ← pow_mul] at hferm_raw
        have hr0_dvd_Pm1 : r0 ∣ P - 1 := dvd_trans hr0_dvd_F hFdvd
        rw [Nat.div_mul_cancel hr0_dvd_Pm1] at hferm_raw
        exact hferm_raw
      apply pocklington_prime P F a hP2 hFpos hFsq hFdvd hferm
      intro r hrp hrdvd
      obtain ⟨x, hxmem, rfl⟩ := prime_dvd_prodF fs r hrp hall_prime hrdvd
      simp only [fs, List.mem_cons] at hxmem
      rcases hxmem with rfl | hxm
      · rw [← ht0_eq]
        exact ⟨ht0_gcd, ht0_ge1⟩
      · have hxok := hrest x hxm
        rcases x with ⟨rx, ex, cx⟩
        have hrx_eq : powMod (powMod a ((P - 1) / F) P) (F / rx) P = (a ^ ((P - 1) / rx)) % P :=
          powMod_u_eq P F a rx hP2 hFdvd hrdvd hPlt
        rw [← hrx_eq]
        exact ⟨hxok.1.2, hxok.1.1.2⟩

/-! ### Part 5: Witness chunks and verification -/

/-! ### Part 5: Witness chunks and verification -/

private def chunk0 : List (ℕ × PockCert) := [
  (1,.s),
  (1,.s),
  (1,.s),
  (1,.s),
  (3,.s),
  (2,.s),
  (4,.s),
  (2,.s),
  (4,.s),
  (1,.s),
  (4,.s),
  (4,.s),
  (5,.s),
  (5,.s),
  (5,.s),
  (4,.s),
  (5,.s),
  (3,.s),
  (8,.s),
  (7,.s),
  (5,.s),
  (8,.s),
  (7,.s),
  (7,.s),
  (6,.s),
  (6,.s),
  (3,.n 2 [(2,2,.s),(3,1,.s),(41,2,.s)]),
  (6,.n 3 [(2,3,.s),(1367,1,.s)]),
  (14,.n 7 [(2,4,.s),(3,1,.s),(401,1,.s)]),
  (9,.s),
  (14,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s)]),
  (11,.n 3 [(2,4,.s),(691,1,.s)]),
  (4,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(313,1,.s)]),
  (14,.n 14 [(2,6,.s),(3,1,.s)]),
  (13,.n 3 [(2,3,.s),(37,1,.s)]),
  (18,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s)]),
  (1,.n 3 [(2,6,.s),(5,2,.s)]),
  (12,.n 5 [(2,3,.s),(3,1,.s),(1783,1,.s)]),
  (12,.n 2 [(2,2,.s),(3,1,.s),(43,1,.s)]),
  (17,.n 2 [(2,2,.s),(3,1,.s),(11,2,.s)]),
  (18,.n 2 [(2,2,.s),(11,2,.s)]),
  (14,.n 11 [(2,4,.s),(3,1,.s),(5,1,.s),(349,1,.s)]),
  (12,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(1013,1,.s)]),
  (16,.n 15 [(2,4,.s),(3,1,.s),(2477,1,.s)]),
  (16,.n 5 [(2,4,.s),(3,2,.s),(11,1,.s)]),
  (1,.n 5 [(2,16,.s)]),
  (17,.n 13 [(2,5,.s),(3,1,.s),(11,1,.s)]),
  (6,.n 3 [(2,2,.s),(5,1,.s),(31,1,.s),(37,1,.s)]),
  (17,.n 10 [(2,4,.s),(3,1,.s),(13,1,.s)]),
  (23,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(61,1,.s)]),
  (30,.n 10 [(2,9,.s),(3,2,.s),(17,1,.s)]),
  (23,.n 3 [(2,4,.s),(5,1,.s),(7,1,.s),(2969,1,.s)]),
  (18,.n 3 [(2,4,.s),(53,1,.s)]),
  (32,.n 5 [(2,3,.s),(3,1,.s),(97,1,.s),(29947,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(23,1,.s)])]),
  (20,.n 5 [(2,3,.s),(3,1,.s),(41,1,.s)]),
  (18,.n 2 [(2,2,.s),(17,1,.s),(16361,1,.n 3 [(2,3,.s),(5,1,.s),(409,1,.s)])]),
  (24,.n 11 [(2,4,.s),(3,3,.s),(7,1,.s)]),
  (20,.n 2 [(2,2,.s),(3,3,.s),(12569,1,.n 3 [(2,3,.s),(1571,1,.s)])]),
  (25,.n 6 [(2,2,.s),(3,1,.s),(43,1,.s),(8093,1,.s)]),
  (36,.n 2 [(2,2,.s),(80798173,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(13,1,.s),(23,1,.s)])]),
  (23,.n 2 [(2,2,.s),(7,1,.s),(89,1,.s)]),
  (5,.n 5 [(2,4,.s),(3,1,.s),(1616269,1,.n 2 [(2,2,.s),(3,1,.s),(367,2,.s)])]),
  (5,.n 10 [(2,4,.s),(3,1,.s),(7,1,.s),(139,1,.s)]),
  (12,.n 3 [(2,3,.s),(3277541,1,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(41,1,.s)])]),
  (12,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(389303,1,.n 5 [(2,1,.s),(61,1,.s),(3191,1,.s)])]),
  (20,.n 6 [(2,2,.s),(3,1,.s),(151,1,.s),(3919,1,.s)]),
  (23,.n 3 [(2,4,.s),(113,1,.s),(3191,1,.s)]),
  (24,.n 22 [(2,4,.s),(3,1,.s),(13,1,.s),(19,1,.s)]),
  (17,.n 17 [(2,4,.s),(3,2,.s),(182657,1,.n 3 [(2,7,.s),(1427,1,.s)])]),
  (12,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(71,1,.s)]),
  (23,.n 31 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(29,1,.s)]),
  (22,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(29,1,.s)]),
  (24,.n 2 [(2,2,.s),(3,1,.s),(41,1,.s),(103,1,.s)]),
  (13,.n 2 [(2,2,.s),(167,1,.s),(491,1,.s)]),
  (18,.n 17 [(2,6,.s),(3,1,.s),(571,1,.s)]),
  (18,.n 26 [(2,8,.s),(3,1,.s),(7,1,.s),(17863,1,.n 6 [(2,1,.s),(3,1,.s),(13,1,.s),(229,1,.s)])]),
  (27,.n 2 [(2,2,.s),(13,3,.s)]),
  (28,.n 2 [(2,2,.s),(97,1,.s),(78889,1,.n 11 [(2,3,.s),(3,1,.s),(19,1,.s)])]),
  (16,.n 5 [(2,7,.s),(3,2,.s),(7,1,.s),(11,1,.s)]),
  (23,.n 11 [(2,4,.s),(3,1,.s),(7,1,.s),(89,1,.s)]),
  (31,.n 2 [(2,2,.s),(15899593,1,.n 10 [(2,3,.s),(3,1,.s),(662483,1,.n 2 [(2,1,.s),(331241,1,.n 3 [(2,3,.s),(5,1,.s),(7,2,.s)])])])]),
  (16,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(47,1,.s),(175573,1,.n 2 [(2,2,.s),(3,2,.s),(4877,1,.s)])]),
  (29,.n 2 [(2,2,.s),(3,1,.s),(173,1,.s),(29633,1,.n 3 [(2,6,.s),(463,1,.s)])]),
  (20,.n 37 [(2,3,.s),(3,1,.s),(47,1,.s),(294001,1,.n 17 [(2,4,.s),(3,1,.s),(5,3,.s)])]),
  (36,.n 2 [(2,2,.s),(11,1,.s),(7648943,1,.n 5 [(2,1,.s),(7,1,.s),(546353,1,.n 3 [(2,4,.s),(34147,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(271,1,.s)])])])]),
  (35,.n 2 [(2,2,.s),(3,2,.s),(13,1,.s),(518159,1,.n 11 [(2,1,.s),(41,1,.s),(71,1,.s)])]),
  (35,.n 13 [(2,3,.s),(3,5,.s),(79,1,.s)]),
  (23,.n 3 [(2,7,.s),(3178691,1,.n 2 [(2,1,.s),(5,1,.s),(29,1,.s),(97,1,.s)])]),
  (36,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(619,1,.s)]),
  (21,.n 10 [(2,4,.s),(3,1,.s),(23,1,.s),(83,1,.s)]),
  (29,.n 3 [(2,3,.s),(353,1,.s),(85447,1,.n 3 [(2,1,.s),(3,2,.s),(47,1,.s)])]),
  (60,.n 3 [(2,3,.s),(116757332849,1,.n 6 [(2,4,.s),(13,3,.s),(23,1,.s)])]),
  (16,.n 5 [(2,2,.s),(3,2,.s),(3637,1,.s)]),
  (29,.n 3 [(2,3,.s),(7,1,.s),(911,1,.s)]),
  (32,.n 5 [(2,3,.s),(3,2,.s),(11,1,.s),(23,1,.s),(18671,1,.n 7 [(2,1,.s),(5,1,.s),(1867,1,.s)])]),
  (27,.n 2 [(2,2,.s),(43,1,.s),(107,1,.s),(49157,1,.n 2 [(2,2,.s),(12289,1,.n 11 [(2,12,.s)])])]),
  (35,.n 5 [(2,3,.s),(3,1,.s),(18415283,1,.n 2 [(2,1,.s),(9207641,1,.n 3 [(2,3,.s),(5,1,.s),(13,1,.s),(17707,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(227,1,.s)])])])]),
  (24,.n 10 [(2,2,.s),(3,2,.s),(5,1,.s),(7,1,.s),(17,1,.s),(19,1,.s)]),
  (38,.n 2 [(2,2,.s),(5,1,.s),(5011,1,.s)]),
  (35,.n 17 [(2,3,.s),(3,3,.s),(7,1,.s),(41,1,.s)])
]

private def chunk1 : List (ℕ × PockCert) := [
  (33,.n 2 [(2,2,.s),(3,1,.s),(69909779,1,.n 2 [(2,1,.s),(19,1,.s),(29,1,.s),(63439,1,.n 3 [(2,1,.s),(3,1,.s),(97,1,.s)])])]),
  (39,.n 17 [(2,4,.s),(3,4,.s),(5,1,.s),(7,1,.s)]),
  (34,.n 2 [(2,2,.s),(13441,1,.n 11 [(2,7,.s)])]),
  (43,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(15149831,1,.n 11 [(2,1,.s),(5,1,.s),(79,1,.s),(127,1,.s)])]),
  (35,.n 5 [(2,3,.s),(3,1,.s),(3203,1,.s)]),
  (44,.n 3 [(2,4,.s),(31,1,.s),(11838193,1,.n 5 [(2,4,.s),(3,1,.s),(23,1,.s),(10723,1,.n 2 [(2,1,.s),(3,1,.s),(1787,1,.s)])])]),
  (12,.n 3 [(2,3,.s),(12623652359,1,.n 13 [(2,1,.s),(6311826179,1,.n 2 [(2,1,.s),(7,1,.s),(47,1,.s),(373,1,.s)])])]),
  (38,.n 3 [(2,6,.s),(653,1,.s),(42239,1,.n 7 [(2,1,.s),(7,2,.s),(431,1,.s)])]),
  (38,.n 3 [(2,6,.s),(829,1,.s)]),
  (38,.n 6 [(2,2,.s),(3,1,.s),(5,2,.s),(7596203,1,.n 2 [(2,1,.s),(29,1,.s),(130969,1,.n 13 [(2,3,.s),(3,2,.s),(17,1,.s)])])]),
  (6,.n 6 [(2,3,.s),(5,1,.s),(59,1,.s),(2671,1,.s)]),
  (23,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(29,1,.s),(109,1,.s)]),
  (39,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(7,1,.s),(2634539,1,.n 2 [(2,1,.s),(47,1,.s),(28027,1,.n 2 [(2,1,.s),(3,4,.s),(173,1,.s)])])]),
  (58,.n 41 [(2,3,.s),(3,3,.s),(13,1,.s),(182194561,1,.n 7 [(2,7,.s),(3,2,.s),(5,1,.s),(47,1,.s)])]),
  (51,.n 17 [(2,4,.s),(3,1,.s),(43,1,.s),(28054207,1,.n 3 [(2,1,.s),(3,2,.s),(47,1,.s),(33161,1,.n 3 [(2,3,.s),(5,1,.s),(829,1,.s)])])]),
  (48,.n 2 [(2,2,.s),(3,1,.s),(19,2,.s),(23,1,.s),(173,1,.s)]),
  (32,.n 10 [(2,3,.s),(3,1,.s),(7,1,.s),(73,1,.s),(421,1,.s)]),
  (24,.n 2 [(2,2,.s),(3,1,.s),(5,5,.s),(19,1,.s)]),
  (48,.n 10 [(2,4,.s),(3,3,.s),(7,1,.s),(11,1,.s),(691763,1,.n 2 [(2,1,.s),(345881,1,.n 3 [(2,3,.s),(5,1,.s),(8647,1,.s)])])]),
  (39,.n 37 [(2,5,.s),(3,1,.s),(5,1,.s),(3673,1,.s)]),
  (44,.n 10 [(2,2,.s),(5,1,.s),(7,1,.s),(1753,1,.s)]),
  (51,.n 10 [(2,4,.s),(3,4,.s),(61,1,.s),(463,1,.s)]),
  (37,.n 2 [(2,2,.s),(3,3,.s),(7,2,.s),(4093181,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(13,2,.s)])]),
  (44,.n 13 [(2,7,.s),(3,1,.s),(5,1,.s),(43,1,.s),(155461,1,.n 7 [(2,2,.s),(3,1,.s),(5,1,.s),(2591,1,.s)])]),
  (38,.n 2 [(2,2,.s),(5,1,.s),(1298620517,1,.n 2 [(2,2,.s),(324655129,1,.n 11 [(2,3,.s),(3,4,.s),(7,1,.s),(19,1,.s)])])]),
  (56,.n 3 [(2,4,.s),(307,1,.s),(619,1,.s)]),
  (48,.n 10 [(2,4,.s),(3,1,.s),(576385039,1,.n 3 [(2,1,.s),(3,3,.s),(37,1,.s),(288481,1,.n 13 [(2,5,.s),(3,1,.s),(5,1,.s),(601,1,.s)])])]),
  (43,.n 10 [(2,3,.s),(3,1,.s),(7,1,.s),(17,1,.s),(653,1,.s)]),
  (44,.n 3 [(2,4,.s),(5,1,.s),(7,1,.s),(167,1,.s),(383,1,.s)]),
  (23,.n 11 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(1583,1,.s),(1101851,1,.n 2 [(2,1,.s),(5,2,.s),(22037,1,.n 2 [(2,2,.s),(7,1,.s),(787,1,.s)])])]),
  (48,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(67,1,.s),(2018593,1,.n 7 [(2,5,.s),(3,2,.s),(43,1,.s)])]),
  (48,.n 5 [(2,4,.s),(3,1,.s),(7,1,.s),(19,1,.s),(97,1,.s)]),
  (54,.n 3 [(2,3,.s),(101,1,.s),(131,1,.s),(1061,1,.s)]),
  (53,.n 5 [(2,3,.s),(3,1,.s),(23,1,.s),(212822803,1,.n 2 [(2,1,.s),(3,6,.s),(145969,1,.n 13 [(2,4,.s),(3,1,.s),(3041,1,.s)])])]),
  (43,.n 14 [(2,3,.s),(3,1,.s),(5,1,.s),(537321671,1,.n 23 [(2,1,.s),(5,1,.s),(1021,1,.s),(52627,1,.n 3 [(2,1,.s),(3,1,.s),(7,2,.s)])])]),
  (49,.n 2 [(2,2,.s),(5,1,.s),(1019,1,.s),(2718673,1,.n 5 [(2,4,.s),(3,1,.s),(11,1,.s),(19,1,.s)])]),
  (54,.n 2 [(2,2,.s),(7,1,.s),(14447,1,.n 5 [(2,1,.s),(31,1,.s),(233,1,.s)])]),
  (36,.n 2 [(2,2,.s),(3,1,.s),(27109341551,1,.n 13 [(2,1,.s),(5,2,.s),(17,2,.s),(19,1,.s)])]),
  (44,.n 3 [(2,10,.s),(7,1,.s),(41,1,.s),(109,1,.s)]),
  (43,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(73,1,.s),(151,1,.s)]),
  (48,.n 5 [(2,4,.s),(3,1,.s),(7,1,.s),(11,1,.s),(67,1,.s),(377561,1,.n 3 [(2,3,.s),(5,1,.s),(9439,1,.s)])]),
  (49,.n 3 [(2,3,.s),(90127,1,.n 3 [(2,1,.s),(3,3,.s),(1669,1,.s)])]),
  (12,.n 2 [(2,2,.s),(321593,1,.n 3 [(2,3,.s),(61,1,.s),(659,1,.s)]),(22605899,1,.n 2 [(2,1,.s),(7,1,.s),(1614707,1,.n 2 [(2,1,.s),(131,1,.s),(6163,1,.s)])])]),
  (61,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(1181,1,.s),(4267859,1,.n 6 [(2,1,.s),(7,1,.s),(304847,1,.n 5 [(2,1,.s),(152423,1,.n 5 [(2,1,.s),(17,1,.s),(4483,1,.s)])])])]),
  (49,.n 15 [(2,3,.s),(5,1,.s),(877,1,.s),(4268167,1,.n 10 [(2,1,.s),(3,1,.s),(7,1,.s),(151,1,.s)])]),
  (21,.n 10 [(2,3,.s),(3,3,.s),(7,1,.s),(191,1,.s),(829,1,.s)]),
  (44,.n 3 [(2,4,.s),(5,1,.s),(7,1,.s),(23,1,.s),(30166531,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(1005551,1,.n 14 [(2,1,.s),(5,2,.s),(7,1,.s),(13,2,.s)])])]),
  (24,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(7,1,.s),(47,1,.s),(131,1,.s)]),
  (54,.n 3 [(2,3,.s),(29,1,.s),(353,1,.s),(3053933,1,.n 2 [(2,2,.s),(7,1,.s),(29,1,.s),(3761,1,.s)])]),
  (52,.n 2 [(2,2,.s),(3,1,.s),(181,1,.s),(5953,1,.s)]),
  (49,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(4227379187,1,.n 2 [(2,1,.s),(47,1,.s),(2521,1,.s)])]),
  (39,.n 17 [(2,5,.s),(3,2,.s),(5,1,.s),(53,1,.s),(101,1,.s)]),
  (52,.n 15 [(2,3,.s),(3,2,.s),(29,1,.s),(169987627,1,.n 14 [(2,1,.s),(3,3,.s),(47,1,.s),(66977,1,.n 5 [(2,5,.s),(7,1,.s),(13,1,.s)])])]),
  (35,.n 10 [(2,3,.s),(3,1,.s),(13,1,.s),(269,1,.s),(4423,1,.s)]),
  (52,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(353,1,.s),(4959503,1,.n 5 [(2,1,.s),(2479751,1,.n 7 [(2,1,.s),(5,3,.s),(7,1,.s)])])]),
  (65,.n 2 [(2,2,.s),(3,1,.s),(137,1,.s),(3823,1,.s)]),
  (58,.n 3 [(2,6,.s),(6991,1,.s),(1585477,1,.n 2 [(2,2,.s),(3,2,.s),(44041,1,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(367,1,.s)])])]),
  (59,.n 3 [(2,6,.s),(509,1,.s),(1297,1,.s)]),
  (48,.n 2 [(2,2,.s),(3,1,.s),(41,1,.s),(18181,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s)])]),
  (60,.n 2 [(2,2,.s),(3,1,.s),(97305529249,1,.n 17 [(2,5,.s),(3,2,.s),(269,1,.s),(1256009,1,.n 3 [(2,3,.s),(13,2,.s)])])]),
  (56,.n 3 [(2,7,.s),(23,1,.s),(9059,1,.s)]),
  (56,.n 3 [(2,4,.s),(13,1,.s),(89,1,.s),(1109,1,.s)]),
  (23,.n 6 [(2,8,.s),(5,1,.s),(43,1,.s),(61,1,.s),(181,1,.s)]),
  (61,.n 13 [(2,6,.s),(3,1,.s),(5,1,.s),(11,1,.s),(31,1,.s),(1409,1,.s)]),
  (35,.n 5 [(2,3,.s),(3,2,.s),(11,1,.s),(13,2,.s),(10243,1,.n 7 [(2,1,.s),(3,2,.s),(569,1,.s)])]),
  (53,.n 13 [(2,3,.s),(3,2,.s),(43,1,.s),(263,1,.s),(2466787,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(58733,1,.n 2 [(2,2,.s),(14683,1,.n 3 [(2,1,.s),(3,1,.s),(2447,1,.s)])])])]),
  (67,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(123572350427,1,.n 2 [(2,1,.s),(7,1,.s),(1433,1,.s),(6159523,1,.n 3 [(2,1,.s),(3,1,.s),(1026587,1,.n 2 [(2,1,.s),(11,1,.s),(46663,1,.n 5 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s)])])])])]),
  (67,.n 3 [(2,4,.s),(7,1,.s),(383,1,.s),(1583,1,.s)]),
  (77,.n 3 [(2,4,.s),(83,1,.s),(6199,1,.s),(13707269,1,.n 2 [(2,2,.s),(47,1,.s),(72911,1,.n 11 [(2,1,.s),(5,1,.s),(23,1,.s),(317,1,.s)])])]),
  (56,.n 3 [(2,4,.s),(1109,1,.s),(140848523,1,.n 2 [(2,1,.s),(71,1,.s),(709,1,.s)])]),
  (68,.n 19 [(2,4,.s),(3,1,.s),(5,1,.s),(146941,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(31,1,.s)])]),
  (134,.n 2 [(2,2,.s),(7,1,.s),(419,1,.s),(8839,1,.s),(640380037151,1,.n 14 [(2,1,.s),(5,2,.s),(7,2,.s),(17,1,.s),(15375271,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(23,1,.s),(22283,1,.n 2 [(2,1,.s),(13,1,.s),(857,1,.s)])])])]),
  (52,.n 5 [(2,3,.s),(3,1,.s),(1999,1,.s),(3217,1,.s)]),
  (58,.n 17 [(2,4,.s),(3,3,.s),(5,1,.s),(7,1,.s),(11,1,.s),(21310937,1,.n 3 [(2,3,.s),(2663867,1,.n 2 [(2,1,.s),(17,1,.s),(47,1,.s),(1667,1,.s)])])]),
  (56,.n 3 [(2,4,.s),(13,1,.s),(24485934019,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(13,1,.s),(43,1,.s),(1042931,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(47,1,.s)])])]),
  (63,.n 7 [(2,3,.s),(3,2,.s),(6917,1,.s),(8365559,1,.n 11 [(2,1,.s),(41,1,.s),(102019,1,.n 2 [(2,1,.s),(3,1,.s),(7,2,.s),(347,1,.s)])])]),
  (69,.n 2 [(2,2,.s),(5,1,.s),(43,1,.s),(1061,1,.s),(14787991,1,.n 15 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s),(23473,1,.n 5 [(2,4,.s),(3,2,.s),(163,1,.s)])])]),
  (60,.n 2 [(2,2,.s),(3,1,.s),(439,1,.s),(961325191,1,.n 12 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s),(31,1,.s),(49223,1,.n 5 [(2,1,.s),(24611,1,.n 13 [(2,1,.s),(5,1,.s),(23,1,.s)])])])]),
  (77,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(13,1,.s),(373,1,.s),(277687297,1,.n 5 [(2,10,.s),(3,2,.s),(29,1,.s)])]),
  (64,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(13,1,.s),(101001839,1,.n 11 [(2,1,.s),(7,3,.s),(29,1,.s)])]),
  (53,.n 5 [(2,3,.s),(3,2,.s),(7,1,.s),(90989,1,.n 2 [(2,2,.s),(23,2,.s)])]),
  (61,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(31,1,.s),(233,1,.s),(4495109,1,.n 2 [(2,2,.s),(1123777,1,.n 5 [(2,6,.s),(3,2,.s),(1951,1,.s)])])]),
  (61,.n 6 [(2,2,.s),(3,2,.s),(5,2,.s),(7,1,.s),(1406885351,1,.n 7 [(2,1,.s),(5,2,.s),(13,1,.s),(197,1,.s)])]),
  (54,.n 6 [(2,3,.s),(11,1,.s),(287001249061,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(181,1,.s),(331,1,.s)])]),
  (56,.n 2 [(2,2,.s),(13,1,.s),(120917,1,.n 2 [(2,2,.s),(19,1,.s),(37,1,.s)])]),
  (60,.n 2 [(2,2,.s),(3703184532547,1,.n 3 [(2,1,.s),(3,1,.s),(31,1,.s),(401,1,.s),(49649861,1,.n 2 [(2,2,.s),(5,1,.s),(13,1,.s),(17,1,.s),(47,1,.s)])])]),
  (68,.n 11 [(2,4,.s),(3,1,.s),(347,1,.s),(4283,1,.s)]),
  (37,.n 3 [(2,3,.s),(62008157368739,1,.n 6 [(2,1,.s),(7,2,.s),(43,1,.s),(1559,1,.s),(9438613,1,.n 2 [(2,2,.s),(3,1,.s),(786551,1,.n 17 [(2,1,.s),(5,2,.s),(15731,1,.n 2 [(2,1,.s),(5,1,.s),(11,2,.s)])])])])]),
  (61,.n 19 [(2,6,.s),(3,2,.s),(5,1,.s),(7,1,.s),(353,1,.s)]),
  (72,.n 6 [(2,2,.s),(3,2,.s),(23,1,.s),(53,1,.s),(239,1,.s)]),
  (73,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(73079,1,.n 13 [(2,1,.s),(61,1,.s),(599,1,.s)]),(9668293,1,.n 6 [(2,2,.s),(3,1,.s),(41,1,.s),(43,1,.s)])]),
  (53,.n 19 [(2,2,.s),(3,1,.s),(5,1,.s),(31,1,.s),(463,1,.s),(107525057,1,.n 3 [(2,6,.s),(1680079,1,.n 3 [(2,1,.s),(3,1,.s),(280013,1,.n 2 [(2,2,.s),(70003,1,.n 2 [(2,1,.s),(3,2,.s),(3889,1,.s)])])])])]),
  (81,.n 5 [(2,2,.s),(3,1,.s),(11,1,.s),(23,1,.s),(107305391107,1,.n 2 [(2,1,.s),(3,2,.s),(593,1,.s),(2693,1,.s)])]),
  (41,.n 2 [(2,2,.s),(3,2,.s),(475697,1,.n 3 [(2,4,.s),(13,1,.s),(2287,1,.s)]),(38092861,1,.n 22 [(2,2,.s),(3,2,.s),(5,1,.s),(13,1,.s),(73,1,.s)])]),
  (67,.n 3 [(2,4,.s),(909239,1,.n 7 [(2,1,.s),(11,1,.s),(37,1,.s),(1117,1,.s)])]),
  (68,.n 11 [(2,4,.s),(3,2,.s),(5,1,.s),(7,1,.s),(23,1,.s),(8933,1,.s)]),
  (73,.n 2 [(2,2,.s),(29,1,.s),(59,1,.s),(55819,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(443,1,.s)])]),
  (43,.n 14 [(2,3,.s),(3,1,.s),(5,1,.s),(11,1,.s),(2011,1,.s),(322635311,1,.n 11 [(2,1,.s),(5,1,.s),(32263531,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(82727,1,.n 5 [(2,1,.s),(7,1,.s),(19,1,.s),(311,1,.s)])])])]),
  (61,.n 38 [(2,6,.s),(3,2,.s),(5,1,.s),(11,1,.s),(109,1,.s),(163,1,.s)]),
  (67,.n 2 [(2,2,.s),(7,1,.s),(271,1,.s),(6079400317,1,.n 2 [(2,2,.s),(3,2,.s),(11,1,.s),(131,1,.s),(117191,1,.n 7 [(2,1,.s),(5,1,.s),(11719,1,.n 6 [(2,1,.s),(3,3,.s),(7,1,.s)])])])])
]

private def chunk2 : List (ℕ × PockCert) := [
  (73,.n 3 [(2,4,.s),(18223,1,.n 3 [(2,1,.s),(3,1,.s),(3037,1,.s)]),(195321457,1,.n 5 [(2,4,.s),(3,5,.s),(11,1,.s)])]),
  (67,.n 3 [(2,5,.s),(7,1,.s),(17,1,.s),(647,1,.s),(3541,1,.s)]),
  (77,.n 2 [(2,2,.s),(31665042451717,1,.n 5 [(2,2,.s),(3,1,.s),(133387,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(43,1,.s)]),(19782689,1,.n 3 [(2,5,.s),(67,1,.s),(9227,1,.s)])])]),
  (69,.n 3 [(2,5,.s),(5,1,.s),(13,1,.s),(601,1,.s),(2381,1,.s)]),
  (67,.n 3 [(2,4,.s),(7,1,.s),(19441,1,.n 13 [(2,4,.s),(3,5,.s)]),(40117843,1,.n 2 [(2,1,.s),(3,5,.s),(23,1,.s)])]),
  (77,.n 2 [(2,2,.s),(19,1,.s),(59,1,.s),(29983818677,1,.n 2 [(2,2,.s),(7,1,.s),(593,1,.s),(1805819,1,.n 2 [(2,1,.s),(7,1,.s),(128987,1,.n 5 [(2,1,.s),(11,2,.s),(13,1,.s)])])])]),
  (71,.n 11 [(2,3,.s),(3,2,.s),(5,2,.s),(13,1,.s),(71,1,.s),(49485853,1,.n 2 [(2,2,.s),(3,2,.s),(13,1,.s),(41,1,.s)])]),
  (63,.n 11 [(2,3,.s),(3,1,.s),(7,1,.s),(563,1,.s),(2306810179,1,.n 3 [(2,1,.s),(3,5,.s),(19,1,.s),(131,1,.s)])]),
  (71,.n 34 [(2,3,.s),(3,2,.s),(5,1,.s),(7,1,.s),(13,1,.s),(17707,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(227,1,.s)])]),
  (88,.n 6 [(2,2,.s),(3,2,.s),(29,1,.s),(211,1,.s),(8866421909,1,.n 2 [(2,2,.s),(2216605477,1,.n 5 [(2,2,.s),(3,1,.s),(271,1,.s),(681613,1,.n 5 [(2,2,.s),(3,1,.s),(79,1,.s)])])])]),
  (118,.n 3 [(2,6,.s),(34320997455563023,1,.n 3 [(2,1,.s),(3,1,.s),(2791,1,.s),(43669,1,.n 2 [(2,2,.s),(3,2,.s),(1213,1,.s)])])]),
  (67,.n 3 [(2,5,.s),(7,1,.s),(859,1,.s),(22877,1,.n 2 [(2,2,.s),(7,1,.s),(19,1,.s)])]),
  (35,.n 2 [(2,2,.s),(3,2,.s),(2837,1,.s),(171990292231,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(1911003247,1,.n 3 [(2,1,.s),(3,3,.s),(31,1,.s),(349,1,.s)])])]),
  (105,.n 5 [(2,3,.s),(3,3,.s),(7,1,.s),(41,1,.s),(251,1,.s),(7531359923,1,.n 2 [(2,1,.s),(73,1,.s),(51584657,1,.n 3 [(2,4,.s),(131,1,.s),(24611,1,.n 13 [(2,1,.s),(5,1,.s),(23,1,.s)])])])]),
  (60,.n 3 [(2,3,.s),(107171492782961,1,.n 3 [(2,4,.s),(5,1,.s),(193,1,.s),(56087,1,.n 5 [(2,1,.s),(29,1,.s),(967,1,.s)])])]),
  (62,.n 3 [(2,3,.s),(1951,1,.s),(10259,1,.n 2 [(2,1,.s),(23,1,.s),(223,1,.s)])]),
  (85,.n 3 [(2,3,.s),(19,1,.s),(607,1,.s),(9661,1,.s)]),
  (60,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(17,1,.s),(6689,1,.s),(67283453,1,.n 2 [(2,2,.s),(83,1,.s),(202661,1,.n 2 [(2,2,.s),(5,1,.s),(10133,1,.n 2 [(2,2,.s),(17,1,.s),(149,1,.s)])])])]),
  (90,.n 2 [(2,2,.s),(13,1,.s),(191,1,.s),(325120368929,1,.n 3 [(2,5,.s),(17,1,.s),(3167,1,.s)])]),
  (69,.n 3 [(2,4,.s),(37,1,.s),(707431,1,.n 7 [(2,1,.s),(3,1,.s),(5,1,.s),(23581,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s)])])]),
  (5,.n 2 [(2,2,.s),(447142303,1,.n 3 [(2,1,.s),(3,3,.s),(47,1,.s),(176179,1,.n 2 [(2,1,.s),(3,1,.s),(29363,1,.n 2 [(2,1,.s),(53,1,.s),(277,1,.s)])])])]),
  (78,.n 3 [(2,3,.s),(1427737,1,.n 5 [(2,3,.s),(3,1,.s),(19,1,.s),(31,1,.s)]),(29318351,1,.n 29 [(2,1,.s),(5,2,.s),(586367,1,.n 5 [(2,1,.s),(11,2,.s),(2423,1,.s)])])]),
  (77,.n 3 [(2,2,.s),(7,1,.s),(197,1,.s),(90887,1,.n 5 [(2,1,.s),(29,1,.s),(1567,1,.s)])]),
  (81,.n 7 [(2,2,.s),(3,1,.s),(11,1,.s),(587,1,.s),(6287988823,1,.n 3 [(2,1,.s),(3,1,.s),(1013,1,.s),(1034549,1,.n 2 [(2,2,.s),(258637,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(3079,1,.s)])])])]),
  (68,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(18868368532579,1,.n 10 [(2,1,.s),(3,1,.s),(31,1,.s),(24551,1,.n 7 [(2,1,.s),(5,2,.s),(491,1,.s)])])]),
  (91,.n 3 [(2,7,.s),(17,1,.s),(2221,1,.s),(861276571,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(372847,1,.n 3 [(2,1,.s),(3,1,.s),(62141,1,.n 2 [(2,2,.s),(5,1,.s),(13,1,.s)])])])]),
  (82,.n 3 [(2,4,.s),(5,1,.s),(7955341260707,1,.n 6 [(2,1,.s),(7,1,.s),(997,1,.s),(569948507,1,.n 2 [(2,1,.s),(3889,1,.s),(73277,1,.n 3 [(2,2,.s),(7,1,.s),(2617,1,.s)])])])]),
  (71,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(13,1,.s),(3209,1,.s),(65328611,1,.n 6 [(2,1,.s),(5,1,.s),(43,1,.s),(139,1,.s)])]),
  (77,.n 2 [(2,2,.s),(3,1,.s),(56813522478991,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(131,1,.s),(14456367043,1,.n 2 [(2,1,.s),(3,1,.s),(13,1,.s),(2297,1,.s)])])]),
  (72,.n 7 [(2,5,.s),(3,2,.s),(79,1,.s),(1061,1,.s),(54412741,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(41,1,.s)])]),
  (85,.n 2 [(2,2,.s),(289592074411363,1,.n 2 [(2,1,.s),(3,5,.s),(421,1,.s),(643,1,.s)])]),
  (69,.n 3 [(2,4,.s),(5,1,.s),(163,1,.s),(1489,1,.s),(129623411,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(1851763,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(28057,1,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s)])])])]),
  (73,.n 6 [(2,7,.s),(5,1,.s),(181,1,.s),(14829345073,1,.n 5 [(2,4,.s),(3,2,.s),(17,1,.s),(103,2,.s)])]),
  (80,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(1627,1,.s),(1964321309,1,.n 2 [(2,2,.s),(19,1,.s),(25846333,1,.n 2 [(2,2,.s),(3,1,.s),(2153861,1,.n 2 [(2,2,.s),(5,1,.s),(107693,1,.n 2 [(2,2,.s),(13,1,.s),(19,1,.s)])])])])]),
  (77,.n 11 [(2,4,.s),(3,1,.s),(7,1,.s),(4158380906437,1,.n 2 [(2,2,.s),(3,1,.s),(346531742203,1,.n 2 [(2,1,.s),(3,1,.s),(113947,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(2713,1,.s)])])])]),
  (90,.n 2 [(2,2,.s),(13,1,.s),(73,1,.s),(967,1,.s),(5827,1,.s)]),
  (87,.n 3 [(2,4,.s),(13,1,.s),(9348862333891,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(37,1,.s),(89,1,.s),(109,1,.s)])]),
  (87,.n 3 [(2,4,.s),(13,1,.s),(71,1,.s),(135991055129,1,.n 3 [(2,3,.s),(113657,1,.n 3 [(2,3,.s),(14207,1,.n 5 [(2,1,.s),(7103,1,.s)])])])]),
  (69,.n 11 [(2,5,.s),(3,1,.s),(5,3,.s),(13,1,.s),(40320352099,1,.n 10 [(2,1,.s),(3,3,.s),(13,1,.s),(4079,1,.s)])]),
  (85,.n 6 [(2,3,.s),(11,1,.s),(20073946729171,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(673,1,.s),(994251943,1,.n 5 [(2,1,.s),(3,3,.s),(457,1,.s),(40289,1,.n 3 [(2,5,.s),(1259,1,.s)])])])]),
  (66,.n 3 [(2,3,.s),(5,2,.s),(173,1,.s),(227,1,.s),(2521,1,.s)]),
  (81,.n 2 [(2,2,.s),(11,1,.s),(229,1,.s),(653,1,.s),(341000551,1,.n 6 [(2,1,.s),(3,3,.s),(5,2,.s),(11,1,.s),(22963,1,.n 3 [(2,1,.s),(3,1,.s),(43,1,.s)])])]),
  (54,.n 2 [(2,2,.s),(3,2,.s),(1667,1,.s),(1163909555789,1,.n 2 [(2,2,.s),(7,1,.s),(101,1,.s),(1801,1,.s)])]),
  (95,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(251,1,.s),(144658710743,1,.n 5 [(2,1,.s),(7,1,.s),(13,1,.s),(17,1,.s),(1319,1,.s)])]),
  (77,.n 2 [(2,2,.s),(3,1,.s),(1601,1,.s),(257617026311,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(3680243233,1,.n 10 [(2,5,.s),(3,1,.s),(17,1,.s),(1237,1,.s)])])]),
  (61,.n 13 [(2,6,.s),(3,2,.s),(5,1,.s),(7,1,.s),(37,1,.s),(67,1,.s),(269,1,.s)]),
  (105,.n 2 [(2,2,.s),(13,1,.s),(97,1,.s),(23261003067319,1,.n 6 [(2,1,.s),(3,1,.s),(271,1,.s),(1559,1,.s),(9176177,1,.n 3 [(2,4,.s),(573511,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(2731,1,.s)])])])]),
  (63,.n 5 [(2,3,.s),(3,2,.s),(701,1,.s),(171937,1,.n 5 [(2,5,.s),(3,3,.s)])]),
  (76,.n 2 [(2,2,.s),(5,1,.s),(467176342165439,1,.n 7 [(2,1,.s),(4253,1,.s),(54923153323,1,.n 2 [(2,1,.s),(3,1,.s),(9153858887,1,.n 5 [(2,1,.s),(181,1,.s),(25286903,1,.n 5 [(2,1,.s),(953,1,.s),(13267,1,.n 3 [(2,1,.s),(3,2,.s),(11,1,.s)])])])])])]),
  (104,.n 6 [(2,2,.s),(3,1,.s),(13,1,.s),(19,1,.s),(53,1,.s),(592978451959,1,.n 3 [(2,1,.s),(3,2,.s),(32943247331,1,.n 2 [(2,1,.s),(5,1,.s),(7,2,.s),(67231117,1,.n 6 [(2,2,.s),(3,2,.s),(23,1,.s),(81197,1,.n 2 [(2,2,.s),(53,1,.s),(383,1,.s)])])])])]),
  (89,.n 26 [(2,3,.s),(3,1,.s),(7,1,.s),(103,1,.s),(137,1,.s),(1847,1,.s)]),
  (83,.n 3 [(2,3,.s),(29,1,.s),(331,1,.s),(81353,1,.n 3 [(2,3,.s),(10169,1,.n 3 [(2,3,.s),(31,1,.s)])])]),
  (93,.n 3 [(2,4,.s),(19,1,.s),(101,1,.s),(5197,1,.s)]),
  (82,.n 2 [(2,2,.s),(5,1,.s),(65119,1,.n 3 [(2,1,.s),(3,1,.s),(10853,1,.n 2 [(2,2,.s),(2713,1,.s)])]),(6569715563,1,.n 2 [(2,1,.s),(37253,1,.n 2 [(2,2,.s),(67,1,.s)]),(88177,1,.n 5 [(2,4,.s),(3,1,.s),(11,1,.s)])])]),
  (89,.n 17 [(2,3,.s),(3,1,.s),(5,1,.s),(80537,1,.n 3 [(2,3,.s),(10067,1,.n 2 [(2,1,.s),(7,1,.s),(719,1,.s)])]),(643666721,1,.n 3 [(2,5,.s),(5,1,.s),(79,1,.s),(50923,1,.n 2 [(2,1,.s),(3,3,.s),(23,1,.s)])])]),
  (112,.n 3 [(2,3,.s),(277,1,.s),(5861,1,.s),(44507,1,.n 2 [(2,1,.s),(7,1,.s),(11,1,.s),(17,2,.s)])]),
  (90,.n 3 [(2,3,.s),(41,1,.s),(263,1,.s),(98729,1,.n 3 [(2,3,.s),(7,1,.s),(41,1,.s)])]),
  (77,.n 5 [(2,4,.s),(3,1,.s),(31,1,.s),(17343354852349,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(206468510147,1,.n 2 [(2,1,.s),(103234255073,1,.n 3 [(2,5,.s),(13,1,.s),(248159267,1,.n 2 [(2,1,.s),(19,1,.s),(73,1,.s),(89459,1,.n 2 [(2,1,.s),(44729,1,.n 3 [(2,3,.s),(5591,1,.s)])])])])])])]),
  (114,.n 3 [(2,5,.s),(5,1,.s),(47,1,.s),(997,1,.s),(1091,1,.s)]),
  (115,.n 5 [(2,3,.s),(3,1,.s),(229,1,.s),(1187,1,.s),(173614713343,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(347,1,.s),(11912633,1,.n 3 [(2,3,.s),(41,1,.s),(36319,1,.n 6 [(2,1,.s),(3,1,.s),(6053,1,.s)])])])]),
  (93,.n 2 [(2,2,.s),(3,3,.s),(71,1,.s),(1063,1,.s),(1418489363,1,.n 2 [(2,1,.s),(709244681,1,.n 3 [(2,3,.s),(5,1,.s),(17731117,1,.n 7 [(2,2,.s),(3,3,.s),(13,1,.s),(73,1,.s)])])])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(499,1,.s),(3701,1,.s),(421580231,1,.n 7 [(2,1,.s),(5,1,.s),(257,1,.s),(164039,1,.n 7 [(2,1,.s),(7,1,.s),(11717,1,.n 2 [(2,2,.s),(29,1,.s)])])])]),
  (92,.n 2 [(2,2,.s),(47,1,.s),(389,1,.s),(180547,1,.n 2 [(2,1,.s),(3,1,.s),(30091,1,.n 21 [(2,1,.s),(3,1,.s),(5,1,.s),(17,1,.s)])])]),
  (87,.n 2 [(2,2,.s),(3,1,.s),(1414689448525751,1,.n 13 [(2,1,.s),(5,3,.s),(29,1,.s),(41,1,.s),(347,1,.s)])]),
  (53,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(18580413344402881,1,.n 14 [(2,6,.s),(3,2,.s),(5,1,.s),(6451532411251,1,.n 7 [(2,1,.s),(3,1,.s),(5,4,.s),(31,1,.s),(55497053,1,.n 3 [(2,2,.s),(13,1,.s),(59,1,.s),(18089,1,.n 3 [(2,3,.s),(7,1,.s),(17,1,.s)])])])])]),
  (63,.n 5 [(2,3,.s),(3,1,.s),(17,1,.s),(223,1,.s),(1787,1,.s),(2360479477,1,.n 5 [(2,2,.s),(3,1,.s),(29,1,.s),(227,1,.s)])]),
  (95,.n 2 [(2,2,.s),(7,1,.s),(52489,1,.n 7 [(2,3,.s),(3,8,.s)]),(12987536953,1,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(41626721,1,.n 3 [(2,5,.s),(5,1,.s),(19,1,.s),(13693,1,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(163,1,.s)])])])]),
  (81,.n 2 [(2,2,.s),(11,1,.s),(103,1,.s),(1009,1,.s),(8689,1,.s)]),
  (95,.n 2 [(2,2,.s),(43,1,.s),(12919,1,.n 6 [(2,1,.s),(3,1,.s),(2153,1,.s)]),(9667380067,1,.n 2 [(2,1,.s),(3,1,.s),(137,1,.s),(11760803,1,.n 2 [(2,1,.s),(5880401,1,.n 3 [(2,4,.s),(5,2,.s),(61,1,.s)])])])]),
  (69,.n 31 [(2,4,.s),(3,1,.s),(5,1,.s),(11,1,.s),(13,1,.s),(41,1,.s),(89,1,.s),(2410864969,1,.n 11 [(2,3,.s),(3,1,.s),(23,1,.s),(103,1,.s)])]),
  (99,.n 10 [(2,2,.s),(5,1,.s),(1838725512666527,1,.n 5 [(2,1,.s),(11,1,.s),(83578432393933,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(673,1,.s),(1478426951,1,.n 7 [(2,1,.s),(5,2,.s),(7,1,.s),(11,1,.s),(13,1,.s)])])])]),
  (53,.n 5 [(2,2,.s),(3,1,.s),(7,1,.s),(19,1,.s),(131,1,.s),(10867,1,.n 2 [(2,1,.s),(3,1,.s),(1811,1,.s)])]),
  (88,.n 5 [(2,3,.s),(3,2,.s),(37,1,.s),(100913,1,.n 3 [(2,4,.s),(7,1,.s),(17,1,.s)])]),
  (43,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(23,1,.s),(43,1,.s),(61,1,.s),(2734756774573,1,.n 2 [(2,2,.s),(3,1,.s),(227896397881,1,.n 31 [(2,3,.s),(3,1,.s),(5,1,.s),(1899136649,1,.n 3 [(2,3,.s),(109,1,.s),(677,1,.s)])])])]),
  (77,.n 3 [(2,4,.s),(47,1,.s),(279679729635431,1,.n 11 [(2,1,.s),(5,1,.s),(27967972963543,1,.n 3 [(2,1,.s),(3,1,.s),(617,1,.s),(947,1,.s),(7977643,1,.n 2 [(2,1,.s),(3,1,.s),(23,1,.s),(57809,1,.n 3 [(2,4,.s),(3613,1,.s)])])])])]),
  (118,.n 5 [(2,6,.s),(3,1,.s),(47,1,.s),(1283,1,.s),(189831377161,1,.n 14 [(2,3,.s),(3,2,.s),(5,1,.s),(527309381,1,.n 3 [(2,2,.s),(5,1,.s),(13,1,.s),(31,1,.s),(65423,1,.n 5 [(2,1,.s),(7,1,.s),(4673,1,.s)])])])]),
  (77,.n 6 [(2,2,.s),(3,1,.s),(89,1,.s),(109,1,.s),(178873,1,.n 10 [(2,3,.s),(3,1,.s),(29,1,.s)])]),
  (104,.n 14 [(2,2,.s),(3,1,.s),(5,1,.s),(53,1,.s),(1319,1,.s),(3511,1,.s)]),
  (48,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(167,1,.s),(64151622112141,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(53,1,.s),(1091,1,.s)])]),
  (121,.n 6 [(2,3,.s),(5,3,.s),(41,1,.s),(1471,1,.s),(51659,1,.n 2 [(2,1,.s),(23,1,.s),(1123,1,.s)])]),
  (81,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(2030206464969029,1,.n 2 [(2,2,.s),(139,1,.s),(675097,1,.n 7 [(2,3,.s),(3,1,.s),(23,1,.s),(1223,1,.s)])])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(83,1,.s),(193,1,.s),(96282379091,1,.n 2 [(2,1,.s),(5,1,.s),(9628237909,1,.n 6 [(2,2,.s),(3,3,.s),(569,1,.s),(156679,1,.n 3 [(2,1,.s),(3,1,.s),(26113,1,.n 5 [(2,9,.s)])])])])]),
  (85,.n 3 [(2,3,.s),(37,1,.s),(2341,1,.s),(4457,1,.s)]),
  (54,.n 13 [(2,3,.s),(3,2,.s),(229,1,.s),(439,1,.s),(1607,1,.s)]),
  (102,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(79,1,.s),(4375917229471,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(19,1,.s),(7677047771,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(107,1,.s),(241,1,.s)])])]),
  (134,.n 2 [(2,2,.s),(3,2,.s),(269,1,.s),(6857438375624297,1,.n 3 [(2,3,.s),(19,1,.s),(2590279,1,.n 6 [(2,1,.s),(3,1,.s),(349,1,.s)])])]),
  (102,.n 5 [(2,3,.s),(3,2,.s),(19,1,.s),(641,1,.s),(1861,1,.s)]),
  (92,.n 5 [(2,2,.s),(3,2,.s),(11,1,.s),(17497,1,.n 5 [(2,3,.s),(3,7,.s)]),(24557740211,1,.n 2 [(2,1,.s),(5,1,.s),(139,1,.s),(17667439,1,.n 3 [(2,1,.s),(3,1,.s),(29,1,.s),(101537,1,.n 3 [(2,5,.s),(19,1,.s)])])])]),
  (95,.n 10 [(2,3,.s),(3,1,.s),(353,1,.s),(42569,1,.n 3 [(2,3,.s),(17,1,.s),(313,1,.s)]),(388616857,1,.n 7 [(2,3,.s),(3,1,.s),(16192369,1,.n 11 [(2,4,.s),(3,2,.s),(23,1,.s),(4889,1,.s)])])]),
  (72,.n 7 [(2,5,.s),(3,2,.s),(173,1,.s),(647,1,.s),(21611,1,.n 2 [(2,1,.s),(5,1,.s),(2161,1,.s)])]),
  (76,.n 3 [(2,3,.s),(5,1,.s),(13,1,.s),(181,1,.s),(239,1,.s),(727,1,.s)]),
  (107,.n 5 [(2,3,.s),(3,2,.s),(25522481,1,.n 3 [(2,4,.s),(5,1,.s),(319031,1,.n 11 [(2,1,.s),(5,1,.s),(61,1,.s)])])]),
  (53,.n 5 [(2,3,.s),(3,3,.s),(307,1,.s),(5670479,1,.n 11 [(2,1,.s),(11,1,.s),(67,1,.s),(3847,1,.s)])]),
  (99,.n 3 [(2,3,.s),(3659,1,.s),(5965452292309,1,.n 7 [(2,2,.s),(3,1,.s),(569,1,.s),(1579,1,.s)])]),
  (91,.n 11 [(2,4,.s),(3,1,.s),(1289,1,.s),(7057102495813,1,.n 5 [(2,2,.s),(3,1,.s),(19,1,.s),(877,1,.s),(35293277,1,.n 2 [(2,2,.s),(919,1,.s),(9601,1,.s)])])]),
  (95,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(379,1,.s),(941,1,.s),(2811691667,1,.n 2 [(2,1,.s),(7,1,.s),(61,1,.s),(271,1,.s)])]),
  (105,.n 5 [(2,3,.s),(3,3,.s),(7,1,.s),(173,1,.s),(263,1,.s),(829,1,.s)]),
  (83,.n 3 [(2,3,.s),(5,1,.s),(39592734016062559,1,.n 3 [(2,1,.s),(3,1,.s),(491,1,.s),(139571,1,.n 2 [(2,1,.s),(5,1,.s),(17,1,.s),(821,1,.s)])])]),
  (88,.n 5 [(2,3,.s),(3,1,.s),(99763957,1,.n 2 [(2,2,.s),(3,2,.s),(17,2,.s)])]),
  (87,.n 3 [(2,4,.s),(17,2,.s),(1327,1,.s),(204515470189,1,.n 2 [(2,2,.s),(3,4,.s),(10709,1,.n 2 [(2,2,.s),(2677,1,.s)])])])
]

private def chunk3 : List (ℕ × PockCert) := [
  (85,.n 2 [(2,2,.s),(1123,1,.s),(208049,1,.n 3 [(2,4,.s),(13003,1,.n 5 [(2,1,.s),(3,1,.s),(11,1,.s),(197,1,.s)])]),(1904120681,1,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(11,1,.s),(101,1,.s)])]),
  (91,.n 3 [(2,4,.s),(62213751854693611,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(2073791728489787,1,.n 2 [(2,1,.s),(53,1,.s),(101,1,.s),(197,1,.s),(1009,1,.s)])])]),
  (90,.n 3 [(2,3,.s),(2017,1,.s),(77876296496177,1,.n 3 [(2,4,.s),(1381,1,.s),(3524452231,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(9037057,1,.n 5 [(2,8,.s),(3,1,.s),(7,1,.s)])])])]),
  (82,.n 29 [(2,4,.s),(3,1,.s),(5,1,.s),(11,1,.s),(944039,1,.n 13 [(2,1,.s),(472019,1,.n 2 [(2,1,.s),(53,1,.s),(61,1,.s)])])]),
  (127,.n 2 [(2,2,.s),(7,1,.s),(3867433,1,.n 5 [(2,3,.s),(3,1,.s),(17,1,.s),(9479,1,.s)]),(141621249547,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(17,1,.s),(66116363,1,.n 2 [(2,1,.s),(13,1,.s),(1109,1,.s)])])]),
  (105,.n 10 [(2,3,.s),(3,2,.s),(13,2,.s),(2039,1,.s),(16891834963,1,.n 3 [(2,1,.s),(3,1,.s),(31,1,.s),(90816317,1,.n 2 [(2,2,.s),(22704079,1,.n 3 [(2,1,.s),(3,1,.s),(17,1,.s),(41,1,.s),(61,1,.s)])])])]),
  (87,.n 5 [(2,6,.s),(3,1,.s),(26861,1,.n 2 [(2,2,.s),(5,1,.s),(17,1,.s)]),(548282927461,1,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(9138048791,1,.n 7 [(2,1,.s),(5,1,.s),(13,1,.s),(47,1,.s),(109,1,.s)])])]),
  (114,.n 23 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(181,1,.s),(3405686357993,1,.n 3 [(2,3,.s),(6673,1,.s),(63796013,1,.n 2 [(2,2,.s),(7,1,.s),(2278429,1,.n 2 [(2,2,.s),(3,1,.s),(181,1,.s)])])])]),
  (105,.n 5 [(2,3,.s),(3,3,.s),(43,1,.s),(10687,1,.n 5 [(2,1,.s),(3,1,.s),(13,1,.s),(137,1,.s)]),(5538069731,1,.n 2 [(2,1,.s),(5,1,.s),(1877,1,.s),(295049,1,.n 3 [(2,3,.s),(13,1,.s),(2837,1,.s)])])]),
  (104,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(3583,1,.s),(2985501111199,1,.n 6 [(2,1,.s),(3,1,.s),(31,1,.s),(83,1,.s),(227,1,.s)])]),
  (105,.n 2 [(2,2,.s),(10957,1,.n 5 [(2,2,.s),(3,1,.s),(11,1,.s)]),(66721,1,.n 13 [(2,5,.s),(3,1,.s),(5,1,.s)])]),
  (68,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(5563,1,.s),(8237,1,.s),(24203,1,.n 2 [(2,1,.s),(12101,1,.n 3 [(2,2,.s),(5,2,.s),(11,2,.s)])])]),
  (118,.n 3 [(2,4,.s),(79,1,.s),(1853264030266723,1,.n 3 [(2,1,.s),(3,1,.s),(101,1,.s),(3058191469087,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(23,1,.s),(1704677519,1,.n 17 [(2,1,.s),(193,1,.s),(4416263,1,.n 5 [(2,1,.s),(2208131,1,.n 6 [(2,1,.s),(5,1,.s),(17,1,.s),(31,1,.s)])])])])])]),
  (118,.n 2 [(2,2,.s),(3,1,.s),(20921,1,.n 3 [(2,3,.s),(5,1,.s),(523,1,.s)]),(9406173132491,1,.n 2 [(2,1,.s),(5,1,.s),(41,1,.s),(22941885689,1,.n 3 [(2,3,.s),(173,1,.s),(16576507,1,.n 5 [(2,1,.s),(3,2,.s),(31,1,.s),(61,1,.s)])])])]),
  (68,.n 2 [(2,2,.s),(3,2,.s),(29,1,.s),(15787,1,.n 2 [(2,1,.s),(3,2,.s),(877,1,.s)]),(3541264101611,1,.n 2 [(2,1,.s),(5,1,.s),(103,1,.s),(3438120487,1,.n 7 [(2,1,.s),(3,1,.s),(15767,1,.n 5 [(2,1,.s),(7883,1,.s)])])])]),
  (118,.n 3 [(2,6,.s),(61,1,.s),(71,1,.s),(281,1,.s),(30899861173,1,.n 2 [(2,2,.s),(3,2,.s),(83,1,.s),(10341319,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(197,1,.s)])])]),
  (56,.n 3 [(2,4,.s),(24469,1,.n 14 [(2,2,.s),(3,1,.s),(2039,1,.s)]),(673891541684107,1,.n 2 [(2,1,.s),(3,1,.s),(41,1,.s),(2739396510911,1,.n 7 [(2,1,.s),(5,1,.s),(17,1,.s),(271,1,.s),(613,1,.s)])])]),
  (134,.n 2 [(2,2,.s),(13087553,1,.n 3 [(2,6,.s),(17,1,.s),(23,1,.s)]),(1269227686949,1,.n 2 [(2,2,.s),(13,1,.s),(23,1,.s),(1061227163,1,.n 2 [(2,1,.s),(53,1,.s),(307,1,.s),(32611,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(1087,1,.s)])])])]),
  (102,.n 6 [(2,2,.s),(3,1,.s),(127,1,.s),(1348989869612159,1,.n 11 [(2,1,.s),(53,1,.s),(778049,1,.n 3 [(2,6,.s),(12157,1,.n 2 [(2,2,.s),(3,1,.s),(1013,1,.s)])])])]),
  (121,.n 2 [(2,2,.s),(11,1,.s),(23,1,.s),(3049,1,.s),(22679,1,.n 13 [(2,1,.s),(17,1,.s),(23,1,.s)])]),
  (107,.n 5 [(2,3,.s),(3,1,.s),(29,1,.s),(9349,1,.s),(245083968839,1,.n 13 [(2,1,.s),(97,1,.s),(6701,1,.s)])]),
  (107,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(17,2,.s),(51010797927979,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(17,1,.s),(23814564859,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(1051,1,.s),(179833,1,.n 5 [(2,3,.s),(3,1,.s),(59,1,.s)])])])]),
  (121,.n 3 [(2,3,.s),(7,1,.s),(81574745787110651,1,.n 2 [(2,1,.s),(5,2,.s),(1631494915742213,1,.n 2 [(2,2,.s),(71,1,.s),(13649,1,.n 3 [(2,4,.s),(853,1,.s)]),(420888007,1,.n 5 [(2,1,.s),(3,2,.s),(7,1,.s),(11,1,.s),(17,1,.s)])])])]),
  (103,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(31,1,.s),(109,1,.s),(75013,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(19,1,.s)])]),
  (121,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(37,2,.s),(20262754611793,1,.n 5 [(2,4,.s),(3,2,.s),(7,1,.s),(11,1,.s),(1063,1,.s)])]),
  (119,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(23948214741772751,1,.n 22 [(2,1,.s),(5,3,.s),(11,1,.s),(13,1,.s),(521243,1,.n 2 [(2,1,.s),(79,1,.s),(3299,1,.s)])])]),
  (29,.n 2 [(2,2,.s),(13,1,.s),(101,1,.s),(251,1,.s),(30931,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(1031,1,.s)]),(292875083719,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(6973216279,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(166028959,1,.n 3 [(2,1,.s),(3,2,.s),(431,1,.s),(21401,1,.n 3 [(2,3,.s),(5,2,.s)])])])])]),
  (99,.n 2 [(2,2,.s),(5,1,.s),(67,1,.s),(1229,1,.s),(131009,1,.n 6 [(2,6,.s),(23,1,.s)])]),
  (119,.n 7 [(2,6,.s),(3,1,.s),(41,1,.s),(1289,1,.s),(35027,1,.n 2 [(2,1,.s),(83,1,.s),(211,1,.s)])]),
  (89,.n 3 [(2,3,.s),(7,1,.s),(17,1,.s),(31,1,.s),(103,1,.s),(3389,1,.s)]),
  (118,.n 3 [(2,6,.s),(31,1,.s),(1738885209707713,1,.n 5 [(2,6,.s),(3,1,.s),(11,1,.s),(823335800051,1,.n 2 [(2,1,.s),(5,2,.s),(17,1,.s),(109,1,.s),(8886517,1,.n 5 [(2,2,.s),(3,1,.s),(131,1,.s),(5653,1,.s)])])])]),
  (115,.n 2 [(2,2,.s),(3,1,.s),(97,1,.s),(631,1,.s),(4261570014839,1,.n 7 [(2,1,.s),(2297,1,.s),(927638227,1,.n 2 [(2,1,.s),(3,2,.s),(43,1,.s),(127,1,.s)])])]),
  (118,.n 3 [(2,6,.s),(59057944404006607,1,.n 3 [(2,1,.s),(3,1,.s),(67,1,.s),(146910309462703,1,.n 3 [(2,1,.s),(3,2,.s),(43,1,.s),(271,1,.s),(700393363,1,.n 17 [(2,1,.s),(3,1,.s),(257,1,.s),(454211,1,.n 2 [(2,1,.s),(5,1,.s),(53,1,.s),(857,1,.s)])])])])]),
  (73,.n 3 [(2,4,.s),(5,1,.s),(17,1,.s),(8011,1,.s),(24215900941417,1,.n 5 [(2,3,.s),(3,1,.s),(1008995872559,1,.n 11 [(2,1,.s),(504497936279,1,.n 7 [(2,1,.s),(7,1,.s),(19,1,.s),(43,1,.s),(44107181,1,.n 2 [(2,2,.s),(5,1,.s),(13,1,.s),(17,2,.s)])])])])]),
  (85,.n 2 [(2,2,.s),(659,1,.s),(103561,1,.n 21 [(2,3,.s),(3,1,.s),(5,1,.s),(863,1,.s)]),(296386549937,1,.n 3 [(2,4,.s),(95791,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(31,1,.s)])])]),
  (121,.n 3 [(2,3,.s),(5,3,.s),(359,1,.s),(16186377393143,1,.n 5 [(2,1,.s),(11,1,.s),(523,1,.s),(1406777107,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(23,2,.s),(63317,1,.n 2 [(2,2,.s),(11,1,.s),(1439,1,.s)])])])]),
  (121,.n 2 [(2,2,.s),(5,2,.s),(103,1,.s),(10306781,1,.n 2 [(2,2,.s),(5,1,.s),(11,2,.s),(4259,1,.s)])]),
  (95,.n 3 [(2,2,.s),(37,1,.s),(653,1,.s),(389696101051319,1,.n 17 [(2,1,.s),(2797,1,.s),(8837,1,.s)])]),
  (105,.n 2 [(2,2,.s),(13,1,.s),(191,1,.s),(1407867984746633,1,.n 3 [(2,3,.s),(175983498093329,1,.n 3 [(2,4,.s),(347,1,.s),(31697315939,1,.n 2 [(2,1,.s),(521,1,.s),(30419689,1,.n 7 [(2,3,.s),(3,1,.s),(13,1,.s),(97499,1,.n 2 [(2,1,.s),(29,1,.s),(41,2,.s)])])])])])]),
  (93,.n 2 [(2,2,.s),(31,1,.s),(41,1,.s),(59,1,.s),(101,1,.s),(193,1,.s),(347,1,.s)]),
  (120,.n 7 [(2,3,.s),(3,2,.s),(983,1,.s),(92866262126713,1,.n 5 [(2,3,.s),(3,1,.s),(269,1,.s),(103613,1,.n 2 [(2,2,.s),(25903,1,.n 5 [(2,1,.s),(3,2,.s),(1439,1,.s)])])])]),
  (119,.n 3 [(2,4,.s),(5,1,.s),(7,2,.s),(1715320220090783,1,.n 5 [(2,1,.s),(307,1,.s),(9901,1,.s),(282161513,1,.n 3 [(2,3,.s),(17,1,.s),(1399,1,.s)])])]),
  (53,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(1251259,1,.n 3 [(2,1,.s),(3,1,.s),(107,1,.s),(1949,1,.s)]),(35577716057027,1,.n 5 [(2,1,.s),(11,1,.s),(13,1,.s),(101,1,.s),(3701,1,.s)])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(127,1,.s),(184859,1,.n 2 [(2,1,.s),(17,1,.s),(5437,1,.s)]),(49970099327,1,.n 7 [(2,1,.s),(7,1,.s),(67,1,.s),(53273027,1,.n 2 [(2,1,.s),(26636513,1,.n 3 [(2,5,.s),(7,1,.s),(118913,1,.n 3 [(2,7,.s),(929,1,.s)])])])])]),
  (136,.n 17 [(2,4,.s),(3,4,.s),(5,1,.s),(11,1,.s),(1433,1,.s),(8093,1,.s)]),
  (123,.n 3 [(2,7,.s),(7,1,.s),(13,1,.s),(131,1,.s),(3581,1,.s)]),
  (121,.n 2 [(2,2,.s),(23,1,.s),(37,1,.s),(131,1,.s),(22082420693779,1,.n 2 [(2,1,.s),(3,1,.s),(3680403448963,1,.n 13 [(2,1,.s),(3,1,.s),(31,1,.s),(4703,1,.s),(4207339,1,.n 10 [(2,1,.s),(3,2,.s),(41,1,.s),(5701,1,.s)])])])]),
  (119,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s),(3476299,1,.n 12 [(2,1,.s),(3,1,.s),(7,1,.s),(37,1,.s),(2237,1,.s)]),(13903157353,1,.n 13 [(2,3,.s),(3,1,.s),(7,1,.s),(82756889,1,.n 3 [(2,3,.s),(73,1,.s),(141707,1,.n 2 [(2,1,.s),(70853,1,.n 2 [(2,2,.s),(17713,1,.n 7 [(2,4,.s),(3,3,.s)])])])])])]),
  (103,.n 2 [(2,2,.s),(5,1,.s),(67,1,.s),(39102523933831349,1,.n 2 [(2,2,.s),(1237,1,.s),(7902692791801,1,.n 13 [(2,3,.s),(3,1,.s),(5,2,.s),(257,1,.s),(1933,1,.s)])])]),
  (121,.n 2 [(2,2,.s),(7,1,.s),(45047257,1,.n 5 [(2,3,.s),(3,1,.s),(103,1,.s),(18223,1,.n 3 [(2,1,.s),(3,1,.s),(3037,1,.s)])]),(9613762621,1,.n 17 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(311,1,.s)])]),
  (95,.n 3 [(2,3,.s),(13,1,.s),(1486899684347983439,1,.n 7 [(2,1,.s),(13,1,.s),(1118783,1,.n 7 [(2,1,.s),(7,1,.s),(157,1,.s)]),(51116659261,1,.n 7 [(2,2,.s),(3,1,.s),(5,1,.s),(127,1,.s),(167,1,.s)])])]),
  (115,.n 13 [(2,3,.s),(3,2,.s),(3359,1,.s),(61961,1,.n 3 [(2,3,.s),(5,1,.s),(1549,1,.s)])]),
  (118,.n 3 [(2,6,.s),(163,1,.s),(32504387,1,.n 2 [(2,1,.s),(16252193,1,.n 3 [(2,5,.s),(11,1,.s),(46171,1,.n 3 [(2,1,.s),(3,5,.s)])])])]),
  (123,.n 2 [(2,2,.s),(5,1,.s),(37,1,.s),(263,1,.s),(139187,1,.n 2 [(2,1,.s),(69593,1,.n 3 [(2,3,.s),(8699,1,.s)])])]),
  (123,.n 3 [(2,7,.s),(7,1,.s),(13,1,.s),(19,1,.s),(31,1,.s),(181,1,.s),(14167415543,1,.n 5 [(2,1,.s),(7,1,.s),(1011958253,1,.n 2 [(2,2,.s),(17,1,.s),(2971,1,.s)])])]),
  (110,.n 2 [(2,2,.s),(13173113473228664419,1,.n 2 [(2,1,.s),(3,1,.s),(541,1,.s),(4058260466182583,1,.n 5 [(2,1,.s),(11,1,.s),(26833,1,.n 5 [(2,4,.s),(3,1,.s),(13,1,.s)]),(74411,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(1063,1,.s)])])])]),
  (105,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(7,1,.s),(11,1,.s),(13,1,.s),(1187,1,.s),(156796299311,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(113,1,.s),(127,2,.s)])]),
  (93,.n 3 [(2,4,.s),(109,1,.s),(6269,1,.s),(36873683993873,1,.n 3 [(2,4,.s),(11,2,.s),(41,1,.s),(5741,1,.s)])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(11,2,.s),(5081,1,.s),(9645939765809,1,.n 3 [(2,4,.s),(602871235363,1,.n 2 [(2,1,.s),(3,2,.s),(11,1,.s),(10597,1,.n 5 [(2,2,.s),(3,1,.s),(883,1,.s)])])])]),
  (111,.n 10 [(2,3,.s),(3,3,.s),(3526619,1,.n 2 [(2,1,.s),(37,1,.s),(47657,1,.n 3 [(2,3,.s),(7,1,.s),(23,1,.s)])]),(95885041873,1,.n 5 [(2,4,.s),(3,1,.s),(23,2,.s),(457,1,.s)])]),
  (127,.n 2 [(2,2,.s),(5,2,.s),(3571,1,.s),(81725263660423,1,.n 5 [(2,1,.s),(3,2,.s),(19,1,.s),(599,1,.s),(398936159,1,.n 13 [(2,1,.s),(379,1,.s),(617,1,.s)])])]),
  (104,.n 2 [(2,2,.s),(3,1,.s),(47,1,.s),(227,1,.s),(36367259,1,.n 2 [(2,1,.s),(18183629,1,.n 2 [(2,2,.s),(163,1,.s),(167,2,.s)])])]),
  (146,.n 2 [(2,2,.s),(67,1,.s),(34583,1,.n 5 [(2,1,.s),(17291,1,.n 6 [(2,1,.s),(5,1,.s),(7,1,.s),(13,1,.s)])]),(1278029,1,.n 2 [(2,2,.s),(283,1,.s)])]),
  (121,.n 2 [(2,2,.s),(191,1,.s),(68737,1,.n 5 [(2,7,.s),(3,1,.s)]),(634247,1,.n 5 [(2,1,.s),(317123,1,.n 2 [(2,1,.s),(13,1,.s),(12197,1,.n 2 [(2,2,.s),(3049,1,.s)])])])]),
  (139,.n 2 [(2,2,.s),(5,1,.s),(19,1,.s),(47,1,.s),(349,1,.s),(518521,1,.n 21 [(2,3,.s),(3,1,.s),(5,1,.s),(29,1,.s)])]),
  (119,.n 2 [(2,2,.s),(7,1,.s),(2182157431857219811,1,.n 34 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(19,1,.s),(9127,1,.s),(59921838997,1,.n 2 [(2,2,.s),(3,1,.s),(263,1,.s),(18986641,1,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(79111,1,.n 6 [(2,1,.s),(3,3,.s),(5,1,.s),(293,1,.s)])])])])]),
  (119,.n 6 [(2,4,.s),(7,1,.s),(1481,1,.s),(14519,1,.n 13 [(2,1,.s),(7,1,.s),(17,1,.s)]),(28163706451,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(11,1,.s),(17068913,1,.n 3 [(2,4,.s),(7,1,.s),(257,1,.s)])])]),
  (123,.n 3 [(2,4,.s),(3338243656915444681,1,.n 17 [(2,3,.s),(3,1,.s),(5,1,.s),(13,1,.s),(1321,1,.s),(170353,1,.n 5 [(2,4,.s),(3,2,.s),(7,1,.s)])])]),
  (118,.n 3 [(2,6,.s),(1443336944948671183,1,.n 3 [(2,1,.s),(3,1,.s),(71,1,.s),(4153,1,.s),(815823475619,1,.n 2 [(2,1,.s),(61,1,.s),(349,1,.s),(19160681,1,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(11,1,.s),(6221,1,.s)])])])]),
  (140,.n 29 [(2,5,.s),(3,1,.s),(31,1,.s),(41,1,.s),(43,1,.s),(167,2,.s)]),
  (127,.n 2 [(2,2,.s),(757,1,.s),(18937701845692561,1,.n 31 [(2,4,.s),(3,3,.s),(5,1,.s),(7,1,.s),(88651,1,.n 3 [(2,1,.s),(3,2,.s),(5,2,.s)])])]),
  (119,.n 6 [(2,4,.s),(5,1,.s),(11,1,.s),(113,1,.s),(163,1,.s),(7075625510111,1,.n 7 [(2,1,.s),(5,1,.s),(179089,1,.n 17 [(2,4,.s),(3,1,.s),(7,1,.s),(13,1,.s)]),(3950899,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(19,1,.s),(4951,1,.s)])])]),
  (159,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(13,1,.s),(883,1,.s),(2967971761125643,1,.n 2 [(2,1,.s),(3,1,.s),(494661960187607,1,.n 5 [(2,1,.s),(19,1,.s),(13017420004937,1,.n 3 [(2,3,.s),(1627177500617,1,.n 3 [(2,3,.s),(167,1,.s),(9479,1,.s)])])])])]),
  (114,.n 3 [(2,4,.s),(5,1,.s),(13,1,.s),(228933748342788449,1,.n 3 [(2,5,.s),(67,1,.s),(1553,1,.s),(68756471689,1,.n 7 [(2,3,.s),(3,1,.s),(929,1,.s),(3083803,1,.n 3 [(2,1,.s),(3,1,.s),(29,1,.s),(37,1,.s)])])])]),
  (129,.n 6 [(2,2,.s),(3,3,.s),(5,1,.s),(13,1,.s),(97,1,.s),(111175228559449,1,.n 11 [(2,3,.s),(3,2,.s),(67,1,.s),(251,1,.s),(91817827,1,.n 2 [(2,1,.s),(3,1,.s),(3221,1,.s)])])]),
  (118,.n 2 [(2,2,.s),(48444695566744623793,1,.n 7 [(2,4,.s),(3,1,.s),(241,1,.s),(47638699,1,.n 2 [(2,1,.s),(3,1,.s),(7939783,1,.n 5 [(2,1,.s),(3,5,.s),(17,1,.s)])])])]),
  (139,.n 2 [(2,2,.s),(5,1,.s),(733,1,.s),(14114629748026781,1,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(59,1,.s),(1801,1,.s),(948802303,1,.n 3 [(2,1,.s),(3,3,.s),(7,1,.s),(23,1,.s),(109133,1,.n 2 [(2,2,.s),(27283,1,.n 5 [(2,1,.s),(3,1,.s),(4547,1,.s)])])])])]),
  (88,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(41,1,.s),(1085779356770807059,1,.n 2 [(2,1,.s),(3,1,.s),(195127,1,.n 3 [(2,1,.s),(3,1,.s),(17,1,.s),(1913,1,.s)]),(698183,1,.n 5 [(2,1,.s),(31,1,.s),(11261,1,.n 2 [(2,2,.s),(5,1,.s),(563,1,.s)])])])]),
  (123,.n 3 [(2,6,.s),(13,1,.s),(79,1,.s),(19629031,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(654301,1,.n 2 [(2,2,.s),(3,2,.s),(5,2,.s)])])]),
  (115,.n 21 [(2,3,.s),(3,1,.s),(5,2,.s),(13,1,.s),(179,1,.s),(397,1,.s),(729346837547,1,.n 2 [(2,1,.s),(331,1,.s),(2011,1,.s)])]),
  (102,.n 5 [(2,3,.s),(3,1,.s),(1823,1,.s),(5281,1,.s),(7517782600093,1,.n 11 [(2,2,.s),(3,3,.s),(31,1,.s),(37,1,.s),(167,1,.s)])]),
  (91,.n 7 [(2,4,.s),(3,1,.s),(17,1,.s),(41,1,.s),(73,1,.s),(203173,1,.n 5 [(2,2,.s),(3,1,.s),(16931,1,.n 2 [(2,1,.s),(5,1,.s),(1693,1,.s)])])]),
  (152,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(88037,1,.n 2 [(2,2,.s),(13,1,.s),(1693,1,.s)]),(201102650471473,1,.n 5 [(2,4,.s),(3,1,.s),(2113,1,.s),(6247,1,.s)])]),
  (152,.n 3 [(2,3,.s),(19,1,.s),(29,1,.s),(1699,1,.s),(9679,1,.s)]),
  (143,.n 3 [(2,3,.s),(10421569,1,.n 19 [(2,6,.s),(3,3,.s),(37,1,.s)]),(5391665713211,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(83,1,.s),(16253,1,.n 2 [(2,2,.s),(17,1,.s),(239,1,.s)])])]),
  (139,.n 2 [(2,2,.s),(2779762067,1,.n 2 [(2,1,.s),(9941,1,.s),(139813,1,.n 5 [(2,2,.s),(3,1,.s),(61,1,.s)])]),(21910485431,1,.n 17 [(2,1,.s),(5,1,.s),(283,1,.s),(7742221,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(129037,1,.n 2 [(2,2,.s),(3,1,.s),(10753,1,.n 5 [(2,9,.s)])])])])]),
  (88,.n 10 [(2,3,.s),(3,2,.s),(1671497,1,.n 3 [(2,3,.s),(43,2,.s)]),(109646279682389,1,.n 2 [(2,2,.s),(31,1,.s),(234211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(37,1,.s)])])]),
  (140,.n 3 [(2,4,.s),(31,1,.s),(16871,1,.n 17 [(2,1,.s),(5,1,.s),(7,1,.s),(241,1,.s)]),(34903445852573,1,.n 3 [(2,2,.s),(11,1,.s),(53,1,.s),(137,1,.s),(109249433,1,.n 3 [(2,3,.s),(47,1,.s),(290557,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(1153,1,.s)])])])]),
  (44,.n 3 [(2,4,.s),(739,1,.s),(1595749,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(11,2,.s)]),(58864479082273,1,.n 5 [(2,5,.s),(3,3,.s),(68130184123,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(11,1,.s),(13,1,.s),(3781229,1,.n 2 [(2,2,.s),(11,1,.s),(19,1,.s),(4523,1,.s)])])])]),
  (139,.n 3 [(2,4,.s),(46704601,1,.n 7 [(2,3,.s),(3,5,.s),(5,2,.s)]),(368586514843,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(13,1,.s),(11939,1,.n 2 [(2,1,.s),(47,1,.s),(127,1,.s)])])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(150274499,1,.n 2 [(2,1,.s),(11,2,.s),(613,1,.s)]),(1087748763947,1,.n 2 [(2,1,.s),(13,1,.s),(71,1,.s),(21341,1,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s)])])]),
  (152,.n 3 [(2,3,.s),(23,1,.s),(206783149,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(13,1,.s),(120503,1,.n 5 [(2,1,.s),(60251,1,.n 6 [(2,1,.s),(5,3,.s)])])]),(65595074401,1,.n 11 [(2,5,.s),(3,3,.s),(5,2,.s),(3036809,1,.n 3 [(2,3,.s),(19,1,.s),(19979,1,.n 2 [(2,1,.s),(7,1,.s),(1427,1,.s)])])])]),
  (121,.n 2 [(2,2,.s),(3,1,.s),(70395884723968143233,1,.n 3 [(2,7,.s),(124907,1,.n 2 [(2,1,.s),(19,2,.s)]),(4403018641117,1,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(29,1,.s),(2539,1,.s)])])]),
  (168,.n 2 [(2,2,.s),(19,1,.s),(26927,1,.n 5 [(2,1,.s),(13463,1,.n 5 [(2,1,.s),(53,1,.s),(127,1,.s)])]),(25450398732300173,1,.n 2 [(2,2,.s),(859,1,.s),(1787,1,.s),(4144926971,1,.n 6 [(2,1,.s),(5,1,.s),(79,1,.s),(5246743,1,.n 3 [(2,1,.s),(3,1,.s),(874457,1,.n 3 [(2,3,.s),(11,1,.s),(19,1,.s)])])])])]),
  (140,.n 3 [(2,5,.s),(223,1,.s),(421,1,.s),(388177,1,.n 5 [(2,4,.s),(3,1,.s),(8087,1,.s)])]),
  (159,.n 6 [(2,3,.s),(5,3,.s),(7,1,.s),(43,1,.s),(5075891,1,.n 6 [(2,1,.s),(5,1,.s),(507589,1,.n 6 [(2,2,.s),(3,1,.s),(42299,1,.n 2 [(2,1,.s),(21149,1,.n 3 [(2,2,.s),(17,1,.s),(311,1,.s)])])])])]),
  (89,.n 2 [(2,2,.s),(7,1,.s),(67,1,.s),(11443,1,.n 2 [(2,1,.s),(3,1,.s),(1907,1,.s)]),(1499075782977841,1,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s),(11503,1,.n 3 [(2,1,.s),(3,4,.s)]),(543001747,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(12928613,1,.n 2 [(2,2,.s),(31,1,.s),(41,1,.s)])])])]),
  (146,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(47,1,.s),(60827999437545209,1,.n 3 [(2,3,.s),(11,1,.s),(691227266335741,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(197,1,.s),(38921,1,.n 6 [(2,3,.s),(5,1,.s),(7,1,.s)])])])]),
  (150,.n 3 [(2,5,.s),(7,1,.s),(7774843613565562073,1,.n 3 [(2,3,.s),(7,1,.s),(11,1,.s),(6359,1,.s),(1984824559313,1,.n 3 [(2,4,.s),(7,1,.s),(17721647851,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(118144319,1,.n 13 [(2,1,.s),(19,1,.s),(29,1,.s),(107209,1,.n 13 [(2,3,.s),(3,2,.s),(1489,1,.s)])])])])])]),
  (150,.n 2 [(2,2,.s),(541,1,.s),(37643,1,.n 2 [(2,1,.s),(11,1,.s),(29,1,.s)]),(21481798577711,1,.n 17 [(2,1,.s),(5,1,.s),(463,1,.s),(15259,1,.n 2 [(2,1,.s),(3,1,.s),(2543,1,.s)])])])
]

private def chunk4 : List (ℕ × PockCert) := [
  (139,.n 3 [(2,4,.s),(5,1,.s),(29,1,.s),(2782163,1,.n 2 [(2,1,.s),(1391081,1,.n 6 [(2,3,.s),(5,1,.s),(83,1,.s)])]),(74159758241,1,.n 3 [(2,5,.s),(5,1,.s),(17,2,.s),(1603801,1,.n 23 [(2,3,.s),(3,6,.s)])])]),
  (132,.n 3 [(2,5,.s),(5,1,.s),(7,1,.s),(6379,1,.s),(101592717761929,1,.n 19 [(2,3,.s),(3,1,.s),(47,1,.s),(90064466101,1,.n 2 [(2,2,.s),(3,2,.s),(5,2,.s),(7,1,.s),(14295947,1,.n 2 [(2,1,.s),(7,2,.s),(17,1,.s),(8581,1,.s)])])])]),
  (123,.n 3 [(2,7,.s),(5,1,.s),(7,1,.s),(37,1,.s),(2333,1,.s),(19121,1,.n 6 [(2,4,.s),(5,1,.s),(239,1,.s)])]),
  (152,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s),(13127,1,.n 5 [(2,1,.s),(6563,1,.s)]),(296545157377237,1,.n 6 [(2,2,.s),(3,2,.s),(1823,1,.s),(4518576787,1,.n 2 [(2,1,.s),(3,1,.s),(197,1,.s),(3822823,1,.n 5 [(2,1,.s),(3,3,.s),(70793,1,.n 3 [(2,3,.s),(8849,1,.s)])])])])]),
  (134,.n 2 [(2,2,.s),(3,2,.s),(22877642183157148693,1,.n 5 [(2,2,.s),(3,1,.s),(67,1,.s),(167879711,1,.n 19 [(2,1,.s),(5,1,.s),(571,1,.s),(29401,1,.n 13 [(2,3,.s),(3,1,.s),(5,2,.s)])])])]),
  (121,.n 3 [(2,3,.s),(10273,1,.n 10 [(2,5,.s),(3,1,.s),(107,1,.s)]),(5562457,1,.n 7 [(2,3,.s),(3,1,.s),(53,1,.s),(4373,1,.s)])]),
  (150,.n 10 [(2,5,.s),(3,2,.s),(7,1,.s),(47,1,.s),(397,1,.s),(48944399589083,1,.n 2 [(2,1,.s),(1321,1,.s),(2857,1,.s)])]),
  (132,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(6596897,1,.n 3 [(2,5,.s),(206153,1,.n 3 [(2,3,.s),(73,1,.s)])]),(832321353239,1,.n 17 [(2,1,.s),(416160676619,1,.n 2 [(2,1,.s),(859,1,.s),(242235551,1,.n 31 [(2,1,.s),(5,2,.s),(17,1,.s),(29,1,.s)])])])]),
  (60,.n 5 [(2,3,.s),(7,1,.s),(17,1,.s),(31,1,.s),(4655369,1,.n 3 [(2,3,.s),(581921,1,.n 3 [(2,5,.s),(5,1,.s),(3637,1,.s)])]),(11724536650889,1,.n 6 [(2,3,.s),(29,1,.s),(32801,1,.n 3 [(2,5,.s),(5,2,.s)])])]),
  (123,.n 3 [(2,6,.s),(7,1,.s),(257,1,.s),(1039,1,.s),(32992118335739,1,.n 2 [(2,1,.s),(31,1,.s),(532130940899,1,.n 2 [(2,1,.s),(266065470449,1,.n 3 [(2,4,.s),(53,1,.s),(281,1,.s),(1116571,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(13,1,.s)])])])])]),
  (196,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(59,1,.s),(359,1,.s),(1558356433311626297,1,.n 3 [(2,3,.s),(194794554163953287,1,.n 5 [(2,1,.s),(3413,1,.s),(28537145350711,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(951238178357,1,.n 2 [(2,2,.s),(237809544589,1,.n 23 [(2,2,.s),(3,2,.s),(7,2,.s),(11,1,.s),(83,1,.s)])])])])])]),
  (140,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(57041,1,.n 11 [(2,4,.s),(5,1,.s),(23,1,.s)]),(311911185480227,1,.n 2 [(2,1,.s),(155955592740113,1,.n 3 [(2,4,.s),(11,1,.s),(408433,1,.n 5 [(2,4,.s),(3,1,.s),(67,1,.s)])])])]),
  (143,.n 3 [(2,3,.s),(137222989541410161581,1,.n 2 [(2,2,.s),(5,1,.s),(6861149477070508079,1,.n 11 [(2,1,.s),(29,1,.s),(4917151,1,.n 3 [(2,1,.s),(3,2,.s),(5,2,.s),(7,2,.s)]),(24057768541,1,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(13,2,.s),(2372561,1,.n 3 [(2,4,.s),(5,1,.s),(47,1,.s)])])])])]),
  (143,.n 2 [(2,2,.s),(3,1,.s),(13,2,.s),(107,1,.s),(27332419,1,.n 3 [(2,1,.s),(3,1,.s),(23,1,.s),(37,1,.s),(53,1,.s)])]),
  (150,.n 3 [(2,4,.s),(11,1,.s),(13,1,.s),(2213,1,.s),(409240437109597,1,.n 2 [(2,2,.s),(3,2,.s),(11367789919711,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(211,1,.s),(521,1,.s)])])]),
  (155,.n 3 [(2,5,.s),(29,1,.s),(71,1,.s),(2102557,1,.n 5 [(2,2,.s),(3,1,.s),(83,1,.s),(2111,1,.s)])]),
  (140,.n 6 [(2,2,.s),(3,1,.s),(7,2,.s),(31,1,.s),(285251,1,.n 2 [(2,1,.s),(5,3,.s),(7,1,.s)]),(315385241971,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(57077,1,.n 2 [(2,2,.s),(19,1,.s),(751,1,.s)])])]),
  (144,.n 3 [(2,3,.s),(5,1,.s),(2111411129,1,.n 3 [(2,3,.s),(269,1,.s),(981139,1,.n 3 [(2,1,.s),(3,1,.s),(17,1,.s),(9619,1,.s)])])]),
  (145,.n 3 [(2,4,.s),(19013,1,.n 2 [(2,2,.s),(7,2,.s)]),(22024711,1,.n 6 [(2,1,.s),(3,4,.s),(5,1,.s),(27191,1,.n 26 [(2,1,.s),(5,1,.s),(2719,1,.s)])])]),
  (85,.n 5 [(2,3,.s),(3,1,.s),(30817,1,.n 5 [(2,5,.s),(3,2,.s)]),(587455852607011249,1,.n 17 [(2,4,.s),(3,1,.s),(7,1,.s),(769,1,.s),(2273576740847,1,.n 5 [(2,1,.s),(503,1,.s),(2260016641,1,.n 34 [(2,9,.s),(3,6,.s)])])])]),
  (114,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(34549609,1,.n 23 [(2,3,.s),(3,1,.s),(191,1,.s),(7537,1,.s)]),(10049311869073,1,.n 5 [(2,4,.s),(3,1,.s),(7,2,.s),(197,1,.s),(269,1,.s)])]),
  (140,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(31,1,.s),(18094672833248273,1,.n 3 [(2,4,.s),(6958547,1,.n 2 [(2,1,.s),(7,1,.s),(643,1,.s)]),(162522011,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(19,1,.s),(89,1,.s)])])]),
  (150,.n 2 [(2,2,.s),(7,1,.s),(13,1,.s),(17,1,.s),(173,1,.s),(11821,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(197,1,.s)]),(205603792003,1,.n 5 [(2,1,.s),(3,2,.s),(7,1,.s),(17,1,.s),(47,1,.s),(2042273,1,.n 3 [(2,5,.s),(19,1,.s),(3359,1,.s)])])]),
  (183,.n 3 [(2,4,.s),(378011,1,.n 2 [(2,1,.s),(5,1,.s),(103,1,.s)]),(2445991,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(81533,1,.n 3 [(2,2,.s),(11,1,.s),(17,1,.s)])])]),
  (146,.n 3 [(2,4,.s),(29,1,.s),(367,1,.s),(343289,1,.n 3 [(2,3,.s),(11,1,.s),(47,1,.s)])]),
  (144,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(47876991033467413981,1,.n 6 [(2,2,.s),(3,3,.s),(5,1,.s),(88661094506421137,1,.n 3 [(2,4,.s),(7,1,.s),(235951,1,.n 6 [(2,1,.s),(3,1,.s),(5,2,.s),(11,2,.s)]),(3355005553,1,.n 10 [(2,4,.s),(3,1,.s),(69895949,1,.n 2 [(2,2,.s),(31,1,.s),(733,1,.s)])])])])]),
  (178,.n 11 [(2,4,.s),(3,3,.s),(7,1,.s),(251,1,.s),(16421,1,.n 2 [(2,2,.s),(5,1,.s),(821,1,.s)]),(26228903935427,1,.n 2 [(2,1,.s),(264211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(8807,1,.s)]),(49636283,1,.n 2 [(2,1,.s),(24818141,1,.n 2 [(2,2,.s),(5,1,.s),(67,1,.s),(18521,1,.n 3 [(2,3,.s),(5,1,.s),(463,1,.s)])])])])]),
  (140,.n 3 [(2,4,.s),(11,1,.s),(53,1,.s),(61,1,.s),(191,1,.s),(723901,1,.n 6 [(2,2,.s),(3,1,.s),(5,2,.s),(19,1,.s)])]),
  (119,.n 3 [(2,6,.s),(83,1,.s),(1380118111,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(43,1,.s),(152837,1,.n 2 [(2,2,.s),(19,1,.s),(2011,1,.s)])])]),
  (91,.n 2 [(2,2,.s),(5,1,.s),(11251,1,.n 13 [(2,1,.s),(3,2,.s),(5,4,.s)]),(974513,1,.n 3 [(2,4,.s),(7,2,.s),(11,1,.s)]),(2888652454123,1,.n 2 [(2,1,.s),(3,1,.s),(199,1,.s),(2419306913,1,.n 3 [(2,5,.s),(11,2,.s),(487,1,.s)])])]),
  (166,.n 3 [(2,3,.s),(5,1,.s),(13,1,.s),(137,1,.s),(263,1,.s),(3221,1,.s),(3527,1,.s)]),
  (152,.n 3 [(2,3,.s),(5,1,.s),(109852738501812204271,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(17,1,.s),(215397526474141577,1,.n 3 [(2,3,.s),(77543,1,.n 5 [(2,1,.s),(137,1,.s),(283,1,.s)]),(347222712679,1,.n 15 [(2,1,.s),(3,1,.s),(57870452113,1,.n 7 [(2,4,.s),(3,1,.s),(11,1,.s),(787,1,.s)])])])])]),
  (119,.n 2 [(2,2,.s),(5,1,.s),(17,1,.s),(19,1,.s),(8964378963646725187,1,.n 2 [(2,1,.s),(3,2,.s),(14629,1,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s)]),(535333,1,.n 11 [(2,2,.s),(3,1,.s),(7,1,.s),(6373,1,.s)])])]),
  (118,.n 6 [(2,9,.s),(31,1,.s),(281,1,.s),(31469,1,.n 2 [(2,2,.s),(7867,1,.s)]),(501251139419,1,.n 2 [(2,1,.s),(250625569709,1,.n 2 [(2,2,.s),(59,1,.s),(107,1,.s),(9924979,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(67,1,.s),(3527,1,.s)])])])]),
  (140,.n 37 [(2,5,.s),(3,1,.s),(7,1,.s),(31,1,.s),(139,1,.s),(17443,1,.n 2 [(2,1,.s),(3,3,.s),(17,1,.s)]),(179567779057,1,.n 5 [(2,4,.s),(3,1,.s),(3740995397,1,.n 2 [(2,2,.s),(71,1,.s),(163,1,.s),(211,1,.s)])])]),
  (189,.n 7 [(2,2,.s),(3,3,.s),(29,1,.s),(1423,1,.s),(4049,1,.s),(129261778149997,1,.n 2 [(2,2,.s),(3,2,.s),(131,1,.s),(5689,1,.s)])]),
  (107,.n 7 [(2,3,.s),(3,3,.s),(5,1,.s),(17,1,.s),(1171,1,.s),(11945519,1,.n 11 [(2,1,.s),(13,1,.s),(459443,1,.n 2 [(2,1,.s),(17,1,.s),(13513,1,.n 5 [(2,3,.s),(3,1,.s),(563,1,.s)])])])]),
  (148,.n 3 [(2,4,.s),(773,1,.s),(1670827,1,.n 3 [(2,1,.s),(3,1,.s),(281,1,.s)]),(312976640903,1,.n 5 [(2,1,.s),(47,1,.s),(3329538733,1,.n 2 [(2,2,.s),(3,2,.s),(13,1,.s),(7114399,1,.n 13 [(2,1,.s),(3,1,.s),(17,1,.s),(19,1,.s),(3671,1,.s)])])])]),
  (155,.n 2 [(2,2,.s),(9257,1,.s),(430433,1,.n 3 [(2,5,.s),(13451,1,.n 2 [(2,1,.s),(5,2,.s),(269,1,.s)])]),(459478817233,1,.n 5 [(2,4,.s),(3,1,.s),(9572475359,1,.n 13 [(2,1,.s),(43,1,.s),(111307853,1,.n 2 [(2,2,.s),(19,3,.s)])])])]),
  (150,.n 7 [(2,5,.s),(31,1,.s),(8123,1,.s),(870067684815523,1,.n 2 [(2,1,.s),(3,1,.s),(820333,1,.n 5 [(2,2,.s),(3,2,.s),(22787,1,.n 2 [(2,1,.s),(11393,1,.n 3 [(2,7,.s)])])]),(176771239,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(23,1,.s),(31,1,.s)])])]),
  (156,.n 3 [(2,4,.s),(536053334549657784571,1,.n 2 [(2,1,.s),(3,4,.s),(5,1,.s),(3271,1,.s),(4231,1,.s),(60631,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(43,1,.s)])])]),
  (152,.n 3 [(2,3,.s),(5,1,.s),(1951237,1,.n 2 [(2,2,.s),(3,3,.s),(7,1,.s),(29,1,.s)]),(100074462339043,1,.n 11 [(2,1,.s),(3,2,.s),(179,1,.s),(83227,1,.n 5 [(2,1,.s),(3,1,.s),(11,1,.s),(13,1,.s)])])]),
  (164,.n 7 [(2,6,.s),(3,1,.s),(5,2,.s),(223361,1,.n 3 [(2,7,.s),(5,1,.s)]),(3044527,1,.n 5 [(2,1,.s),(3,1,.s),(507421,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(2819,1,.s)])])]),
  (177,.n 11 [(2,3,.s),(3,1,.s),(7,1,.s),(163,1,.s),(26053,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(167,1,.s)]),(171659,1,.n 2 [(2,1,.s),(85829,1,.n 2 [(2,2,.s),(43,1,.s),(499,1,.s)])])]),
  (177,.n 26 [(2,3,.s),(3,1,.s),(5,1,.s),(31,1,.s),(151,1,.s),(599,1,.s),(1171,1,.s),(693282369881,1,.n 3 [(2,3,.s),(5,1,.s),(101,1,.s),(277,1,.s)])]),
  (181,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(11549,1,.n 2 [(2,2,.s),(2887,1,.s)]),(405601518306587047,1,.n 5 [(2,1,.s),(3,1,.s),(19,1,.s),(3557908055320939,1,.n 3 [(2,1,.s),(3,3,.s),(11,1,.s),(19,1,.s),(31,1,.s),(173,1,.s)])])]),
  (156,.n 5 [(2,5,.s),(3,1,.s),(29,1,.s),(2549,1,.s),(24738947,1,.n 2 [(2,1,.s),(67,1,.s),(353,1,.s)])]),
  (140,.n 2 [(2,2,.s),(7,1,.s),(191717,1,.n 2 [(2,2,.s),(7,1,.s),(41,1,.s)]),(6037123907099063,1,.n 5 [(2,1,.s),(3018561953549531,1,.n 2 [(2,1,.s),(5,1,.s),(301856195354953,1,.n 5 [(2,3,.s),(3,1,.s),(7,2,.s),(256680438227,1,.n 2 [(2,1,.s),(29,1,.s),(4425524797,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(17,1,.s),(281737,1,.n 10 [(2,3,.s),(3,2,.s),(7,1,.s),(13,1,.s)])])])])])])]),
  (156,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(593,1,.s),(1097,1,.s),(92641,1,.n 11 [(2,5,.s),(3,1,.s),(5,1,.s)])]),
  (162,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(1045013,1,.n 2 [(2,2,.s),(79,1,.s),(3307,1,.s)]),(76986522431941,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s),(19,1,.s),(1031,1,.s)])]),
  (99,.n 3 [(2,3,.s),(5,1,.s),(223,1,.s),(65173,1,.n 2 [(2,2,.s),(3,1,.s),(5431,1,.s)]),(1482773,1,.n 2 [(2,2,.s),(370693,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(1471,1,.s)])])]),
  (140,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(41947,1,.n 5 [(2,1,.s),(3,1,.s),(6991,1,.s)]),(222991,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7433,1,.s)])]),
  (172,.n 3 [(2,3,.s),(41,1,.s),(3242800801,1,.n 17 [(2,5,.s),(3,2,.s),(5,2,.s),(233,1,.s)])]),
  (145,.n 5 [(2,4,.s),(3,3,.s),(229321,1,.n 19 [(2,3,.s),(3,2,.s),(5,1,.s),(7,2,.s)]),(6972037,1,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(25261,1,.n 7 [(2,2,.s),(3,1,.s),(5,1,.s),(421,1,.s)])])]),
  (168,.n 3 [(2,5,.s),(7,1,.s),(11,1,.s),(167,1,.s),(7573,1,.s),(49639,1,.n 3 [(2,1,.s),(3,1,.s),(8273,1,.s)])]),
  (183,.n 3 [(2,2,.s),(7,1,.s),(29,1,.s),(47,1,.s),(3257,1,.s),(7853,1,.s)]),
  (159,.n 2 [(2,2,.s),(13,1,.s),(19,1,.s),(139,1,.s),(88001,1,.n 3 [(2,6,.s),(5,3,.s)]),(1777353655379,1,.n 2 [(2,1,.s),(7,1,.s),(23,1,.s),(29,1,.s),(190335581,1,.n 3 [(2,2,.s),(5,1,.s),(23,1,.s),(149,1,.s)])])]),
  (138,.n 5 [(2,4,.s),(3,2,.s),(7,1,.s),(139,1,.s),(740837520215481263,1,.n 5 [(2,1,.s),(7,1,.s),(67,1,.s),(293,1,.s),(354313,1,.n 15 [(2,3,.s),(3,2,.s),(7,1,.s),(19,1,.s)])])]),
  (161,.n 2 [(2,2,.s),(6475875955976458309783,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(17,1,.s),(29363291,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(173,1,.s)]),(308884119293,1,.n 2 [(2,2,.s),(7,1,.s),(17,1,.s),(648916217,1,.n 3 [(2,3,.s),(13,1,.s),(47,1,.s),(132757,1,.n 6 [(2,2,.s),(3,1,.s),(13,1,.s),(23,1,.s)])])])])]),
  (157,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s),(1163,1,.s),(102176859728103341,1,.n 2 [(2,2,.s),(5,1,.s),(19,1,.s),(41,1,.s),(59,1,.s),(2017,1,.s)])]),
  (159,.n 3 [(2,3,.s),(61,1,.s),(109,1,.s),(87313,1,.n 5 [(2,4,.s),(3,1,.s),(17,1,.s)]),(5883402989543,1,.n 5 [(2,1,.s),(13,1,.s),(59,1,.s),(2351,1,.s)])]),
  (157,.n 3 [(2,6,.s),(7,1,.s),(5477,1,.s),(12406786838664011,1,.n 2 [(2,1,.s),(5,1,.s),(13,1,.s),(95436821835877,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(31,1,.s),(2441,1,.s)])])]),
  (157,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(14479,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(127,1,.s)]),(16243797685316141,1,.n 2 [(2,2,.s),(5,1,.s),(73,1,.s),(241,1,.s),(263,1,.s),(7993,1,.s)])]),
  (188,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(163,1,.s),(191,1,.s),(4289,1,.s),(12647,1,.n 5 [(2,1,.s),(6323,1,.s)])]),
  (168,.n 3 [(2,5,.s),(7,2,.s),(47,1,.s),(174344981,1,.n 2 [(2,2,.s),(5,1,.s),(283,1,.s),(30803,1,.n 2 [(2,1,.s),(15401,1,.n 6 [(2,3,.s),(5,2,.s)])])])]),
  (111,.n 10 [(2,3,.s),(3,4,.s),(55589,1,.n 2 [(2,2,.s),(13,1,.s),(1069,1,.s)]),(77811135512226271,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(101,1,.s),(333509646017,1,.n 3 [(2,6,.s),(19,1,.s),(23,1,.s),(461,1,.s)])])]),
  (159,.n 2 [(2,2,.s),(7,1,.s),(19,1,.s),(78418736502920396659,1,.n 2 [(2,1,.s),(3,2,.s),(1877209879,1,.n 3 [(2,1,.s),(3,1,.s),(3719,1,.s),(84127,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(2003,1,.s)])])])]),
  (134,.n 3 [(2,4,.s),(5,1,.s),(53,1,.s),(114599,1,.n 7 [(2,1,.s),(11,1,.s),(5209,1,.s)]),(4872293,1,.n 2 [(2,2,.s),(367,1,.s),(3319,1,.s)])]),
  (186,.n 10 [(2,3,.s),(3,1,.s),(83,1,.s),(690197909813741832911,1,.n 13 [(2,1,.s),(5,1,.s),(11,1,.s),(83,1,.s),(4943,1,.s),(15293688903749,1,.n 2 [(2,2,.s),(17,1,.s),(1867,1,.s),(120464483,1,.n 2 [(2,1,.s),(17,1,.s),(3543073,1,.n 5 [(2,5,.s),(3,1,.s),(13,1,.s),(17,1,.s)])])])])]),
  (139,.n 3 [(2,4,.s),(937,1,.s),(19848545688722263339,1,.n 7 [(2,1,.s),(3,1,.s),(7,1,.s),(12251,1,.n 2 [(2,1,.s),(5,3,.s)]),(38575171101139,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(918456454789,1,.n 2 [(2,2,.s),(3,1,.s),(76538037899,1,.n 2 [(2,1,.s),(7,1,.s),(5467002707,1,.n 2 [(2,1,.s),(11,1,.s),(31,1,.s),(8016133,1,.n 5 [(2,2,.s),(3,1,.s),(47,1,.s),(61,1,.s)])])])])])])]),
  (169,.n 7 [(2,3,.s),(3,1,.s),(43,1,.s),(1262987861,1,.n 2 [(2,2,.s),(5,1,.s),(63149393,1,.n 3 [(2,4,.s),(3946837,1,.n 5 [(2,2,.s),(3,1,.s),(67,1,.s),(4909,1,.s)])])])]),
  (177,.n 17 [(2,3,.s),(3,1,.s),(7,1,.s),(19,1,.s),(733,1,.s),(120290370963211343,1,.n 5 [(2,1,.s),(60145185481605671,1,.n 13 [(2,1,.s),(5,1,.s),(37,1,.s),(157207,1,.n 5 [(2,1,.s),(3,1,.s),(7,1,.s),(19,1,.s)]),(1034016013,1,.n 5 [(2,2,.s),(3,2,.s),(43,1,.s),(131,1,.s)])])])]),
  (156,.n 3 [(2,5,.s),(2590198680985458910853,1,.n 2 [(2,2,.s),(47,1,.s),(61,1,.s),(131,1,.s),(251831,1,.n 13 [(2,1,.s),(5,1,.s),(25183,1,.n 5 [(2,1,.s),(3,2,.s),(1399,1,.s)])])])]),
  (253,.n 7 [(2,3,.s),(3,1,.s),(31,1,.s),(109,1,.s),(28086229,1,.n 7 [(2,2,.s),(3,2,.s),(780173,1,.n 2 [(2,2,.s),(195043,1,.n 2 [(2,1,.s),(3,1,.s),(32507,1,.n 2 [(2,1,.s),(16253,1,.n 2 [(2,2,.s),(17,1,.s),(239,1,.s)])])])])]),(37108871032754923,1,.n 2 [(2,1,.s),(3,1,.s),(6184811838792487,1,.n 3 [(2,1,.s),(3,1,.s),(3583,1,.s),(287692429007,1,.n 5 [(2,1,.s),(143846214503,1,.n 5 [(2,1,.s),(71923107251,1,.n 2 [(2,1,.s),(5,3,.s),(287692429,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(1410257,1,.n 3 [(2,4,.s),(19,1,.s),(4639,1,.s)])])])])])])])]),
  (181,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(17,1,.s),(23,1,.s),(1431139,1,.n 2 [(2,1,.s),(3,1,.s),(97,1,.s),(2459,1,.s)]),(8484251763487,1,.n 13 [(2,1,.s),(3,1,.s),(1414041960581,1,.n 2 [(2,2,.s),(5,1,.s),(1453,1,.s),(48659393,1,.n 3 [(2,6,.s),(863,1,.s)])])])]),
  (155,.n 31 [(2,5,.s),(3,3,.s),(7,1,.s),(11,1,.s),(17,1,.s),(1871,1,.s),(6378881,1,.n 3 [(2,7,.s),(5,1,.s),(9967,1,.s)])]),
  (159,.n 22 [(2,3,.s),(3,2,.s),(5,2,.s),(7,1,.s),(20296867,1,.n 2 [(2,1,.s),(3,1,.s),(607,1,.s),(5573,1,.s)]),(371290843771,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,2,.s),(14611997,1,.n 2 [(2,2,.s),(7,2,.s),(74551,1,.n 11 [(2,1,.s),(3,1,.s),(5,2,.s),(7,1,.s)])])])]),
  (173,.n 17 [(2,4,.s),(3,1,.s),(5,1,.s),(23,1,.s),(587,1,.s),(1621,1,.s),(29552400037883,1,.n 2 [(2,1,.s),(19,1,.s),(5501,1,.s),(141373339,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(1240117,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(6079,1,.s)])])])]),
  (148,.n 3 [(2,4,.s),(1576103,1,.n 5 [(2,1,.s),(11,1,.s),(31,1,.s),(2311,1,.s)]),(11837333226194039,1,.n 7 [(2,1,.s),(41,1,.s),(144357722270659,1,.n 2 [(2,1,.s),(3,2,.s),(13,1,.s),(7297,1,.s),(84543421,1,.n 17 [(2,2,.s),(3,1,.s),(5,1,.s),(13,1,.s),(283,1,.s)])])])]),
  (211,.n 2 [(2,2,.s),(3,2,.s),(36087133,1,.n 5 [(2,2,.s),(3,1,.s),(3007261,1,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(5569,1,.s)])]),(42762019,1,.n 2 [(2,1,.s),(3,1,.s),(13,1,.s),(281,1,.s)])]),
  (156,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(647357,1,.n 2 [(2,2,.s),(161839,1,.n 3 [(2,1,.s),(3,7,.s)])]),(11679919,1,.n 19 [(2,1,.s),(3,1,.s),(17,1,.s),(43,1,.s)])]),
  (155,.n 7 [(2,2,.s),(3,3,.s),(17,1,.s),(19,1,.s),(263,1,.s),(13259,1,.n 6 [(2,1,.s),(7,1,.s),(947,1,.s)]),(180949,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(887,1,.s)])]),
  (90,.n 2 [(2,2,.s),(269,1,.s),(757,1,.s),(313147,1,.n 2 [(2,1,.s),(3,4,.s),(1933,1,.s)]),(332307584700257,1,.n 3 [(2,5,.s),(11,1,.s),(17,1,.s),(55532684609,1,.n 3 [(2,6,.s),(9059,1,.s)])])]),
  (127,.n 3 [(2,4,.s),(83,1,.s),(2897,1,.s),(6547,1,.s),(133712986445839,1,.n 3 [(2,1,.s),(3,2,.s),(7428499246991,1,.n 11 [(2,1,.s),(5,1,.s),(23,1,.s),(739,1,.s),(4483,1,.s)])])]),
  (193,.n 5 [(2,3,.s),(3,3,.s),(7,2,.s),(444962389451785983059,1,.n 2 [(2,1,.s),(41,1,.s),(2797,1,.s),(4397,1,.s),(441225414041,1,.n 3 [(2,3,.s),(5,1,.s),(17,1,.s),(648860903,1,.n 5 [(2,1,.s),(1259,1,.s),(257689,1,.n 7 [(2,3,.s),(3,3,.s),(1193,1,.s)])])])])]),
  (166,.n 3 [(2,3,.s),(7,1,.s),(337,1,.s),(1709,1,.s),(4325180682157807,1,.n 5 [(2,1,.s),(3,1,.s),(179,1,.s),(4027170095119,1,.n 6 [(2,1,.s),(3,2,.s),(223731671951,1,.n 13 [(2,1,.s),(5,2,.s),(4474633439,1,.n 11 [(2,1,.s),(11,1,.s),(53,1,.s),(113,1,.s)])])])])]),
  (148,.n 2 [(2,2,.s),(4946519,1,.n 7 [(2,1,.s),(23,1,.s),(191,1,.s)]),(32071213516825883,1,.n 2 [(2,1,.s),(7,1,.s),(2290800965487563,1,.n 2 [(2,1,.s),(11,1,.s),(104127316613071,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(53,1,.s),(83,1,.s),(789022631,1,.n 11 [(2,1,.s),(5,1,.s),(11,1,.s),(293,1,.s)])])])])]),
  (148,.n 3 [(2,5,.s),(1321,1,.s),(141829829,1,.n 2 [(2,2,.s),(7,1,.s),(5065351,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(33769,1,.n 11 [(2,3,.s),(3,2,.s),(7,1,.s)])])])]),
  (169,.n 11 [(2,3,.s),(3,2,.s),(5,1,.s),(167,1,.s),(2593,1,.s),(4289,1,.s)]),
  (119,.n 2 [(2,2,.s),(1009,1,.s),(3209,1,.s),(1200161,1,.n 3 [(2,5,.s),(5,1,.s),(13,1,.s)])]),
  (249,.n 26 [(2,5,.s),(3,2,.s),(7,1,.s),(2243,1,.s),(16843,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(401,1,.s)]),(599257345031442947,1,.n 2 [(2,1,.s),(67,1,.s),(4472069739040619,1,.n 2 [(2,1,.s),(11,2,.s),(13,1,.s),(89,1,.s),(15972019897,1,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(131,1,.s),(725737,1,.n 7 [(2,3,.s),(3,1,.s),(11,1,.s),(2749,1,.s)])])])])]),
  (169,.n 7 [(2,3,.s),(3,1,.s),(13,2,.s),(17,1,.s),(503,1,.s),(798667,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(12101,1,.n 3 [(2,2,.s),(5,2,.s),(11,2,.s)])])]),
  (169,.n 7 [(2,3,.s),(3,2,.s),(13,2,.s),(23,1,.s),(683,1,.s),(1799123,1,.n 2 [(2,1,.s),(13,1,.s),(69197,1,.n 2 [(2,2,.s),(17299,1,.n 2 [(2,1,.s),(3,2,.s),(31,2,.s)])])])]),
  (155,.n 2 [(2,2,.s),(79,1,.s),(61603,1,.n 2 [(2,1,.s),(3,1,.s),(10267,1,.n 2 [(2,1,.s),(3,1,.s),(29,1,.s)])]),(3879607,1,.n 6 [(2,1,.s),(3,1,.s),(107,1,.s),(6043,1,.s)])]),
  (156,.n 10 [(2,2,.s),(5,1,.s),(17,1,.s),(79,1,.s),(281,1,.s),(1153367,1,.n 5 [(2,1,.s),(576683,1,.n 2 [(2,1,.s),(37,1,.s),(7793,1,.s)])])]),
  (194,.n 3 [(2,3,.s),(17,1,.s),(41,1,.s),(61,1,.s),(34159,1,.n 3 [(2,1,.s),(3,1,.s),(5693,1,.s)]),(535771,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(5953,1,.s)])]),
  (172,.n 6 [(2,2,.s),(3,1,.s),(13,1,.s),(41,1,.s),(367,1,.s),(117977498116790099,1,.n 2 [(2,1,.s),(101,1,.s),(373,1,.s),(600421,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(10007,1,.n 5 [(2,1,.s),(5003,1,.s)])])])]),
  (127,.n 2 [(2,2,.s),(929,1,.s),(102793,1,.n 5 [(2,3,.s),(3,1,.s),(4283,1,.s)]),(2882351,1,.n 29 [(2,1,.s),(5,2,.s),(17,1,.s),(3391,1,.s)])]),
  (193,.n 22 [(2,2,.s),(3,2,.s),(5,1,.s),(13,1,.s),(19,1,.s),(29,1,.s),(3253,1,.s),(997121,1,.n 3 [(2,8,.s),(5,1,.s)])]),
  (188,.n 5 [(2,3,.s),(3,1,.s),(47,1,.s),(397,1,.s),(467,1,.s),(487,1,.s),(90617,1,.n 3 [(2,3,.s),(47,1,.s)])])
]

private def chunk5 : List (ℕ × PockCert) := [
  (177,.n 3 [(2,3,.s),(19,1,.s),(514847,1,.n 5 [(2,1,.s),(137,1,.s),(1879,1,.s)]),(5430402488669857,1,.n 5 [(2,5,.s),(3,1,.s),(1144993,1,.n 5 [(2,5,.s),(3,1,.s),(11927,1,.n 5 [(2,1,.s),(67,1,.s)])])])]),
  (155,.n 3 [(2,2,.s),(7,1,.s),(43,1,.s),(281,1,.s),(1303,1,.s),(7727221,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(42929,1,.n 3 [(2,4,.s),(2683,1,.s)])])]),
  (148,.n 3 [(2,5,.s),(103,1,.s),(62940337,1,.n 5 [(2,4,.s),(3,1,.s),(67,1,.s),(19571,1,.n 2 [(2,1,.s),(5,1,.s),(19,1,.s)])]),(13516481297831,1,.n 13 [(2,1,.s),(5,1,.s),(7,1,.s),(331,1,.s),(583361299,1,.n 2 [(2,1,.s),(3,3,.s),(13,2,.s),(97,1,.s)])])]),
  (156,.n 2 [(2,2,.s),(17,1,.s),(43,1,.s),(443,1,.s),(159373741,1,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(2656229,1,.n 2 [(2,2,.s),(443,1,.s)])])]),
  (155,.n 2 [(2,2,.s),(19,1,.s),(31,1,.s),(74897,1,.n 3 [(2,4,.s),(31,1,.s)]),(10039745482386869,1,.n 2 [(2,2,.s),(4339,1,.s),(578459638303,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(13,1,.s),(3709,1,.s)])])]),
  (183,.n 5 [(2,4,.s),(7,1,.s),(137272669,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(879953,1,.n 3 [(2,4,.s),(43,1,.s),(1279,1,.s)])]),(61299035781439,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(13,1,.s),(211,1,.s),(532081973,1,.n 2 [(2,2,.s),(133020493,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(1007731,1,.n 10 [(2,1,.s),(3,2,.s),(5,1,.s),(11197,1,.n 2 [(2,2,.s),(3,2,.s),(311,1,.s)])])])])])]),
  (182,.n 2 [(2,2,.s),(3,3,.s),(2099,1,.s),(320791,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(17,2,.s)]),(11549704688149,1,.n 7 [(2,2,.s),(3,1,.s),(11,1,.s),(87497762789,1,.n 2 [(2,2,.s),(23,1,.s),(951062639,1,.n 7 [(2,1,.s),(83,1,.s),(241,1,.s)])])])]),
  (159,.n 3 [(2,3,.s),(239,1,.s),(479,1,.s),(1201,1,.s),(19670153,1,.n 3 [(2,3,.s),(23,1,.s),(106903,1,.n 5 [(2,1,.s),(3,2,.s),(5939,1,.s)])])]),
  (178,.n 13 [(2,4,.s),(3,2,.s),(7,1,.s),(1249,1,.s),(576379,1,.n 3 [(2,1,.s),(3,2,.s),(11,1,.s),(41,1,.s)]),(860223565741,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(17,1,.s),(569,1,.s)])]),
  (172,.n 29 [(2,3,.s),(3,1,.s),(13,1,.s),(103,1,.s),(1291,1,.s),(368653,1,.n 7 [(2,2,.s),(3,1,.s),(31,1,.s),(991,1,.s)])]),
  (190,.n 5 [(2,3,.s),(3,1,.s),(3119,1,.s),(90616649,1,.n 3 [(2,3,.s),(29,1,.s),(619,1,.s)])]),
  (177,.n 26 [(2,3,.s),(3,1,.s),(7,1,.s),(5683,1,.s),(229487,1,.n 5 [(2,1,.s),(114743,1,.n 5 [(2,1,.s),(103,1,.s),(557,1,.s)])]),(3227237224381,1,.n 18 [(2,2,.s),(3,2,.s),(5,1,.s),(13,1,.s),(29,1,.s),(281,1,.s)])]),
  (165,.n 3 [(2,2,.s),(5,1,.s),(83,1,.s),(349,1,.s),(2903,1,.s),(890609970357557,1,.n 2 [(2,2,.s),(222652492589389,1,.n 2 [(2,2,.s),(3,1,.s),(12149,1,.n 2 [(2,2,.s),(3037,1,.s)]),(32687,1,.n 5 [(2,1,.s),(59,1,.s),(277,1,.s)])])])]),
  (194,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(41,1,.s),(821,1,.s),(1510121,1,.n 3 [(2,3,.s),(5,1,.s),(19,1,.s),(1987,1,.s)])]),
  (196,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(5507,1,.s),(640853,1,.n 2 [(2,2,.s),(131,1,.s),(1223,1,.s)])]),
  (144,.n 3 [(2,3,.s),(101,1,.s),(56747,1,.n 2 [(2,1,.s),(17,1,.s),(1669,1,.s)]),(301512059,1,.n 2 [(2,1,.s),(150756029,1,.n 2 [(2,2,.s),(223,1,.s),(169009,1,.n 17 [(2,4,.s),(3,1,.s),(7,1,.s),(503,1,.s)])])])]),
  (166,.n 26 [(2,3,.s),(3,1,.s),(5,1,.s),(7,1,.s),(3696577943,1,.n 5 [(2,1,.s),(73,1,.s),(25319027,1,.n 2 [(2,1,.s),(37,1,.s),(61,1,.s),(71,1,.s)])])]),
  (183,.n 5 [(2,5,.s),(3,2,.s),(127,1,.s),(673,1,.s),(19687,1,.n 5 [(2,1,.s),(3,1,.s),(17,1,.s),(193,1,.s)]),(665813,1,.n 13 [(2,2,.s),(7,2,.s),(43,1,.s)])]),
  (102,.n 5 [(2,3,.s),(3,2,.s),(9352555555805245124232233,1,.n 3 [(2,3,.s),(11,1,.s),(17,1,.s),(138382861,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(7,2,.s),(11,2,.s)]),(45176897009147,1,.n 2 [(2,1,.s),(7,1,.s),(19,1,.s),(4217,1,.s),(40274593,1,.n 5 [(2,5,.s),(3,1,.s),(419527,1,.n 5 [(2,1,.s),(3,3,.s),(17,1,.s)])])])])]),
  (192,.n 3 [(2,3,.s),(13,1,.s),(23,1,.s),(1583,1,.s),(4057,1,.s),(271627191551021,1,.n 2 [(2,2,.s),(5,1,.s),(251,1,.s),(54109002301,1,.n 6 [(2,2,.s),(3,1,.s),(5,2,.s),(180363341,1,.n 2 [(2,2,.s),(5,1,.s),(167,1,.s),(54001,1,.n 11 [(2,4,.s),(3,3,.s)])])])])]),
  (190,.n 5 [(2,3,.s),(7,1,.s),(113,1,.s),(4951,1,.s),(6907,1,.s),(14227164541747,1,.n 11 [(2,1,.s),(3,2,.s),(13,1,.s),(60799848469,1,.n 2 [(2,2,.s),(3,1,.s),(5066654039,1,.n 13 [(2,1,.s),(19,1,.s),(23,1,.s),(53,1,.s),(109379,1,.n 2 [(2,1,.s),(17,1,.s),(3217,1,.s)])])])])]),
  (177,.n 3 [(2,3,.s),(7,1,.s),(24701213364965545633133,1,.n 2 [(2,2,.s),(6175303341241386408283,1,.n 2 [(2,1,.s),(3,2,.s),(31,1,.s),(11066851866023989979,1,.n 2 [(2,1,.s),(31,1,.s),(229,1,.s),(293,1,.s),(7001,1,.s)])])])]),
  (155,.n 3 [(2,5,.s),(2917,1,.s),(405082607,1,.n 5 [(2,1,.s),(11593,1,.n 5 [(2,3,.s),(3,2,.s),(7,1,.s)])])]),
  (192,.n 2 [(2,2,.s),(13,1,.s),(23,1,.s),(3575490518616205052933,1,.n 2 [(2,2,.s),(59,1,.s),(163,1,.s),(719,1,.s),(6479989,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(97,1,.s)])])]),
  (183,.n 7 [(2,2,.s),(3,2,.s),(35575597,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(79,1,.s)]),(1283109240520609,1,.n 11 [(2,5,.s),(3,1,.s),(59,1,.s),(127,1,.s),(21377,1,.n 3 [(2,7,.s),(167,1,.s)])])]),
  (185,.n 2 [(2,2,.s),(3,2,.s),(797,1,.s),(66674844999409953829,1,.n 2 [(2,2,.s),(3,1,.s),(29,1,.s),(37,1,.s),(367,1,.s),(1489,1,.s),(9475895981,1,.n 2 [(2,2,.s),(5,1,.s),(473794799,1,.n 7 [(2,1,.s),(367,1,.s),(645497,1,.n 3 [(2,3,.s),(80687,1,.n 5 [(2,1,.s),(40343,1,.n 5 [(2,1,.s),(23,1,.s),(877,1,.s)])])])])])])]),
  (194,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(70924025932166592299747,1,.n 2 [(2,1,.s),(311,1,.s),(2703607,1,.n 6 [(2,1,.s),(3,1,.s),(450601,1,.n 13 [(2,3,.s),(3,1,.s),(5,2,.s),(751,1,.s)])]),(42175421636449,1,.n 7 [(2,5,.s),(3,1,.s),(187277,1,.n 2 [(2,2,.s),(46819,1,.n 2 [(2,1,.s),(3,4,.s),(17,2,.s)])])])])]),
  (238,.n 13 [(2,5,.s),(3,1,.s),(857,1,.s),(12511,1,.n 3 [(2,1,.s),(3,2,.s),(5,1,.s),(139,1,.s)]),(559369,1,.n 11 [(2,3,.s),(3,2,.s),(17,1,.s)])]),
  (165,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(293,1,.s),(364619911619587258043,1,.n 2 [(2,1,.s),(5503,1,.s),(36791,1,.n 17 [(2,1,.s),(5,1,.s),(13,1,.s),(283,1,.s)]),(900470066677,1,.n 2 [(2,2,.s),(3,1,.s),(19,2,.s),(113,1,.s),(1839511,1,.n 3 [(2,1,.s),(3,5,.s),(5,1,.s)])])])]),
  (177,.n 13 [(2,3,.s),(3,1,.s),(7,1,.s),(107,1,.s),(151,1,.s),(2015779,1,.n 2 [(2,1,.s),(3,1,.s),(139,1,.s),(2417,1,.s)])]),
  (226,.n 5 [(2,4,.s),(3,1,.s),(2647,1,.s),(6266107801,1,.n 11 [(2,3,.s),(3,2,.s),(5,2,.s),(3481171,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,2,.s)])])]),
  (169,.n 2 [(2,2,.s),(3,2,.s),(131,1,.s),(262747,1,.n 2 [(2,1,.s),(3,2,.s),(11,1,.s),(1327,1,.s)]),(5619143,1,.n 5 [(2,1,.s),(317,1,.s),(8863,1,.s)])]),
  (182,.n 7 [(2,3,.s),(3,2,.s),(19853,1,.n 2 [(2,2,.s),(7,1,.s),(709,1,.s)]),(287671,1,.n 12 [(2,1,.s),(3,1,.s),(5,1,.s),(43,1,.s)]),(6348792791123,1,.n 2 [(2,1,.s),(971,1,.s),(3269203291,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(36324481,1,.n 11 [(2,7,.s),(3,1,.s),(5,1,.s),(18919,1,.n 3 [(2,1,.s),(3,2,.s),(1051,1,.s)])])])])]),
  (201,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(43,1,.s),(3181,1,.s),(1947287,1,.n 5 [(2,1,.s),(11,1,.s),(88513,1,.n 10 [(2,6,.s),(3,1,.s),(461,1,.s)])])]),
  (123,.n 3 [(2,7,.s),(7,2,.s),(1307,1,.s),(66553,1,.n 10 [(2,3,.s),(3,1,.s),(47,1,.s)]),(805348314622063,1,.n 3 [(2,1,.s),(3,2,.s),(17,1,.s),(2631857237327,1,.n 5 [(2,1,.s),(4019,1,.s),(327426877,1,.n 5 [(2,2,.s),(3,2,.s),(7,1,.s),(79,1,.s)])])])]),
  (143,.n 2 [(2,2,.s),(409,1,.s),(79907,1,.n 2 [(2,1,.s),(39953,1,.n 3 [(2,4,.s),(11,1,.s),(227,1,.s)])]),(648381575278981949,1,.n 2 [(2,2,.s),(37,1,.s),(13249,1,.n 7 [(2,6,.s),(3,2,.s)]),(330663188899,1,.n 7 [(2,1,.s),(3,3,.s),(7,1,.s),(211,1,.s),(487,1,.s)])])]),
  (192,.n 3 [(2,3,.s),(20157653,1,.n 2 [(2,2,.s),(563,1,.s),(8951,1,.s)]),(70837031,1,.n 13 [(2,1,.s),(5,1,.s),(11,2,.s),(58543,1,.n 6 [(2,1,.s),(3,1,.s),(11,1,.s),(887,1,.s)])])]),
  (203,.n 5 [(2,3,.s),(3,1,.s),(10781,1,.n 3 [(2,2,.s),(5,1,.s),(7,2,.s)]),(621938923,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(41,1,.s),(229837,1,.n 7 [(2,2,.s),(3,1,.s),(107,1,.s)])])]),
  (44,.n 3 [(2,11,.s),(4273244671,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(142441489,1,.n 13 [(2,4,.s),(3,2,.s),(7,1,.s),(141311,1,.n 7 [(2,1,.s),(5,1,.s),(13,1,.s),(1087,1,.s)])])]),(44886314166552671,1,.n 13 [(2,1,.s),(5,1,.s),(7,2,.s),(107,1,.s),(856118904569,1,.n 3 [(2,3,.s),(829,1,.s),(5689,1,.s)])])]),
  (161,.n 3 [(2,3,.s),(173,1,.s),(54205312001,1,.n 3 [(2,10,.s),(5,3,.s),(7,1,.s)])]),
  (185,.n 3 [(2,8,.s),(11,1,.s),(211,1,.s),(239,1,.s),(16709783,1,.n 5 [(2,1,.s),(163,1,.s),(51257,1,.n 3 [(2,3,.s),(43,1,.s)])])]),
  (201,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(23,1,.s),(29,1,.s),(13726753,1,.n 15 [(2,5,.s),(3,1,.s),(13,1,.s),(17,1,.s)]),(9340776002911,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s),(131,1,.s),(367,1,.s)])]),
  (194,.n 3 [(2,3,.s),(331,1,.s),(2722390072184963126861,1,.n 2 [(2,2,.s),(5,1,.s),(43,1,.s),(3165569851377864101,1,.n 2 [(2,2,.s),(5,2,.s),(165829,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(1063,1,.s)]),(190893622429,1,.n 2 [(2,2,.s),(3,4,.s),(31,1,.s),(19005737,1,.n 3 [(2,3,.s),(137,1,.s),(17341,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(17,2,.s)])])])])])]),
  (190,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(162499,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(53,1,.s)]),(144071784956224681,1,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(1200598207968539,1,.n 2 [(2,1,.s),(31,1,.s),(1033,1,.s),(18745873403,1,.n 2 [(2,1,.s),(23,1,.s),(9473,1,.s)])])])]),
  (156,.n 3 [(2,5,.s),(210229,1,.n 2 [(2,2,.s),(3,1,.s),(17519,1,.n 13 [(2,1,.s),(19,1,.s),(461,1,.s)])]),(168773233,1,.n 7 [(2,4,.s),(3,1,.s),(3516109,1,.n 6 [(2,2,.s),(3,1,.s),(113,1,.s),(2593,1,.s)])])]),
  (183,.n 2 [(2,2,.s),(7,1,.s),(37,1,.s),(41983,1,.n 6 [(2,1,.s),(3,1,.s),(6997,1,.s)]),(71542711,1,.n 3 [(2,1,.s),(3,3,.s),(5,1,.s),(29,1,.s),(9137,1,.s)])]),
  (190,.n 3 [(2,3,.s),(29,1,.s),(71,1,.s),(2897,1,.s),(40693,1,.n 2 [(2,2,.s),(3,1,.s),(3391,1,.s)]),(3166692191671,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(47,1,.s),(6691,1,.s)])]),
  (194,.n 2 [(2,2,.s),(3,1,.s),(31,1,.s),(318889,1,.n 11 [(2,3,.s),(3,2,.s),(43,1,.s)]),(235555813,1,.n 2 [(2,2,.s),(3,2,.s),(229,1,.s),(28573,1,.n 2 [(2,2,.s),(3,1,.s),(2381,1,.s)])])]),
  (186,.n 2 [(2,2,.s),(27073,1,.n 5 [(2,6,.s),(3,2,.s)]),(28631,1,.n 11 [(2,1,.s),(5,1,.s),(7,1,.s),(409,1,.s)]),(1125797,1,.n 2 [(2,2,.s),(7,1,.s),(31,1,.s),(1297,1,.s)])]),
  (190,.n 3 [(2,3,.s),(7,2,.s),(73039,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(37,1,.s)]),(251936554850566589,1,.n 2 [(2,2,.s),(431,1,.s),(9127,1,.s),(16011273431,1,.n 17 [(2,1,.s),(5,1,.s),(21149,1,.n 3 [(2,2,.s),(17,1,.s),(311,1,.s)])])])]),
  (221,.n 14 [(2,4,.s),(3,3,.s),(5,2,.s),(17,1,.s),(29,1,.s),(3769086329,1,.n 3 [(2,3,.s),(7,1,.s),(701,1,.s),(96013,1,.n 2 [(2,2,.s),(3,3,.s),(7,1,.s)])])]),
  (189,.n 7 [(2,2,.s),(3,2,.s),(79,1,.s),(14519,1,.n 13 [(2,1,.s),(7,1,.s),(17,1,.s)]),(197577849150036053,1,.n 2 [(2,2,.s),(17,1,.s),(116167,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(1019,1,.s)]),(25011893267,1,.n 2 [(2,1,.s),(12505946633,1,.n 3 [(2,3,.s),(419,1,.s),(719,1,.s)])])])]),
  (203,.n 2 [(2,2,.s),(3221,1,.s),(65701,1,.n 6 [(2,2,.s),(3,2,.s),(5,2,.s)]),(33228004278380567,1,.n 5 [(2,1,.s),(16614002139190283,1,.n 2 [(2,1,.s),(77546969,1,.n 3 [(2,3,.s),(37,1,.s),(261983,1,.n 5 [(2,1,.s),(7,1,.s),(18713,1,.n 3 [(2,3,.s),(2339,1,.s)])])])])])]),
  (182,.n 5 [(2,3,.s),(11,1,.s),(17,1,.s),(47,1,.s),(193,1,.s),(347,1,.s),(48952339,1,.n 2 [(2,1,.s),(3,1,.s),(661,1,.s),(12343,1,.n 7 [(2,1,.s),(3,1,.s),(11,2,.s)])])]),
  (193,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(277,1,.s),(337,1,.s),(379,1,.s),(218993,1,.n 3 [(2,4,.s),(13687,1,.n 3 [(2,1,.s),(3,1,.s),(2281,1,.s)])])]),
  (156,.n 13 [(2,5,.s),(3,1,.s),(5,1,.s),(31,1,.s),(2939,1,.s),(85831,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(2861,1,.s)]),(41584581118649,1,.n 3 [(2,3,.s),(61,1,.s),(85214305571,1,.n 2 [(2,1,.s),(5,1,.s),(17,1,.s),(29,1,.s),(17284849,1,.n 17 [(2,4,.s),(3,1,.s),(7,2,.s),(7349,1,.s)])])])]),
  (190,.n 2 [(2,2,.s),(11,1,.s),(2551,1,.s),(99393032968441916903,1,.n 5 [(2,1,.s),(11,1,.s),(95327,1,.n 5 [(2,1,.s),(7,1,.s),(11,1,.s),(619,1,.s)]),(154027,1,.n 2 [(2,1,.s),(3,2,.s),(43,1,.s)])])]),
  (195,.n 2 [(2,2,.s),(3,2,.s),(131,1,.s),(735331,1,.n 7 [(2,1,.s),(3,1,.s),(5,1,.s),(127,1,.s)]),(1707353,1,.n 3 [(2,3,.s),(457,1,.s)])]),
  (192,.n 2 [(2,2,.s),(349,1,.s),(126703,1,.n 3 [(2,1,.s),(3,2,.s),(7039,1,.s)]),(69676663259992429,1,.n 6 [(2,2,.s),(3,2,.s),(421,1,.s),(4597298974663,1,.n 6 [(2,1,.s),(3,1,.s),(71479,1,.n 6 [(2,1,.s),(3,2,.s),(11,1,.s),(19,2,.s)]),(10719463,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(53,1,.s)])])])]),
  (215,.n 3 [(2,4,.s),(7,1,.s),(461,1,.s),(370897,1,.n 13 [(2,4,.s),(3,1,.s),(7727,1,.s)]),(10396309099186523,1,.n 2 [(2,1,.s),(38360879,1,.n 7 [(2,1,.s),(307,1,.s),(62477,1,.n 2 [(2,2,.s),(15619,1,.n 7 [(2,1,.s),(3,1,.s),(19,1,.s),(137,1,.s)])])]),(135506659,1,.n 3 [(2,1,.s),(3,1,.s),(7,2,.s),(460907,1,.n 2 [(2,1,.s),(230453,1,.n 2 [(2,2,.s),(17,1,.s),(3389,1,.s)])])])])]),
  (156,.n 3 [(2,4,.s),(59,1,.s),(191,1,.s),(509,1,.s),(2622415830730997051,1,.n 2 [(2,1,.s),(5,2,.s),(3191,1,.s),(41843,1,.n 2 [(2,1,.s),(20921,1,.n 3 [(2,3,.s),(5,1,.s),(523,1,.s)])])])]),
  (195,.n 5 [(2,2,.s),(3,3,.s),(139219380583754981529689,1,.n 3 [(2,3,.s),(5749,1,.s),(34868321,1,.n 3 [(2,5,.s),(5,1,.s),(383,1,.s)])])]),
  (189,.n 2 [(2,2,.s),(3,5,.s),(5,1,.s),(79,1,.s),(193,1,.s),(18131,1,.n 7 [(2,1,.s),(5,1,.s),(7,2,.s)]),(26947,1,.n 2 [(2,1,.s),(3,3,.s),(499,1,.s)])]),
  (209,.n 13 [(2,7,.s),(3,3,.s),(41,1,.s),(163,1,.s),(3270614848236449711,1,.n 7 [(2,1,.s),(5,1,.s),(19,1,.s),(2293,1,.s),(7507092175813,1,.n 5 [(2,2,.s),(3,3,.s),(32749,1,.n 2 [(2,2,.s),(3,1,.s),(2729,1,.s)])])])]),
  (168,.n 11 [(2,5,.s),(3,1,.s),(5,2,.s),(7,1,.s),(7159343901691869407423,1,.n 5 [(2,1,.s),(7,2,.s),(461,1,.s),(158469695464426699,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(811,1,.s),(275461,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(4591,1,.s)])])])]),
  (226,.n 17 [(2,5,.s),(3,2,.s),(5,1,.s),(311,1,.s),(1009,1,.s),(147341,1,.n 3 [(2,2,.s),(5,1,.s),(53,1,.s)])]),
  (199,.n 17 [(2,3,.s),(3,1,.s),(7181861,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(43,1,.s)]),(29241181,1,.n 10 [(2,2,.s),(3,2,.s),(5,1,.s),(162451,1,.n 10 [(2,1,.s),(3,2,.s),(5,2,.s)])])]),
  (203,.n 5 [(2,3,.s),(3,1,.s),(79,1,.s),(11354621,1,.n 2 [(2,2,.s),(5,1,.s),(89,1,.s),(6379,1,.s)]),(1548969614328067,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(11353,1,.n 7 [(2,3,.s),(3,1,.s),(11,1,.s)]),(3248500741,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(107,1,.s),(311,1,.s)])])]),
  (218,.n 7 [(2,7,.s),(3,1,.s),(5,1,.s),(11,1,.s),(13,1,.s),(1487,1,.s),(123341,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(881,1,.s)])]),
  (194,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(83,1,.s),(4903690136681964004427,1,.n 6 [(2,1,.s),(7,1,.s),(1913,1,.s),(2539,1,.s),(72113622613537,1,.n 10 [(2,5,.s),(3,1,.s),(7,1,.s),(89,1,.s),(1205752117,1,.n 2 [(2,2,.s),(3,1,.s),(379,1,.s),(265117,1,.n 2 [(2,2,.s),(3,1,.s),(22093,1,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(263,1,.s)])])])])])]),
  (188,.n 3 [(2,3,.s),(4633299404287966429909817,1,.n 3 [(2,3,.s),(503,1,.s),(51143683,1,.n 5 [(2,1,.s),(3,1,.s),(947,1,.s),(9001,1,.s)]),(22513364024923,1,.n 2 [(2,1,.s),(3,2,.s),(1250742445829,1,.n 2 [(2,2,.s),(312685611457,1,.n 5 [(2,6,.s),(3,1,.s),(29,1,.s),(56157617,1,.n 3 [(2,4,.s),(19,1,.s),(31,1,.s)])])])])])]),
  (203,.n 3 [(2,3,.s),(643,1,.s),(919,1,.s),(7698709698411221423,1,.n 5 [(2,1,.s),(3849354849205610711,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(43,1,.s),(311,1,.s),(4112075342861,1,.n 2 [(2,2,.s),(5,1,.s),(83,1,.s),(89,1,.s),(27833189,1,.n 2 [(2,2,.s),(1013,1,.s),(6869,1,.s)])])])])]),
  (149,.n 3 [(2,6,.s),(39581,1,.n 2 [(2,2,.s),(5,1,.s),(1979,1,.s)]),(481306576550070619937,1,.n 5 [(2,5,.s),(7,1,.s),(946733,1,.n 2 [(2,2,.s),(19,1,.s),(12457,1,.n 10 [(2,3,.s),(3,2,.s),(173,1,.s)])]),(2269584005083,1,.n 3 [(2,1,.s),(3,1,.s),(43,1,.s),(75731,1,.n 2 [(2,1,.s),(5,1,.s),(7573,1,.s)])])])]),
  (139,.n 3 [(2,4,.s),(41,1,.s),(61,1,.s),(689287969,1,.n 7 [(2,5,.s),(3,5,.s),(88643,1,.n 2 [(2,1,.s),(23,1,.s),(41,1,.s)])]),(111308757264167,1,.n 5 [(2,1,.s),(7,1,.s),(11,1,.s),(12037,1,.n 5 [(2,2,.s),(3,1,.s),(17,1,.s)]),(60046867,1,.n 11 [(2,1,.s),(3,3,.s),(11,1,.s),(101089,1,.n 31 [(2,5,.s),(3,5,.s)])])])]),
  (177,.n 3 [(2,3,.s),(5,1,.s),(86297,1,.n 3 [(2,3,.s),(7,1,.s),(23,1,.s)]),(66197543,1,.n 5 [(2,1,.s),(23,1,.s),(1439077,1,.n 6 [(2,2,.s),(3,1,.s),(119923,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(23,1,.s)])])])]),
  (144,.n 6 [(2,3,.s),(7,3,.s),(5479,1,.s),(641419,1,.n 3 [(2,1,.s),(3,1,.s),(106903,1,.n 5 [(2,1,.s),(3,2,.s),(5939,1,.s)])]),(1211393,1,.n 3 [(2,10,.s),(7,1,.s)])]),
  (237,.n 3 [(2,4,.s),(5,1,.s),(281,1,.s),(383,1,.s),(409,1,.s),(3531347,1,.n 2 [(2,1,.s),(7,1,.s),(13,1,.s),(19403,1,.n 2 [(2,1,.s),(89,1,.s)])])]),
  (168,.n 3 [(2,4,.s),(3878647,1,.n 3 [(2,1,.s),(3,1,.s),(53,1,.s),(12197,1,.n 2 [(2,2,.s),(3049,1,.s)])]),(5965145500117763353,1,.n 5 [(2,3,.s),(3,1,.s),(31,1,.s),(52937,1,.n 5 [(2,3,.s),(13,1,.s),(509,1,.s)]),(151456801159,1,.n 3 [(2,1,.s),(3,3,.s),(13,1,.s),(215750429,1,.n 2 [(2,2,.s),(1039,1,.s),(51913,1,.n 10 [(2,3,.s),(3,2,.s),(7,1,.s)])])])])]),
  (196,.n 7 [(2,4,.s),(3,1,.s),(17,1,.s),(41,1,.s),(79,1,.s),(1290571,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(43019,1,.n 2 [(2,1,.s),(137,1,.s)])]),(3278329,1,.n 7 [(2,3,.s),(3,1,.s),(23,1,.s),(5939,1,.s)])]),
  (196,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(202479359,1,.n 11 [(2,1,.s),(197,1,.s),(347,1,.s)]),(2721412726301911,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(4517,1,.s),(20082744641,1,.n 3 [(2,6,.s),(5,1,.s),(7,1,.s),(17,1,.s),(19,1,.s)])])]),
  (168,.n 6 [(2,5,.s),(5,2,.s),(29,1,.s),(43,1,.s),(5119,1,.s),(15615043,1,.n 2 [(2,1,.s),(3,1,.s),(2602507,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(37,1,.s)])])]),
  (199,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(19,1,.s),(1283,1,.s),(16547319118157516263,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(137,1,.s),(347,1,.s),(2762530333183,1,.n 3 [(2,1,.s),(3,3,.s),(4049,1,.s),(12634717,1,.n 2 [(2,2,.s),(3,1,.s),(1052893,1,.n 2 [(2,2,.s),(3,3,.s),(9749,1,.s)])])])])]),
  (173,.n 23 [(2,5,.s),(3,1,.s),(5,1,.s),(11,1,.s),(83,1,.s),(881,1,.s),(6361301,1,.n 2 [(2,2,.s),(5,2,.s),(11,1,.s),(5783,1,.s)])]),
  (196,.n 2 [(2,2,.s),(3,1,.s),(8849,1,.s),(54499,1,.n 3 [(2,1,.s),(3,1,.s),(31,1,.s),(293,1,.s)]),(56041,1,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(467,1,.s)])]),
  (240,.n 5 [(2,3,.s),(3,1,.s),(13,2,.s),(1049,1,.s),(28233451703,1,.n 5 [(2,1,.s),(1097,1,.s),(12868483,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(194977,1,.n 10 [(2,5,.s),(3,2,.s),(677,1,.s)])])])]),
  (157,.n 2 [(2,2,.s),(157,1,.s),(2958329545555845566556757,1,.n 2 [(2,2,.s),(3,2,.s),(192658007,1,.n 5 [(2,1,.s),(96329003,1,.n 2 [(2,1,.s),(7,2,.s),(11,1,.s),(193,1,.s)])]),(426537271871003,1,.n 2 [(2,1,.s),(7177,1,.s),(29715568613,1,.n 2 [(2,2,.s),(23,1,.s),(37,1,.s),(8729603,1,.n 2 [(2,1,.s),(7,1,.s),(17,1,.s),(43,1,.s)])])])])]),
  (225,.n 26 [(2,2,.s),(3,1,.s),(23,1,.s),(3716995592681096699846423,1,.n 5 [(2,1,.s),(11,1,.s),(387971,1,.n 6 [(2,1,.s),(5,1,.s),(11,1,.s),(3527,1,.s)]),(533984881,1,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s),(11,1,.s),(13,1,.s)])])]),
  (193,.n 7 [(2,3,.s),(3,1,.s),(1097,1,.s),(5189,1,.s),(3597527,1,.n 5 [(2,1,.s),(1798763,1,.n 2 [(2,1,.s),(7,1,.s),(128483,1,.n 2 [(2,1,.s),(227,1,.s)])])])]),
  (219,.n 3 [(2,4,.s),(71,1,.s),(85581177337,1,.n 5 [(2,3,.s),(3,2,.s),(2053,1,.s),(578971,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s),(919,1,.s)])])]),
  (148,.n 3 [(2,4,.s),(241,1,.s),(7972571797,1,.n 5 [(2,2,.s),(3,1,.s),(7,1,.s),(229,1,.s),(414461,1,.n 2 [(2,2,.s),(5,1,.s),(17,1,.s),(23,1,.s)])]),(178704367958269,1,.n 6 [(2,2,.s),(3,2,.s),(17,1,.s),(83,1,.s),(1249,1,.s)])]),
  (251,.n 7 [(2,4,.s),(5,1,.s),(13,1,.s),(89,1,.s),(191,1,.s),(5303,1,.s),(1704961,1,.n 7 [(2,10,.s),(3,2,.s)])]),
  (244,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(193,1,.s),(17707,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(227,1,.s)]),(50093,1,.n 2 [(2,2,.s),(7,1,.s),(1789,1,.s)]),(5036621,1,.n 2 [(2,2,.s),(5,1,.s),(251831,1,.n 13 [(2,1,.s),(5,1,.s),(25183,1,.n 5 [(2,1,.s),(3,2,.s),(1399,1,.s)])])])]),
  (211,.n 5 [(2,6,.s),(3,1,.s),(697074552203514307378931,1,.n 6 [(2,1,.s),(5,1,.s),(11,1,.s),(353,1,.s),(2309,1,.s),(7541,1,.s),(1031000709559,1,.n 3 [(2,1,.s),(3,1,.s),(58237,1,.n 15 [(2,2,.s),(3,1,.s),(23,1,.s)]),(2950589,1,.n 2 [(2,2,.s),(17,1,.s),(43391,1,.n 17 [(2,1,.s),(5,1,.s),(4339,1,.s)])])])])]),
  (134,.n 3 [(2,5,.s),(5,2,.s),(40521869,1,.n 2 [(2,2,.s),(67,1,.s),(151201,1,.n 11 [(2,5,.s),(3,3,.s)])]),(741732797239340623,1,.n 5 [(2,1,.s),(3,1,.s),(3257,1,.s),(37955828330741,1,.n 2 [(2,2,.s),(5,1,.s),(419,1,.s),(12109,1,.n 6 [(2,2,.s),(3,1,.s),(1009,1,.s)])])])]),
  (202,.n 6 [(2,2,.s),(3,2,.s),(2971895992882504715758483,1,.n 3 [(2,1,.s),(3,2,.s),(151,1,.s),(12451,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s)]),(87817267762698349,1,.n 10 [(2,2,.s),(3,2,.s),(7,2,.s),(71,1,.s),(337,1,.s),(35407,1,.n 6 [(2,1,.s),(3,2,.s),(7,1,.s),(281,1,.s)])])])]),
  (164,.n 13 [(2,6,.s),(3,1,.s),(157,1,.s),(100189,1,.n 2 [(2,2,.s),(3,2,.s),(11,2,.s)]),(210811691,1,.n 2 [(2,1,.s),(5,1,.s),(21081169,1,.n 13 [(2,4,.s),(3,3,.s),(48799,1,.n 3 [(2,1,.s),(3,2,.s),(2711,1,.s)])])])]),
  (161,.n 3 [(2,3,.s),(331,1,.s),(751,1,.s),(1678135792539149878211,1,.n 2 [(2,1,.s),(5,1,.s),(167813579253914987821,1,.n 11 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(719,1,.s),(555710905536509,1,.n 2 [(2,2,.s),(613,1,.s),(6287,1,.s),(36048317,1,.n 2 [(2,2,.s),(61,1,.s),(147739,1,.n 7 [(2,1,.s),(3,1,.s),(24623,1,.n 5 [(2,1,.s),(13,1,.s),(947,1,.s)])])])])])])]),
  (201,.n 11 [(2,4,.s),(3,1,.s),(47,1,.s),(1129,1,.s),(1249,1,.s),(1693,1,.s),(25800981178481,1,.n 3 [(2,4,.s),(5,1,.s),(322512264731,1,.n 2 [(2,1,.s),(5,1,.s),(17,1,.s),(233,1,.s),(283,1,.s)])])]),
  (143,.n 3 [(2,3,.s),(13,1,.s),(166942902813624889632635663,1,.n 5 [(2,1,.s),(2791,1,.s),(21067,1,.n 2 [(2,1,.s),(3,1,.s),(3511,1,.s)]),(47381,1,.n 2 [(2,2,.s),(5,1,.s),(23,1,.s)]),(29962028368183,1,.n 3 [(2,1,.s),(3,1,.s),(2551,1,.s),(7873,1,.s)])])]),
  (176,.n 2 [(2,2,.s),(37,1,.s),(43,1,.s),(7890610009,1,.n 11 [(2,3,.s),(3,1,.s),(328775417,1,.n 3 [(2,3,.s),(131,1,.s),(313717,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(2011,1,.s)])])])])
]

private def chunk6 : List (ℕ × PockCert) := [
  (235,.n 3 [(2,4,.s),(29,1,.s),(349,1,.s),(8123,1,.s),(497918087,1,.n 5 [(2,1,.s),(7459,1,.s),(33377,1,.n 5 [(2,5,.s),(7,1,.s)])])]),
  (212,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(702065455897613397029569,1,.n 7 [(2,6,.s),(3,3,.s),(43,1,.s),(9448555338846002867,1,.n 2 [(2,1,.s),(835063519,1,.n 3 [(2,1,.s),(3,1,.s),(71,1,.s),(571,1,.s)]),(5657387207,1,.n 5 [(2,1,.s),(2828693603,1,.n 5 [(2,1,.s),(7,1,.s),(202049543,1,.n 5 [(2,1,.s),(2861,1,.s),(35311,1,.n 11 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s)])])])])])])]),
  (214,.n 22 [(2,4,.s),(3,2,.s),(5,1,.s),(7,1,.s),(13,1,.s),(83,1,.s),(2797,1,.s),(478967,1,.n 5 [(2,1,.s),(71,1,.s),(3373,1,.s)])]),
  (199,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(2711707,1,.n 2 [(2,1,.s),(3,1,.s),(283,1,.s)]),(780443221945727287,1,.n 19 [(2,1,.s),(3,4,.s),(5237,1,.s),(26713,1,.n 10 [(2,3,.s),(3,2,.s),(7,1,.s)])])]),
  (193,.n 10 [(2,3,.s),(3,1,.s),(13,1,.s),(163,1,.s),(2141,1,.s),(4078477225403364241,1,.n 7 [(2,4,.s),(3,2,.s),(5,1,.s),(103,1,.s),(54995647591739,1,.n 6 [(2,1,.s),(7,1,.s),(53,1,.s),(227,1,.s),(326511557,1,.n 2 [(2,2,.s),(7,1,.s),(43,1,.s),(139,1,.s)])])])]),
  (203,.n 2 [(2,2,.s),(57203760559095278483249143,1,.n 3 [(2,1,.s),(3,2,.s),(14086643,1,.n 2 [(2,1,.s),(17,1,.s),(414313,1,.n 15 [(2,3,.s),(3,1,.s),(61,1,.s)])]),(225602842190826833,1,.n 3 [(2,4,.s),(557,1,.s),(10973,1,.n 2 [(2,2,.s),(13,1,.s),(211,1,.s)]),(2306980957,1,.n 5 [(2,2,.s),(3,1,.s),(7,3,.s),(560491,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(17,1,.s)])])])])]),
  (225,.n 5 [(2,3,.s),(3,1,.s),(23,1,.s),(3224983331,1,.n 2 [(2,1,.s),(5,1,.s),(41,1,.s),(877,1,.s)]),(591342028829701,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(107,1,.s),(18421870057,1,.n 10 [(2,3,.s),(3,1,.s),(23,1,.s),(89,1,.s),(374977,1,.n 5 [(2,6,.s),(3,3,.s)])])])]),
  (204,.n 10 [(2,2,.s),(3,2,.s),(5,1,.s),(11,1,.s),(5059,1,.s),(25157249830578589553,1,.n 3 [(2,4,.s),(1184728399,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(53,1,.s),(79,1,.s)])])]),
  (219,.n 31 [(2,6,.s),(3,2,.s),(5,1,.s),(7,1,.s),(13,1,.s),(71,1,.s),(179,1,.s),(11545783,1,.n 6 [(2,1,.s),(3,1,.s),(1924297,1,.n 10 [(2,3,.s),(3,1,.s),(11,1,.s),(37,1,.s)])])]),
  (223,.n 7 [(2,5,.s),(3,2,.s),(5,1,.s),(17,1,.s),(109,1,.s),(14731,1,.n 10 [(2,1,.s),(3,1,.s),(5,1,.s),(491,1,.s)]),(20357,1,.n 2 [(2,2,.s),(7,1,.s),(727,1,.s)])]),
  (216,.n 3 [(2,4,.s),(43,1,.s),(486343992092437119561367,1,.n 3 [(2,1,.s),(3,1,.s),(812691571,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(47,1,.s),(576377,1,.n 3 [(2,3,.s),(72047,1,.n 5 [(2,1,.s),(13,1,.s),(17,1,.s)])])]),(99739353658691,1,.n 6 [(2,1,.s),(5,1,.s),(4493,1,.s),(5431,1,.s)])])]),
  (249,.n 2 [(2,2,.s),(3,2,.s),(1553,1,.s),(816458455631679711946001,1,.n 3 [(2,4,.s),(5,3,.s),(39293,1,.n 2 [(2,2,.s),(11,1,.s),(19,1,.s)]),(10389362680778761,1,.n 31 [(2,3,.s),(3,2,.s),(5,1,.s),(7,1,.s),(17,1,.s),(1861,1,.s),(130314599,1,.n 7 [(2,1,.s),(53,1,.s),(59,1,.s),(67,1,.s)])])])]),
  (195,.n 7 [(2,3,.s),(3,1,.s),(11587,1,.n 2 [(2,1,.s),(3,1,.s),(1931,1,.s)]),(24671,1,.n 11 [(2,1,.s),(5,1,.s),(2467,1,.s)]),(857203,1,.n 3 [(2,1,.s),(3,1,.s),(142867,1,.n 2 [(2,1,.s),(3,2,.s),(7937,1,.s)])])]),
  (186,.n 3 [(2,3,.s),(67,1,.s),(73,1,.s),(83,1,.s),(6899,1,.s),(9409607,1,.n 5 [(2,1,.s),(827,1,.s),(5689,1,.s)])]),
  (168,.n 2 [(2,2,.s),(7,1,.s),(79,1,.s),(163,1,.s),(6257,1,.s),(3680172221198853923,1,.n 2 [(2,1,.s),(134753,1,.n 3 [(2,5,.s),(4211,1,.s)]),(13655251538737,1,.n 5 [(2,4,.s),(3,1,.s),(1949,1,.s),(11897,1,.n 3 [(2,3,.s),(1487,1,.s)])])])]),
  (204,.n 3 [(2,4,.s),(5,2,.s),(13,1,.s),(2089,1,.s),(43324165017429871921,1,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s),(9041,1,.s),(200483,1,.n 2 [(2,1,.s),(59,1,.s),(1699,1,.s)])])]),
  (210,.n 3 [(2,3,.s),(7,1,.s),(36913,1,.n 5 [(2,4,.s),(3,1,.s),(769,1,.s)]),(38342401,1,.n 7 [(2,8,.s),(3,1,.s),(5,2,.s)])]),
  (227,.n 2 [(2,2,.s),(5914333,1,.n 2 [(2,2,.s),(3,2,.s),(41,1,.s),(4007,1,.s)]),(14586883,1,.n 3 [(2,1,.s),(3,1,.s),(107,1,.s),(22721,1,.n 3 [(2,6,.s),(5,1,.s)])])]),
  (196,.n 2 [(2,2,.s),(3,2,.s),(81967,1,.n 5 [(2,1,.s),(3,1,.s),(19,1,.s),(719,1,.s)]),(382383753298059503083,1,.n 2 [(2,1,.s),(3,1,.s),(23,1,.s),(67,1,.s),(41356668104916667,1,.n 2 [(2,1,.s),(3,1,.s),(6892778017486111,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(107,1,.s),(193,1,.s),(11125817987,1,.n 2 [(2,1,.s),(5562908993,1,.n 3 [(2,6,.s),(29,1,.s),(139,1,.s)])])])])])]),
  (238,.n 5 [(2,4,.s),(3,1,.s),(89,1,.s),(1922039262496752239926441,1,.n 13 [(2,3,.s),(3,3,.s),(5,1,.s),(109,1,.s),(127,1,.s),(45997453,1,.n 7 [(2,2,.s),(3,2,.s),(281,1,.s)])])]),
  (215,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(467,1,.s),(662819,1,.n 2 [(2,1,.s),(13,2,.s),(37,1,.s)]),(9533212115407859,1,.n 2 [(2,1,.s),(179,1,.s),(26629084121251,1,.n 2 [(2,1,.s),(3,1,.s),(5,4,.s),(13,1,.s),(37,1,.s),(14763179,1,.n 2 [(2,1,.s),(109,1,.s),(241,1,.s)])])])]),
  (168,.n 7 [(2,5,.s),(3,1,.s),(153601658283548997739281041,1,.n 3 [(2,4,.s),(5,1,.s),(1920020728544362471741013,1,.n 2 [(2,2,.s),(13,1,.s),(16138231,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(537941,1,.n 3 [(2,2,.s),(5,1,.s),(13,1,.s),(2069,1,.s)])]),(2287950615462751,1,.n 6 [(2,1,.s),(3,1,.s),(5,3,.s),(7,1,.s),(409,1,.s),(1065525959,1,.n 7 [(2,1,.s),(7,1,.s),(41,1,.s),(59,1,.s)])])])])]),
  (204,.n 29 [(2,4,.s),(3,3,.s),(19,1,.s),(4523,1,.s),(22343440198556910967,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(149,1,.s),(1922512493422553,1,.n 3 [(2,3,.s),(23,1,.s),(10448437464253,1,.n 2 [(2,2,.s),(3,2,.s),(290234374007,1,.n 5 [(2,1,.s),(13679,1,.n 7 [(2,1,.s),(7,1,.s),(977,1,.s)]),(10608757,1,.n 7 [(2,2,.s),(3,1,.s),(827,1,.s)])])])])])]),
  (196,.n 26 [(2,4,.s),(3,1,.s),(5,1,.s),(281,1,.s),(170231,1,.n 17 [(2,1,.s),(5,1,.s),(29,1,.s),(587,1,.s)]),(149470885317296527,1,.n 3 [(2,1,.s),(3,1,.s),(38543,1,.n 5 [(2,1,.s),(7,1,.s),(2753,1,.s)]),(646338225347,1,.n 2 [(2,1,.s),(11,2,.s),(19,1,.s),(193,1,.s)])])]),
  (188,.n 5 [(2,2,.s),(3,1,.s),(31,2,.s),(12197,1,.n 2 [(2,2,.s),(3049,1,.s)]),(4789951,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(11,1,.s),(2903,1,.s)])]),
  (199,.n 7 [(2,2,.s),(3,2,.s),(5,1,.s),(67,1,.s),(12569,1,.n 3 [(2,3,.s),(1571,1,.s)]),(511300367,1,.n 5 [(2,1,.s),(113,1,.s),(2262391,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(5801,1,.s)])])]),
  (237,.n 10 [(2,4,.s),(3,1,.s),(13,1,.s),(89,1,.s),(126901478212052284520341,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s),(17,1,.s),(273653,1,.n 2 [(2,2,.s),(37,1,.s),(43,2,.s)]),(41330780863949,1,.n 2 [(2,2,.s),(1063,1,.s),(1493,1,.s),(6510593,1,.n 3 [(2,11,.s),(11,1,.s)])])])]),
  (192,.n 3 [(2,3,.s),(188351,1,.n 7 [(2,1,.s),(5,2,.s),(3767,1,.s)]),(26377770541,1,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s),(107,1,.s),(373517,1,.n 2 [(2,2,.s),(11,1,.s),(13,1,.s),(653,1,.s)])])]),
  (221,.n 21 [(2,2,.s),(3,1,.s),(5,2,.s),(45215132477,1,.n 2 [(2,2,.s),(3931,1,.s),(2875549,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(18433,1,.n 5 [(2,11,.s)])])]),(62186644536187,1,.n 5 [(2,1,.s),(3,1,.s),(164821,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(41,1,.s)]),(62883011,1,.n 2 [(2,1,.s),(5,1,.s),(6288301,1,.n 2 [(2,2,.s),(3,3,.s),(5,2,.s)])])])]),
  (219,.n 3 [(2,4,.s),(49151661414003389667414643,1,.n 3 [(2,1,.s),(3,1,.s),(193337,1,.n 3 [(2,3,.s),(11,1,.s),(13,3,.s)]),(832368871,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(9248543,1,.n 5 [(2,1,.s),(883,1,.s),(5237,1,.s)])])])]),
  (203,.n 3 [(2,3,.s),(33487,1,.n 6 [(2,1,.s),(3,1,.s),(5581,1,.s)]),(6474231094131460006493,1,.n 2 [(2,2,.s),(31,1,.s),(113,1,.s),(6067,1,.s),(76157744539523,1,.n 2 [(2,1,.s),(61,1,.s),(73,1,.s),(8551285037,1,.n 3 [(2,2,.s),(7,1,.s),(305403037,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(1339487,1,.n 5 [(2,1,.s),(71,1,.s),(9433,1,.s)])])])])])]),
  (222,.n 10 [(2,4,.s),(3,1,.s),(67,1,.s),(244338581209,1,.n 11 [(2,3,.s),(3,1,.s),(307,1,.s),(33162131,1,.n 2 [(2,1,.s),(5,1,.s),(59,1,.s),(56207,1,.n 5 [(2,1,.s),(157,1,.s)])])])]),
  (225,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(199853,1,.n 3 [(2,2,.s),(17,1,.s),(2939,1,.s)]),(79359233070440113099,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(53,1,.s),(137,1,.s),(23656966224239,1,.n 17 [(2,1,.s),(11828483112119,1,.n 7 [(2,1,.s),(1429,1,.s),(24197,1,.n 2 [(2,2,.s),(23,1,.s),(263,1,.s)])])])])]),
  (202,.n 5 [(2,3,.s),(3,1,.s),(1031,1,.s),(97457889487869828371213,1,.n 2 [(2,2,.s),(11,1,.s),(2214952033815223372073,1,.n 3 [(2,3,.s),(13,1,.s),(17,1,.s),(14009,1,.n 3 [(2,3,.s),(17,1,.s)]),(486539,1,.n 2 [(2,1,.s),(13,1,.s),(18713,1,.n 3 [(2,3,.s),(2339,1,.s)])])])])]),
  (263,.n 3 [(2,5,.s),(3467,1,.s),(1286112668381,1,.n 2 [(2,2,.s),(5,1,.s),(191,1,.s),(233,1,.s),(1444973,1,.n 2 [(2,2,.s),(31,1,.s),(43,1,.s)])])]),
  (214,.n 14 [(2,4,.s),(3,1,.s),(5,1,.s),(1871,1,.s),(421493711,1,.n 7 [(2,1,.s),(5,1,.s),(11,1,.s),(773,1,.s)])]),
  (213,.n 2 [(2,2,.s),(11,1,.s),(13,1,.s),(47,1,.s),(101,1,.s),(351991,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(3911,1,.s)]),(1035479,1,.n 7 [(2,1,.s),(517739,1,.n 2 [(2,1,.s),(13,1,.s),(19913,1,.n 3 [(2,3,.s),(19,1,.s)])])])]),
  (266,.n 5 [(2,4,.s),(3,1,.s),(12644438159325735963370782379,1,.n 2 [(2,1,.s),(3,3,.s),(13,1,.s),(11421530473,1,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(43263373,1,.n 2 [(2,2,.s),(3,1,.s),(3605281,1,.n 17 [(2,5,.s),(3,1,.s),(5,1,.s),(7,1,.s)])])]),(1577023343111443,1,.n 2 [(2,1,.s),(3,1,.s),(593,1,.s),(443233092499,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(10553168869,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(79948249,1,.n 7 [(2,3,.s),(3,1,.s),(3331177,1,.n 5 [(2,3,.s),(3,1,.s),(138799,1,.n 11 [(2,1,.s),(3,2,.s),(11,1,.s),(701,1,.s)])])])])])])])]),
  (221,.n 14 [(2,4,.s),(3,1,.s),(5,2,.s),(1627,1,.s),(2963,1,.s),(218678632509897437,1,.n 2 [(2,2,.s),(431,1,.s),(1619,1,.s),(104147,1,.n 2 [(2,1,.s),(7,1,.s),(43,1,.s)])])]),
  (218,.n 3 [(2,7,.s),(123231463001,1,.n 6 [(2,3,.s),(5,3,.s),(123231463,1,.n 3 [(2,1,.s),(3,1,.s),(47,1,.s),(251,1,.s)])]),(85873113404857,1,.n 5 [(2,3,.s),(3,2,.s),(19,1,.s),(37,1,.s),(1091,1,.s)])]),
  (219,.n 3 [(2,4,.s),(5,1,.s),(751,1,.s),(23512832273988018787481,1,.n 3 [(2,3,.s),(5,1,.s),(722850593,1,.n 3 [(2,5,.s),(19,1,.s),(1188899,1,.n 2 [(2,1,.s),(594449,1,.n 3 [(2,4,.s),(53,1,.s)])])]),(813198207959,1,.n 7 [(2,1,.s),(19,1,.s),(79,1,.s),(270885479,1,.n 7 [(2,1,.s),(135442739,1,.n 2 [(2,1,.s),(173,1,.s),(391453,1,.n 5 [(2,2,.s),(3,1,.s),(32621,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(233,1,.s)])])])])])])]),
  (239,.n 2 [(2,2,.s),(3,2,.s),(11,2,.s),(13,1,.s),(1429,1,.s),(6257,1,.s),(19314873770838577,1,.n 10 [(2,4,.s),(3,1,.s),(7,1,.s),(3152833,1,.n 5 [(2,6,.s),(3,1,.s),(16421,1,.n 2 [(2,2,.s),(5,1,.s),(821,1,.s)])])])]),
  (146,.n 2 [(2,2,.s),(223,1,.s),(47269,1,.n 6 [(2,2,.s),(3,2,.s),(13,1,.s)]),(10897358004374092691287,1,.n 5 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(257115743,1,.n 5 [(2,1,.s),(13,1,.s),(9889067,1,.n 2 [(2,1,.s),(11,1,.s),(67,1,.s),(6709,1,.s)])])])]),
  (49,.n 12 [(2,3,.s),(7,1,.s),(13,1,.s),(23,1,.s),(5633144778139,1,.n 2 [(2,1,.s),(3,1,.s),(127,1,.s),(7392578449,1,.n 17 [(2,4,.s),(3,1,.s),(223,1,.s),(443,1,.s)])])]),
  (189,.n 17 [(2,4,.s),(3,1,.s),(37,1,.s),(1621,1,.s),(1545983,1,.n 5 [(2,1,.s),(772991,1,.n 7 [(2,1,.s),(5,1,.s),(17,1,.s),(4547,1,.s)])]),(3901476022658821,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(443,1,.s),(11149,1,.n 10 [(2,2,.s),(3,1,.s),(929,1,.s)])])]),
  (223,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(109,1,.s),(353,1,.s),(177347,1,.n 2 [(2,1,.s),(13,1,.s),(19,1,.s)]),(1512418440582827,1,.n 2 [(2,1,.s),(7,2,.s),(3793,1,.s),(4068769109,1,.n 2 [(2,2,.s),(283,1,.s),(3594319,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(13,1,.s),(29,1,.s)])])])]),
  (235,.n 3 [(2,4,.s),(13,1,.s),(181,1,.s),(32355397,1,.n 2 [(2,2,.s),(3,3,.s),(41,1,.s),(7307,1,.s)]),(4534592425206931,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(43,1,.s),(277,1,.s),(4230069707,1,.n 2 [(2,1,.s),(2115034853,1,.n 2 [(2,2,.s),(7,1,.s),(75536959,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(131,1,.s),(13729,1,.n 23 [(2,5,.s),(3,1,.s),(11,1,.s)])])])])])]),
  (240,.n 7 [(2,2,.s),(3,1,.s),(191,1,.s),(293,1,.s),(17158261530409432263923,1,.n 5 [(2,1,.s),(7,2,.s),(13,1,.s),(28087,1,.n 3 [(2,1,.s),(3,1,.s),(31,1,.s)]),(9098963,1,.n 2 [(2,1,.s),(373,1,.s),(12197,1,.n 2 [(2,2,.s),(3049,1,.s)])])])]),
  (194,.n 17 [(2,3,.s),(3,1,.s),(10613,1,.n 2 [(2,2,.s),(7,1,.s),(379,1,.s)]),(23789,1,.n 2 [(2,2,.s),(19,1,.s),(313,1,.s)]),(2641669231605501661,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(55387583,1,.n 5 [(2,1,.s),(73,1,.s),(97,1,.s)])])]),
  (221,.n 5 [(2,2,.s),(3,2,.s),(13,1,.s),(3889,1,.s),(1312970374085904627593,1,.n 3 [(2,3,.s),(23,1,.s),(61,1,.s),(457,1,.s),(2833,1,.s),(22469,1,.n 2 [(2,2,.s),(41,1,.s)])])]),
  (251,.n 7 [(2,5,.s),(3,3,.s),(5,1,.s),(14421831870128306391919939,1,.n 2 [(2,1,.s),(3,1,.s),(17,1,.s),(31,1,.s),(199,1,.s),(22919518322364997651,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(53,1,.s),(496631,1,.n 7 [(2,1,.s),(5,1,.s),(49663,1,.n 3 [(2,1,.s),(3,2,.s),(31,1,.s)])]),(5805030857,1,.n 5 [(2,3,.s),(137,1,.s),(293,1,.s)])])])]),
  (220,.n 13 [(2,4,.s),(3,1,.s),(367,1,.s),(25011499,1,.n 2 [(2,1,.s),(3,1,.s),(4168583,1,.n 10 [(2,1,.s),(11,1,.s),(89,1,.s),(2129,1,.s)])]),(6447443692256183,1,.n 7 [(2,1,.s),(7,1,.s),(11,1,.s),(29,1,.s),(1443673016627,1,.n 2 [(2,1,.s),(712951,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(7,2,.s)])])])]),
  (226,.n 2 [(2,2,.s),(3,2,.s),(1075759,1,.n 11 [(2,1,.s),(3,1,.s),(41,1,.s),(4373,1,.s)]),(1339147,1,.n 2 [(2,1,.s),(3,3,.s),(24799,1,.n 6 [(2,1,.s),(3,1,.s),(4133,1,.s)])]),(53418505965017,1,.n 3 [(2,3,.s),(10321,1,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s)]),(646963787,1,.n 5 [(2,1,.s),(7,1,.s),(71,1,.s),(650869,1,.n 6 [(2,2,.s),(3,1,.s),(73,1,.s)])])])]),
  (211,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(38907143639107683871608227,1,.n 2 [(2,1,.s),(11,1,.s),(1803757091,1,.n 2 [(2,1,.s),(5,1,.s),(3889,1,.s),(46381,1,.n 7 [(2,2,.s),(3,1,.s),(5,1,.s),(773,1,.s)])]),(980457145740113,1,.n 3 [(2,4,.s),(47,1,.s),(83,1,.s),(15708426457,1,.n 5 [(2,3,.s),(3,1,.s),(654517769,1,.n 3 [(2,3,.s),(41,1,.s),(1995481,1,.n 7 [(2,3,.s),(3,2,.s),(5,1,.s),(23,1,.s)])])])])])]),
  (192,.n 3 [(2,3,.s),(7,3,.s),(1049,1,.s),(10656293784437874467737,1,.n 5 [(2,3,.s),(3,2,.s),(29,1,.s),(53,1,.s),(109,1,.s),(883432400419111,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(410629,1,.n 6 [(2,2,.s),(3,1,.s),(19,1,.s),(1801,1,.s)]),(71713753,1,.n 7 [(2,3,.s),(3,1,.s),(11,1,.s),(17,1,.s),(19,1,.s)])])])]),
  (239,.n 7 [(2,7,.s),(3,2,.s),(5,1,.s),(11,1,.s),(10103,1,.n 5 [(2,1,.s),(5051,1,.s)]),(427659989,1,.n 2 [(2,2,.s),(7,1,.s),(73,1,.s),(209227,1,.n 3 [(2,1,.s),(3,1,.s),(34871,1,.n 7 [(2,1,.s),(5,1,.s),(11,1,.s),(317,1,.s)])])])]),
  (159,.n 13 [(2,3,.s),(3,4,.s),(1719217,1,.n 5 [(2,4,.s),(3,2,.s),(11939,1,.n 2 [(2,1,.s),(47,1,.s),(127,1,.s)])]),(203903353,1,.n 5 [(2,3,.s),(3,3,.s),(241,1,.s)])]),
  (214,.n 13 [(2,4,.s),(3,1,.s),(1018999,1,.n 7 [(2,1,.s),(3,2,.s),(56611,1,.n 26 [(2,1,.s),(3,2,.s),(5,1,.s),(17,1,.s)])]),(1107409021,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(613,1,.s)])]),
  (237,.n 3 [(2,5,.s),(28619,1,.n 2 [(2,1,.s),(41,1,.s),(349,1,.s)]),(198701,1,.n 2 [(2,2,.s),(5,2,.s),(1987,1,.s)]),(44028612810498287,1,.n 5 [(2,1,.s),(22014306405249143,1,.n 5 [(2,1,.s),(101,1,.s),(17027,1,.n 2 [(2,1,.s),(8513,1,.s)]),(71389,1,.n 11 [(2,2,.s),(3,3,.s),(661,1,.s)])])])]),
  (225,.n 10 [(2,3,.s),(3,2,.s),(13,1,.s),(18826460011,1,.n 3 [(2,1,.s),(3,2,.s),(5,1,.s),(209182889,1,.n 3 [(2,3,.s),(113,1,.s),(149,1,.s)])]),(232144556875327,1,.n 3 [(2,1,.s),(3,4,.s),(61,1,.s),(937,1,.s),(25071139,1,.n 2 [(2,1,.s),(3,2,.s),(29,1,.s),(48029,1,.n 2 [(2,2,.s),(12007,1,.n 13 [(2,1,.s),(3,2,.s),(23,1,.s)])])])])]),
  (233,.n 3 [(2,4,.s),(5,1,.s),(11,1,.s),(257,1,.s),(23900984507423070317489,1,.n 3 [(2,4,.s),(79,1,.s),(3781201057,1,.n 5 [(2,5,.s),(3,1,.s),(41,2,.s)])])]),
  (219,.n 2 [(2,2,.s),(7,1,.s),(17,1,.s),(2089,1,.s),(6386938484094085702907,1,.n 2 [(2,1,.s),(11,1,.s),(1663,1,.s),(110010517,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(67,1,.s)])])]),
  (216,.n 2 [(2,2,.s),(7,1,.s),(137,1,.s),(2225247191001742356525191,1,.n 11 [(2,1,.s),(5,1,.s),(37,1,.s),(269,1,.s),(22357552406327161223,1,.n 5 [(2,1,.s),(197,1,.s),(18424871,1,.n 11 [(2,1,.s),(5,1,.s),(19,1,.s),(96973,1,.n 2 [(2,2,.s),(3,1,.s),(8081,1,.s)])])])])]),
  (173,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(101,1,.s),(4261,1,.s),(11783,1,.n 5 [(2,1,.s),(43,1,.s),(137,1,.s)]),(26987,1,.n 2 [(2,1,.s),(103,1,.s)])]),
  (239,.n 7 [(2,6,.s),(3,3,.s),(5,1,.s),(151,1,.s),(8447176509857832904973,1,.n 2 [(2,2,.s),(1979,1,.s),(1067101630856219417,1,.n 3 [(2,3,.s),(23,1,.s),(139,1,.s),(14207,1,.n 5 [(2,1,.s),(7103,1,.s)]),(2936775713,1,.n 3 [(2,5,.s),(13,1,.s),(29,1,.s),(243433,1,.n 5 [(2,3,.s),(3,3,.s),(7,2,.s)])])])])]),
  (165,.n 2 [(2,2,.s),(73,1,.s),(199,1,.s),(3821,1,.s),(706297,1,.n 10 [(2,3,.s),(3,1,.s),(29429,1,.n 2 [(2,2,.s),(7,1,.s),(1051,1,.s)])]),(25149211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(563,1,.s)])]),
  (242,.n 5 [(2,2,.s),(3,2,.s),(7,1,.s),(11,1,.s),(6945990901,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(17,1,.s),(1361959,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(19,1,.s)])]),(866040273148543,1,.n 10 [(2,1,.s),(3,1,.s),(17,1,.s),(19,1,.s),(446873205959,1,.n 11 [(2,1,.s),(17,1,.s),(967,1,.s),(13591861,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(226531,1,.n 7 [(2,1,.s),(3,3,.s),(5,1,.s),(839,1,.s)])])])])]),
  (226,.n 71 [(2,4,.s),(3,1,.s),(5,1,.s),(13,1,.s),(17,1,.s),(31,1,.s),(353,1,.s),(499,1,.s),(58393,1,.n 5 [(2,3,.s),(3,2,.s),(811,1,.s)])]),
  (254,.n 11 [(2,5,.s),(3,1,.s),(167,1,.s),(40879,1,.n 6 [(2,1,.s),(3,3,.s),(757,1,.s)]),(32193517,1,.n 2 [(2,2,.s),(3,1,.s),(2682793,1,.n 5 [(2,3,.s),(3,2,.s),(7,1,.s),(5323,1,.s)])])]),
  (166,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(1081335131,1,.n 2 [(2,1,.s),(5,1,.s),(73,1,.s),(1481281,1,.n 11 [(2,6,.s),(3,1,.s),(5,1,.s),(1543,1,.s)])]),(4366932981190836547,1,.n 5 [(2,1,.s),(3,1,.s),(7,1,.s),(542683,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(59,1,.s)]),(191593609511,1,.n 26 [(2,1,.s),(5,1,.s),(29,1,.s),(3529,1,.s)])])]),
  (210,.n 3 [(2,3,.s),(13,1,.s),(377851,1,.n 10 [(2,1,.s),(3,1,.s),(5,2,.s),(11,1,.s)]),(665836381347815119997,1,.n 2 [(2,2,.s),(503,1,.s),(2909,1,.s),(24923,1,.n 2 [(2,1,.s),(17,1,.s),(733,1,.s)])])]),
  (221,.n 5 [(2,4,.s),(3,2,.s),(336446933,1,.n 2 [(2,2,.s),(17,1,.s),(67,1,.s),(73847,1,.n 5 [(2,1,.s),(36923,1,.n 2 [(2,1,.s),(18461,1,.n 2 [(2,2,.s),(5,1,.s),(13,1,.s)])])])]),(249046062305923243,1,.n 2 [(2,1,.s),(3,2,.s),(25915957,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(17,1,.s),(11549,1,.n 2 [(2,2,.s),(2887,1,.s)])]),(533875417,1,.n 5 [(2,3,.s),(3,1,.s),(61,1,.s),(364669,1,.n 2 [(2,2,.s),(3,1,.s),(30389,1,.n 2 [(2,2,.s),(71,1,.s)])])])])]),
  (233,.n 19 [(2,4,.s),(3,1,.s),(5,1,.s),(211,1,.s),(5624401,1,.n 7 [(2,4,.s),(3,1,.s),(5,2,.s),(43,1,.s)]),(29323125984244291,1,.n 10 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s),(88857957528013,1,.n 2 [(2,2,.s),(3,1,.s),(37,1,.s),(587,1,.s),(340937879,1,.n 7 [(2,1,.s),(23,1,.s),(41,1,.s),(180773,1,.n 2 [(2,2,.s),(43,1,.s),(1051,1,.s)])])])])]),
  (237,.n 2 [(2,2,.s),(3,1,.s),(73,1,.s),(12111400671950375322282131,1,.n 2 [(2,1,.s),(5,1,.s),(2399,1,.s),(504852049685301180587,1,.n 2 [(2,1,.s),(1009,1,.s),(113557,1,.n 5 [(2,2,.s),(3,1,.s),(9463,1,.s)]),(2203073828561,1,.n 6 [(2,4,.s),(5,1,.s),(11,1,.s),(433,1,.s),(1327,1,.s)])])])]),
  (235,.n 26 [(2,4,.s),(3,1,.s),(5,1,.s),(7,3,.s),(2107694489,1,.n 3 [(2,3,.s),(3761,1,.s),(70051,1,.n 7 [(2,1,.s),(3,1,.s),(5,2,.s),(467,1,.s)])])]),
  (212,.n 2 [(2,2,.s),(3,1,.s),(2781315306350990056137269893,1,.n 2 [(2,2,.s),(3,1,.s),(7,2,.s),(40576099,1,.n 2 [(2,1,.s),(3,1,.s),(347,1,.s),(19489,1,.n 19 [(2,5,.s),(3,1,.s),(7,1,.s)])]),(116574244163429641,1,.n 19 [(2,3,.s),(3,1,.s),(5,1,.s),(7,1,.s),(479317,1,.n 2 [(2,2,.s),(3,1,.s),(59,1,.s)])])])]),
  (196,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s),(31,1,.s),(43,1,.s),(563,1,.s),(59614579,1,.n 2 [(2,1,.s),(3,2,.s),(3311921,1,.n 3 [(2,4,.s),(5,1,.s),(41399,1,.n 7 [(2,1,.s),(7,1,.s),(2957,1,.s)])])])]),
  (201,.n 3 [(2,4,.s),(7,1,.s),(19,1,.s),(14143,1,.n 3 [(2,1,.s),(3,1,.s),(2357,1,.s)]),(3141857096781351009283,1,.n 2 [(2,1,.s),(3,2,.s),(13,1,.s),(3186263,1,.n 5 [(2,1,.s),(19,1,.s),(191,1,.s)]),(4213945844971,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(2207,1,.s),(63645157,1,.n 2 [(2,2,.s),(3,3,.s),(53,1,.s),(11119,1,.n 3 [(2,1,.s),(3,1,.s),(17,1,.s),(109,1,.s)])])])])]),
  (189,.n 11 [(2,5,.s),(3,3,.s),(79,1,.s),(63132382109,1,.n 2 [(2,2,.s),(9511,1,.s),(1659457,1,.n 5 [(2,6,.s),(3,2,.s),(43,1,.s)])])]),
  (188,.n 3 [(2,2,.s),(5,1,.s),(20483,1,.n 5 [(2,1,.s),(7,2,.s),(11,1,.s)]),(670597,1,.n 2 [(2,2,.s),(3,1,.s),(29,1,.s),(41,1,.s)]),(1129743944319337297,1,.n 5 [(2,4,.s),(3,1,.s),(71,1,.s),(1949,1,.s),(170086011413,1,.n 2 [(2,2,.s),(1783,1,.s),(23848291,1,.n 2 [(2,1,.s),(3,3,.s),(5,1,.s),(88327,1,.n 5 [(2,1,.s),(3,2,.s),(7,1,.s),(701,1,.s)])])])])]),
  (216,.n 3 [(2,4,.s),(331,1,.s),(541,1,.s),(641,1,.s),(162370939,1,.n 2 [(2,1,.s),(3,1,.s),(23,1,.s),(1176601,1,.n 11 [(2,3,.s),(3,1,.s),(5,2,.s),(37,1,.s)])])]),
  (240,.n 7 [(2,3,.s),(3,1,.s),(13,1,.s),(79,1,.s),(948749,1,.n 2 [(2,2,.s),(113,1,.s),(2099,1,.s)]),(714346319058825769,1,.n 17 [(2,3,.s),(3,1,.s),(7,1,.s),(853,1,.s),(4984831679917,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(37763876363,1,.n 2 [(2,1,.s),(18881938181,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(19,1,.s),(31,1,.s),(228983,1,.n 5 [(2,1,.s),(13,1,.s),(8807,1,.s)])])])])])]),
  (234,.n 3 [(2,3,.s),(7,1,.s),(13,1,.s),(1103,1,.s),(633724111,1,.n 11 [(2,1,.s),(3,2,.s),(5,1,.s),(43,1,.s),(163753,1,.n 5 [(2,3,.s),(3,1,.s),(6823,1,.s)])])]),
  (172,.n 3 [(2,3,.s),(7,1,.s),(463,1,.s),(567569,1,.n 3 [(2,4,.s),(19,1,.s),(1867,1,.s)]),(100183647952364198281,1,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(67,1,.s),(2053,1,.s),(6069485012369,1,.n 3 [(2,4,.s),(421,1,.s),(17027,1,.n 2 [(2,1,.s),(8513,1,.s)])])])]),
  (195,.n 5 [(2,3,.s),(3,2,.s),(6043,1,.s),(609390510800572902182597,1,.n 2 [(2,2,.s),(59,1,.s),(97,1,.s),(1021,1,.s),(26072712030436703,1,.n 5 [(2,1,.s),(43,1,.s),(25183,1,.n 5 [(2,1,.s),(3,2,.s),(1399,1,.s)]),(31013,1,.n 2 [(2,2,.s),(7753,1,.s)])])])]),
  (234,.n 3 [(2,3,.s),(3373,1,.s),(270859,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(6449,1,.s)]),(2306205593558758343,1,.n 5 [(2,1,.s),(11,1,.s),(3164071,1,.n 11 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(13,1,.s)]),(33130586191,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(163,1,.s),(521167,1,.n 3 [(2,1,.s),(3,1,.s),(86861,1,.n 2 [(2,2,.s),(5,1,.s),(43,1,.s)])])])])]),
  (222,.n 61 [(2,4,.s),(3,1,.s),(37,1,.s),(20654696355778326735266621,1,.n 3 [(2,2,.s),(5,1,.s),(13,2,.s),(89,1,.s),(9467,1,.s),(11635709,1,.n 2 [(2,2,.s),(7,1,.s),(149,1,.s)])])]),
  (195,.n 7 [(2,3,.s),(3,2,.s),(43,1,.s),(3221,1,.s),(990809,1,.n 3 [(2,3,.s),(7,1,.s),(13,1,.s),(1361,1,.s)]),(33980965023878987,1,.n 2 [(2,1,.s),(23,1,.s),(6133,1,.s),(16273,1,.n 7 [(2,4,.s),(3,2,.s)])])]),
  (211,.n 2 [(2,2,.s),(3,2,.s),(17,1,.s),(1701560879,1,.n 7 [(2,1,.s),(850780439,1,.n 11 [(2,1,.s),(173,1,.s),(2458903,1,.n 3 [(2,1,.s),(3,1,.s),(409817,1,.n 3 [(2,3,.s),(11,1,.s),(4657,1,.s)])])])]),(98424341367249059,1,.n 2 [(2,1,.s),(7,2,.s),(7841,1,.s),(128086980481,1,.n 7 [(2,7,.s),(3,3,.s),(5,1,.s),(31,1,.s)])])]),
  (210,.n 3 [(2,3,.s),(397,1,.s),(1956226501,1,.n 10 [(2,2,.s),(3,2,.s),(5,3,.s),(434717,1,.n 2 [(2,2,.s),(191,1,.s)])]),(19341534061326773,1,.n 2 [(2,2,.s),(41,1,.s),(173,1,.s),(17623,1,.n 3 [(2,1,.s),(3,2,.s),(11,1,.s)])])]),
  (279,.n 3 [(2,3,.s),(5,2,.s),(13,1,.s),(37,1,.s),(89,1,.s),(270034507,1,.n 3 [(2,1,.s),(3,3,.s),(7,1,.s),(714377,1,.n 3 [(2,3,.s),(13,1,.s),(6869,1,.s)])])]),
  (222,.n 13 [(2,5,.s),(3,1,.s),(5,1,.s),(7,1,.s),(236601577,1,.n 29 [(2,3,.s),(3,2,.s),(3286133,1,.n 2 [(2,2,.s),(109,1,.s),(7537,1,.s)])]),(68657757188892161,1,.n 6 [(2,9,.s),(5,1,.s),(23,1,.s),(137,1,.s),(277,1,.s)])]),
  (244,.n 3 [(2,3,.s),(333097,1,.n 5 [(2,3,.s),(3,1,.s),(13879,1,.n 6 [(2,1,.s),(3,3,.s),(257,1,.s)])]),(11548467470940818565233,1,.n 3 [(2,4,.s),(297359,1,.n 17 [(2,1,.s),(157,1,.s),(947,1,.s)]),(8241143,1,.n 5 [(2,1,.s),(7,1,.s),(13,1,.s),(45281,1,.n 3 [(2,5,.s),(5,1,.s),(283,1,.s)])])])]),
  (235,.n 3 [(2,4,.s),(5,1,.s),(23,1,.s),(2441,1,.s),(47221,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(787,1,.s)]),(913027,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(8009,1,.s)])]),
  (261,.n 3 [(2,4,.s),(5,1,.s),(7,2,.s),(2111,1,.s),(105997,1,.n 5 [(2,2,.s),(3,1,.s),(11,2,.s)]),(28820369,1,.n 3 [(2,4,.s),(1801273,1,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(6823,1,.s)])])]),
  (266,.n 29 [(2,5,.s),(3,1,.s),(13,1,.s),(487933023969302770858144381,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(127,1,.s),(211,1,.s),(321821,1,.n 2 [(2,2,.s),(5,1,.s),(16091,1,.n 6 [(2,1,.s),(5,1,.s),(1609,1,.s)])]),(942992863659929,1,.n 3 [(2,3,.s),(17,1,.s),(181,1,.s),(643,1,.s),(59577181,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(13,1,.s),(17,1,.s)])])])]),
  (220,.n 5 [(2,4,.s),(3,1,.s),(41,1,.s),(503,1,.s),(911227,1,.n 3 [(2,1,.s),(3,1,.s),(151871,1,.n 11 [(2,1,.s),(5,1,.s),(15187,1,.n 2 [(2,1,.s),(3,1,.s),(2531,1,.s)])])]),(50545193,1,.n 3 [(2,3,.s),(6318149,1,.n 2 [(2,2,.s),(71,1,.s),(22247,1,.n 5 [(2,1,.s),(7,2,.s),(227,1,.s)])])])]),
  (234,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(17,1,.s),(41,1,.s),(1663,1,.s),(10093,1,.n 2 [(2,2,.s),(3,1,.s),(29,2,.s)]),(17851625482542109,1,.n 7 [(2,2,.s),(3,1,.s),(17,1,.s),(29,1,.s),(199,1,.s),(271,1,.s)])]),
  (192,.n 3 [(2,3,.s),(59,1,.s),(919,1,.s),(7079,1,.s),(668715809,1,.n 3 [(2,5,.s),(17,1,.s),(1229257,1,.n 11 [(2,3,.s),(3,4,.s),(7,1,.s)])])]),
  (194,.n 3 [(2,3,.s),(5243869,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(20809,1,.n 7 [(2,3,.s),(3,2,.s),(17,2,.s)])]),(12777529,1,.n 11 [(2,3,.s),(3,1,.s),(359,1,.s)]),(1728764427586571,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(115771,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(17,1,.s)]),(135751097,1,.n 3 [(2,3,.s),(13,1,.s),(691,1,.s)])])])
]

private def chunk7 : List (ℕ × PockCert) := [
  (238,.n 5 [(2,5,.s),(3,1,.s),(1340668971809,1,.n 3 [(2,5,.s),(19,1,.s),(23,1,.s),(59,1,.s),(1624943,1,.n 5 [(2,1,.s),(11,1,.s),(233,1,.s)])]),(301843599930703,1,.n 3 [(2,1,.s),(3,3,.s),(54367,1,.n 5 [(2,1,.s),(3,1,.s),(13,1,.s),(17,1,.s)]),(102814139,1,.n 2 [(2,1,.s),(7,1,.s),(1093,1,.s)])])]),
  (272,.n 3 [(2,3,.s),(11,1,.s),(29,1,.s),(67,1,.s),(8693542008907747198276907,1,.n 2 [(2,1,.s),(241,1,.s),(657089,1,.n 3 [(2,6,.s),(10267,1,.n 2 [(2,1,.s),(3,1,.s),(29,1,.s)])]),(5721409,1,.n 13 [(2,6,.s),(3,3,.s),(7,1,.s)])])]),
  (229,.n 3 [(2,6,.s),(11,1,.s),(197,1,.s),(47161,1,.n 17 [(2,3,.s),(3,2,.s),(5,1,.s)]),(11669132565744210061,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(82129,1,.n 13 [(2,4,.s),(3,1,.s),(29,1,.s)]),(338292795067,1,.n 3 [(2,1,.s),(3,1,.s),(2657,1,.s),(21220223,1,.n 5 [(2,1,.s),(1213,1,.s),(8747,1,.s)])])])]),
  (235,.n 5 [(2,9,.s),(3,1,.s),(7,2,.s),(489481666889,1,.n 3 [(2,3,.s),(733,1,.s),(953,1,.s)])]),
  (189,.n 6 [(2,2,.s),(3,1,.s),(41,1,.s),(43,1,.s),(149,1,.s),(48853465907,1,.n 2 [(2,1,.s),(7,1,.s),(43499,1,.n 2 [(2,1,.s),(7,1,.s),(13,1,.s),(239,1,.s)])])]),
  (232,.n 5 [(2,3,.s),(3,1,.s),(7573,1,.s),(426557397115784447919191,1,.n 7 [(2,1,.s),(5,1,.s),(277,1,.s),(349,2,.s),(353,1,.s),(853,1,.s)])]),
  (254,.n 3 [(2,4,.s),(5,1,.s),(385223,1,.n 5 [(2,1,.s),(192611,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(17,1,.s)])]),(3638014442724125663443,1,.n 5 [(2,1,.s),(3,3,.s),(67370637828224549323,1,.n 5 [(2,1,.s),(3,3,.s),(7,1,.s),(17,2,.s),(37,1,.s),(443,1,.s),(37624918351,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(7703,1,.s)])])])]),
  (261,.n 2 [(2,2,.s),(7,1,.s),(443,1,.s),(2222342941961,1,.n 6 [(2,3,.s),(5,1,.s),(29,1,.s),(19759,1,.n 3 [(2,1,.s),(3,1,.s),(37,1,.s)])])]),
  (276,.n 57 [(2,3,.s),(3,1,.s),(5,1,.s),(7,1,.s),(13,1,.s),(109,1,.s),(353,1,.s),(6386312076875962310221,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(29,1,.s),(43,1,.s),(85355681326863971,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(43,1,.s),(18045598589189,1,.n 2 [(2,2,.s),(17,1,.s),(265376449841,1,.n 3 [(2,4,.s),(5,1,.s),(31,1,.s),(107006633,1,.n 3 [(2,3,.s),(19,1,.s),(703991,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(89,1,.s)])])])])])])]),
  (215,.n 3 [(2,5,.s),(2003,1,.s),(6543357439,1,.n 3 [(2,1,.s),(3,1,.s),(1090559573,1,.n 2 [(2,2,.s),(16103,1,.n 5 [(2,1,.s),(83,1,.s)])])]),(937106409880273,1,.n 5 [(2,4,.s),(3,1,.s),(1453,1,.s),(1997,1,.s)])]),
  (244,.n 3 [(2,3,.s),(5,1,.s),(7,1,.s),(71,1,.s),(3187213296160942747928237,1,.n 2 [(2,2,.s),(7,1,.s),(57221,1,.n 2 [(2,2,.s),(5,1,.s),(2861,1,.s)]),(2155613,1,.n 2 [(2,2,.s),(139,1,.s),(3877,1,.s)])])]),
  (239,.n 26 [(2,7,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(1291001,1,.n 6 [(2,3,.s),(5,3,.s),(1291,1,.s)]),(409860333937339421,1,.n 2 [(2,2,.s),(5,1,.s),(89,1,.s),(5217991,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(173933,1,.n 2 [(2,2,.s),(11,1,.s),(59,1,.s)])])])]),
  (242,.n 2 [(2,2,.s),(3,2,.s),(7,2,.s),(1233116996291,1,.n 10 [(2,1,.s),(5,1,.s),(335417,1,.n 3 [(2,3,.s),(41927,1,.n 5 [(2,1,.s),(20963,1,.n 2 [(2,1,.s),(47,1,.s),(223,1,.s)])])])])]),
  (270,.n 5 [(2,3,.s),(3,1,.s),(46224872155773651073909513903,1,.n 3 [(2,1,.s),(3,1,.s),(103,1,.s),(443,1,.s),(577,1,.s),(402371,1,.n 2 [(2,1,.s),(5,1,.s),(40237,1,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(479,1,.s)])]),(1943743,1,.n 3 [(2,1,.s),(3,1,.s),(323957,1,.n 2 [(2,2,.s),(80989,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(397,1,.s)])])])])]),
  (166,.n 3 [(2,3,.s),(2011,1,.s),(8513,1,.s),(3951427,1,.n 3 [(2,1,.s),(3,1,.s),(197,1,.s),(3343,1,.s)]),(45136124622623317,1,.n 5 [(2,2,.s),(3,1,.s),(83,1,.s),(404009,1,.n 3 [(2,3,.s),(11,1,.s),(4591,1,.s)])])]),
  (235,.n 3 [(2,4,.s),(5,1,.s),(857,1,.s),(28967723711,1,.n 17 [(2,1,.s),(5,1,.s),(139,1,.s),(1657,1,.s)])]),
  (229,.n 6 [(2,2,.s),(3,2,.s),(6343959151751146852744023473,1,.n 3 [(2,4,.s),(7,1,.s),(46678952941,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(9631,1,.s)]),(1213448221470241,1,.n 17 [(2,5,.s),(3,3,.s),(5,1,.s),(7,2,.s),(41,1,.s),(139816223,1,.n 5 [(2,1,.s),(7,1,.s),(13,1,.s),(768221,1,.n 2 [(2,2,.s),(5,1,.s),(71,1,.s)])])])])]),
  (219,.n 7 [(2,4,.s),(3,2,.s),(5,2,.s),(373,1,.s),(37651492079,1,.n 11 [(2,1,.s),(37,1,.s),(508803947,1,.n 2 [(2,1,.s),(7,2,.s),(37,1,.s),(140321,1,.n 6 [(2,5,.s),(5,1,.s),(877,1,.s)])])])]),
  (192,.n 3 [(2,3,.s),(853637,1,.n 2 [(2,2,.s),(7,1,.s),(43,1,.s)]),(9947009,1,.n 3 [(2,7,.s),(77711,1,.n 14 [(2,1,.s),(5,1,.s),(19,1,.s),(409,1,.s)])]),(68513309393678843,1,.n 2 [(2,1,.s),(7,1,.s),(11,1,.s),(1103,1,.s),(1213,1,.s),(332520107,1,.n 2 [(2,1,.s),(59,1,.s),(2817967,1,.n 3 [(2,1,.s),(3,1,.s),(19,2,.s)])])])]),
  (251,.n 5 [(2,4,.s),(3,2,.s),(9403,1,.s),(124991,1,.n 11 [(2,1,.s),(5,1,.s),(29,1,.s),(431,1,.s)]),(3789073,1,.n 5 [(2,4,.s),(3,3,.s),(7,2,.s)])]),
  (304,.n 11 [(2,4,.s),(3,2,.s),(5,1,.s),(797,1,.s),(971,1,.s),(5929493,1,.n 2 [(2,2,.s),(23,1,.s),(64451,1,.n 2 [(2,1,.s),(5,2,.s),(1289,1,.s)])]),(11352611,1,.n 6 [(2,1,.s),(5,1,.s),(1135261,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(7,1,.s)])])]),
  (222,.n 5 [(2,5,.s),(3,1,.s),(67,1,.s),(90412743344636976711444233,1,.n 3 [(2,3,.s),(37,1,.s),(107,1,.s),(2854658478928927024231,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(95155282630964234141,1,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(11,1,.s),(185732321,1,.n 3 [(2,5,.s),(5,1,.s),(89,1,.s)])])])])]),
  (242,.n 3 [(2,3,.s),(5,1,.s),(11,1,.s),(22273,1,.n 5 [(2,8,.s)]),(14833999415500446279689,1,.n 3 [(2,3,.s),(131,1,.s),(14154579594943173931,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(5821,1,.s),(2224513,1,.n 5 [(2,7,.s),(3,2,.s),(1931,1,.s)])])])]),
  (259,.n 14 [(2,3,.s),(3,1,.s),(5,2,.s),(412064571876401958273446737,1,.n 5 [(2,4,.s),(3,1,.s),(7,1,.s),(52673,1,.n 3 [(2,6,.s),(823,1,.s)]),(23282946754391309537,1,.n 3 [(2,5,.s),(1165223,1,.n 5 [(2,1,.s),(61,1,.s),(9551,1,.s)]),(624423038401,1,.n 13 [(2,6,.s),(3,4,.s),(5,2,.s),(7,1,.s)])])])]),
  (254,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(21601,1,.n 7 [(2,5,.s),(3,3,.s)]),(343589,1,.n 3 [(2,2,.s),(7,2,.s),(1753,1,.s)]),(128351243,1,.n 2 [(2,1,.s),(64175621,1,.n 2 [(2,2,.s),(5,1,.s),(3208781,1,.n 2 [(2,2,.s),(5,1,.s),(83,1,.s),(1933,1,.s)])])])]),
  (281,.n 5 [(2,4,.s),(3,3,.s),(7,1,.s),(3769591341647,1,.n 5 [(2,1,.s),(13,1,.s),(43,1,.s),(67,1,.s),(1061,1,.s)])]),
  (257,.n 13 [(2,3,.s),(3,1,.s),(7,1,.s),(6536077,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(109,1,.s)]),(191029580103461324593,1,.n 10 [(2,4,.s),(3,1,.s),(219977,1,.n 3 [(2,3,.s),(31,1,.s),(887,1,.s)]),(18091813775177,1,.n 3 [(2,3,.s),(2261476721897,1,.n 3 [(2,3,.s),(7,1,.s),(40383512891,1,.n 6 [(2,1,.s),(5,1,.s),(7,1,.s),(907,1,.s),(636061,1,.n 7 [(2,2,.s),(3,1,.s),(5,1,.s),(10601,1,.n 3 [(2,3,.s),(5,2,.s)])])])])])])]),
  (214,.n 11 [(2,4,.s),(3,1,.s),(35838841942088606961905777681,1,.n 3 [(2,4,.s),(5,1,.s),(191,1,.s),(1801237,1,.n 2 [(2,2,.s),(3,1,.s),(367,1,.s)]),(1302146219009252263,1,.n 3 [(2,1,.s),(3,1,.s),(36866371,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(17,1,.s),(72287,1,.n 5 [(2,1,.s),(47,1,.s),(769,1,.s)])]),(5886784187,1,.n 2 [(2,1,.s),(2943392093,1,.n 2 [(2,2,.s),(31,1,.s),(23737033,1,.n 5 [(2,3,.s),(3,2,.s),(11,1,.s),(17,1,.s)])])])])])]),
  (249,.n 11 [(2,4,.s),(3,1,.s),(7,1,.s),(179,1,.s),(2755439955258706039008317,1,.n 2 [(2,2,.s),(37,1,.s),(103,1,.s),(2749,1,.s),(74861,1,.n 2 [(2,2,.s),(5,1,.s),(19,1,.s)])])]),
  (166,.n 3 [(2,3,.s),(5,1,.s),(9397,1,.s),(197611710039612601853238973,1,.n 2 [(2,2,.s),(3,3,.s),(7,1,.s),(261391150846048415149787,1,.n 2 [(2,1,.s),(83,1,.s),(1574645487024388043071,1,.n 3 [(2,1,.s),(3,2,.s),(5,1,.s),(13,1,.s),(31231,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(347,1,.s)]),(43093427799641,1,.n 3 [(2,3,.s),(5,1,.s),(1077335694991,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(47317,1,.n 6 [(2,2,.s),(3,1,.s),(3943,1,.s)])])])])])])]),
  (259,.n 10 [(2,2,.s),(3,2,.s),(11,1,.s),(23,1,.s),(179,1,.s),(168395639810661852304829,1,.n 2 [(2,2,.s),(7,1,.s),(163,1,.s),(173,1,.s),(195973,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(2333,1,.s)]),(1088285549363,1,.n 2 [(2,1,.s),(11,1,.s),(1471,1,.s),(33628501,1,.n 6 [(2,2,.s),(3,3,.s),(5,3,.s)])])])]),
  (309,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s),(821789069599843,1,.n 2 [(2,1,.s),(3,1,.s),(142427,1,.n 5 [(2,1,.s),(17,1,.s),(59,1,.s)]),(961649441,1,.n 3 [(2,5,.s),(5,1,.s),(73,1,.s),(281,1,.s)])])]),
  (251,.n 2 [(2,2,.s),(3,4,.s),(103,1,.s),(6080827117493404776936743,1,.n 5 [(2,1,.s),(29,1,.s),(149,1,.s),(703636556062648088051,1,.n 2 [(2,1,.s),(5,2,.s),(1499,1,.s),(10267,1,.n 2 [(2,1,.s),(3,1,.s),(29,1,.s)]),(914393636617,1,.n 5 [(2,3,.s),(3,1,.s),(38099734859,1,.n 2 [(2,1,.s),(17,1,.s),(821,1,.s),(1364897,1,.n 3 [(2,5,.s),(13,1,.s),(17,1,.s)])])])])])]),
  (237,.n 2 [(2,2,.s),(127,1,.s),(409,1,.s),(1352489797777,1,.n 5 [(2,4,.s),(3,1,.s),(13,1,.s),(107,1,.s),(20256557,1,.n 2 [(2,2,.s),(5064139,1,.n 3 [(2,1,.s),(3,2,.s),(353,1,.s)])])])]),
  (272,.n 3 [(2,3,.s),(83,1,.s),(45307,1,.n 2 [(2,1,.s),(3,3,.s),(839,1,.s)]),(50362765423853863725229,1,.n 6 [(2,2,.s),(3,1,.s),(11,1,.s),(381536101695862603979,1,.n 2 [(2,1,.s),(281,1,.s),(8821,1,.s),(76962913577689,1,.n 7 [(2,3,.s),(3,1,.s),(113,1,.s),(13537,1,.n 7 [(2,5,.s),(3,2,.s)])])])])]),
  (226,.n 19 [(2,4,.s),(3,3,.s),(5,1,.s),(17,1,.s),(131,1,.s),(179,1,.s),(1468506116399427052007,1,.n 5 [(2,1,.s),(73,1,.s),(569,1,.s),(2539,1,.s),(3529,1,.s)])]),
  (150,.n 3 [(2,5,.s),(7,2,.s),(11,1,.s),(211,1,.s),(936950023,1,.n 3 [(2,1,.s),(3,2,.s),(643,1,.s),(80953,1,.n 7 [(2,3,.s),(3,1,.s),(3373,1,.s)])]),(116645952313454713,1,.n 5 [(2,3,.s),(3,1,.s),(41,1,.s),(47,1,.s),(2522183712019,1,.n 3 [(2,1,.s),(3,1,.s),(2531,1,.s),(166086113,1,.n 3 [(2,5,.s),(5190191,1,.n 26 [(2,1,.s),(5,1,.s),(41,1,.s),(12659,1,.n 2 [(2,1,.s),(6329,1,.s)])])])])])]),
  (294,.n 3 [(2,3,.s),(31,1,.s),(563,1,.s),(27827,1,.n 2 [(2,1,.s),(13913,1,.n 3 [(2,3,.s),(37,1,.s)])]),(28219,1,.n 3 [(2,1,.s),(3,1,.s),(4703,1,.s)]),(25296701,1,.n 3 [(2,2,.s),(5,2,.s),(11,1,.s),(13,1,.s)])]),
  (298,.n 13 [(2,6,.s),(3,1,.s),(59,1,.s),(397,1,.s),(14339970786324384080046053,1,.n 2 [(2,2,.s),(283,1,.s),(12667818715834261554811,1,.n 2 [(2,1,.s),(3,6,.s),(5,1,.s),(60719,1,.n 7 [(2,1,.s),(7,1,.s),(4337,1,.s)]),(28618686746831,1,.n 11 [(2,1,.s),(5,1,.s),(617,1,.s),(4638360899,1,.n 2 [(2,1,.s),(2319180449,1,.n 3 [(2,5,.s),(13,1,.s),(5574953,1,.n 3 [(2,3,.s),(47,1,.s),(14827,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(353,1,.s)])])])])])])])]),
  (234,.n 3 [(2,3,.s),(733,1,.s),(5845447668947,1,.n 2 [(2,1,.s),(73,1,.s),(40037312801,1,.n 6 [(2,5,.s),(5,2,.s),(1549,1,.s)])])]),
  (218,.n 3 [(2,2,.s),(7,1,.s),(13,1,.s),(47,1,.s),(53,1,.s),(3863,1,.s),(979522566623120450303,1,.n 5 [(2,1,.s),(3769278361,1,.n 22 [(2,3,.s),(3,1,.s),(5,1,.s),(31410653,1,.n 2 [(2,2,.s),(7,1,.s),(13,1,.s),(86293,1,.n 2 [(2,2,.s),(3,3,.s),(17,1,.s)])])]),(129935026391,1,.n 7 [(2,1,.s),(5,1,.s),(13,2,.s),(37,1,.s),(263,1,.s)])])]),
  (270,.n 2 [(2,2,.s),(3,2,.s),(11,1,.s),(67,1,.s),(857,1,.s),(3697,1,.s),(13873947969272338939,1,.n 2 [(2,1,.s),(3,1,.s),(2312324661545389823,1,.n 5 [(2,1,.s),(43,1,.s),(26887496064481277,1,.n 2 [(2,2,.s),(7,1,.s),(19,1,.s),(3786271,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(61,1,.s),(2069,1,.s)])])])])]),
  (281,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(7,1,.s),(499,1,.s),(2973333892444274472545891,1,.n 2 [(2,1,.s),(5,1,.s),(83,1,.s),(2992879,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(23753,1,.n 3 [(2,3,.s),(2969,1,.s)])]),(3168619,1,.n 2 [(2,1,.s),(3,1,.s),(23,1,.s),(22961,1,.n 6 [(2,4,.s),(5,1,.s),(7,1,.s)])])])]),
  (235,.n 2 [(2,2,.s),(5,1,.s),(9392003,1,.n 2 [(2,1,.s),(4696001,1,.n 6 [(2,6,.s),(5,3,.s)])]),(49327146877,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(587227939,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(101,1,.s),(88093,1,.n 2 [(2,2,.s),(3,2,.s),(2447,1,.s)])])])]),
  (254,.n 2 [(2,2,.s),(43,1,.s),(233,1,.s),(590659,1,.n 2 [(2,1,.s),(3,1,.s),(98443,1,.n 2 [(2,1,.s),(3,3,.s),(1823,1,.s)])]),(16281213979863047477,1,.n 2 [(2,2,.s),(1319,1,.s),(30269,1,.n 3 [(2,2,.s),(7,1,.s),(23,1,.s)]),(38873,1,.n 3 [(2,3,.s),(43,1,.s)])])]),
  (232,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(227,1,.s),(124981,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(2083,1,.s)]),(361550277641774572667,1,.n 2 [(2,1,.s),(7,1,.s),(32653,1,.n 2 [(2,2,.s),(3,2,.s),(907,1,.s)]),(8553673,1,.n 11 [(2,3,.s),(3,2,.s),(118801,1,.n 17 [(2,4,.s),(3,3,.s)])])])]),
  (162,.n 7 [(2,3,.s),(3,3,.s),(89,1,.s),(1103,1,.s),(135221,1,.n 2 [(2,2,.s),(5,1,.s),(6761,1,.s)]),(555143,1,.n 5 [(2,1,.s),(7,1,.s),(19,1,.s),(2087,1,.s)])]),
  (252,.n 5 [(2,3,.s),(3,2,.s),(223,1,.s),(3664808899,1,.n 2 [(2,1,.s),(3,1,.s),(17,1,.s),(35929499,1,.n 2 [(2,1,.s),(11,2,.s),(148469,1,.n 2 [(2,2,.s),(37117,1,.n 2 [(2,2,.s),(3,2,.s),(1031,1,.s)])])])]),(8452252315724989,1,.n 2 [(2,2,.s),(3,1,.s),(439,1,.s),(7039,1,.s),(227937469,1,.n 6 [(2,2,.s),(3,1,.s),(11,1,.s),(503,1,.s)])])]),
  (254,.n 3 [(2,5,.s),(101,1,.s),(311,1,.s),(773,1,.s),(7649,1,.s),(82676085535911467,1,.n 2 [(2,1,.s),(50139751,1,.n 7 [(2,1,.s),(3,1,.s),(5,3,.s),(66853,1,.n 2 [(2,2,.s),(3,3,.s),(619,1,.s)])]),(824456483,1,.n 2 [(2,1,.s),(23,1,.s),(79,1,.s),(307,1,.s)])])]),
  (259,.n 6 [(2,2,.s),(3,1,.s),(11,1,.s),(13,1,.s),(199,1,.s),(1458489423625784985323377,1,.n 10 [(2,4,.s),(3,2,.s),(17,1,.s),(67,1,.s),(379,1,.s),(23462692995936959,1,.n 7 [(2,1,.s),(11731346497968479,1,.n 7 [(2,1,.s),(19,1,.s),(6035761,1,.n 19 [(2,4,.s),(3,2,.s),(5,1,.s),(83,1,.s)])])])])]),
  (216,.n 3 [(2,6,.s),(5,1,.s),(7,1,.s),(59,1,.s),(2237,1,.s),(13463,1,.n 5 [(2,1,.s),(53,1,.s),(127,1,.s)]),(2144899831205624041,1,.n 14 [(2,3,.s),(3,2,.s),(5,1,.s),(263,1,.s),(1889,1,.s),(4283,1,.s)])]),
  (252,.n 3 [(2,3,.s),(98831639,1,.n 7 [(2,1,.s),(49415819,1,.n 2 [(2,1,.s),(24707909,1,.n 2 [(2,2,.s),(367,1,.s),(16831,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(11,1,.s)])])])]),(826398718151138417023,1,.n 6 [(2,1,.s),(3,1,.s),(181,1,.s),(633468443,1,.n 2 [(2,1,.s),(316734221,1,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s),(1439701,1,.n 17 [(2,2,.s),(3,1,.s),(5,2,.s),(4799,1,.s)])])])])]),
  (251,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(53,1,.s),(21517,1,.n 5 [(2,2,.s),(3,1,.s),(11,1,.s),(163,1,.s)]),(27919,1,.n 3 [(2,1,.s),(3,3,.s),(11,1,.s)]),(166261857855768853,1,.n 2 [(2,2,.s),(3,1,.s),(263,1,.s),(52681197039217,1,.n 5 [(2,4,.s),(3,1,.s),(23,1,.s),(129959,1,.n 7 [(2,1,.s),(181,1,.s)])])])]),
  (254,.n 3 [(2,4,.s),(5,1,.s),(37,1,.s),(269,1,.s),(25867,1,.n 2 [(2,1,.s),(3,3,.s),(479,1,.s)]),(32988222684353320207,1,.n 3 [(2,1,.s),(3,1,.s),(59,1,.s),(419,1,.s),(2617,1,.s),(84984145093,1,.n 2 [(2,2,.s),(3,2,.s),(7,2,.s),(11,1,.s),(67,1,.s)])])]),
  (173,.n 46 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,2,.s),(1031,1,.s),(2659,1,.s),(7728403,1,.n 5 [(2,1,.s),(3,1,.s),(11,1,.s),(19,1,.s),(6163,1,.s)])]),
  (252,.n 5 [(2,3,.s),(3,2,.s),(17,1,.s),(707354610718818077426893649,1,.n 3 [(2,4,.s),(829,1,.s),(6217,1,.s),(39063097,1,.n 5 [(2,3,.s),(3,2,.s),(151,1,.s)])])]),
  (261,.n 5 [(2,6,.s),(3,1,.s),(23,1,.s),(67,1,.s),(2402332200890846962063673,1,.n 3 [(2,3,.s),(103,1,.s),(173,1,.s),(27697,1,.n 5 [(2,4,.s),(3,1,.s),(577,1,.s)]),(58693,1,.n 2 [(2,2,.s),(3,1,.s),(67,1,.s)])])]),
  (220,.n 5 [(2,4,.s),(3,2,.s),(13,2,.s),(61,1,.s),(2025984933569,1,.n 3 [(2,6,.s),(101,1,.s),(313425887,1,.n 5 [(2,1,.s),(331,1,.s),(473453,1,.n 2 [(2,2,.s),(7,1,.s),(37,1,.s)])])])]),
  (210,.n 3 [(2,3,.s),(5,1,.s),(13302041567351,1,.n 17 [(2,1,.s),(5,2,.s),(59,1,.s),(283,1,.s),(15933451,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(13,1,.s),(8171,1,.s)])]),(45907765956640337,1,.n 3 [(2,4,.s),(7,1,.s),(31,1,.s),(13222282821613,1,.n 2 [(2,2,.s),(3,1,.s),(79,1,.s),(23371,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(19,1,.s)])])])]),
  (273,.n 3 [(2,4,.s),(5,1,.s),(11,1,.s),(29,1,.s),(75654879264054471281978171,1,.n 2 [(2,1,.s),(5,1,.s),(23,1,.s),(36251,1,.n 2 [(2,1,.s),(5,4,.s)]),(9073798175769000829,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(11,1,.s),(765587,1,.n 2 [(2,1,.s),(19,1,.s),(20147,1,.n 6 [(2,1,.s),(7,1,.s),(1439,1,.s)])]),(12826926131,1,.n 2 [(2,1,.s),(5,1,.s),(349,1,.s),(3675337,1,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(131,1,.s)])])])])]),
  (210,.n 2 [(2,2,.s),(11,1,.s),(644429079139781666871353953037,1,.n 2 [(2,2,.s),(11,1,.s),(17,1,.s),(43,1,.s),(2503,1,.s),(2350877,1,.n 2 [(2,2,.s),(11,1,.s),(23,2,.s)]),(3404978069950529,1,.n 3 [(2,6,.s),(1726489,1,.n 11 [(2,3,.s),(3,3,.s),(7993,1,.s)])])])]),
  (304,.n 34 [(2,4,.s),(3,2,.s),(5,2,.s),(31,1,.s),(151,1,.s),(8934115836831812730033071,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(691,1,.s),(184703655919615727311,1,.n 3 [(2,1,.s),(3,2,.s),(5,1,.s),(13,1,.s),(743,1,.s),(188333,1,.n 2 [(2,2,.s),(197,1,.s)])])])]),
  (276,.n 3 [(2,3,.s),(2966579669,1,.n 2 [(2,2,.s),(13,1,.s),(19,1,.s),(3002611,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(7699,1,.s)])]),(121771722626432961193,1,.n 5 [(2,3,.s),(3,2,.s),(11,3,.s),(41,1,.s),(644729,1,.n 3 [(2,3,.s),(7,1,.s),(29,1,.s)])])]),
  (284,.n 13 [(2,3,.s),(3,1,.s),(67409,1,.n 3 [(2,4,.s),(11,1,.s),(383,1,.s)]),(18001273,1,.n 5 [(2,3,.s),(3,1,.s),(23,1,.s),(32611,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(1087,1,.s)])]),(300706201806314461,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(13,1,.s),(19,1,.s),(41,1,.s),(1523,1,.s)])]),
  (242,.n 2 [(2,2,.s),(106129,1,.n 23 [(2,4,.s),(3,2,.s),(11,1,.s)]),(7969823,1,.n 5 [(2,1,.s),(7,1,.s),(23,1,.s),(53,1,.s)]),(1018518798310100657,1,.n 3 [(2,4,.s),(63657424894381291,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s),(31,1,.s),(893939,1,.n 2 [(2,1,.s),(446969,1,.n 3 [(2,3,.s),(55871,1,.n 7 [(2,1,.s),(5,1,.s),(37,1,.s)])])])])])]),
  (275,.n 2 [(2,2,.s),(877132776743,1,.n 5 [(2,1,.s),(438566388371,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(83,1,.s),(48035749,1,.n 2 [(2,2,.s),(3,1,.s),(4002979,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(191,1,.s)])])])]),(741122163645262019,1,.n 2 [(2,1,.s),(370561081822631009,1,.n 3 [(2,5,.s),(10313,1,.n 3 [(2,3,.s),(1289,1,.s)]),(575669,1,.n 2 [(2,2,.s),(71,1,.s),(2027,1,.s)])])])]),
  (259,.n 7 [(2,3,.s),(3,2,.s),(5,1,.s),(127,1,.s),(233,1,.s),(1597,1,.s),(76020063132616530119,1,.n 11 [(2,1,.s),(1511,1,.s),(25155547032632869,1,.n 6 [(2,2,.s),(3,2,.s),(619,1,.s),(2591,1,.s),(435685597,1,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(107,1,.s)])])])]),
  (269,.n 14 [(2,5,.s),(3,1,.s),(5,2,.s),(43,1,.s),(491,1,.s),(1548440129,1,.n 3 [(2,6,.s),(4013,1,.s)])]),
  (269,.n 6 [(2,5,.s),(5,1,.s),(199,1,.s),(48090782652656470334547769,1,.n 29 [(2,3,.s),(3,4,.s),(9397,1,.s),(1641602441,1,.n 3 [(2,3,.s),(5,1,.s),(41040061,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(43,1,.s),(15907,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(241,1,.s)])])])])]),
  (223,.n 7 [(2,5,.s),(3,1,.s),(5,1,.s),(11,1,.s),(27065851,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(7,1,.s),(149,1,.s)]),(1090387951,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(89,1,.s),(81677,1,.n 3 [(2,2,.s),(7,1,.s),(2917,1,.s)])])]),
  (273,.n 11 [(2,4,.s),(3,2,.s),(15405214394584591906083068177,1,.n 3 [(2,4,.s),(659,1,.s),(1873,1,.s),(2182133,1,.n 2 [(2,2,.s),(545533,1,.n 6 [(2,2,.s),(3,1,.s),(13,2,.s)])]),(357473090550031,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(13,2,.s),(43,1,.s),(197,1,.s)])])]),
  (250,.n 2 [(2,2,.s),(3,1,.s),(47,1,.s),(7609669,1,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(57649,1,.n 13 [(2,4,.s),(3,1,.s),(1201,1,.s)])]),(752932873094125275221,1,.n 2 [(2,2,.s),(5,1,.s),(37646643654706263761,1,.n 3 [(2,4,.s),(5,1,.s),(11,1,.s),(97324681,1,.n 19 [(2,3,.s),(3,1,.s),(5,1,.s),(811039,1,.n 3 [(2,1,.s),(3,1,.s),(135173,1,.n 2 [(2,2,.s),(47,1,.s),(719,1,.s)])])])])])]),
  (254,.n 3 [(2,4,.s),(7,1,.s),(79,1,.s),(296620521718323307175941141,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(13,2,.s),(9750838978248629427217,1,.n 5 [(2,4,.s),(3,2,.s),(59,1,.s),(67,1,.s),(127,1,.s),(134880434816119,1,.n 3 [(2,1,.s),(3,1,.s),(269,1,.s),(83569042637,1,.n 2 [(2,2,.s),(20892260659,1,.n 2 [(2,1,.s),(3,1,.s),(16189,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s)]),(215087,1,.n 5 [(2,1,.s),(41,1,.s),(43,1,.s)])])])])])])]),
  (240,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(22963,1,.n 3 [(2,1,.s),(3,1,.s),(43,1,.s)]),(33490319479,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(72489869,1,.n 2 [(2,2,.s),(11,1,.s),(1647497,1,.n 3 [(2,3,.s),(205937,1,.n 3 [(2,4,.s),(61,1,.s)])])])])]),
  (263,.n 6 [(2,5,.s),(61,1,.s),(953369424578863114674014699,1,.n 2 [(2,1,.s),(476684712289431557337007349,1,.n 2 [(2,2,.s),(13,2,.s),(53,1,.s),(67,1,.s),(198579245236957818923,1,.n 2 [(2,1,.s),(13,2,.s),(23,1,.s),(109,1,.s),(156539,1,.n 2 [(2,1,.s),(23,1,.s),(41,1,.s)])])])])]),
  (250,.n 5 [(2,4,.s),(3,1,.s),(683,1,.s),(4159,1,.s),(23209,1,.n 31 [(2,3,.s),(3,1,.s),(967,1,.s)]),(1379701274463327139,1,.n 3 [(2,1,.s),(3,1,.s),(229950212410554523,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(21193,1,.n 11 [(2,3,.s),(3,1,.s),(883,1,.s)]),(95177989261,1,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(71,1,.s),(7447417,1,.n 10 [(2,3,.s),(3,1,.s),(227,1,.s)])])])])]),
  (246,.n 2 [(2,2,.s),(3,2,.s),(17,1,.s),(19,1,.s),(31,1,.s),(37,1,.s),(475013474946996231518801,1,.n 3 [(2,4,.s),(5,2,.s),(11,1,.s),(107957607942499143527,1,.n 5 [(2,1,.s),(300239,1,.n 7 [(2,1,.s),(19,1,.s),(7901,1,.s)]),(179786116964317,1,.n 2 [(2,2,.s),(3,1,.s),(1693,1,.s),(8699,1,.s)])])])]),
  (242,.n 2 [(2,2,.s),(3,2,.s),(37,1,.s),(329321,1,.n 3 [(2,3,.s),(5,1,.s),(8233,1,.s)]),(21023415500789444472403,1,.n 2 [(2,1,.s),(3,1,.s),(32467,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(773,1,.s)]),(645907,1,.n 3 [(2,1,.s),(3,1,.s),(83,1,.s),(1297,1,.s)]),(167085926443,1,.n 5 [(2,1,.s),(3,3,.s),(3094183823,1,.n 5 [(2,1,.s),(449,1,.s),(3445639,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(82039,1,.n 15 [(2,1,.s),(3,1,.s),(11,2,.s)])])])])])]),
  (270,.n 2 [(2,2,.s),(3,1,.s),(43,1,.s),(4403360198168302059019646443,1,.n 2 [(2,1,.s),(3,2,.s),(459312961,1,.n 23 [(2,6,.s),(3,1,.s),(5,1,.s),(478451,1,.n 2 [(2,1,.s),(5,2,.s),(7,1,.s),(1367,1,.s)])]),(532602262274199629,1,.n 2 [(2,2,.s),(7,1,.s),(47599,1,.n 3 [(2,1,.s),(3,1,.s),(7933,1,.s)]),(110059,1,.n 10 [(2,1,.s),(3,1,.s),(13,1,.s),(17,1,.s)])])])]),
  (308,.n 2 [(2,2,.s),(109,1,.s),(2532644068193,1,.n 3 [(2,5,.s),(7,1,.s),(11306446733,1,.n 2 [(2,2,.s),(7,1,.s),(8521,1,.s)])]),(238893485098687589,1,.n 2 [(2,2,.s),(13,1,.s),(79,1,.s),(3797,1,.s),(15315573863,1,.n 5 [(2,1,.s),(41,1,.s),(1283,1,.s),(145577,1,.n 3 [(2,3,.s),(31,1,.s),(587,1,.s)])])])]),
  (266,.n 7 [(2,5,.s),(3,1,.s),(271,1,.s),(13613,1,.n 2 [(2,2,.s),(41,1,.s)]),(1030903151,1,.n 11 [(2,1,.s),(5,2,.s),(509,1,.s),(40507,1,.n 2 [(2,1,.s),(3,1,.s),(43,1,.s)])])]),
  (311,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(181,1,.s),(953,1,.s),(44236741,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(737279,1,.n 7 [(2,1,.s),(43,1,.s),(8573,1,.s)])]),(291778145842795013,1,.n 2 [(2,2,.s),(1019,1,.s),(77563,1,.n 2 [(2,1,.s),(3,2,.s),(31,1,.s)]),(922919849,1,.n 3 [(2,3,.s),(31,1,.s),(3721451,1,.n 2 [(2,1,.s),(5,2,.s),(263,1,.s)])])])]),
  (216,.n 2 [(2,2,.s),(5,1,.s),(4631139559234705062240399118493,1,.n 2 [(2,2,.s),(13,1,.s),(1783,1,.s),(2393,1,.s),(58965761957,1,.n 2 [(2,2,.s),(41,1,.s),(4451,1,.s)])])]),
  (219,.n 19 [(2,4,.s),(3,2,.s),(5,2,.s),(11,1,.s),(71,1,.s),(11157143951,1,.n 7 [(2,1,.s),(5,2,.s),(53,1,.s),(199,1,.s)])]),
  (250,.n 17 [(2,4,.s),(3,1,.s),(5,1,.s),(1847,1,.s),(16553,1,.n 3 [(2,3,.s),(2069,1,.s)]),(1170710369755563051589,1,.n 2 [(2,2,.s),(3,1,.s),(29,1,.s),(214391,1,.n 7 [(2,1,.s),(5,1,.s),(11,1,.s),(1949,1,.s)]),(15691471460641,1,.n 13 [(2,5,.s),(3,2,.s),(5,1,.s),(17837,1,.n 2 [(2,2,.s),(7,3,.s)])])])]),
  (201,.n 3 [(2,4,.s),(11,1,.s),(13,1,.s),(19,1,.s),(2804497,1,.n 5 [(2,4,.s),(3,1,.s),(58427,1,.n 2 [(2,1,.s),(131,1,.s)])]),(2823097456272124500137,1,.n 3 [(2,3,.s),(433,1,.s),(167267,1,.n 2 [(2,1,.s),(11,1,.s),(7603,1,.s)]),(4872341493847,1,.n 6 [(2,1,.s),(3,2,.s),(53,1,.s),(4283,1,.s)])])]),
  (273,.n 3 [(2,4,.s),(53,1,.s),(109,1,.s),(340061,1,.n 2 [(2,2,.s),(5,1,.s),(7,2,.s)]),(26473637,1,.n 2 [(2,2,.s),(7,1,.s),(29,1,.s),(32603,1,.n 2 [(2,1,.s),(16301,1,.n 2 [(2,2,.s),(5,2,.s),(163,1,.s)])])])]),
  (235,.n 2 [(2,2,.s),(653,1,.s),(4051,1,.s),(13903,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(331,1,.s)]),(101833,1,.n 5 [(2,3,.s),(3,1,.s),(4243,1,.s)])]),
  (275,.n 3 [(2,4,.s),(906090036893,1,.n 2 [(2,2,.s),(37,1,.s),(643,1,.s),(9521353,1,.n 5 [(2,3,.s),(3,2,.s),(132241,1,.n 11 [(2,4,.s),(3,1,.s),(5,1,.s),(19,1,.s)])])]),(278220030821967251,1,.n 2 [(2,1,.s),(5,3,.s),(223,1,.s),(4990493826403,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(118821281581,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(1321,1,.s),(499711,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(16657,1,.n 5 [(2,4,.s),(3,1,.s),(347,1,.s)])])])])])]),
  (216,.n 3 [(2,6,.s),(13725503298673,1,.n 5 [(2,4,.s),(3,1,.s),(11,1,.s),(139,1,.s),(187016341,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,2,.s),(63611,1,.n 2 [(2,1,.s),(5,1,.s),(6361,1,.s)])])]),(176086305104216323,1,.n 2 [(2,1,.s),(3,1,.s),(10611079,1,.n 13 [(2,1,.s),(3,1,.s),(199,1,.s),(8887,1,.s)]),(2765761853,1,.n 2 [(2,2,.s),(7,1,.s),(701,1,.s),(140909,1,.n 2 [(2,2,.s),(35227,1,.n 2 [(2,1,.s),(3,2,.s),(19,1,.s)])])])])]),
  (260,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(149,1,.s),(206926475123,1,.n 5 [(2,1,.s),(277,1,.s),(373513493,1,.n 2 [(2,2,.s),(11,1,.s),(61,1,.s),(317,1,.s)])])]),
  (269,.n 2 [(2,2,.s),(5,1,.s),(739,1,.s),(1307,1,.s),(28861838827,1,.n 5 [(2,1,.s),(3,1,.s),(37,1,.s),(211,1,.s),(616153,1,.n 5 [(2,3,.s),(3,1,.s),(25673,1,.n 3 [(2,3,.s),(3209,1,.s)])])])]),
  (266,.n 5 [(2,4,.s),(3,1,.s),(13,1,.s),(8968156187,1,.n 2 [(2,1,.s),(11,1,.s),(407643463,1,.n 3 [(2,1,.s),(3,3,.s),(7548953,1,.n 3 [(2,3,.s),(17,1,.s),(47,1,.s)])])]),(940107265759077569,1,.n 3 [(2,6,.s),(35831,1,.n 11 [(2,1,.s),(5,1,.s),(3583,1,.s)]),(409957188677,1,.n 5 [(2,2,.s),(7,1,.s),(24547,1,.n 2 [(2,1,.s),(3,1,.s),(4091,1,.s)])])])]),
  (293,.n 2 [(2,2,.s),(31,1,.s),(304214209939457,1,.n 3 [(2,11,.s),(97,1,.s),(1531361801,1,.n 6 [(2,3,.s),(5,2,.s),(7656809,1,.n 3 [(2,3,.s),(191,1,.s),(5011,1,.s)])])])]),
  (285,.n 3 [(2,3,.s),(7,1,.s),(13,1,.s),(227,1,.s),(2953,1,.s),(25409,1,.n 3 [(2,6,.s),(397,1,.s)]),(67161833,1,.n 3 [(2,3,.s),(17,1,.s),(379,1,.s)])]),
  (293,.n 2 [(2,2,.s),(3,1,.s),(440683385777,1,.n 3 [(2,4,.s),(43,1,.s),(307,1,.s),(809,1,.s)]),(6117768241439826337,1,.n 10 [(2,5,.s),(3,1,.s),(59,1,.s),(313783,1,.n 10 [(2,1,.s),(3,1,.s),(7,1,.s),(31,1,.s)]),(3442233803,1,.n 2 [(2,1,.s),(7,1,.s),(37,1,.s),(41,1,.s),(162079,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(17,1,.s)])])])]),
  (275,.n 2 [(2,2,.s),(5,2,.s),(43,1,.s),(83,1,.s),(20627,1,.n 2 [(2,1,.s),(10313,1,.n 3 [(2,3,.s),(1289,1,.s)])]),(745960379563821979159,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(1571827,1,.n 3 [(2,1,.s),(3,1,.s),(261971,1,.n 6 [(2,1,.s),(5,1,.s),(17,1,.s),(23,1,.s)])]),(11299565040037,1,.n 2 [(2,2,.s),(3,1,.s),(7,2,.s),(13,1,.s),(167,1,.s),(8851657,1,.n 5 [(2,3,.s),(3,1,.s),(11,1,.s),(33529,1,.n 7 [(2,3,.s),(3,1,.s),(11,1,.s)])])])])]),
  (287,.n 3 [(2,2,.s),(11,1,.s),(113,1,.s),(447416350427,1,.n 2 [(2,1,.s),(1663,1,.s),(5749,1,.s)]),(6610314096422507,1,.n 2 [(2,1,.s),(23,1,.s),(389,1,.s),(369415116599,1,.n 7 [(2,1,.s),(11,1,.s),(61,1,.s),(275272069,1,.n 6 [(2,2,.s),(3,1,.s),(43,1,.s),(113,1,.s)])])])]),
  (263,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(7,1,.s),(23,1,.s),(12273814601,1,.n 3 [(2,3,.s),(5,2,.s),(277,1,.s),(221549,1,.n 2 [(2,2,.s),(97,1,.s),(571,1,.s)])]),(26970769366277717,1,.n 2 [(2,2,.s),(7,1,.s),(3407,1,.s),(282724321421,1,.n 3 [(2,2,.s),(5,1,.s),(557,1,.s),(25379203,1,.n 2 [(2,1,.s),(3,1,.s),(43,1,.s),(98369,1,.n 3 [(2,6,.s),(29,1,.s)])])])])]),
  (263,.n 7 [(2,5,.s),(3,4,.s),(5,1,.s),(23,1,.s),(257,1,.s),(743,1,.s),(6781,1,.s),(861803,1,.n 2 [(2,1,.s),(19,1,.s),(22679,1,.n 13 [(2,1,.s),(17,1,.s),(23,1,.s)])])])
]

private def chunk8 : List (ℕ × PockCert) := [
  (281,.n 21 [(2,5,.s),(3,1,.s),(5,1,.s),(19,1,.s),(71,1,.s),(167,1,.s),(94777,1,.n 10 [(2,3,.s),(3,1,.s),(11,1,.s),(359,1,.s)]),(810557923520965469,1,.n 2 [(2,2,.s),(1423,1,.s),(12157,1,.n 2 [(2,2,.s),(3,1,.s),(1013,1,.s)]),(11713663597,1,.n 5 [(2,2,.s),(3,1,.s),(31,2,.s),(1015753,1,.n 5 [(2,3,.s),(3,1,.s),(42323,1,.n 2 [(2,1,.s),(7,1,.s),(3023,1,.s)])])])])]),
  (237,.n 5 [(2,5,.s),(3,1,.s),(11,1,.s),(83,1,.s),(912297830708153181845088667,1,.n 2 [(2,1,.s),(3,2,.s),(13,1,.s),(33037,1,.n 2 [(2,2,.s),(3,1,.s),(2753,1,.s)]),(298021,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(4967,1,.s)]),(395980056973337,1,.n 3 [(2,3,.s),(11,1,.s),(23,1,.s),(373,1,.s),(524510243,1,.n 2 [(2,1,.s),(262255121,1,.n 3 [(2,4,.s),(5,1,.s),(29,1,.s),(113041,1,.n 7 [(2,4,.s),(3,2,.s),(5,1,.s)])])])])])]),
  (150,.n 3 [(2,5,.s),(29,1,.s),(27823,1,.n 6 [(2,1,.s),(3,1,.s),(4637,1,.s)]),(1605811668307744645400832853,1,.n 2 [(2,2,.s),(3,1,.s),(457,1,.s),(360970718561,1,.n 3 [(2,5,.s),(5,1,.s),(17,1,.s),(151,1,.s),(878873,1,.n 3 [(2,3,.s),(109859,1,.n 2 [(2,1,.s),(7,2,.s),(19,1,.s)])])])])]),
  (201,.n 3 [(2,4,.s),(11,1,.s),(13,1,.s),(23,1,.s),(23839226829824590167893819353,1,.n 5 [(2,3,.s),(3,3,.s),(6199,1,.s),(32225719657,1,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(17,1,.s),(6075739,1,.n 2 [(2,1,.s),(3,2,.s),(337541,1,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(2411,1,.s)])])])])]),
  (263,.n 2 [(2,2,.s),(3,2,.s),(5,1,.s),(13,1,.s),(179,1,.s),(6521,1,.s),(5437092216302223388283,1,.n 2 [(2,1,.s),(7,1,.s),(17,1,.s),(67,1,.s),(68749,1,.n 6 [(2,2,.s),(3,1,.s),(17,1,.s),(337,1,.s)]),(4959621725533,1,.n 6 [(2,2,.s),(3,1,.s),(109,1,.s),(3791759729,1,.n 3 [(2,4,.s),(9697,1,.s)])])])]),
  (229,.n 6 [(2,2,.s),(3,2,.s),(1858751040768683,1,.n 2 [(2,1,.s),(241,1,.s),(3856329960101,1,.n 2 [(2,2,.s),(5,2,.s),(103,1,.s),(293,1,.s)])])]),
  (266,.n 2 [(2,2,.s),(3,1,.s),(11,1,.s),(106244441430692662237352340581,1,.n 2 [(2,2,.s),(5,1,.s),(2237,1,.s),(2969,1,.s),(72467,1,.n 2 [(2,1,.s),(19,1,.s),(1907,1,.s)]),(11037221481843979,1,.n 2 [(2,1,.s),(3,1,.s),(19,1,.s),(2897,1,.s),(33419997341,1,.n 2 [(2,2,.s),(5,1,.s),(1069,1,.s),(1563143,1,.n 5 [(2,1,.s),(7,1,.s),(111653,1,.n 2 [(2,2,.s),(103,1,.s)])])])])])]),
  (251,.n 3 [(2,5,.s),(499,1,.s),(11449150379659,1,.n 2 [(2,1,.s),(3,3,.s),(1171,1,.s),(181060037,1,.n 2 [(2,2,.s),(1249,1,.s),(36241,1,.n 19 [(2,4,.s),(3,1,.s),(5,1,.s)])])])]),
  (281,.n 22 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(19,1,.s),(23,1,.s),(47,1,.s),(131,1,.s),(383821,1,.n 14 [(2,2,.s),(3,1,.s),(5,1,.s),(6397,1,.s)])]),
  (254,.n 3 [(2,5,.s),(89,1,.s),(8363,1,.s),(1730532220015629073581467,1,.n 2 [(2,1,.s),(137,1,.s),(1732727,1,.n 5 [(2,1,.s),(631,1,.s),(1373,1,.s)]),(3559351,1,.n 12 [(2,1,.s),(3,1,.s),(5,2,.s),(61,1,.s)])])]),
  (313,.n 5 [(2,4,.s),(3,1,.s),(59,1,.s),(159673,1,.n 5 [(2,3,.s),(3,1,.s),(6653,1,.s)]),(1170951520891816881917737,1,.n 5 [(2,3,.s),(3,1,.s),(37,1,.s),(947,1,.s),(2575819,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(20443,1,.n 2 [(2,1,.s),(3,1,.s),(3407,1,.s)])])])]),
  (276,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(13,1,.s),(101,1,.s),(7734261206179,1,.n 10 [(2,1,.s),(3,2,.s),(13,1,.s),(29,1,.s),(1139737873,1,.n 5 [(2,4,.s),(3,1,.s),(7,1,.s),(13,1,.s),(311,1,.s)])])]),
  (309,.n 31 [(2,6,.s),(3,1,.s),(5,1,.s),(11,1,.s),(163,1,.s),(487,1,.s),(362710575237116428287331,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(29,1,.s),(416908707169099342859,1,.n 2 [(2,1,.s),(43,1,.s),(263,1,.s),(1039,1,.s),(130699,1,.n 2 [(2,1,.s),(3,2,.s),(53,1,.s)])])])]),
  (287,.n 3 [(2,3,.s),(1061,1,.s),(2119968555016811914032973009,1,.n 11 [(2,4,.s),(3,1,.s),(27988403,1,.n 2 [(2,1,.s),(13,1,.s),(1076477,1,.n 2 [(2,2,.s),(191,1,.s),(1409,1,.s)])]),(1578011134213347157,1,.n 2 [(2,2,.s),(3,2,.s),(43833642617037421,1,.n 6 [(2,2,.s),(3,5,.s),(5,1,.s),(7,2,.s),(311,1,.s),(8167,1,.s)])])])]),
  (261,.n 3 [(2,7,.s),(7,2,.s),(29,1,.s),(37,1,.s),(83,1,.s),(179,1,.s),(210525307,1,.n 3 [(2,1,.s),(3,1,.s),(35087551,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(233917,1,.n 6 [(2,2,.s),(3,1,.s),(101,1,.s)])])])]),
  (289,.n 38 [(2,4,.s),(3,1,.s),(23,1,.s),(5147,1,.s),(29483,1,.n 2 [(2,1,.s),(14741,1,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s)])]),(439973,1,.n 2 [(2,2,.s),(13,1,.s),(8461,1,.s)])]),
  (321,.n 5 [(2,4,.s),(3,1,.s),(19,1,.s),(55837,1,.n 5 [(2,2,.s),(3,3,.s),(11,1,.s)]),(73379,1,.n 2 [(2,1,.s),(19,1,.s),(1931,1,.s)]),(109663,1,.n 11 [(2,1,.s),(3,1,.s),(7,2,.s),(373,1,.s)])]),
  (279,.n 3 [(2,3,.s),(47,1,.s),(41777243245607199565407074503,1,.n 5 [(2,1,.s),(3,1,.s),(19,2,.s),(47,1,.s),(410377431146806541771351,1,.n 11 [(2,1,.s),(5,2,.s),(87257,1,.n 3 [(2,3,.s),(13,1,.s),(839,1,.s)]),(90638263,1,.n 3 [(2,1,.s),(3,2,.s),(11,1,.s),(13,1,.s),(23,1,.s)])])])]),
  (233,.n 3 [(2,6,.s),(5,1,.s),(11,1,.s),(13315112193407,1,.n 5 [(2,1,.s),(6657556096703,1,.n 5 [(2,1,.s),(7,1,.s),(67,1,.s),(383,1,.s),(18531613,1,.n 2 [(2,2,.s),(3,3,.s),(11,1,.s),(19,1,.s)])])])]),
  (263,.n 6 [(2,5,.s),(5,1,.s),(142771,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(4759,1,.s)]),(66815347,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(97,1,.s),(8831,1,.s)]),(29267201178970609,1,.n 19 [(2,4,.s),(3,1,.s),(7,3,.s),(43,1,.s),(41340657529,1,.n 11 [(2,3,.s),(3,4,.s),(17,1,.s),(3752783,1,.n 5 [(2,1,.s),(11,1,.s),(43,1,.s),(3967,1,.s)])])])]),
  (219,.n 3 [(2,4,.s),(5,1,.s),(59,1,.s),(1129,1,.s),(1657,1,.s),(54037,1,.n 2 [(2,2,.s),(3,2,.s),(19,1,.s)]),(2448135666958666081,1,.n 7 [(2,5,.s),(3,1,.s),(5,1,.s),(11,1,.s),(1511,1,.s),(306857748601,1,.n 11 [(2,3,.s),(3,3,.s),(5,2,.s),(13,1,.s),(17,1,.s)])])]),
  (296,.n 5 [(2,4,.s),(3,1,.s),(647,1,.s),(2925485831,1,.n 7 [(2,1,.s),(5,1,.s),(292548583,1,.n 5 [(2,1,.s),(3,2,.s),(16252699,1,.n 7 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(127,1,.s)])])]),(581547916635247271,1,.n 13 [(2,1,.s),(5,1,.s),(2459,1,.s),(31601,1,.n 3 [(2,4,.s),(5,2,.s)])])]),
  (293,.n 14 [(2,3,.s),(3,1,.s),(5,1,.s),(23156207,1,.n 5 [(2,1,.s),(11578103,1,.n 5 [(2,1,.s),(881,1,.s),(6571,1,.s)])]),(13482351277113971719783,1,.n 5 [(2,1,.s),(3,2,.s),(7,1,.s),(47,1,.s),(103,1,.s),(15233,1,.n 3 [(2,7,.s)]),(298559,1,.n 7 [(2,1,.s),(13,1,.s),(11483,1,.n 2 [(2,1,.s),(5741,1,.s)])])])]),
  (311,.n 2 [(2,2,.s),(3,2,.s),(41,1,.s),(272554127517896469935481801473,1,.n 3 [(2,8,.s),(251,1,.s),(4241691476560888787591537,1,.n 3 [(2,4,.s),(19,2,.s),(53,1,.s),(13855940902370540387,1,.n 2 [(2,1,.s),(7,1,.s),(41,1,.s),(1721,1,.s),(376969,1,.n 13 [(2,3,.s),(3,1,.s),(113,1,.s)])])])])]),
  (283,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(7,1,.s),(3656231,1,.n 13 [(2,1,.s),(5,1,.s),(59,1,.s),(6197,1,.s)]),(1586963391817308157111,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(16879339,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(133963,1,.n 2 [(2,1,.s),(3,1,.s),(83,1,.s)])]),(3133936685983,1,.n 5 [(2,1,.s),(3,1,.s),(73,1,.s),(2371,1,.s),(3017759,1,.n 29 [(2,1,.s),(1508879,1,.n 7 [(2,1,.s),(7,1,.s),(107777,1,.n 3 [(2,8,.s),(421,1,.s)])])])])])]),
  (266,.n 19 [(2,5,.s),(3,2,.s),(11,1,.s),(179089,1,.n 17 [(2,4,.s),(3,1,.s),(7,1,.s),(13,1,.s)]),(98528019234195396304169,1,.n 3 [(2,3,.s),(17,1,.s),(724470729663201443413,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(9467,1,.s),(911022662259379,1,.n 2 [(2,1,.s),(3,2,.s),(50612370125521,1,.n 17 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(691,1,.s),(919,1,.s)])])])])]),
  (302,.n 17 [(2,4,.s),(3,1,.s),(5,1,.s),(37,1,.s),(91161076598881,1,.n 17 [(2,5,.s),(3,1,.s),(5,1,.s),(137,1,.s),(8191,1,.s)])]),
  (244,.n 3 [(2,3,.s),(29,1,.s),(227,1,.s),(409,1,.s),(429517267,1,.n 3 [(2,1,.s),(3,1,.s),(71586211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(29,1,.s),(107,1,.s)])]),(34606200794640149,1,.n 2 [(2,2,.s),(109,1,.s),(653,1,.s),(89891,1,.n 7 [(2,1,.s),(5,1,.s),(89,1,.s)])])]),
  (313,.n 2 [(2,2,.s),(23,1,.s),(1948122399324623,1,.n 5 [(2,1,.s),(974061199662311,1,.n 13 [(2,1,.s),(5,1,.s),(677,1,.s),(143879054603,1,.n 2 [(2,1,.s),(1049,1,.s),(68579149,1,.n 6 [(2,2,.s),(3,1,.s),(11,1,.s),(519539,1,.n 2 [(2,1,.s),(47,1,.s),(5527,1,.s)])])])])])]),
  (313,.n 2 [(2,2,.s),(3,1,.s),(47,1,.s),(941785227601549275491323677553,1,.n 10 [(2,4,.s),(3,1,.s),(191,1,.s),(106613279,1,.n 11 [(2,1,.s),(31,1,.s),(89,1,.s),(139,2,.s)]),(963531614019158941,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(2294122890521807,1,.n 5 [(2,1,.s),(1147061445260903,1,.n 5 [(2,1,.s),(17,1,.s),(23,1,.s),(1466830492661,1,.n 2 [(2,2,.s),(5,1,.s),(13,1,.s),(113,1,.s),(157,1,.s)])])])])])]),
  (216,.n 10 [(2,4,.s),(3,2,.s),(7,2,.s),(754829287,1,.n 3 [(2,1,.s),(3,1,.s),(53,1,.s),(379,1,.s)]),(552136373790580290563,1,.n 2 [(2,1,.s),(1301,1,.s),(3413,1,.s),(107857,1,.n 5 [(2,4,.s),(3,2,.s),(7,1,.s)])])]),
  (150,.n 2 [(2,2,.s),(5266868687,1,.n 5 [(2,1,.s),(2633434343,1,.n 5 [(2,1,.s),(7,2,.s),(11,1,.s),(2442889,1,.n 26 [(2,3,.s),(3,2,.s),(7,1,.s),(37,1,.s)])])]),(14108436451751846734530719,1,.n 11 [(2,1,.s),(37,1,.s),(15438457,1,.n 5 [(2,3,.s),(3,2,.s),(11,1,.s),(101,1,.s)]),(77719073,1,.n 3 [(2,5,.s),(29,1,.s),(89,1,.s)])])]),
  (304,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(7,2,.s),(29,1,.s),(7318073899967,1,.n 5 [(2,1,.s),(19031,1,.n 11 [(2,1,.s),(5,1,.s),(11,1,.s),(173,1,.s)]),(192267193,1,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(97,1,.s)])])]),
  (235,.n 2 [(2,2,.s),(5,1,.s),(47134098553039418021943997785473,1,.n 3 [(2,7,.s),(7354528523,1,.n 2 [(2,1,.s),(11,1,.s),(334296751,1,.n 3 [(2,1,.s),(3,1,.s),(5,3,.s),(233,1,.s)])]),(50069170823667285313,1,.n 5 [(2,6,.s),(3,3,.s),(11,1,.s),(70753,1,.n 5 [(2,5,.s),(3,1,.s),(11,1,.s)]),(37229664013,1,.n 2 [(2,2,.s),(3,1,.s),(17,1,.s),(23,1,.s),(2687,1,.s)])])])]),
  (294,.n 2 [(2,2,.s),(7829,1,.s),(172007807,1,.n 5 [(2,1,.s),(79,1,.s),(1088657,1,.n 3 [(2,4,.s),(68041,1,.n 22 [(2,3,.s),(3,5,.s)])])]),(648246961,1,.n 14 [(2,4,.s),(3,2,.s),(5,1,.s),(269,1,.s)])]),
  (199,.n 2 [(2,2,.s),(3,2,.s),(5,2,.s),(19,1,.s),(597803,1,.n 2 [(2,1,.s),(499,1,.s)]),(2500937,1,.n 3 [(2,3,.s),(312617,1,.n 3 [(2,3,.s),(23,1,.s),(1699,1,.s)])]),(537230179677541387,1,.n 2 [(2,1,.s),(3,1,.s),(89538363279590231,1,.n 23 [(2,1,.s),(5,1,.s),(2089,1,.s),(4286183019607,1,.n 3 [(2,1,.s),(3,2,.s),(17,1,.s),(313,1,.s),(2113,1,.s)])])])]),
  (286,.n 5 [(2,2,.s),(3,1,.s),(7,1,.s),(43,1,.s),(2297,1,.s),(113279,1,.n 11 [(2,1,.s),(11,1,.s),(19,1,.s)]),(11466031,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(229,1,.s)])]),
  (204,.n 7 [(2,2,.s),(3,3,.s),(5,1,.s),(405211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(1039,1,.s)]),(50948277759726686166596441,1,.n 6 [(2,3,.s),(5,1,.s),(7,1,.s),(283937,1,.n 5 [(2,5,.s),(19,1,.s)]),(640839816072462329,1,.n 3 [(2,3,.s),(7,1,.s),(179,1,.s),(63930548291347,1,.n 2 [(2,1,.s),(3,2,.s),(11,1,.s),(322881557027,1,.n 2 [(2,1,.s),(7,1,.s),(29,1,.s),(1181,1,.s),(673391,1,.n 29 [(2,1,.s),(5,1,.s),(67339,1,.n 3 [(2,1,.s),(3,3,.s),(29,1,.s)])])])])])])]),
  (269,.n 3 [(2,4,.s),(149,1,.s),(907,1,.s),(6353,1,.s),(12508415593,1,.n 5 [(2,3,.s),(3,1,.s),(19403,1,.n 2 [(2,1,.s),(89,1,.s)])])]),
  (275,.n 7 [(2,4,.s),(3,1,.s),(5,2,.s),(89,1,.s),(593,1,.s),(21364021303,1,.n 5 [(2,1,.s),(3,1,.s),(13,1,.s),(273897709,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(23,1,.s),(141769,1,.n 14 [(2,3,.s),(3,2,.s),(11,1,.s)])])])]),
  (284,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(441006466499557978856212253459,1,.n 2 [(2,1,.s),(7,2,.s),(18367,1,.n 3 [(2,1,.s),(3,1,.s),(3061,1,.s)]),(88730431,1,.n 12 [(2,1,.s),(3,1,.s),(5,1,.s),(29,1,.s),(79,1,.s)]),(2761264852109273,1,.n 3 [(2,3,.s),(2027,1,.s),(170280269617,1,.n 10 [(2,4,.s),(3,1,.s),(17,1,.s),(208676801,1,.n 3 [(2,6,.s),(5,2,.s),(130423,1,.n 3 [(2,1,.s),(3,1,.s),(21737,1,.n 5 [(2,3,.s),(11,1,.s),(13,1,.s)])])])])])])]),
  (289,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(647,1,.s),(1051,1,.s),(1217,1,.s),(3120529,1,.n 7 [(2,4,.s),(3,1,.s),(65011,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s)])])]),
  (308,.n 3 [(2,6,.s),(7,1,.s),(17,1,.s),(181,1,.s),(3457,1,.s),(57133536590925424000169,1,.n 3 [(2,3,.s),(7,1,.s),(347,1,.s),(2940177881377389049,1,.n 7 [(2,3,.s),(3,1,.s),(11,1,.s),(21593161,1,.n 11 [(2,3,.s),(3,2,.s),(5,1,.s),(59981,1,.n 2 [(2,2,.s),(5,1,.s),(2999,1,.s)])])])])]),
  (333,.n 2 [(2,2,.s),(670264622760167,1,.n 5 [(2,1,.s),(7,1,.s),(17,1,.s),(33391,1,.n 6 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s)]),(84341227,1,.n 2 [(2,1,.s),(3,1,.s),(619,1,.s),(22709,1,.n 2 [(2,2,.s),(7,1,.s),(811,1,.s)])])]),(3033493618802082971,1,.n 10 [(2,1,.s),(5,1,.s),(23,1,.s),(307,1,.s),(9181,1,.s),(4679364617,1,.n 3 [(2,3,.s),(1613,1,.s),(362629,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(1439,1,.s)])])])]),
  (289,.n 19 [(2,5,.s),(3,1,.s),(13,1,.s),(293,1,.s),(107364767,1,.n 5 [(2,1,.s),(53682383,1,.n 5 [(2,1,.s),(13,1,.s),(157,1,.s),(13151,1,.n 13 [(2,1,.s),(5,2,.s),(263,1,.s)])])]),(1500842548530643141,1,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(43,1,.s),(128389,1,.n 6 [(2,2,.s),(3,1,.s),(13,1,.s),(823,1,.s)]),(1510310899,1,.n 2 [(2,1,.s),(3,2,.s),(199,1,.s),(421639,1,.n 7 [(2,1,.s),(3,1,.s),(7,1,.s),(10039,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(239,1,.s)])])])])]),
  (293,.n 2 [(2,2,.s),(5,1,.s),(331,1,.s),(3049,1,.s),(114493,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(29,1,.s)]),(27920825447425913369,1,.n 3 [(2,3,.s),(43,1,.s),(127,1,.s),(639095986253111,1,.n 7 [(2,1,.s),(5,1,.s),(4649,1,.s),(13746956039,1,.n 11 [(2,1,.s),(19,1,.s),(361762001,1,.n 3 [(2,4,.s),(5,3,.s),(277,1,.s)])])])])]),
  (304,.n 11 [(2,4,.s),(3,1,.s),(5,2,.s),(971,1,.s),(1365251,1,.n 2 [(2,1,.s),(5,3,.s),(43,1,.s)]),(35897803,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(23,1,.s),(13691,1,.n 2 [(2,1,.s),(5,1,.s),(37,2,.s)])])]),
  (293,.n 3 [(2,3,.s),(7,1,.s),(1151,1,.s),(31455859,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(23,1,.s),(32563,1,.n 2 [(2,1,.s),(3,5,.s)])]),(34424453780283575887,1,.n 3 [(2,1,.s),(3,1,.s),(5737408963380595981,1,.n 11 [(2,2,.s),(3,2,.s),(5,1,.s),(17,1,.s),(157,1,.s),(199,1,.s),(60012490781,1,.n 2 [(2,2,.s),(5,1,.s),(11,1,.s),(272784049,1,.n 7 [(2,4,.s),(3,1,.s),(23,1,.s),(247087,1,.n 5 [(2,1,.s),(3,2,.s),(7,1,.s),(37,1,.s)])])])])])]),
  (285,.n 3 [(2,3,.s),(19,1,.s),(42849011,1,.n 6 [(2,1,.s),(5,1,.s),(17,1,.s),(269,1,.s)]),(20594230171,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(47,1,.s),(2179,1,.s)])]),
  (309,.n 3 [(2,2,.s),(61,1,.s),(3701,1,.s),(9547,1,.s),(21773,1,.n 2 [(2,2,.s),(5443,1,.s)]),(1686996606610366927,1,.n 5 [(2,1,.s),(3,1,.s),(7,2,.s),(19,1,.s),(71,1,.s),(1102159,1,.n 3 [(2,1,.s),(3,2,.s),(61231,1,.n 7 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s)])])])]),
  (237,.n 23 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(17,1,.s),(43,1,.s),(2281,1,.s),(12799,1,.n 13 [(2,1,.s),(3,4,.s)]),(76423863325124708207,1,.n 5 [(2,1,.s),(11,1,.s),(23,1,.s),(499,1,.s),(1459,1,.s),(8209,1,.s)])]),
  (311,.n 2 [(2,2,.s),(19,1,.s),(227,1,.s),(18123643,1,.n 2 [(2,1,.s),(3,3,.s),(101,1,.s)]),(1324450465689883783523,1,.n 2 [(2,1,.s),(662225232844941891761,1,.n 3 [(2,4,.s),(5,1,.s),(89,1,.s),(115013,1,.n 2 [(2,2,.s),(28753,1,.n 10 [(2,4,.s),(3,1,.s),(599,1,.s)])]),(808683904571,1,.n 2 [(2,1,.s),(5,1,.s),(10631,1,.n 11 [(2,1,.s),(5,1,.s),(1063,1,.s)]),(7606847,1,.n 5 [(2,1,.s),(13,1,.s),(307,1,.s)])])])])]),
  (286,.n 2 [(2,2,.s),(3,1,.s),(105526147,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(37,1,.s),(79,1,.s)]),(82259340164096604387127,1,.n 5 [(2,1,.s),(3,1,.s),(870593,1,.n 3 [(2,6,.s),(61,1,.s)]),(15747760465969097,1,.n 3 [(2,3,.s),(1968470058246137,1,.n 3 [(2,3,.s),(11709667,1,.n 2 [(2,1,.s),(3,2,.s),(650537,1,.n 3 [(2,3,.s),(233,1,.s)])])])])])]),
  (281,.n 5 [(2,5,.s),(3,1,.s),(2003,1,.s),(776749272107560908976876057,1,.n 15 [(2,3,.s),(3,1,.s),(7,1,.s),(11,1,.s),(13,1,.s),(383,1,.s),(22543,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(17,2,.s)]),(3744769153525801,1,.n 13 [(2,3,.s),(3,1,.s),(5,2,.s),(55219,1,.n 2 [(2,1,.s),(3,1,.s),(9203,1,.s)]),(113027797,1,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(23,1,.s),(19501,1,.n 2 [(2,2,.s),(3,1,.s),(5,3,.s)])])])])]),
  (285,.n 3 [(2,3,.s),(373,1,.s),(571717,1,.n 2 [(2,2,.s),(3,2,.s),(15881,1,.n 3 [(2,3,.s),(5,1,.s),(397,1,.s)])]),(73516200101928902400029,1,.n 2 [(2,2,.s),(8237,1,.s),(12539,1,.n 2 [(2,1,.s),(6269,1,.s)]),(177947172436249,1,.n 7 [(2,3,.s),(3,2,.s),(17,1,.s),(35491,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s)])])])]),
  (304,.n 47 [(2,4,.s),(3,2,.s),(5,1,.s),(7,1,.s),(19,1,.s),(5503,1,.s),(33340974101,1,.n 10 [(2,2,.s),(5,2,.s),(7,1,.s),(47629963,1,.n 3 [(2,1,.s),(3,2,.s),(2646109,1,.n 2 [(2,2,.s),(3,4,.s),(8167,1,.s)])])])]),
  (313,.n 17 [(2,4,.s),(3,1,.s),(43,1,.s),(90529,1,.n 7 [(2,5,.s),(3,1,.s),(23,1,.s)]),(33791963,1,.n 2 [(2,1,.s),(109,1,.s),(155009,1,.n 3 [(2,7,.s),(7,1,.s)])]),(86442525294294031,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(2881417509809801,1,.n 3 [(2,3,.s),(5,2,.s),(13,1,.s),(29,1,.s),(22157,1,.n 2 [(2,2,.s),(29,1,.s),(191,1,.s)])])])]),
  (293,.n 7 [(2,3,.s),(3,1,.s),(5,2,.s),(4282331,1,.n 2 [(2,1,.s),(5,1,.s),(13,1,.s),(32941,1,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s)])]),(63626952299,1,.n 2 [(2,1,.s),(7,1,.s),(13,3,.s),(107,1,.s)])]),
  (269,.n 3 [(2,4,.s),(11,1,.s),(1351590941,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(9654221,1,.n 2 [(2,2,.s),(5,1,.s),(482711,1,.n 11 [(2,1,.s),(5,1,.s),(48271,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(1609,1,.s)])])])]),(2080254433409494378513,1,.n 5 [(2,4,.s),(3,1,.s),(7,1,.s),(9281,1,.s),(1351621,1,.n 2 [(2,2,.s),(3,3,.s),(5,1,.s),(2503,1,.s)])])]),
  (311,.n 3 [(2,5,.s),(5,1,.s),(7,1,.s),(13,1,.s),(522167,1,.n 5 [(2,1,.s),(131,1,.s),(1993,1,.s)]),(55917119938753695607499,1,.n 2 [(2,1,.s),(17,1,.s),(19,1,.s),(479,1,.s),(30884717,1,.n 2 [(2,2,.s),(17,1,.s),(71,1,.s),(6397,1,.s)])])]),
  (283,.n 12 [(2,5,.s),(11,1,.s),(13,1,.s),(173,1,.s),(87251,1,.n 2 [(2,1,.s),(5,3,.s),(349,1,.s)]),(3105979900901013244951,1,.n 6 [(2,1,.s),(3,2,.s),(5,2,.s),(599,1,.s),(60138269,1,.n 2 [(2,2,.s),(19,2,.s),(41647,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(631,1,.s)])])])]),
  (286,.n 11 [(2,3,.s),(3,1,.s),(13,1,.s),(37,1,.s),(125003,1,.n 2 [(2,1,.s),(62501,1,.n 2 [(2,2,.s),(5,6,.s)])]),(132035919619079057907079,1,.n 3 [(2,1,.s),(3,2,.s),(13,1,.s),(19,1,.s),(2499793,1,.n 10 [(2,4,.s),(3,1,.s),(19,1,.s),(2741,1,.s)]),(11880058758301,1,.n 10 [(2,2,.s),(3,2,.s),(5,2,.s),(1697,1,.s),(7778471,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(111121,1,.n 7 [(2,4,.s),(3,1,.s),(5,1,.s),(463,1,.s)])])])])]),
  (261,.n 3 [(2,7,.s),(29,1,.s),(19271711,1,.n 14 [(2,1,.s),(5,1,.s),(17,1,.s),(113363,1,.n 2 [(2,1,.s),(56681,1,.n 3 [(2,3,.s),(5,1,.s),(13,1,.s)])])]),(16332891068671001309993,1,.n 3 [(2,3,.s),(13,1,.s),(157047029506451935673,1,.n 3 [(2,3,.s),(31,1,.s),(281,1,.s),(60679,1,.n 3 [(2,1,.s),(3,2,.s),(3371,1,.s)]),(37139265511,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(1237975517,1,.n 2 [(2,2,.s),(309493879,1,.n 3 [(2,1,.s),(3,1,.s),(51582313,1,.n 5 [(2,3,.s),(3,3,.s),(47,1,.s)])])])])])])]),
  (294,.n 3 [(2,3,.s),(93557,1,.n 2 [(2,2,.s),(19,1,.s),(1231,1,.s)]),(20424731,1,.n 2 [(2,1,.s),(5,1,.s),(1087,1,.s)]),(33580031,1,.n 7 [(2,1,.s),(5,1,.s),(11,1,.s),(19,1,.s),(16067,1,.n 2 [(2,1,.s),(29,1,.s),(277,1,.s)])])]),
  (293,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(277,1,.s),(457,1,.s),(54761116843,1,.n 2 [(2,1,.s),(3,2,.s),(3042284269,1,.n 2 [(2,2,.s),(3,1,.s),(2377,1,.s),(106657,1,.n 5 [(2,5,.s),(3,1,.s),(11,1,.s)])])])]),
  (326,.n 3 [(2,4,.s),(17,1,.s),(53,1,.s),(2237,1,.s),(4357,1,.s),(22532734040976554740259,1,.n 2 [(2,1,.s),(19,1,.s),(1165627159,1,.n 3 [(2,1,.s),(3,1,.s),(194271193,1,.n 5 [(2,3,.s),(3,2,.s),(2698211,1,.n 6 [(2,1,.s),(5,1,.s),(41,1,.s),(6581,1,.s)])])]),(508710423149,1,.n 2 [(2,2,.s),(127177605787,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(97,1,.s),(181,1,.s)])])])]),
  (317,.n 3 [(2,7,.s),(7,1,.s),(389,1,.s),(239215208191,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(61,1,.s),(79,1,.s)])]),
  (299,.n 2 [(2,2,.s),(5,1,.s),(9079223938165748077562108739173,1,.n 2 [(2,2,.s),(683,1,.s),(1571,1,.s),(15232159,1,.n 3 [(2,1,.s),(3,3,.s),(311,1,.s)]),(138877018297657639,1,.n 17 [(2,1,.s),(3,1,.s),(83,1,.s),(271,1,.s),(1029038799461,1,.n 3 [(2,2,.s),(5,1,.s),(7,1,.s),(7350277139,1,.n 2 [(2,1,.s),(45659,1,.n 2 [(2,1,.s),(37,1,.s),(617,1,.s)])])])])])]),
  (296,.n 5 [(2,4,.s),(3,1,.s),(109,1,.s),(1522331,1,.n 2 [(2,1,.s),(5,1,.s),(41,1,.s),(47,1,.s)]),(24143944457582324729993,1,.n 3 [(2,3,.s),(11,1,.s),(4943,1,.s),(158786393,1,.n 3 [(2,3,.s),(17,1,.s),(1167547,1,.n 2 [(2,1,.s),(3,1,.s),(194591,1,.n 11 [(2,1,.s),(5,1,.s),(11,1,.s),(29,1,.s)])])])])]),
  (234,.n 3 [(2,2,.s),(7,1,.s),(283,1,.s),(1616931674281365043407821278687,1,.n 3 [(2,1,.s),(3,3,.s),(29,1,.s),(3089637706943,1,.n 5 [(2,1,.s),(17,1,.s),(31,1,.s),(67,1,.s),(281,1,.s)])])]),
  (261,.n 3 [(2,7,.s),(7,1,.s),(173,1,.s),(1407057191,1,.n 7 [(2,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(17,2,.s)]),(9464928529375755647,1,.n 5 [(2,1,.s),(7,1,.s),(109,1,.s),(953983,1,.n 5 [(2,1,.s),(3,2,.s),(52999,1,.n 3 [(2,1,.s),(3,1,.s),(11,2,.s)])]),(6501628787,1,.n 2 [(2,1,.s),(263,1,.s),(857,1,.s)])])]),
  (324,.n 2 [(2,2,.s),(5,1,.s),(23,1,.s),(63691,1,.n 15 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s)]),(82744010400943999570407979,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(487,1,.s),(1013,1,.s),(430883,1,.n 2 [(2,1,.s),(17,1,.s),(19,1,.s),(23,1,.s)])])]),
  (293,.n 17 [(2,3,.s),(3,1,.s),(181,1,.s),(269,1,.s),(3169,1,.s),(128621,1,.n 2 [(2,2,.s),(5,1,.s),(59,1,.s)]),(569209651764536977,1,.n 10 [(2,4,.s),(3,1,.s),(23,1,.s),(29,1,.s),(127,1,.s),(67217,1,.n 3 [(2,4,.s),(4201,1,.s)])])]),
  (321,.n 2 [(2,2,.s),(31,1,.s),(997,1,.s),(557369,1,.n 3 [(2,3,.s),(7,1,.s),(37,1,.s)]),(20147131,1,.n 2 [(2,1,.s),(3,5,.s),(5,1,.s),(8291,1,.s)])]),
  (293,.n 11 [(2,3,.s),(5,1,.s),(2381,1,.s),(6449659,1,.n 2 [(2,1,.s),(3,1,.s),(29,1,.s),(101,1,.s)]),(3044483789,1,.n 2 [(2,2,.s),(12959,1,.n 7 [(2,1,.s),(11,1,.s),(19,1,.s)]),(58733,1,.n 2 [(2,2,.s),(14683,1,.n 3 [(2,1,.s),(3,1,.s),(2447,1,.s)])])])]),
  (294,.n 6 [(2,3,.s),(5,1,.s),(11,2,.s),(1451,1,.s),(2579922939263,1,.n 5 [(2,1,.s),(643,1,.s),(2006160917,1,.n 2 [(2,2,.s),(2917,1,.s),(171937,1,.n 5 [(2,5,.s),(3,3,.s)])])])]),
  (285,.n 5 [(2,3,.s),(3,3,.s),(7,1,.s),(27442646320501,1,.n 7 [(2,2,.s),(3,2,.s),(5,3,.s),(31,1,.s),(181,1,.s)])]),
  (330,.n 14 [(2,2,.s),(3,1,.s),(7,1,.s),(13,1,.s),(17,1,.s),(31,1,.s),(157,1,.s),(1879,1,.s),(32087482912381914595943,1,.n 5 [(2,1,.s),(7,2,.s),(13,1,.s),(109,1,.s),(5214197,1,.n 2 [(2,2,.s),(13,1,.s),(197,1,.s)])])]),
  (285,.n 2 [(2,2,.s),(7243,1,.s),(60763,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(19,1,.s)]),(165772303,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(1454143,1,.n 3 [(2,1,.s),(3,1,.s),(242357,1,.n 2 [(2,2,.s),(60589,1,.n 2 [(2,2,.s),(3,4,.s)])])])])]),
  (313,.n 2 [(2,2,.s),(11,1,.s),(17,1,.s),(787,1,.s),(10069,1,.n 2 [(2,2,.s),(3,1,.s),(839,1,.s)]),(30109,1,.n 2 [(2,2,.s),(3,1,.s),(13,1,.s),(193,1,.s)]),(3483116310679812133,1,.n 6 [(2,2,.s),(3,1,.s),(47,1,.s),(1481,1,.s),(4169978487173,1,.n 2 [(2,2,.s),(14081,1,.n 3 [(2,8,.s)]),(74035553,1,.n 3 [(2,5,.s),(19,1,.s),(263,1,.s)])])])]),
  (293,.n 3 [(2,3,.s),(5,1,.s),(23,1,.s),(1627,1,.s),(31663,1,.n 3 [(2,1,.s),(3,2,.s),(1759,1,.s)]),(17768689457,1,.n 3 [(2,4,.s),(7,1,.s),(158649013,1,.n 2 [(2,2,.s),(3,2,.s),(19,1,.s),(231943,1,.n 3 [(2,1,.s),(3,1,.s),(29,1,.s),(31,1,.s)])])])]),
  (257,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(6873961,1,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(57283,1,.n 2 [(2,1,.s),(3,1,.s),(9547,1,.s)])]),(3431795177958541864647941,1,.n 2 [(2,2,.s),(5,1,.s),(7,1,.s),(463,1,.s),(52943461554436005317,1,.n 2 [(2,2,.s),(727,1,.s),(439969,1,.n 7 [(2,5,.s),(3,1,.s),(4583,1,.s)]),(41380511383,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(43,1,.s),(7637599,1,.n 6 [(2,1,.s),(3,3,.s),(67,1,.s)])])])])]),
  (272,.n 3 [(2,3,.s),(151,1,.s),(2203,1,.s),(833157392756662615037244833,1,.n 3 [(2,5,.s),(7814525203,1,.n 2 [(2,1,.s),(3,2,.s),(11,1,.s),(39467299,1,.n 10 [(2,1,.s),(3,1,.s),(13,1,.s),(53,1,.s),(9547,1,.s)])]),(3331765890735167,1,.n 5 [(2,1,.s),(167,1,.s),(217681,1,.n 22 [(2,4,.s),(3,1,.s),(5,1,.s),(907,1,.s)])])])]),
  (306,.n 3 [(2,3,.s),(937,1,.s),(77817332516171,1,.n 6 [(2,1,.s),(5,1,.s),(13,1,.s),(17,1,.s),(35211462677,1,.n 2 [(2,2,.s),(13,1,.s),(677143513,1,.n 5 [(2,3,.s),(3,2,.s),(37,1,.s),(157,1,.s)])])])]),
  (311,.n 6 [(2,5,.s),(5,1,.s),(131,1,.s),(3391,1,.s),(7813917831707964020253947,1,.n 2 [(2,1,.s),(11,1,.s),(355178083259452910011543,1,.n 3 [(2,1,.s),(3,2,.s),(13,1,.s),(457,1,.s),(28961,1,.n 3 [(2,5,.s),(5,1,.s),(181,1,.s)]),(114683396879719,1,.n 3 [(2,1,.s),(3,2,.s),(107,1,.s),(163129,1,.n 11 [(2,3,.s),(3,1,.s),(7,1,.s),(971,1,.s)])])])])]),
  (316,.n 15 [(2,3,.s),(3,1,.s),(23,1,.s),(197,1,.s),(8429031504302335220659992323,1,.n 2 [(2,1,.s),(1201,1,.s),(254916827873,1,.n 3 [(2,5,.s),(7,1,.s),(19993,1,.n 10 [(2,3,.s),(3,1,.s),(7,2,.s)])])])]),
  (308,.n 6 [(2,2,.s),(3,2,.s),(7,1,.s),(17,1,.s),(1097,1,.s),(20091737,1,.n 3 [(2,3,.s),(7,1,.s),(499,1,.s)]),(5151642745408537687,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(11,1,.s),(30610553,1,.n 3 [(2,3,.s),(7,1,.s),(546617,1,.n 5 [(2,3,.s),(7,1,.s),(43,1,.s)])])])]),
  (276,.n 2 [(2,2,.s),(23,1,.s),(3405002728153163,1,.n 2 [(2,1,.s),(19,1,.s),(181,1,.s),(353,1,.s),(421,1,.s)])]),
  (301,.n 5 [(2,3,.s),(3,1,.s),(29,1,.s),(755983500385287172069507380811,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(2039789,1,.n 2 [(2,2,.s),(509947,1,.n 2 [(2,1,.s),(3,1,.s),(84991,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(2833,1,.s)])])]),(1482033811,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(1609,1,.s)])])]),
  (321,.n 2 [(2,2,.s),(13,1,.s),(181,1,.s),(180710075923550219139639044893,1,.n 2 [(2,2,.s),(3,1,.s),(43,1,.s),(73,1,.s),(4797442814153929572571919,1,.n 7 [(2,1,.s),(7,1,.s),(2548933,1,.n 2 [(2,2,.s),(3,1,.s),(212411,1,.n 2 [(2,1,.s),(5,1,.s),(11,1,.s),(1931,1,.s)])]),(134438404903259789,1,.n 2 [(2,2,.s),(53,1,.s),(653,1,.s),(971123153683,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(173,1,.s),(5233,1,.s)])])])])]),
  (313,.n 3 [(2,4,.s),(23,2,.s),(43,1,.s),(67,2,.s),(137,1,.s),(1933,1,.s),(144383,1,.n 5 [(2,1,.s),(7,1,.s),(10313,1,.n 3 [(2,3,.s),(1289,1,.s)])])]),
  (294,.n 19 [(2,3,.s),(3,1,.s),(131,1,.s),(290721833406681311529438453347,1,.n 2 [(2,1,.s),(19,1,.s),(5282870267,1,.n 2 [(2,1,.s),(59,1,.s),(397,1,.s),(112771,1,.n 2 [(2,1,.s),(3,2,.s),(5,1,.s),(7,1,.s)])]),(1448185205516749201,1,.n 7 [(2,4,.s),(3,2,.s),(5,2,.s),(8274527,1,.n 5 [(2,1,.s),(13,1,.s),(23,1,.s),(101,1,.s)])])])]),
  (313,.n 5 [(2,5,.s),(3,1,.s),(17,1,.s),(9228251,1,.n 2 [(2,1,.s),(5,3,.s),(36913,1,.n 5 [(2,4,.s),(3,1,.s),(769,1,.s)])]),(51027110976046829779021,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(421,1,.s),(1023083,1,.n 2 [(2,1,.s),(511541,1,.n 2 [(2,2,.s),(5,1,.s),(25577,1,.n 3 [(2,3,.s),(23,1,.s)])])]),(1376737,1,.n 5 [(2,5,.s),(3,1,.s),(14341,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(239,1,.s)])])])]),
  (304,.n 34 [(2,9,.s),(3,1,.s),(7,1,.s),(11,1,.s),(435103,1,.n 3 [(2,1,.s),(3,1,.s),(127,1,.s)]),(3583128557,1,.n 2 [(2,2,.s),(7,1,.s),(17,1,.s),(349,1,.s)])]),
  (287,.n 3 [(2,3,.s),(168127,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(4003,1,.s)]),(1451179,1,.n 3 [(2,1,.s),(3,2,.s),(80621,1,.n 2 [(2,2,.s),(5,1,.s),(29,1,.s)])]),(8392747457,1,.n 3 [(2,6,.s),(7459,1,.s)])]),
  (279,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(1331756626933,1,.n 5 [(2,2,.s),(3,3,.s),(29,1,.s),(425209651,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(61,1,.s),(46471,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(1549,1,.s)])])]),(21218013791301032683,1,.n 3 [(2,1,.s),(3,1,.s),(6221,1,.s),(9300497,1,.n 3 [(2,4,.s),(17,1,.s),(31,1,.s)])])]),
  (299,.n 11 [(2,7,.s),(3,2,.s),(7,1,.s),(97,1,.s),(783829,1,.n 2 [(2,2,.s),(3,2,.s),(21773,1,.n 2 [(2,2,.s),(5443,1,.s)])]),(1552498404642618875399,1,.n 11 [(2,1,.s),(11,1,.s),(109,1,.s),(223,1,.s),(233,1,.s),(5099,1,.s)])]),
  (254,.n 23 [(2,4,.s),(3,1,.s),(5,1,.s),(78803,1,.n 2 [(2,1,.s),(31,2,.s)]),(9045506775559,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(59,1,.s),(2741,1,.s)])]),
  (233,.n 5 [(2,4,.s),(3,1,.s),(11,1,.s),(43,1,.s),(281,1,.s),(15795565969835901561789807389,1,.n 2 [(2,2,.s),(41,1,.s),(167,1,.s),(714577,1,.n 5 [(2,4,.s),(3,1,.s),(14887,1,.n 3 [(2,1,.s),(3,2,.s),(827,1,.s)])]),(807097196921641513,1,.n 11 [(2,3,.s),(3,1,.s),(33629049871735063,1,.n 3 [(2,1,.s),(3,1,.s),(9322393,1,.n 5 [(2,3,.s),(3,1,.s),(17,1,.s),(73,1,.s)]),(601223489,1,.n 3 [(2,6,.s),(599,1,.s)])])])])]),
  (279,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(148667,1,.n 2 [(2,1,.s),(7,2,.s),(37,1,.s)]),(314287022537,1,.n 3 [(2,3,.s),(2447,1,.s),(16054711,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(89,1,.s)])])])
]

private def chunk9 : List (ℕ × PockCert) := [
  (287,.n 7 [(2,3,.s),(3,1,.s),(211,1,.s),(543715185447128402067537817247,1,.n 5 [(2,1,.s),(61,1,.s),(63099731,1,.n 2 [(2,1,.s),(5,1,.s),(6309973,1,.n 2 [(2,2,.s),(3,2,.s),(175277,1,.n 2 [(2,2,.s),(29,1,.s),(1511,1,.s)])])]),(70629173489301911353,1,.n 5 [(2,3,.s),(3,2,.s),(11,1,.s),(4229,1,.s),(1764199,1,.n 6 [(2,1,.s),(3,2,.s),(98011,1,.n 7 [(2,1,.s),(3,4,.s),(5,1,.s)])])])])]),
  (146,.n 2 [(2,2,.s),(5,2,.s),(119293,1,.n 5 [(2,2,.s),(3,1,.s),(9941,1,.s)]),(216931308091,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(1033006229,1,.n 2 [(2,2,.s),(2459,1,.s),(105023,1,.n 5 [(2,1,.s),(52511,1,.n 7 [(2,1,.s),(5,1,.s),(59,1,.s)])])])]),(14673988965413397283,1,.n 11 [(2,1,.s),(3,1,.s),(13,1,.s),(19,1,.s),(9901477034691901,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(7,1,.s),(4714989064139,1,.n 2 [(2,1,.s),(71,1,.s),(2239,1,.s),(14829901,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(49433,1,.n 3 [(2,3,.s),(37,1,.s)])])])])])]),
  (301,.n 5 [(2,3,.s),(3,3,.s),(17,1,.s),(902524954033,1,.n 10 [(2,4,.s),(3,2,.s),(13,1,.s),(482118031,1,.n 3 [(2,1,.s),(3,2,.s),(5,1,.s),(5356867,1,.n 3 [(2,1,.s),(3,1,.s),(269,1,.s),(3319,1,.s)])])]),(382230013542072071,1,.n 19 [(2,1,.s),(5,1,.s),(38223001354207207,1,.n 3 [(2,1,.s),(3,1,.s),(23357,1,.n 2 [(2,2,.s),(5839,1,.s)]),(272744797093,1,.n 2 [(2,2,.s),(3,1,.s),(181,1,.s),(8009,1,.s)])])])]),
  (14,.n 13 [(2,4,.s),(3,1,.s),(5,3,.s),(7,1,.s),(47,1,.s),(1867,1,.s),(14743763,1,.n 2 [(2,1,.s),(11,1,.s),(167,1,.s),(4013,1,.s)]),(2623446913386388025361197,1,.n 2 [(2,2,.s),(139,1,.s),(2843,1,.s),(102481,1,.n 13 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s)]),(2751253,1,.n 5 [(2,2,.s),(3,1,.s),(7,2,.s),(4679,1,.s)])])]),
  (320,.n 3 [(2,3,.s),(13,1,.s),(73,1,.s),(151,1,.s),(877,1,.s),(1724278552209983707541267,1,.n 2 [(2,1,.s),(13,1,.s),(1734133,1,.n 2 [(2,2,.s),(3,1,.s),(144511,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(4817,1,.s)])]),(38242975512391577,1,.n 3 [(2,3,.s),(29,1,.s),(164840411691343,1,.n 6 [(2,1,.s),(3,2,.s),(181,1,.s),(11939,1,.n 2 [(2,1,.s),(47,1,.s),(127,1,.s)])])])])]),
  (325,.n 3 [(2,6,.s),(5,1,.s),(211,1,.s),(197893,1,.n 2 [(2,2,.s),(3,2,.s),(23,1,.s)]),(11003437243,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(47,1,.s),(1858061,1,.n 2 [(2,2,.s),(5,1,.s),(61,1,.s),(1523,1,.s)])])]),
  (185,.n 19 [(2,8,.s),(3,2,.s),(7,1,.s),(11,1,.s),(17,1,.s),(23,1,.s),(60747814474009168843263774119,1,.n 19 [(2,1,.s),(19,1,.s),(607337,1,.n 3 [(2,3,.s),(89,1,.s),(853,1,.s)]),(2632190524674854012953,1,.n 5 [(2,3,.s),(3,1,.s),(298093,1,.n 5 [(2,2,.s),(3,1,.s),(24841,1,.n 14 [(2,3,.s),(3,3,.s)])]),(423769,1,.n 7 [(2,3,.s),(3,1,.s),(17657,1,.n 3 [(2,3,.s),(2207,1,.s)])])])])]),
  (302,.n 5 [(2,4,.s),(11,1,.s),(17,1,.s),(79,1,.s),(7052735114342015330743706347,1,.n 2 [(2,1,.s),(3,1,.s),(449,1,.s),(3001,1,.s),(102677,1,.n 3 [(2,2,.s),(7,1,.s),(19,1,.s)]),(8496123469130467,1,.n 3 [(2,1,.s),(3,2,.s),(13,1,.s),(79,1,.s),(7583,1,.s)])])]),
  (338,.n 2 [(2,2,.s),(5,1,.s),(115783,1,.n 13 [(2,1,.s),(3,1,.s),(23,1,.s),(839,1,.s)]),(6921380844824389447850975393,1,.n 3 [(2,5,.s),(23,1,.s),(839,1,.s),(307691,1,.n 2 [(2,1,.s),(5,1,.s),(29,1,.s),(1061,1,.s)]),(16750859,1,.n 2 [(2,1,.s),(163,1,.s),(51383,1,.n 5 [(2,1,.s),(23,1,.s),(1117,1,.s)])])])]),
  (316,.n 2 [(2,2,.s),(3,2,.s),(17,1,.s),(23,1,.s),(37,1,.s),(443,1,.s),(787289,1,.n 3 [(2,3,.s),(98411,1,.n 2 [(2,1,.s),(5,1,.s),(13,1,.s),(757,1,.s)])]),(8036803053146943067,1,.n 2 [(2,1,.s),(3,1,.s),(1339467175524490511,1,.n 7 [(2,1,.s),(5,1,.s),(133946717552449051,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(23,1,.s),(786889,1,.n 14 [(2,3,.s),(3,3,.s),(3643,1,.s)])])])])]),
  (239,.n 11 [(2,4,.s),(3,1,.s),(5,1,.s),(7,1,.s),(23,1,.s),(37,2,.s),(97,1,.s),(49523,1,.n 2 [(2,1,.s),(11,1,.s),(2251,1,.s)]),(595815882127549710713,1,.n 3 [(2,3,.s),(74476985265943713839,1,.n 7 [(2,1,.s),(7,1,.s),(11,1,.s),(601,1,.s),(804686834344747,1,.n 2 [(2,1,.s),(3,1,.s),(17,1,.s),(35879,1,.n 7 [(2,1,.s),(17939,1,.n 2 [(2,1,.s),(8969,1,.s)])]),(219880337,1,.n 3 [(2,4,.s),(13,1,.s),(1057117,1,.n 5 [(2,2,.s),(3,1,.s),(88093,1,.n 2 [(2,2,.s),(3,2,.s),(2447,1,.s)])])])])])])]),
  (283,.n 10 [(2,2,.s),(3,4,.s),(5,1,.s),(41,1,.s),(349,1,.s),(1217,1,.s),(279074050955551487803561,1,.n 34 [(2,3,.s),(3,1,.s),(5,1,.s),(29,1,.s),(5141668583,1,.n 5 [(2,1,.s),(2570834291,1,.n 2 [(2,1,.s),(5,1,.s),(997,1,.s),(257857,1,.n 7 [(2,6,.s),(3,1,.s),(17,1,.s)])])])])]),
  (346,.n 2 [(2,2,.s),(5,2,.s),(11,2,.s),(260983993,1,.n 5 [(2,3,.s),(3,1,.s),(29,1,.s),(374977,1,.n 5 [(2,6,.s),(3,3,.s)])]),(14615264841339458746783,1,.n 3 [(2,1,.s),(3,2,.s),(71,1,.s),(7088173,1,.n 5 [(2,2,.s),(3,1,.s),(7,1,.s),(13,1,.s),(6491,1,.s)]),(1613398047253,1,.n 2 [(2,2,.s),(3,1,.s),(134449837271,1,.n 7 [(2,1,.s),(5,1,.s),(7,2,.s),(677,1,.s),(405299,1,.n 2 [(2,1,.s),(37,1,.s),(5477,1,.s)])])])])]),
  (332,.n 3 [(2,7,.s),(16637524753,1,.n 5 [(2,4,.s),(3,1,.s),(163,1,.s),(373,1,.s)]),(3467105136695870608259,1,.n 2 [(2,1,.s),(223,1,.s),(443,1,.s),(7459,1,.s),(2352598519279,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(56014250459,1,.n 2 [(2,1,.s),(28007125229,1,.n 2 [(2,2,.s),(7001781307,1,.n 3 [(2,1,.s),(3,1,.s),(13,1,.s),(7673,1,.s)])])])])])]),
  (308,.n 5 [(2,2,.s),(3,4,.s),(31,1,.s),(5389907,1,.n 2 [(2,1,.s),(811,1,.s),(3323,1,.s)]),(35682557027181646311949,1,.n 2 [(2,2,.s),(3,1,.s),(2973546418931803859329,1,.n 7 [(2,7,.s),(3,3,.s),(5323,1,.s),(981287,1,.n 5 [(2,1,.s),(490643,1,.n 2 [(2,1,.s),(245321,1,.n 3 [(2,3,.s),(5,1,.s),(6133,1,.s)])])])])])]),
  (308,.n 3 [(2,6,.s),(23451433,1,.n 15 [(2,3,.s),(3,1,.s),(17,1,.s),(229,1,.s)]),(1368911008999530982108051,1,.n 10 [(2,1,.s),(3,1,.s),(5,2,.s),(9126073393330206547387,1,.n 14 [(2,1,.s),(3,2,.s),(46301,1,.n 2 [(2,2,.s),(5,2,.s),(463,1,.s)]),(26427229,1,.n 6 [(2,2,.s),(3,1,.s),(2202269,1,.n 2 [(2,2,.s),(313,1,.s),(1759,1,.s)])])])])]),
  (309,.n 3 [(2,6,.s),(37,1,.s),(61,1,.s),(18336739,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(331,1,.s)]),(573477977,1,.n 3 [(2,3,.s),(71684747,1,.n 2 [(2,1,.s),(7,2,.s),(97,1,.s)])])]),
  (293,.n 2 [(2,2,.s),(506491,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(16883,1,.n 2 [(2,1,.s),(23,1,.s),(367,1,.s)])]),(22350091,1,.n 11 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(71,1,.s)]),(131980687419700198147,1,.n 2 [(2,1,.s),(3,1,.s),(3317879,1,.n 11 [(2,1,.s),(359,1,.s),(4621,1,.s)]),(6629771982829,1,.n 2 [(2,2,.s),(3,1,.s),(4013,1,.s),(137672813,1,.n 2 [(2,2,.s),(1153,1,.s),(29851,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(199,1,.s)])])])])]),
  (306,.n 2 [(2,2,.s),(5,1,.s),(59,1,.s),(61,1,.s),(233,1,.s),(757,1,.s),(3583,1,.s),(28437901,1,.n 6 [(2,2,.s),(3,1,.s),(5,2,.s),(94793,1,.n 3 [(2,3,.s),(17,2,.s)])])]),
  (326,.n 19 [(2,2,.s),(5,1,.s),(13,1,.s),(101,1,.s),(145172108177424198322386111517,1,.n 2 [(2,2,.s),(3,1,.s),(389,1,.s),(829,1,.s),(32323,1,.n 2 [(2,1,.s),(3,1,.s),(5387,1,.s)]),(1160609559921722111,1,.n 11 [(2,1,.s),(5,1,.s),(29,1,.s),(67,1,.s),(59732864638277,1,.n 2 [(2,2,.s),(29,1,.s),(8269,1,.s),(62273369,1,.n 3 [(2,3,.s),(37,1,.s),(101,1,.s)])])])])]),
  (177,.n 2 [(2,2,.s),(5,2,.s),(1136041,1,.n 31 [(2,3,.s),(3,1,.s),(5,1,.s),(9467,1,.s)]),(154710761391770869632349681759,1,.n 11 [(2,1,.s),(3,3,.s),(23116501,1,.n 2 [(2,2,.s),(3,2,.s),(5,3,.s),(11,1,.s)]),(77916961,1,.n 7 [(2,5,.s),(3,2,.s),(5,1,.s),(11,1,.s)])])]),
  (304,.n 23 [(2,4,.s),(3,1,.s),(5,1,.s),(11,1,.s),(109313,1,.n 3 [(2,8,.s),(7,1,.s)]),(13114563734316665384030011,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(349,1,.s),(1252584883888888766383,1,.n 3 [(2,1,.s),(3,3,.s),(9209,1,.s),(28652717,1,.n 2 [(2,2,.s),(7163179,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(108533,1,.n 2 [(2,2,.s),(43,1,.s),(631,1,.s)])])])])])]),
  (219,.n 2 [(2,2,.s),(269,1,.s),(2303533,1,.n 2 [(2,2,.s),(3,3,.s),(7,1,.s),(11,1,.s)]),(29130649,1,.n 23 [(2,3,.s),(3,1,.s),(19,1,.s),(193,1,.s)]),(63314891,1,.n 2 [(2,1,.s),(5,1,.s),(83,1,.s),(76283,1,.n 2 [(2,1,.s),(43,1,.s),(887,1,.s)])])]),
  (301,.n 5 [(2,3,.s),(3,1,.s),(31,1,.s),(750353,1,.n 3 [(2,4,.s),(23,1,.s),(2039,1,.s)]),(7912823,1,.n 5 [(2,1,.s),(373,1,.s),(10607,1,.n 5 [(2,1,.s),(5303,1,.s)])]),(1191837726436231991,1,.n 7 [(2,1,.s),(5,1,.s),(17,1,.s),(79,1,.s),(887,1,.s),(85829,1,.n 2 [(2,2,.s),(43,1,.s),(499,1,.s)])])]),
  (273,.n 3 [(2,4,.s),(323523831473,1,.n 3 [(2,4,.s),(17,1,.s),(47,1,.s),(1889,1,.s)]),(7478554753484432492621,1,.n 2 [(2,2,.s),(5,1,.s),(4679,1,.s),(79916165350335889,1,.n 17 [(2,4,.s),(3,1,.s),(7,1,.s),(19,2,.s),(57737,1,.n 3 [(2,3,.s),(7,1,.s),(1031,1,.s)])])])]),
  (302,.n 3 [(2,4,.s),(1837836505757129,1,.n 3 [(2,3,.s),(19,1,.s),(79,1,.s),(153051008141,1,.n 2 [(2,2,.s),(5,1,.s),(7652550407,1,.n 5 [(2,1,.s),(61,1,.s),(163,1,.s),(384821,1,.n 2 [(2,2,.s),(5,1,.s),(71,1,.s)])])])]),(192327631851343379,1,.n 2 [(2,1,.s),(13,3,.s),(43,1,.s),(25463,1,.n 5 [(2,1,.s),(29,1,.s),(439,1,.s)])])]),
  (320,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(823,1,.s),(2039,1,.s),(2131,1,.s),(6673,1,.s),(165589,1,.n 2 [(2,2,.s),(3,1,.s),(13799,1,.n 7 [(2,1,.s),(6899,1,.s)])])]),
  (326,.n 3 [(2,5,.s),(135052418521296148877415743397563,1,.n 2 [(2,1,.s),(7,1,.s),(214559,1,.n 7 [(2,1,.s),(107279,1,.n 7 [(2,1,.s),(53639,1,.n 11 [(2,1,.s),(13,1,.s),(2063,1,.s)])])]),(44960133683274646693056037,1,.n 2 [(2,2,.s),(3,1,.s),(67,1,.s),(4464206777,1,.n 3 [(2,3,.s),(558025847,1,.n 5 [(2,1,.s),(7,1,.s),(3209,1,.s)])]),(12526427891017,1,.n 7 [(2,3,.s),(3,2,.s),(13,1,.s),(43013,1,.n 2 [(2,2,.s),(10753,1,.n 5 [(2,9,.s)])])])])])]),
  (304,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(41,1,.s),(25889,1,.n 3 [(2,5,.s),(809,1,.s)]),(22786553030480002295922011,1,.n 6 [(2,1,.s),(5,1,.s),(31,1,.s),(353,1,.s),(463,1,.s),(449739718033896089,1,.n 3 [(2,3,.s),(37,1,.s),(14033,1,.n 3 [(2,4,.s),(877,1,.s)]),(108272709991,1,.n 3 [(2,1,.s),(3,3,.s),(5,1,.s),(23,2,.s),(758053,1,.n 2 [(2,2,.s),(3,3,.s),(7019,1,.s)])])])])]),
  (326,.n 3 [(2,5,.s),(7,1,.s),(41,1,.s),(490069200392082923976876620389,1,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(5834157147524796714010435957,1,.n 2 [(2,2,.s),(3,1,.s),(127,1,.s),(687523,1,.n 2 [(2,1,.s),(3,1,.s),(11,2,.s),(947,1,.s)]),(12735967,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(47,1,.s)])])])]),
  (324,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(107,1,.s),(2273,1,.s),(8627,1,.s),(4186591,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(17,1,.s),(8209,1,.s)])]),
  (284,.n 22 [(2,3,.s),(3,3,.s),(5,1,.s),(37,1,.s),(735898126466487392186581143007,1,.n 3 [(2,1,.s),(3,1,.s),(19,1,.s),(6455246723390240282338431079,1,.n 3 [(2,1,.s),(3,1,.s),(626033,1,.n 3 [(2,4,.s),(11,1,.s),(3557,1,.s)]),(1640413097,1,.n 3 [(2,3,.s),(7,1,.s),(17,1,.s),(1063,1,.s)])])])]),
  (269,.n 7 [(2,5,.s),(5,1,.s),(11,1,.s),(193,1,.s),(397361,1,.n 3 [(2,4,.s),(5,1,.s),(4967,1,.s)]),(617011,1,.n 10 [(2,1,.s),(3,1,.s),(5,1,.s),(131,1,.s)]),(2108759,1,.n 7 [(2,1,.s),(67,1,.s),(15737,1,.n 3 [(2,3,.s),(7,1,.s),(281,1,.s)])])]),
  (259,.n 13 [(2,3,.s),(3,1,.s),(41,1,.s),(191,1,.s),(986759104339740676417787391557,1,.n 2 [(2,2,.s),(246689776084935169104446847889,1,.n 11 [(2,4,.s),(3,3,.s),(3907,1,.s),(68700642469,1,.n 10 [(2,2,.s),(3,1,.s),(2819,1,.s),(2030881,1,.n 11 [(2,5,.s),(3,1,.s),(5,1,.s),(4231,1,.s)])])])])]),
  (321,.n 11 [(2,5,.s),(3,1,.s),(5,1,.s),(19,1,.s),(1482301,1,.n 6 [(2,2,.s),(3,5,.s),(5,2,.s)]),(320566473598268219212459,1,.n 3 [(2,1,.s),(3,2,.s),(293,1,.s),(60782418202174482217,1,.n 5 [(2,3,.s),(3,1,.s),(13,1,.s),(194815442955687443,1,.n 2 [(2,1,.s),(7,1,.s),(43,1,.s),(137,1,.s),(2362143741733,1,.n 2 [(2,2,.s),(3,2,.s),(19,1,.s),(53,1,.s),(65158991,1,.n 7 [(2,1,.s),(5,1,.s),(13,1,.s),(501223,1,.n 5 [(2,1,.s),(3,1,.s),(83537,1,.n 3 [(2,4,.s),(23,1,.s)])])])])])])])]),
  (345,.n 3 [(2,4,.s),(208285367492099,1,.n 2 [(2,1,.s),(13,1,.s),(19,1,.s),(4969,1,.s),(84852143,1,.n 5 [(2,1,.s),(42426071,1,.n 7 [(2,1,.s),(5,1,.s),(109,1,.s),(38923,1,.n 2 [(2,1,.s),(3,1,.s),(13,1,.s),(499,1,.s)])])])]),(12268205579853778739,1,.n 2 [(2,1,.s),(23,1,.s),(266700121301169103,1,.n 3 [(2,1,.s),(3,1,.s),(3539,1,.s),(12560050923103,1,.n 5 [(2,1,.s),(3,3,.s),(43,1,.s),(5409151991,1,.n 11 [(2,1,.s),(5,1,.s),(11,1,.s),(19,1,.s),(563,1,.s)])])])])]),
  (284,.n 14 [(2,3,.s),(3,2,.s),(26861,1,.n 2 [(2,2,.s),(5,1,.s),(17,1,.s)]),(21442841281789613292817173289,1,.n 17 [(2,3,.s),(3,1,.s),(13,1,.s),(379,1,.s),(181337877019396634977481,1,.n 6 [(2,3,.s),(5,1,.s),(14787376321,1,.n 31 [(2,6,.s),(3,1,.s),(5,1,.s),(15403517,1,.n 2 [(2,2,.s),(1049,1,.s)])])])])]),
  (316,.n 13 [(2,3,.s),(3,1,.s),(11,1,.s),(19,1,.s),(3739,1,.s),(9837857,1,.n 3 [(2,5,.s),(7,1,.s),(37,1,.s)]),(1428071891,1,.n 10 [(2,1,.s),(5,1,.s),(7,1,.s),(313,1,.s),(65179,1,.n 2 [(2,1,.s),(3,3,.s),(17,1,.s)])])]),
  (309,.n 3 [(2,6,.s),(53,1,.s),(179,1,.s),(14391177855640974487836992341,1,.n 10 [(2,2,.s),(3,2,.s),(5,1,.s),(17,1,.s),(282182941,1,.n 6 [(2,2,.s),(3,4,.s),(5,1,.s),(13,1,.s)]),(16666490477994829,1,.n 2 [(2,2,.s),(3,1,.s),(647,1,.s),(12211,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(11,1,.s)]),(175795357,1,.n 5 [(2,2,.s),(3,1,.s),(11,1,.s),(1331783,1,.n 5 [(2,1,.s),(79,1,.s),(8429,1,.s)])])])])]),
  (306,.n 10 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(23,1,.s),(1721,1,.s),(20353,1,.n 5 [(2,7,.s),(3,1,.s)]),(33536281787293677038513,1,.n 3 [(2,4,.s),(83,1,.s),(617,1,.s),(4220803,1,.n 2 [(2,1,.s),(3,3,.s),(78163,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(1861,1,.s)])])])]),
  (345,.n 3 [(2,4,.s),(619057,1,.n 5 [(2,4,.s),(3,3,.s),(1433,1,.s)]),(4150885453748279648283791593,1,.n 5 [(2,3,.s),(3,3,.s),(31,1,.s),(139,1,.s),(487,1,.s),(110899,1,.n 3 [(2,1,.s),(3,2,.s),(61,1,.s)]),(440311,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(13,1,.s),(1129,1,.s)])])]),
  (273,.n 3 [(2,4,.s),(29,1,.s),(266269466450018387827292943128237,1,.n 2 [(2,2,.s),(1993,1,.s),(123181366608197,1,.n 2 [(2,2,.s),(13,2,.s),(19,1,.s),(15919,1,.n 6 [(2,1,.s),(3,1,.s),(7,1,.s),(379,1,.s)])])])]),
  (285,.n 10 [(2,2,.s),(3,2,.s),(7,1,.s),(103,1,.s),(3767,1,.s),(88872680021,1,.n 3 [(2,2,.s),(5,1,.s),(11887,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(283,1,.s)]),(373823,1,.n 5 [(2,1,.s),(311,1,.s)])])]),
  (312,.n 2 [(2,2,.s),(5,1,.s),(61,1,.s),(8326575889746461911950205268159,1,.n 7 [(2,1,.s),(257,1,.s),(1231,1,.s),(1277,1,.s),(1459,1,.s),(7063160637929270759,1,.n 11 [(2,1,.s),(13,1,.s),(59,1,.s),(4604407195521037,1,.n 5 [(2,2,.s),(3,1,.s),(61,1,.s),(397,1,.s),(431,1,.s)])])])]),
  (324,.n 7 [(2,2,.s),(3,1,.s),(288628421,1,.n 10 [(2,2,.s),(5,1,.s),(14431421,1,.n 2 [(2,2,.s),(5,1,.s),(721571,1,.n 2 [(2,1,.s),(5,1,.s),(59,1,.s),(1223,1,.s)])])]),(4737920141,1,.n 2 [(2,2,.s),(5,1,.s),(6311,1,.s)])]),
  (312,.n 2 [(2,2,.s),(3,2,.s),(7,1,.s),(46066044631425960195113865826073,1,.n 3 [(2,3,.s),(13,1,.s),(151,1,.s),(30368874788557,1,.n 2 [(2,2,.s),(3,1,.s),(23,1,.s),(79,1,.s),(467,1,.s)])])]),
  (283,.n 3 [(2,5,.s),(5,1,.s),(4739213,1,.n 2 [(2,2,.s),(61,1,.s),(19423,1,.n 3 [(2,1,.s),(3,2,.s),(13,1,.s)])]),(32498070613,1,.n 5 [(2,2,.s),(3,1,.s),(7,1,.s),(43,1,.s),(211,1,.s)])]),
  (311,.n 2 [(2,2,.s),(5,2,.s),(7,1,.s),(45863,1,.n 10 [(2,1,.s),(23,1,.s),(997,1,.s)]),(31742133739,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(31,1,.s),(317,1,.s)])]),
  (330,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(53,1,.s),(970861831,1,.n 6 [(2,1,.s),(3,1,.s),(5,1,.s),(32362061,1,.n 3 [(2,2,.s),(5,1,.s),(367,1,.s)])]),(1075365397,1,.n 2 [(2,2,.s),(3,7,.s),(7,1,.s)])]),
  (251,.n 3 [(2,4,.s),(73,1,.s),(4603,1,.s),(980159,1,.n 11 [(2,1,.s),(31,1,.s),(15809,1,.n 3 [(2,6,.s),(13,1,.s)])]),(10726267,1,.n 5 [(2,1,.s),(3,1,.s),(283,1,.s),(6317,1,.s)])]),
  (335,.n 3 [(2,3,.s),(13,1,.s),(2081,1,.s),(333959525891,1,.n 2 [(2,1,.s),(5,1,.s),(41,1,.s),(53,1,.s),(1523,1,.s)]),(190879288882987247,1,.n 5 [(2,1,.s),(397,1,.s),(12087107,1,.n 2 [(2,1,.s),(6043553,1,.n 3 [(2,5,.s),(188861,1,.n 14 [(2,2,.s),(5,1,.s),(7,1,.s),(19,1,.s)])])])])]),
  (299,.n 3 [(2,7,.s),(43,1,.s),(397493,1,.n 2 [(2,2,.s),(43,1,.s),(2311,1,.s)]),(18985250570282328314920579,1,.n 2 [(2,1,.s),(3,1,.s),(79,1,.s),(1578601837,1,.n 2 [(2,2,.s),(3,2,.s),(7,2,.s),(223,1,.s)]),(25372624246681,1,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(73,1,.s),(2896418293,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s),(12703589,1,.n 2 [(2,2,.s),(3175897,1,.n 5 [(2,3,.s),(3,1,.s),(132329,1,.n 3 [(2,3,.s),(7,1,.s),(17,1,.s)])])])])])])]),
  (303,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(11,1,.s),(1249,1,.s),(2099,1,.s),(280751287,1,.n 5 [(2,1,.s),(3,1,.s),(46791881,1,.n 3 [(2,3,.s),(5,1,.s),(61,1,.s),(127,1,.s)])])]),
  (355,.n 2 [(2,2,.s),(37,1,.s),(5134092443,1,.n 2 [(2,1,.s),(2567046221,1,.n 3 [(2,2,.s),(5,1,.s),(128352311,1,.n 23 [(2,1,.s),(5,1,.s),(491,1,.s),(26141,1,.n 2 [(2,2,.s),(5,1,.s),(1307,1,.s)])])])]),(198989954319113720684627,1,.n 2 [(2,1,.s),(190901295971,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(19,1,.s),(41,1,.s)]),(521185446403,1,.n 5 [(2,1,.s),(3,1,.s),(37,1,.s),(6217,1,.s)])])]),
  (355,.n 2 [(2,2,.s),(1163,1,.s),(285079,1,.n 3 [(2,1,.s),(3,1,.s),(47513,1,.n 3 [(2,3,.s),(5939,1,.s)])]),(544781,1,.n 2 [(2,2,.s),(5,1,.s),(27239,1,.n 7 [(2,1,.s),(13619,1,.n 2 [(2,1,.s),(11,1,.s),(619,1,.s)])])]),(8485027,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(59,1,.s)])]),
  (261,.n 10 [(2,7,.s),(3,1,.s),(7,1,.s),(37,1,.s),(457,1,.s),(1434089113967,1,.n 5 [(2,1,.s),(61,1,.s),(49523,1,.n 2 [(2,1,.s),(11,1,.s),(2251,1,.s)])])]),
  (222,.n 5 [(2,4,.s),(3,2,.s),(7,1,.s),(59,1,.s),(2532319,1,.n 3 [(2,1,.s),(3,1,.s),(587,1,.s)]),(2987968231,1,.n 3 [(2,1,.s),(3,3,.s),(5,1,.s),(13,1,.s),(851273,1,.n 3 [(2,3,.s),(97,1,.s),(1097,1,.s)])])]),
  (302,.n 3 [(2,4,.s),(197,1,.s),(236667311,1,.n 11 [(2,1,.s),(5,1,.s),(11,1,.s),(2151521,1,.n 3 [(2,5,.s),(5,1,.s),(7,1,.s),(17,1,.s)])]),(68426323671413838167413,1,.n 2 [(2,2,.s),(3,1,.s),(127,1,.s),(179,1,.s),(36067,1,.n 5 [(2,1,.s),(3,1,.s),(6011,1,.s)]),(6954648574441,1,.n 33 [(2,3,.s),(3,1,.s),(5,1,.s),(7,2,.s),(83,1,.s),(2557,1,.s)])])]),
  (335,.n 6 [(2,3,.s),(5,1,.s),(179,1,.s),(851176232783,1,.n 5 [(2,1,.s),(953,1,.s),(5101,1,.s)]),(2655233694273471457,1,.n 5 [(2,5,.s),(3,1,.s),(373,1,.s),(811,1,.s),(282011,1,.n 2 [(2,1,.s),(5,1,.s),(28201,1,.n 11 [(2,3,.s),(3,1,.s),(5,2,.s)])])])]),
  (335,.n 2 [(2,2,.s),(4234099,1,.n 7 [(2,1,.s),(3,1,.s),(11,1,.s),(64153,1,.n 5 [(2,3,.s),(3,6,.s)])]),(8392949,1,.n 2 [(2,2,.s),(29,1,.s),(72353,1,.n 3 [(2,5,.s),(7,1,.s),(17,1,.s)])]),(116673841562213657357,1,.n 2 [(2,2,.s),(23,1,.s),(31,1,.s),(40909481613679403,1,.n 2 [(2,1,.s),(2674349,1,.n 2 [(2,2,.s),(23,1,.s),(41,1,.s)]),(7648493449,1,.n 17 [(2,3,.s),(3,1,.s),(569,1,.s),(560083,1,.n 3 [(2,1,.s),(3,1,.s),(17,3,.s)])])])])]),
  (321,.n 11 [(2,4,.s),(3,1,.s),(5,1,.s),(13,1,.s),(41,1,.s),(67,1,.s),(491,1,.s),(4397793100482430011055127,1,.n 5 [(2,1,.s),(7,2,.s),(251701,1,.n 6 [(2,2,.s),(3,1,.s),(5,2,.s),(839,1,.s)]),(745051,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(4967,1,.s)])])]),
  (293,.n 3 [(2,3,.s),(79,1,.s),(479,1,.s),(408217703680182331302553266181,1,.n 18 [(2,2,.s),(3,1,.s),(5,1,.s),(425521,1,.n 7 [(2,4,.s),(3,3,.s),(5,1,.s)]),(15988936843703848979743,1,.n 3 [(2,1,.s),(3,1,.s),(71,1,.s),(101,1,.s),(371611045500484567,1,.n 5 [(2,1,.s),(3,1,.s),(7,1,.s),(7282259,1,.n 2 [(2,1,.s),(313,1,.s),(11633,1,.n 3 [(2,4,.s),(727,1,.s)])]),(1214991397,1,.n 2 [(2,2,.s),(3,2,.s),(33749761,1,.n 7 [(2,8,.s),(3,1,.s),(5,1,.s),(11,1,.s)])])])])])]),
  (332,.n 6 [(2,6,.s),(5,1,.s),(7,1,.s),(5323,1,.s),(30881,1,.n 3 [(2,5,.s),(5,1,.s),(193,1,.s)]),(32633,1,.n 3 [(2,3,.s),(4079,1,.s)]),(345811,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(11527,1,.n 5 [(2,1,.s),(3,1,.s),(17,1,.s),(113,1,.s)])])]),
  (360,.n 5 [(2,5,.s),(7,1,.s),(11,1,.s),(41,1,.s),(2864385255831138703296790727279,1,.n 13 [(2,1,.s),(191,1,.s),(1667,1,.s),(4498134806281369961552387,1,.n 2 [(2,1,.s),(5650553,1,.n 3 [(2,3,.s),(61,1,.s),(11579,1,.n 2 [(2,1,.s),(7,1,.s),(827,1,.s)])]),(187387339,1,.n 2 [(2,1,.s),(3,1,.s),(31231223,1,.n 5 [(2,1,.s),(11,1,.s),(509,1,.s)])])])])]),
  (381,.n 11 [(2,3,.s),(3,1,.s),(23,1,.s),(211,1,.s),(691,1,.s),(12253,1,.n 2 [(2,2,.s),(3,1,.s),(1021,1,.s)]),(1188637,1,.n 5 [(2,2,.s),(3,1,.s),(99053,1,.n 2 [(2,2,.s),(24763,1,.n 2 [(2,1,.s),(3,1,.s),(4127,1,.s)])])]),(20498201,1,.n 3 [(2,3,.s),(5,2,.s),(113,1,.s)])]),
  (392,.n 5 [(2,4,.s),(3,2,.s),(2574167,1,.n 5 [(2,1,.s),(7,2,.s),(26267,1,.n 2 [(2,1,.s),(23,1,.s),(571,1,.s)])]),(45306030970506900178709460137,1,.n 3 [(2,3,.s),(180379,1,.n 2 [(2,1,.s),(3,2,.s),(11,1,.s),(911,1,.s)]),(4478251,1,.n 3 [(2,1,.s),(3,1,.s),(5,3,.s),(7,1,.s)]),(7010865315964973,1,.n 2 [(2,2,.s),(7,1,.s),(11,3,.s),(127,1,.s),(167,1,.s)])])]),
  (362,.n 3 [(2,3,.s),(103,1,.s),(454664535667076711661907736283779,1,.n 2 [(2,1,.s),(1289867,1,.n 2 [(2,1,.s),(644933,1,.n 2 [(2,2,.s),(161233,1,.n 5 [(2,4,.s),(3,1,.s),(3359,1,.s)])])]),(176244735180866210106122467,1,.n 3 [(2,1,.s),(3,7,.s),(829,1,.s),(3163,1,.s),(19483,1,.n 2 [(2,1,.s),(3,1,.s),(17,1,.s),(191,1,.s)])])])]),
  (330,.n 6 [(2,2,.s),(3,2,.s),(5,1,.s),(11,1,.s),(277,1,.s),(12659,1,.n 2 [(2,1,.s),(6329,1,.s)]),(35747,1,.n 2 [(2,1,.s),(61,1,.s),(293,1,.s)]),(81176230134915826529,1,.n 3 [(2,5,.s),(2536757191716119579,1,.n 2 [(2,1,.s),(283,1,.s),(293,1,.s),(15296597834731,1,.n 10 [(2,1,.s),(3,1,.s),(5,1,.s),(31,1,.s),(61,1,.s),(7621,1,.s)])])])]),
  (335,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(26393,1,.n 3 [(2,3,.s),(3299,1,.s)]),(625828337,1,.n 5 [(2,4,.s),(7,1,.s),(5587753,1,.n 7 [(2,3,.s),(3,1,.s),(232823,1,.n 5 [(2,1,.s),(116411,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(1663,1,.s)])])])]),(21985202684704223509,1,.n 2 [(2,2,.s),(3,1,.s),(19073,1,.n 3 [(2,7,.s),(149,1,.s)]),(96057265439383,1,.n 6 [(2,1,.s),(3,1,.s),(13,1,.s),(67,1,.s),(18380647807,1,.n 3 [(2,1,.s),(3,1,.s),(3063441301,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s),(23,1,.s),(113,1,.s)])])])])]),
  (378,.n 11 [(2,3,.s),(3,1,.s),(17,1,.s),(71,1,.s),(99922253845494764651859431606411,1,.n 2 [(2,1,.s),(5,1,.s),(9992225384549476465185943160641,1,.n 14 [(2,6,.s),(3,1,.s),(5,1,.s),(1951,1,.s),(9161,1,.s),(5732120323,1,.n 3 [(2,1,.s),(3,2,.s),(318451129,1,.n 11 [(2,3,.s),(3,1,.s),(331,1,.s),(40087,1,.n 3 [(2,1,.s),(3,2,.s),(17,1,.s)])])])])])]),
  (306,.n 37 [(2,3,.s),(3,1,.s),(5,1,.s),(31,1,.s),(379574942633,1,.n 3 [(2,3,.s),(47446867829,1,.n 2 [(2,2,.s),(11861716957,1,.n 6 [(2,2,.s),(3,1,.s),(71,1,.s),(13922203,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(211,1,.s)])])])]),(66816346793566765403,1,.n 5 [(2,1,.s),(7,1,.s),(205559,1,.n 7 [(2,1,.s),(79,1,.s),(1301,1,.s)]),(23217646512877,1,.n 7 [(2,2,.s),(3,1,.s),(29,1,.s),(509,1,.s),(131075393,1,.n 3 [(2,6,.s),(7,4,.s)])])])]),
  (312,.n 3 [(2,3,.s),(41,1,.s),(39901,1,.n 2 [(2,2,.s),(3,1,.s),(5,2,.s)]),(5151153089132772267649206487,1,.n 3 [(2,1,.s),(3,1,.s),(2995823371,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(23,1,.s),(421,1,.s)]),(286574142910464011,1,.n 2 [(2,1,.s),(5,1,.s),(7,1,.s),(5051947,1,.n 2 [(2,1,.s),(3,1,.s),(31,1,.s),(157,1,.s)]),(810364069,1,.n 6 [(2,2,.s),(3,3,.s),(43,1,.s),(211,1,.s)])])])]),
  (326,.n 5 [(2,5,.s),(3,2,.s),(7,1,.s),(1229,1,.s),(115223,1,.n 5 [(2,1,.s),(53,1,.s),(1087,1,.s)]),(307403716229,1,.n 2 [(2,2,.s),(7,1,.s),(10978704151,1,.n 3 [(2,1,.s),(3,1,.s),(5,2,.s),(47,1,.s),(151,1,.s)])])]),
  (346,.n 29 [(2,3,.s),(3,1,.s),(5,2,.s),(139,1,.s),(1223003,1,.n 2 [(2,1,.s),(11,1,.s),(23,1,.s),(2417,1,.s)]),(21372007,1,.n 5 [(2,1,.s),(3,1,.s),(293,1,.s),(12157,1,.n 2 [(2,2,.s),(3,1,.s),(1013,1,.s)])])]),
  (309,.n 11 [(2,8,.s),(3,1,.s),(5,1,.s),(1879,1,.s),(2900413,1,.n 2 [(2,2,.s),(3,2,.s),(80567,1,.n 5 [(2,1,.s),(40283,1,.n 2 [(2,1,.s),(11,1,.s),(1831,1,.s)])])]),(44069618429,1,.n 3 [(2,2,.s),(11,1,.s),(89,1,.s),(11253733,1,.n 6 [(2,2,.s),(3,1,.s),(7,2,.s),(19139,1,.n 2 [(2,1,.s),(7,1,.s),(1367,1,.s)])])])]),
  (287,.n 2 [(2,2,.s),(47,1,.s),(1487,1,.s),(1999,1,.s),(3911,1,.s),(4967,1,.s),(71399351,1,.n 7 [(2,1,.s),(5,2,.s),(11,1,.s),(43,1,.s)])]),
  (381,.n 7 [(2,3,.s),(3,2,.s),(5,1,.s),(13,1,.s),(31,1,.s),(101,1,.s),(863,1,.s),(334504123058517803367571289,1,.n 3 [(2,3,.s),(31,1,.s),(1348806947816604045836981,1,.n 2 [(2,2,.s),(5,1,.s),(19,1,.s),(45863,1,.n 10 [(2,1,.s),(23,1,.s),(997,1,.s)]),(5637271,1,.n 12 [(2,1,.s),(3,1,.s),(5,1,.s),(187909,1,.n 6 [(2,2,.s),(3,1,.s),(7,1,.s),(2237,1,.s)])])])])]),
  (293,.n 7 [(2,3,.s),(3,1,.s),(47,1,.s),(1068268177,1,.n 5 [(2,4,.s),(3,4,.s),(824281,1,.n 7 [(2,3,.s),(3,1,.s),(5,1,.s),(6869,1,.s)])]),(301732781719731340283033,1,.n 3 [(2,3,.s),(7,1,.s),(13,1,.s),(19069,1,.n 2 [(2,2,.s),(3,1,.s),(7,1,.s),(227,1,.s)]),(21735177867631901,1,.n 2 [(2,2,.s),(5,2,.s),(7,3,.s),(23,1,.s),(59,1,.s),(73,1,.s)])])]),
  (333,.n 5 [(2,5,.s),(3,1,.s),(7,1,.s),(107,1,.s),(469273890438214760095470888793,1,.n 5 [(2,3,.s),(3,1,.s),(641,1,.s),(170873,1,.n 3 [(2,3,.s),(13,1,.s),(31,1,.s)]),(1497877,1,.n 2 [(2,2,.s),(3,1,.s),(124823,1,.n 5 [(2,1,.s),(139,1,.s),(449,1,.s)])])])]),
  (321,.n 6 [(2,4,.s),(5,1,.s),(7,1,.s),(83,1,.s),(391217,1,.n 3 [(2,4,.s),(7,2,.s)]),(3526644772820421731593013,1,.n 2 [(2,2,.s),(307,1,.s),(1117,1,.s),(177721823,1,.n 5 [(2,1,.s),(31,1,.s),(101,2,.s)])])]),
  (244,.n 3 [(2,2,.s),(5,1,.s),(7,2,.s),(11,1,.s),(69647629,1,.n 6 [(2,2,.s),(3,1,.s),(5803969,1,.n 7 [(2,6,.s),(3,1,.s),(19,1,.s)])]),(1727546773,1,.n 11 [(2,2,.s),(3,1,.s),(7,1,.s),(359,1,.s),(57287,1,.n 5 [(2,1,.s),(28643,1,.n 2 [(2,1,.s),(14321,1,.n 3 [(2,4,.s),(5,1,.s),(179,1,.s)])])])])]),
  (382,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(677,1,.s),(1427,1,.s),(82789478139868454989468318999,1,.n 3 [(2,1,.s),(3,1,.s),(31,1,.s),(389,1,.s),(1144228075018222281967387,1,.n 2 [(2,1,.s),(3,5,.s),(13,1,.s),(251,1,.s),(721538080043373377,1,.n 3 [(2,6,.s),(7,1,.s),(6449,1,.s),(249740435963,1,.n 2 [(2,1,.s),(107,1,.s),(22807,1,.n 3 [(2,1,.s),(3,2,.s),(7,1,.s),(181,1,.s)])])])])])]),
  (343,.n 11 [(2,6,.s),(3,3,.s),(27702134342089271337864168564061,1,.n 6 [(2,2,.s),(3,1,.s),(5,1,.s),(107,1,.s),(5711,1,.s),(160223489,1,.n 3 [(2,8,.s),(613,1,.s)])])]),
  (276,.n 5 [(2,3,.s),(3,1,.s),(7,1,.s),(31360739,1,.n 2 [(2,1,.s),(15680369,1,.n 3 [(2,4,.s),(11,1,.s),(41,2,.s)])]),(318803337869647911360825923,1,.n 2 [(2,1,.s),(159401668934823955680412961,1,.n 6 [(2,5,.s),(5,1,.s),(7,1,.s),(59,1,.s),(937,1,.s),(3853,1,.s),(18719,1,.n 7 [(2,1,.s),(7,2,.s),(191,1,.s)])])])]),
  (331,.n 6 [(2,4,.s),(5,2,.s),(142893863891,1,.n 2 [(2,1,.s),(5,1,.s),(593,1,.s),(24096773,1,.n 3 [(2,2,.s),(7,1,.s),(860599,1,.n 6 [(2,1,.s),(3,3,.s),(15937,1,.n 7 [(2,6,.s),(3,1,.s)])])])]),(885554562101380424987,1,.n 2 [(2,1,.s),(23,1,.s),(312451,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(2083,1,.s)]),(61613456614441,1,.n 11 [(2,3,.s),(3,1,.s),(5,1,.s),(17,1,.s),(30202674811,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(7,1,.s),(11,1,.s),(17,1,.s),(311,1,.s)])])])]),
  (338,.n 3 [(2,3,.s),(5,1,.s),(59616769,1,.n 19 [(2,9,.s),(3,1,.s),(37,1,.s)]),(360896839,1,.n 3 [(2,1,.s),(3,1,.s),(60149473,1,.n 5 [(2,5,.s),(3,1,.s),(47,1,.s),(13331,1,.n 2 [(2,1,.s),(5,1,.s),(31,1,.s)])])])]),
  (321,.n 5 [(2,4,.s),(3,1,.s),(13,1,.s),(739,1,.s),(3655727,1,.n 5 [(2,1,.s),(1827863,1,.n 5 [(2,1,.s),(41,1,.s),(22291,1,.n 3 [(2,1,.s),(3,1,.s),(5,1,.s),(743,1,.s)])])]),(8028719,1,.n 17 [(2,1,.s),(1471,1,.s)])]),
  (321,.n 2 [(2,2,.s),(3863,1,.s),(72911,1,.n 11 [(2,1,.s),(5,1,.s),(23,1,.s),(317,1,.s)]),(97152380162769677996407453,1,.n 2 [(2,2,.s),(3,1,.s),(131,1,.s),(32467,1,.n 2 [(2,1,.s),(3,1,.s),(7,1,.s),(773,1,.s)]),(1903525689203813173,1,.n 2 [(2,2,.s),(3,1,.s),(521,1,.s),(4795103,1,.n 10 [(2,1,.s),(13,1,.s),(43,1,.s),(4289,1,.s)])])])]),
  (302,.n 2 [(2,2,.s),(57073,1,.n 5 [(2,4,.s),(3,1,.s),(29,1,.s)]),(162739,1,.n 2 [(2,1,.s),(3,2,.s),(9041,1,.s)]),(15419909027,1,.n 2 [(2,1,.s),(37,1,.s),(3919,1,.s)])]),
  (312,.n 3 [(2,3,.s),(5,1,.s),(1119674518597241,1,.n 6 [(2,3,.s),(5,1,.s),(27991862964931,1,.n 2 [(2,1,.s),(3,1,.s),(5,1,.s),(37,1,.s),(82651,1,.n 2 [(2,1,.s),(3,1,.s),(5,2,.s),(19,1,.s)])])]),(5080260419589409007,1,.n 5 [(2,1,.s),(3023,1,.s),(18358841,1,.n 3 [(2,3,.s),(5,1,.s),(458971,1,.n 7 [(2,1,.s),(3,1,.s),(5,1,.s),(15299,1,.n 2 [(2,1,.s),(7649,1,.s)])])])])]),
  (302,.n 3 [(2,2,.s),(5,1,.s),(67,1,.s),(299493679,1,.n 7 [(2,1,.s),(3,1,.s),(11,1,.s),(4537783,1,.n 3 [(2,1,.s),(3,5,.s),(9337,1,.s)])]),(1184517996973096721089997,1,.n 2 [(2,2,.s),(272281470551,1,.n 23 [(2,1,.s),(5,2,.s),(5445629411,1,.n 2 [(2,1,.s),(5,1,.s),(13,1,.s),(139,1,.s),(301363,1,.n 2 [(2,1,.s),(3,1,.s),(50227,1,.n 2 [(2,1,.s),(3,1,.s),(11,1,.s),(761,1,.s)])])])])])]),
  (308,.n 5 [(2,6,.s),(3,3,.s),(101,1,.s),(307,1,.s),(15277,1,.n 6 [(2,2,.s),(3,1,.s),(19,1,.s)]),(1362967,1,.n 3 [(2,1,.s),(3,1,.s),(11,1,.s),(107,1,.s)])]),
  (223,.n 11 [(2,4,.s),(3,2,.s),(479,1,.s),(70351,1,.n 6 [(2,1,.s),(3,1,.s),(5,2,.s),(7,1,.s)]),(243233,1,.n 3 [(2,5,.s),(11,1,.s),(691,1,.s)]),(68228693723,1,.n 2 [(2,1,.s),(7,1,.s),(1567,1,.s),(3110069,1,.n 2 [(2,2,.s),(13,1,.s),(59809,1,.n 17 [(2,5,.s),(3,1,.s),(7,1,.s)])])])]),
  (346,.n 3 [(2,3,.s),(7,1,.s),(67,1,.s),(2423,1,.s),(169369,1,.n 11 [(2,3,.s),(3,1,.s),(7057,1,.s)]),(10887787,1,.n 7 [(2,1,.s),(3,2,.s),(7,1,.s),(13,1,.s),(17,2,.s)])]),
  (284,.n 13 [(2,3,.s),(3,1,.s),(5,1,.s),(29,1,.s),(588245711472179548108761633790703,1,.n 5 [(2,1,.s),(7,1,.s),(233,1,.s),(31082047,1,.n 3 [(2,1,.s),(3,1,.s),(5180341,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(11,1,.s),(47,1,.s)])]),(5801832682864858128343,1,.n 3 [(2,1,.s),(3,1,.s),(7,1,.s),(19,1,.s),(71,1,.s),(127,1,.s),(806306645351437,1,.n 2 [(2,2,.s),(3,1,.s),(347,1,.s),(193637522899,1,.n 3 [(2,1,.s),(3,2,.s),(29,1,.s),(5659,1,.s)])])])])]),
  (311,.n 11 [(2,5,.s),(3,2,.s),(7,1,.s),(180535239913627924138838870076853,1,.n 2 [(2,2,.s),(3,2,.s),(179,1,.s),(269,1,.s),(104148777291822671352642307,1,.n 2 [(2,1,.s),(3,2,.s),(7,1,.s),(19,1,.s),(43504084081797272912549,1,.n 2 [(2,2,.s),(223,1,.s),(48771394710535059319,1,.n 3 [(2,1,.s),(3,3,.s),(7,1,.s),(58191607,1,.n 11 [(2,1,.s),(3,2,.s),(11,1,.s),(277,1,.s)])])])])])]),
  (332,.n 5 [(2,6,.s),(3,2,.s),(175786853829207765857386974206341,1,.n 2 [(2,2,.s),(3,1,.s),(5,1,.s),(7,1,.s),(43,1,.s),(133460461,1,.n 2 [(2,2,.s),(3,5,.s),(5,1,.s),(7,1,.s)]),(72931647918324750199,1,.n 7 [(2,1,.s),(3,1,.s),(7,2,.s),(1481,1,.s),(669923,1,.n 2 [(2,1,.s),(11,1,.s),(37,1,.s),(823,1,.s)])])])]),
  (311,.n 2 [(2,2,.s),(5,1,.s),(19,1,.s),(229,1,.s),(26945393,1,.n 3 [(2,4,.s),(653,1,.s)]),(2344814987,1,.n 2 [(2,1,.s),(37,2,.s),(431,1,.s)])]),
  (368,.n 11 [(2,3,.s),(5,2,.s),(17,2,.s),(47,1,.s),(113,1,.s),(317,1,.s),(52057571,1,.n 6 [(2,1,.s),(5,1,.s),(17,2,.s),(18013,1,.n 2 [(2,2,.s),(3,1,.s),(19,1,.s)])])])
]

private def checkChunk (pVal qVal : ℕ) : ℕ → List (ℕ × PockCert) → Bool
  | _, [] => true
  | n, (k, cert) :: rest =>
    Nat.blt 0 k && Nat.blt k n && Nat.blt k 400 && Nat.ble n 1000 &&
    checkCert 12 (lane 400 pVal k ^ 2 + lane 450 qVal (n - k) ^ 2) cert &&
    checkChunk pVal qVal (n + 1) rest

private lemma checkChunk_sound (pVal qVal : ℕ)
    (hp : Packed 400 400 (fun k => (pSet 400 k).card) pVal)
    (hq : Packed 450 1001 (fun m => (qSet 1000 m).card) qVal) :
    ∀ (start : ℕ) (xs : List (ℕ × PockCert)),
      checkChunk pVal qVal start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length →
        ∃ k : ℕ, 0 < k ∧ k < n ∧
          (Fintype.card (Nat.Partition k) ^ 2 + (Nat.Partition.distincts (n - k)).card ^ 2).Prime
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | start, (k, cert) :: rest, h, n, h1, h2 => by
    unfold checkChunk at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hk0, hkn⟩, hk400⟩, hn1000⟩, hcert⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨k, hk0, hkn, ?_⟩
      have hpr := checkCert_sound 12 _ cert hcert
      have h25 : 2 ^ 25 = 33554432 := by decide
      rw [packed_lane 400 400 _ pVal hp k hk400 (by omega) (by omega),
          packed_lane 450 1001 _ qVal hq (start - k) (by omega) (by omega) (by omega),
          pSet_eq_univ 400 k (by omega),
          qSet_eq_distincts 1000 (start - k) (by omega)] at hpr
      exact hpr
    · exact checkChunk_sound pVal qVal hp hq (start + 1) rest hrest n (by omega) (by simp at h2; omega)

private def allChunks : List (ℕ × List (ℕ × PockCert)) := [(2, chunk0), (102, chunk1), (202, chunk2), (302, chunk3), (402, chunk4), (502, chunk5), (602, chunk6), (702, chunk7), (802, chunk8), (902, chunk9)]

private def pValComp : ℕ :=
  runPBlocks (pow2 (400 * 400)) (pow2 400) (pow2 (400 * 100)) 4 0 (pow2 400) 1

private def qValComp : ℕ :=
  runQBlocks (pow2 (450 * 1001)) (pow2 450) (pow2 (450 * 100)) 10 (pow2 450) 1

private def checkAll : Bool :=
  allChunks.all (fun (start, xs) => checkChunk pValComp qValComp start xs)

private theorem checkAll_ok : checkAll = true := by decide +kernel

private lemma packed_init (W N : ℕ) (hW : 1 ≤ W) (hN : 1 ≤ N) (f : ℕ → ℕ)
    (hf : ∀ n, f n = if n = 0 then 1 else 0) :
    Packed W N f 1 := by
  refine ⟨?_, ?_⟩
  · have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [hf 0]
    · intro b _ hb; simp [hf b, hb]
    · intro h0; exact (h0 hmem).elim
  · intro n _
    rw [hf n]
    split_ifs
    · exact Nat.one_lt_pow (by omega) (by decide)
    · exact Nat.pow_pos (by decide)

private lemma mem_allChunks_cover (n : ℕ) (hn1 : 1 < n) (hn2 : n ≤ 1000) :
    ∃ p ∈ allChunks, p.1 ≤ n ∧ n < p.1 + p.2.length := by
  by_cases h0 : n < 102
  · exact ⟨(2, chunk0), by simp [allChunks], by omega, by dsimp only; have : chunk0.length = 100 := rfl; omega⟩
  by_cases h1 : n < 202
  · exact ⟨(102, chunk1), by simp [allChunks], by omega, by dsimp only; have : chunk1.length = 100 := rfl; omega⟩
  by_cases h2 : n < 302
  · exact ⟨(202, chunk2), by simp [allChunks], by omega, by dsimp only; have : chunk2.length = 100 := rfl; omega⟩
  by_cases h3 : n < 402
  · exact ⟨(302, chunk3), by simp [allChunks], by omega, by dsimp only; have : chunk3.length = 100 := rfl; omega⟩
  by_cases h4 : n < 502
  · exact ⟨(402, chunk4), by simp [allChunks], by omega, by dsimp only; have : chunk4.length = 100 := rfl; omega⟩
  by_cases h5 : n < 602
  · exact ⟨(502, chunk5), by simp [allChunks], by omega, by dsimp only; have : chunk5.length = 100 := rfl; omega⟩
  by_cases h6 : n < 702
  · exact ⟨(602, chunk6), by simp [allChunks], by omega, by dsimp only; have : chunk6.length = 100 := rfl; omega⟩
  by_cases h7 : n < 802
  · exact ⟨(702, chunk7), by simp [allChunks], by omega, by dsimp only; have : chunk7.length = 100 := rfl; omega⟩
  by_cases h8 : n < 902
  · exact ⟨(802, chunk8), by simp [allChunks], by omega, by dsimp only; have : chunk8.length = 100 := rfl; omega⟩
  · exact ⟨(902, chunk9), by simp [allChunks], by omega, by dsimp only; have : chunk9.length = 99 := rfl; omega⟩


end OMA_oeis_a233307_R1_H1

/-!
Proof sketch. `qValComp` packs `q(0..1000)` (450-bit lanes) and `pValComp` packs `p(0..399)`
(400-bit lanes); both are computed by pure-GMP generating-function DPs whose soundness is proved
(`runQBlocks_sound`, `runPBlocks_sound`). For each `2 ≤ n ≤ 1000` a chunk row stores a witness
`0 < k < n` and a nested Pocklington certificate for `p(k)^2 + q(n-k)^2`, all checked in the kernel
(`checkAll_ok`) and turned into primality via `checkCert_sound`.
-/

theorem OMA.solution : OMA.R_oeis_a233307_R1.H1 := by
  have hok := OMA_oeis_a233307_R1_H1.checkAll_ok
  unfold OMA_oeis_a233307_R1_H1.checkAll at hok
  simp only [List.all_eq_true] at hok
  have hP0 := OMA_oeis_a233307_R1_H1.packed_init 400 400 (by decide) (by decide)
    (fun n => (OMA_oeis_a233307_R1_H1.pSet 0 n).card) OMA_oeis_a233307_R1_H1.pSet_zero
  have hQ0 := OMA_oeis_a233307_R1_H1.packed_init 450 1001 (by decide) (by decide)
    (fun n => (OMA_oeis_a233307_R1_H1.qSet 0 n).card) OMA_oeis_a233307_R1_H1.qSet_zero
  have hP := OMA_oeis_a233307_R1_H1.runPBlocks_sound
    (OMA_oeis_a233307_R1_H1.pow2 (400 * 400)) (OMA_oeis_a233307_R1_H1.pow2 400)
    (OMA_oeis_a233307_R1_H1.pow2 (400 * 100))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    4 0 (OMA_oeis_a233307_R1_H1.pow2 400) 1
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide)) hP0
  have hQ := OMA_oeis_a233307_R1_H1.runQBlocks_sound
    (OMA_oeis_a233307_R1_H1.pow2 (450 * 1001)) (OMA_oeis_a233307_R1_H1.pow2 450)
    (OMA_oeis_a233307_R1_H1.pow2 (450 * 100))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a233307_R1_H1.pow2 450) 1
    (OMA_oeis_a233307_R1_H1.pow2_eq _ (by decide)) hQ0
  intro n hn1 hn1000
  obtain ⟨⟨start, xs⟩, hmem, hlo, hhi⟩ := OMA_oeis_a233307_R1_H1.mem_allChunks_cover n hn1 hn1000
  exact OMA_oeis_a233307_R1_H1.checkChunk_sound
    OMA_oeis_a233307_R1_H1.pValComp OMA_oeis_a233307_R1_H1.qValComp hP hQ
    start xs (hok _ hmem) n hlo hhi
