import OMAReductions.R_oeis_a233417_R1

namespace OMA_oeis_a233417_R1_H1

open OMA.S_oeis_a233417

-- Source: https://github.com/survexman/open-math-agents/blob/1c858601ff656806ffa84590f7f687995486b5d9/proofs/oeis-a233307.R1.H1.lean#L168-L286
-- Strict-partition recurrence by @MELBKIMT, originally submitted in PR #202914.
-- Source: https://github.com/survexman/open-math-agents/blob/1c858601ff656806ffa84590f7f687995486b5d9/proofs/oeis-a233307.R1.H1.lean#L10-L164
-- Packed coefficient arithmetic by @MELBKIMT.
open Finset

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
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn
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

-- The count in each coefficient is at most the number of subsets of the allowed parts.
private theorem qSet_le_pow (m n : ℕ) : (qSet m n).card ≤ 2 ^ m := by
  induction m generalizing n with
  | zero => rw [qSet_zero]; split <;> decide
  | succ m ih =>
    rw [qSet_succ, pow_succ, Nat.mul_two]
    apply Nat.add_le_add (ih n)
    split
    · exact ih _
    · exact Nat.zero_le _

-- Shifting a packed row adds the partitions that use the new part.
private def counts : ℕ → ℕ
  | 0 => 1
  | m + 1 => (counts m * (1 + pow2 (101 * (m + 1)))) % pow2 (101 * 101)

private theorem counts_correct (m : ℕ) (hm : m ≤ 100) :
    Packed 101 101 (fun n => (qSet m n).card) (counts m) := by
  induction m with
  | zero =>
    refine ⟨?_, fun n _ => lt_of_le_of_lt (qSet_le_pow 0 n) (by decide)⟩
    simp [counts, qSet_zero, ite_mul]
  | succ m ih =>
    have hb (n : ℕ) (_ : n < 101) :
        (qSet m n).card + (if m + 1 ≤ n then (qSet m (n - (m + 1))).card else 0) < 2 ^ 101 := by
      rw [← qSet_succ]
      exact lt_of_le_of_lt (qSet_le_pow (m + 1) n) (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [counts, pow2_eq _ (by omega), pow2_eq _ (by decide), Nat.mul_add, Nat.mul_one]
    simpa only [← qSet_succ] using
      packed_add_shift 101 101 (m + 1) _ _ (ih (by omega)) (by omega) hb

private def entry (xs : Array ℕ) (n : ℕ) : ℕ := xs[n]?.getD 0

private def table : Array ℕ := #[
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142,
  165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610,
  1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352,
  40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792,
  133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856,
  376256, 409174, 444793]

private def pack : List ℕ → ℕ
  | [] => 0
  | n :: ns => n + pow2 101 * pack ns

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem table_correct : counts 100 = pack table.toList := by decide +kernel

private theorem packed_table_entry : ∀ n : Fin 101,
    lane 101 (pack table.toList) n.val = entry table n.val := by
  decide +kernel

private theorem q_eq_table (n : ℕ) (hn : n ≤ 100) : q n = entry table n := by
  have hc := packed_lane 101 101 _ _ (counts_correct 100 (by decide)) n (by omega)
    (by decide) (by omega)
  rw [table_correct, packed_table_entry ⟨n, by omega⟩] at hc
  rw [q, ← qSet_eq_distincts 100 n hn]
  exact hc.symm

-- At each n = 2, …, 100 the two entries give the witnesses for +1 and -1.
private def witnesses : Array (ℕ × ℕ) := #[
  (1, 0), (1, 0), (2, 0), (1, 0), (2, 1), (1, 2), (2, 2), (1, 1), (2, 2), (1, 2), (2, 1), (2, 2),
  (1, 1), (2, 2), (2, 4), (4, 1), (6, 2), (1, 2), (2, 1), (5, 2), (3, 3), (4, 4), (5, 1), (3, 2),
  (4, 5), (13, 9), (1, 1), (2, 2), (2, 3), (2, 4), (5, 4), (3, 1), (1, 2), (2, 5), (5, 5), (5, 11),
  (1, 6), (2, 1), (1, 2), (2, 5), (5, 1), (1, 2), (2, 1), (4, 2), (3, 4), (4, 3), (1, 4), (2, 1),
  (10, 2), (1, 4), (2, 17), (1, 7), (2, 1), (7, 2), (1, 2), (2, 7), (2, 5), (4, 1), (7, 2), (7, 2),
  (6, 3), (14, 4), (8, 3), (7, 4), (5, 1), (7, 2), (12, 4), (5, 5), (3, 8), (4, 7), (1, 5), (2, 5),
  (2, 3), (13, 4), (8, 3), (3, 4), (4, 5), (4, 5), (1, 1), (2, 2), (3, 4), (4, 1), (16, 2), (1, 7),
  (2, 8), (14, 1), (7, 2), (3, 2), (1, 7), (2, 7), (26, 9), (7, 12), (5, 8), (8, 23), (8, 7), (1, 8),
  (2, 7), (10, 8), (23, 5)]

private def witness (n : ℕ) : ℕ × ℕ := witnesses[n - 2]?.getD (0, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_correct : ∀ i : Fin 101, 1 < i.val →
    let n := i.val
    let p := (witness n).1
    let m := (witness n).2
    (1 ≤ p ∧ p ≤ n / 2 ∧ (entry table p * entry table (n - p) + 1).Prime) ∧
    (5 < n → 0 < m ∧ m < n ∧ (entry table m * entry table (n - m) - 1).Prime) := by
  simp only [Nat.prime_def_minFac]
  decide +kernel

end OMA_oeis_a233417_R1_H1

open OMA_oeis_a233417_R1_H1 OMA.S_oeis_a233417 in
theorem OMA.solution : OMA.R_oeis_a233417_R1.H1 := by
  intro n hn hb
  have hw := witnesses_correct ⟨n, by omega⟩ hn
  dsimp only at hw
  obtain ⟨⟨p₁, p₂, hp⟩, hm⟩ := hw
  refine ⟨?_, ?_⟩
  · unfold a
    apply Finset.card_pos.mpr
    refine ⟨(witness n).1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p₁, p₂⟩, ?_⟩⟩
    rw [q_eq_table _ (by omega), q_eq_table _ (by omega)]
    exact hp
  · intro h5
    obtain ⟨m₁, m₂, hprime⟩ := hm h5
    refine ⟨(witness n).2, m₁, m₂, ?_⟩
    rw [q_eq_table _ (by omega), q_eq_table _ (by omega)]
    exact hprime
