import OMAStatements.S_mo_426479

/-!
# Proof of mo-426479: First returns along edges of the degree-three honeycomb graph

We prove the convolution recurrence for `loops` in terms of `first` by splitting each
loop at its first return time, establish `(first n).card ≤ 9 ^ n` from `first n ⊆ words n`,
and prove `9 ^ n ≤ (n + 1) ^ 3 * (first (n + 2)).card` via Cauchy-Schwarz on coordinate
counts and a cyclic-rotation-and-wrap injection from `loops n` into
`range (n + 1) ×ˢ first (n + 2)`.
-/

namespace OMA.P_mo_426479

open Finset OMA.S_mo_426479

private lemma pos_nil : pos [] = 0 := rfl

private lemma pos_cons (a : Move) (w : List Move) : pos (a :: w) = delta a + pos w := by
  simp [pos]

private lemma pos_append (u v : List Move) : pos (u ++ v) = pos u + pos v := by
  simp [pos]

private lemma mem_words_iff {n : ℕ} {w : List Move} : w ∈ words n ↔ w.length = n := by
  constructor
  · rintro hw
    rcases mem_image.mp hw with ⟨f, -, rfl⟩
    simp
  · intro h
    refine mem_image.mpr ⟨fun i => w.get (i.cast h.symm), mem_univ _, ?_⟩
    apply List.ext_get
    · simp [h]
    · intro i hi₁ hi₂
      simp

private lemma mem_loops_iff {n : ℕ} {w : List Move} :
    w ∈ loops n ↔ w.length = n ∧ pos w = 0 := by
  simp [loops, mem_words_iff]

private lemma mem_first_iff {n : ℕ} {w : List Move} :
    w ∈ first n ↔ w.length = n ∧ pos w = 0 ∧ ∀ j ∈ Ico 1 n, pos (w.take j) ≠ 0 := by
  classical
  simp [first, mem_loops_iff, and_assoc]

private lemma card_first_le (n : ℕ) : (first n).card ≤ 9 ^ n := by
  calc
    (first n).card ≤ (loops n).card :=
      card_le_card fun w hw => by
        rw [mem_first_iff] at hw
        exact mem_loops_iff.mpr ⟨hw.1, hw.2.1⟩
    _ ≤ (words n).card := card_filter_le _ _
    _ ≤ (univ : Finset (Fin n → Move)).card := card_image_le
    _ = 9 ^ n := by simp

private lemma loops_card_succ (n : ℕ) :
    (loops (n + 1)).card = ∑ j ∈ range (n + 1), (first (j + 1)).card * (loops (n - j)).card := by
  classical
  let S : ℕ → Finset (List Move) := fun j =>
    (first (j + 1) ×ˢ loops (n - j)).image fun p => p.1 ++ p.2
  have hEq : loops (n + 1) = (range (n + 1)).biUnion S := by
    ext w
    simp only [mem_biUnion, mem_range, mem_image, mem_product, S, Prod.exists]
    constructor
    · intro hw
      rw [mem_loops_iff] at hw
      rcases hw with ⟨hlen, hpos⟩
      let T : Finset ℕ := (Icc 1 (n + 1)).filter fun k => pos (w.take k) = 0
      have hT : T.Nonempty := by
        refine ⟨n + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
        rw [List.take_of_length_le hlen.le, hpos]
      let k := T.min' hT
      have hk_mem : k ∈ T := min'_mem T hT
      rcases mem_filter.mp hk_mem with ⟨hk_icc, hk_pos⟩
      rcases mem_Icc.mp hk_icc with ⟨hk1, hkn⟩
      refine ⟨k - 1, by omega, w.take k, w.drop k, ⟨?_, ?_⟩, List.take_append_drop k w⟩
      · rw [mem_first_iff]
        refine ⟨by simp [hlen]; omega, hk_pos, ?_⟩
        intro i hi hpi
        rcases mem_Ico.mp hi with ⟨hi1, hik⟩
        have hi_take : (w.take k).take i = w.take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hi_take] at hpi
        have hiT : i ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, by omega⟩, hpi⟩
        have hle : k ≤ i := min'_le T i hiT
        omega
      · rw [mem_loops_iff]
        refine ⟨by simp [hlen]; omega, ?_⟩
        have hsum : pos (w.take k) + pos (w.drop k) = 0 := by
          rw [← pos_append, List.take_append_drop, hpos]
        rw [hk_pos, zero_add] at hsum
        exact hsum
    · rintro ⟨j, hj, u, v, ⟨hu, hv⟩, rfl⟩
      rw [mem_first_iff] at hu
      rw [mem_loops_iff] at hv ⊢
      refine ⟨by simp [hu.1, hv.1]; omega, ?_⟩
      rw [pos_append, hu.2.1, hv.2, add_zero]
  have hDisj : Set.PairwiseDisjoint (range (n + 1) : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases mem_image.mp hw₁ with ⟨⟨u₁, v₁⟩, h₁, rfl⟩
    rcases mem_image.mp hw₂ with ⟨⟨u₂, v₂⟩, h₂, hEqw⟩
    rcases mem_product.mp h₁ with ⟨hu₁, _⟩
    rcases mem_product.mp h₂ with ⟨hu₂, _⟩
    rw [mem_first_iff] at hu₁ hu₂
    rcases hu₁ with ⟨hu₁_len, hu₁_pos, hu₁_first⟩
    rcases hu₂ with ⟨hu₂_len, hu₂_pos, hu₂_first⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : u₂.take (j₁ + 1) = u₁ := by
        have h1 : (u₂ ++ v₂).take (j₁ + 1) = (u₁ ++ v₁).take (j₁ + 1) := by rw [hEqw]
        rw [List.take_append_of_le_length (hu₂_len ▸ Nat.succ_le_succ hlt.le),
            List.take_append_of_le_length hu₁_len.ge,
            List.take_of_length_le hu₁_len.le] at h1
        exact h1
      exact hu₂_first (j₁ + 1) (mem_Ico.mpr ⟨by omega, by omega⟩) (by rw [htake, hu₁_pos])
    · have htake : u₁.take (j₂ + 1) = u₂ := by
        have h1 : (u₁ ++ v₁).take (j₂ + 1) = (u₂ ++ v₂).take (j₂ + 1) := by rw [hEqw]
        rw [List.take_append_of_le_length (hu₁_len ▸ Nat.succ_le_succ hgt.le),
            List.take_append_of_le_length hu₂_len.ge,
            List.take_of_length_le hu₂_len.le] at h1
        exact h1
      exact hu₁_first (j₂ + 1) (mem_Ico.mpr ⟨by omega, by omega⟩) (by rw [htake, hu₂_pos])
  rw [hEq, card_biUnion hDisj]
  refine sum_congr rfl fun j _ => ?_
  rw [card_image_of_injOn, card_product]
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEqw
  rcases mem_product.mp h₁ with ⟨hu₁, _⟩
  rcases mem_product.mp h₂ with ⟨hu₂, _⟩
  rw [mem_first_iff] at hu₁ hu₂
  have hinj := List.append_inj hEqw (by omega)
  exact Prod.ext hinj.1 hinj.2

private def coordCount {n : ℕ} (a : Fin n → Fin 3) : ℕ × ℕ :=
  ((univ.filter fun i => a i = 1).card, (univ.filter fun i => a i = 2).card)

private lemma sum_offset_eq {n : ℕ} (a : Fin n → Fin 3) :
    (∑ i : Fin n, offset (a i)) = (((coordCount a).1 : ℤ), ((coordCount a).2 : ℤ)) := by
  apply Prod.ext
  · simp [offset, coordCount, Prod.fst_sum]
  · simp [offset, coordCount, Prod.snd_sum]

private lemma pos_ofFn_eq_zero_iff {n : ℕ} (f : Fin n → Move) :
    pos (List.ofFn f) = 0 ↔ coordCount (fun i => (f i).1) = coordCount (fun i => (f i).2) := by
  have hpos : pos (List.ofFn f) =
      (∑ i : Fin n, offset (f i).1) - (∑ i : Fin n, offset (f i).2) := by
    simp [pos, delta, List.map_ofFn, Function.comp_def, List.sum_ofFn, sum_sub_distrib]
  rw [hpos, sub_eq_zero, sum_offset_eq, sum_offset_eq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2),
         fun h => ⟨congrArg (fun p : ℕ × ℕ => (p.1 : ℤ)) h,
                   congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) h⟩⟩

private lemma coordCount_mem {n : ℕ} (a : Fin n → Fin 3) :
    coordCount a ∈ range (n + 1) ×ˢ range (n + 1) := by
  rw [mem_product, mem_range, mem_range]
  dsimp only [coordCount]
  have hle : ∀ s : Finset (Fin n), s.card < n + 1 := fun s =>
    Nat.lt_succ_of_le ((card_le_univ s).trans (by simp))
  exact ⟨hle _, hle _⟩

private lemma pow_nine_le_loops (n : ℕ) : 9 ^ n ≤ (n + 1) ^ 2 * (loops n).card := by
  let B : Finset (ℕ × ℕ) := range (n + 1) ×ˢ range (n + 1)
  let fib : ℕ × ℕ → Finset (Fin n → Fin 3) := fun p => univ.filter fun a => coordCount a = p
  have hsum_fib : ∑ p ∈ B, (fib p).card = 3 ^ n := by
    have h1 := card_eq_sum_card_fiberwise (f := coordCount) (s := (univ : Finset (Fin n → Fin 3)))
      (t := B) (fun a _ => coordCount_mem a)
    simpa [fib] using h1.symm
  have hloops_card : (loops n).card = ∑ p ∈ B, (fib p).card ^ 2 := by
    have h1 : (loops n).card =
        (univ.filter fun f : Fin n → Move => pos (List.ofFn f) = 0).card := by
      have heq : loops n =
          (univ.filter fun f : Fin n → Move => pos (List.ofFn f) = 0).image List.ofFn := by
        ext w
        simp only [loops, words, mem_filter, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha.symm ▸ h, ha⟩, fun ⟨a, h, ha⟩ => ⟨⟨a, ha⟩, ha ▸ h⟩⟩
      rw [heq, card_image_of_injective _ List.ofFn_injective]
    rw [h1]
    let pairSet : Finset ((Fin n → Fin 3) × (Fin n → Fin 3)) :=
      B.biUnion fun p => fib p ×ˢ fib p
    have h2 : (univ.filter fun f : Fin n → Move => pos (List.ofFn f) = 0).card = pairSet.card := by
      refine card_bij (fun f _ => (fun i => (f i).1, fun i => (f i).2)) ?_ ?_ ?_
      · intro f hf
        rw [mem_filter] at hf
        rw [pos_ofFn_eq_zero_iff] at hf
        refine mem_biUnion.mpr ⟨coordCount (fun i => (f i).1), coordCount_mem _, ?_⟩
        rw [mem_product, mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, rfl⟩, ⟨mem_univ _, hf.2.symm⟩⟩
      · intro f₁ _ f₂ _ hEq
        funext i
        exact Prod.ext (congrFun (congrArg Prod.fst hEq) i) (congrFun (congrArg Prod.snd hEq) i)
      · rintro ⟨a, b⟩ hab
        rcases mem_biUnion.mp hab with ⟨p, _, hp⟩
        rcases mem_product.mp hp with ⟨ha, hb⟩
        rw [mem_filter] at ha hb
        refine ⟨fun i => (a i, b i), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [pos_ofFn_eq_zero_iff]
        exact ha.2.trans hb.2.symm
    rw [h2, card_biUnion]
    · refine sum_congr rfl fun p _ => ?_
      rw [card_product, sq]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h₁ h₂
      rcases mem_product.mp h₁ with ⟨ha₁, _⟩
      rcases mem_product.mp h₂ with ⟨ha₂, _⟩
      rw [mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
  have hcs : (∑ p ∈ B, ((fib p).card : ℤ)) ^ 2 ≤
      (B.card : ℤ) * ∑ p ∈ B, ((fib p).card : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hB : B.card = (n + 1) ^ 2 := by simp [B, sq]
  have hcs_nat : (∑ p ∈ B, (fib p).card) ^ 2 ≤ B.card * ∑ p ∈ B, (fib p).card ^ 2 := by
    exact_mod_cast hcs
  rw [hsum_fib, hB, ← hloops_card] at hcs_nat
  have h9 : 9 ^ n = (3 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simpa [h9] using hcs_nat

private noncomputable def minIdx (n : ℕ) (w : List Move) : ℕ :=
  Classical.choose (exists_min_image (range (n + 1)) (fun k => (pos (w.take k)).1)
    ⟨0, mem_range.mpr (Nat.succ_pos n)⟩)

private lemma minIdx_mem (n : ℕ) (w : List Move) : minIdx n w ∈ range (n + 1) :=
  (Classical.choose_spec (exists_min_image (range (n + 1)) (fun k => (pos (w.take k)).1)
    ⟨0, mem_range.mpr (Nat.succ_pos n)⟩)).1

private lemma minIdx_le (n : ℕ) (w : List Move) {k : ℕ} (hk : k ∈ range (n + 1)) :
    (pos (w.take (minIdx n w))).1 ≤ (pos (w.take k)).1 :=
  (Classical.choose_spec (exists_min_image (range (n + 1)) (fun k => (pos (w.take k)).1)
    ⟨0, mem_range.mpr (Nat.succ_pos n)⟩)).2 k hk

private def rot (k : ℕ) (w : List Move) : List Move := w.drop k ++ w.take k

private def stepPlus : Move := (1, 0)
private def stepMinus : Move := (0, 1)

private def wrap (w : List Move) : List Move := stepPlus :: (w ++ [stepMinus])

private lemma delta_stepPlus : delta stepPlus = (1, 0) := by
  decide

private lemma delta_stepMinus : delta stepMinus = (-1, 0) := by
  decide

private lemma rot_prefix_fst_nonneg {n : ℕ} {w : List Move} (hw : w ∈ loops n)
    {j : ℕ} (hj : j ≤ n) : 0 ≤ (pos ((rot (minIdx n w) w).take j)).1 := by
  rw [mem_loops_iff] at hw
  rcases hw with ⟨hlen, hpos⟩
  set k := minIdx n w
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (minIdx_mem n w))
  have hdrop_len : (w.drop k).length = n - k := by simp [hlen]
  by_cases hjk : j ≤ n - k
  · have htake : (rot k w).take j = (w.drop k).take j := by
      simp [rot, List.take_append_of_le_length, hdrop_len, hjk]
    have hsplit : w.take k ++ (w.drop k).take j = w.take (k + j) := by
      rw [← List.take_append_drop k (w.take (k + j))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right k j)]
      · rw [List.drop_take, Nat.add_sub_cancel_left]
    have hpos_eq : pos ((rot k w).take j) = pos (w.take (k + j)) - pos (w.take k) := by
      rw [htake]
      have hsum : pos (w.take k) + pos ((w.drop k).take j) = pos (w.take (k + j)) := by
        rw [← pos_append, hsplit]
      exact eq_sub_of_add_eq' hsum
    rw [hpos_eq, Prod.fst_sub]
    have hmin := minIdx_le n w (mem_range.mpr (by omega : k + j < n + 1))
    linarith
  · have htake : (rot k w).take j = w.drop k ++ w.take (j - (n - k)) := by
      rw [rot, List.take_append, hdrop_len, List.take_of_length_le (by omega),
          List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_pos : pos (w.drop k) = -pos (w.take k) := by
      have hsum : pos (w.take k) + pos (w.drop k) = 0 := by
        rw [← pos_append, List.take_append_drop, hpos]
      exact eq_neg_of_add_eq_zero_right hsum
    rw [htake, pos_append, hdrop_pos, Prod.fst_add, Prod.fst_neg]
    have hmin := minIdx_le n w (mem_range.mpr (by omega : j - (n - k) < n + 1))
    linarith

private lemma wrap_rot_mem_first {n : ℕ} {w : List Move} (hw : w ∈ loops n) :
    wrap (rot (minIdx n w) w) ∈ first (n + 2) := by
  have hw' := hw
  rw [mem_loops_iff] at hw'
  rcases hw' with ⟨hlen, hpos⟩
  set k := minIdx n w
  have hrot_len : (rot k w).length = n := by
    simp [rot, hlen]
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (minIdx_mem n w))
    omega
  have hrot_pos : pos (rot k w) = 0 := by
    rw [rot, pos_append, add_comm, ← pos_append, List.take_append_drop, hpos]
  rw [mem_first_iff]
  refine ⟨by simp [wrap, hrot_len], ?_, ?_⟩
  · simp [wrap, pos_cons, pos_append, pos_nil, delta_stepPlus, delta_stepMinus, hrot_pos]
  · intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjn⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : m ≤ n := by omega
    have htake : (wrap (rot k w)).take (m + 1) = stepPlus :: (rot k w).take m := by
      simp [wrap, List.take_append_of_le_length, hrot_len, hm]
    rw [htake, pos_cons, delta_stepPlus]
    have hfst : 0 ≤ (pos ((rot k w).take m)).1 := rot_prefix_fst_nonneg hw hm
    intro h0
    have h1 := congrArg Prod.fst h0
    simp at h1
    linarith

private lemma loops_le_mul_first (n : ℕ) : (loops n).card ≤ (n + 1) * (first (n + 2)).card := by
  have hcard : ((range (n + 1)) ×ˢ first (n + 2)).card = (n + 1) * (first (n + 2)).card := by
    simp
  rw [← hcard]
  refine card_le_card_of_injOn (fun w => (minIdx n w, wrap (rot (minIdx n w) w))) ?_ ?_
  · intro w hw
    exact mem_product.mpr ⟨minIdx_mem n w, wrap_rot_mem_first hw⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hk : minIdx n w₁ = minIdx n w₂ := congrArg Prod.fst hEq
    have hwrap : wrap (rot (minIdx n w₁) w₁) = wrap (rot (minIdx n w₂) w₂) := congrArg Prod.snd hEq
    rw [← hk] at hwrap
    have hrot : rot (minIdx n w₁) w₁ = rot (minIdx n w₁) w₂ := by
      simp only [wrap, List.cons.injEq, true_and] at hwrap
      exact List.append_cancel_right hwrap
    rw [mem_coe, mem_loops_iff] at hw₁ hw₂
    have hlen_drop : (w₁.drop (minIdx n w₁)).length = (w₂.drop (minIdx n w₁)).length := by
      simp [hw₁.1, hw₂.1]
    have hinj := List.append_inj hrot hlen_drop
    rw [← List.take_append_drop (minIdx n w₁) w₁, ← List.take_append_drop (minIdx n w₁) w₂,
        hinj.1, hinj.2]

end OMA.P_mo_426479

theorem OMA.solution : type_of% @OMA.S_mo_426479.main := by
  refine ⟨OMA.P_mo_426479.loops_card_succ, fun n => ⟨?_, OMA.P_mo_426479.card_first_le n⟩⟩
  calc
    9 ^ n ≤ (n + 1) ^ 2 * (OMA.S_mo_426479.loops n).card := OMA.P_mo_426479.pow_nine_le_loops n
    _ ≤ (n + 1) ^ 2 * ((n + 1) * (OMA.S_mo_426479.first (n + 2)).card) :=
      Nat.mul_le_mul_left _ (OMA.P_mo_426479.loops_le_mul_first n)
    _ = (n + 1) ^ 3 * (OMA.S_mo_426479.first (n + 2)).card := by ring
