import OMAStatements.S_arxiv_2212_00534

namespace OMA.X_arxiv_2212_00534

open OMA.S_arxiv_2212_00534

def step (b : Bool) : ℤ := if b then 1 else -1

def balance (w : List Bool) : ℤ := (w.map step).sum

@[simp] lemma balance_nil : balance [] = 0 := rfl

@[simp] lemma balance_cons (b : Bool) (w : List Bool) :
    balance (b :: w) = step b + balance w := rfl

lemma parity_balance (w : List Bool) : balance w % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [balance_cons, step, Bool.false_eq_true, if_false, if_true,
      List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega

def crosses (x y : ℤ) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

instance (x y : ℤ) : Decidable (crosses x y) := by unfold crosses; infer_instance

def crossCount (x : ℤ) : List Bool → ℕ
  | [] => 0
  | b :: w => (if crosses x (x + step b) then 1 else 0) + crossCount (x + step b) w

def orient (x : ℤ) (b : Bool) : Bool := if 0 < x then b else !b

def foldWord (x : ℤ) : List Bool → List Bool
  | [] => []
  | b :: w => orient x b :: foldWord (x + step b) w

def unfoldWord (x : ℤ) : List Bool → List Bool
  | [] => []
  | b :: w => orient x b :: unfoldWord (x + step (orient x b)) w

lemma orient_involutive (x : ℤ) (b : Bool) : orient x (orient x b) = b := by
  by_cases hx : 0 < x <;> simp [orient, hx]

@[simp] lemma foldWord_length (x : ℤ) (w : List Bool) : (foldWord x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp [foldWord, ih]

@[simp] lemma unfoldWord_length (x : ℤ) (w : List Bool) : (unfoldWord x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp [unfoldWord, ih]

@[simp] lemma unfold_fold_word (x : ℤ) (w : List Bool) : unfoldWord x (foldWord x w) = w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp [foldWord, unfoldWord, orient_involutive, ih]

@[simp] lemma fold_unfold_word (x : ℤ) (w : List Bool) : foldWord x (unfoldWord x w) = w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp [foldWord, unfoldWord, orient_involutive, ih]

def folded (x : ℤ) : ℤ := if 0 < x then x - 1 else -x

lemma folded_nonneg (x : ℤ) : 0 ≤ folded x := by unfold folded; split <;> omega

lemma folded_eq_zero (x : ℤ) : folded x = 0 ↔ x = 0 ∨ x = 1 := by
  unfold folded
  split <;> omega

lemma folded_step (x : ℤ) (b : Bool) :
    folded (x + step b) = max 0 (folded x + step (orient x b)) := by
  cases b <;> simp [step, orient, folded] <;> split_ifs <;> omega

lemma folded_cross (x : ℤ) (b : Bool) :
    folded (x + step b) =
      folded x + step (orient x b) + if crosses x (x + step b) then 1 else 0 := by
  cases b <;> simp [step, orient, folded, crosses] <;> split_ifs <;> omega

lemma folded_balance (x : ℤ) (w : List Bool) :
    folded (x + balance w) =
      folded x + balance (foldWord x w) + (crossCount x w : ℤ) := by
  induction w generalizing x with
  | nil => simp [foldWord, crossCount]
  | cons b w ih =>
    simpa only [balance_cons, ← add_assoc, foldWord, crossCount, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] using
      (ih (x + step b)).trans (by rw [folded_cross x b]; abel)

def SuffixLE : List Bool → ℤ → Prop
  | [], B => 0 ≤ B
  | b :: w, B => balance (b :: w) ≤ B ∧ SuffixLE w B

lemma suffix_self {w : List Bool} {B : ℤ} (h : SuffixLE w B) : balance w ≤ B := by
  cases w with
  | nil => exact h
  | cons b w => exact h.1

lemma folded_suffix (x : ℤ) (w : List Bool) {B : ℤ} (hB : 0 ≤ B) :
    folded (x + balance w) ≤ B ↔
      SuffixLE (foldWord x w) B ∧ folded x + balance (foldWord x w) ≤ B := by
  induction w generalizing x with
  | nil => simp [foldWord, SuffixLE, hB]
  | cons b w ih =>
    simp only [balance_cons, ← add_assoc, foldWord, SuffixLE]
    rw [ih (x + step b), folded_step, ← max_add_add_right, max_le_iff, zero_add]
    have hx := folded_nonneg x
    constructor
    · rintro ⟨hS, _, h⟩
      exact ⟨⟨by omega, hS⟩, by omega⟩
    · rintro ⟨⟨_, hS⟩, h⟩
      exact ⟨hS, suffix_self hS, by omega⟩

lemma bridge_folded (w : List Bool) (n k : ℕ) (hw : w.length = 2 * n) :
    balance w = 0 ∧ 2 * k ≤ crossCount 0 w ↔
      SuffixLE (foldWord 0 w) 0 ∧ balance (foldWord 0 w) ≤ -(2 * (k : ℤ)) := by
  have hZ : folded (balance w) = 0 ↔ balance w = 0 := by
    rw [folded_eq_zero]
    have hp := parity_balance w
    rw [hw, Nat.cast_mul, Nat.cast_ofNat] at hp
    omega
  have hF := folded_balance 0 w
  have hS := folded_suffix 0 w (B := 0) le_rfl
  have h0 : folded 0 = 0 := rfl
  simp only [zero_add, h0] at hF hS
  have heq : balance w = 0 ↔ SuffixLE (foldWord 0 w) 0 := by
    rw [← hZ]
    constructor
    · intro h
      exact (hS.mp h.le).1
    · intro h
      exact (hS.mpr ⟨h, suffix_self h⟩).antisymm (folded_nonneg _)
  rw [heq]
  constructor
  · rintro ⟨hs, hc⟩
    have he := hZ.mpr (heq.mpr hs)
    exact ⟨hs, by omega⟩
  · rintro ⟨hs, hc⟩
    have he := hZ.mpr (heq.mpr hs)
    exact ⟨hs, by omega⟩

def consEmbedding (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h ↦ (List.cons.inj h).2⟩

@[simp] lemma consEmbedding_apply (b : Bool) (w : List Bool) : consEmbedding b w = b :: w := rfl

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).map (consEmbedding false) ∪ (words n).map (consEmbedding true)

@[simp] lemma mem_words (w : List Bool) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

lemma word_card_succ (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((words (n + 1)).filter P).card =
      ((words n).filter fun w ↦ P (false :: w)).card +
      ((words n).filter fun w ↦ P (true :: w)).card := by
  simp only [words, Finset.filter_union, Finset.filter_map]
  rw [Finset.card_union_of_disjoint]
  · simp only [Finset.card_map]
    rfl
  · refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hb
    simp at hv

instance (w : List Bool) (h : ℤ) : Decidable (SuffixLE w h) := by
  induction w with
  | nil => simp only [SuffixLE]; infer_instance
  | cons b w ih => simp only [SuffixLE]; infer_instance

def tailPred (h : ℤ) (w : List Bool) : Prop :=
  SuffixLE w 0 ∧ balance w ≤ -h ∧ balance w % 2 = h % 2

instance (h : ℤ) : DecidablePred (tailPred h) := fun w ↦ by unfold tailPred; infer_instance

lemma tail_cons (h : ℤ) (hh : 0 ≤ h) (b : Bool) (w : List Bool) :
    tailPred h (b :: w) ↔ tailPred (h + step b) w := by
  simp only [tailPred, SuffixLE, balance_cons]
  constructor
  · rintro ⟨⟨_, hs⟩, hle, hp⟩
    exact ⟨hs, by omega, by cases b <;> simp [step] at * <;> omega⟩
  · rintro ⟨hs, hle, hp⟩
    exact ⟨⟨by omega, hs⟩, by omega, by cases b <;> simp [step] at * <;> omega⟩

lemma tail_neg_one (w : List Bool) : tailPred (-1) w ↔ tailPred 1 w := by
  simp only [tailPred]
  have hl (h : SuffixLE w 0) := suffix_self h
  constructor
  · rintro ⟨hs, hle, hp⟩
    exact ⟨hs, by have := hl hs; omega, by omega⟩
  · rintro ⟨hs, hle, hp⟩
    exact ⟨hs, by omega, by omega⟩

def endPred (h : ℤ) (w : List Bool) : Prop := balance w = -h

instance (h : ℤ) : DecidablePred (endPred h) := fun w ↦ by unfold endPred; infer_instance

lemma end_cons (h : ℤ) (b : Bool) (w : List Bool) :
    endPred h (b :: w) ↔ endPred (h + step b) w := by
  simp only [endPred, balance_cons]
  omega

lemma balance_flip (w : List Bool) : balance (w.map (!·)) = -balance w := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [step, ih] <;> omega

lemma end_card_neg (m : ℕ) (h : ℤ) :
    ((words m).filter (endPred (-h))).card = ((words m).filter (endPred h)).card := by
  classical
  refine Finset.card_bij (fun w _ ↦ w.map (!·)) ?_ ?_ ?_
  · intro w hw
    have hw' := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨by simpa using hw'.1, by simp_all [endPred, balance_flip]⟩
  · intro w hw u hu hwu
    have hwu' := congrArg (List.map (!·)) hwu
    simpa [List.map_map, Function.comp_def] using hwu'
  · intro w hw
    refine ⟨w.map (!·), ?_, by simp [List.map_map, Function.comp_def]⟩
    have hw' := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨by simpa using hw'.1, by simp_all [endPred, balance_flip]⟩

lemma tail_card (m : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    ((words m).filter (tailPred h)).card = ((words m).filter (endPred h)).card := by
  classical
  induction m generalizing h with
  | zero =>
    have equiv : tailPred h [] ↔ endPred h [] := by
      simp [tailPred, endPred, SuffixLE]
      omega
    congr 1
    ext w
    simp only [words, Finset.mem_filter, Finset.mem_singleton]
    by_cases he : w = []
    · simpa [he] using equiv
    · simp [he]
  | succ m ih =>
    rw [word_card_succ, word_card_succ]
    simp only [tail_cons h hh, end_cons, step, Bool.false_eq_true, if_false, if_true]
    congr 1
    · by_cases h0 : h = 0
      · subst h
        simp only [zero_add]
        have hs : ((words m).filter (tailPred (-1))).card =
            ((words m).filter (tailPred 1)).card := by
          congr 1
          ext w
          simp only [Finset.mem_filter, tail_neg_one]
        rw [hs, ih 1 (by norm_num)]
        simpa using (end_card_neg m 1).symm
      · exact ih _ (by omega)
    · exact ih _ (by omega)

lemma balance_count (w : List Bool) : balance w = (w.length : ℤ) - 2 * (w.count false : ℤ) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [step, ih] <;> omega

lemma card_count_words (m j : ℕ) :
    ((words m).filter fun w ↦ w.count false = j).card = m.choose j := by
  induction m generalizing j with
  | zero => cases j <;> simp [words, Finset.filter_singleton]
  | succ m ih =>
    rw [word_card_succ]
    cases j with
    | zero => simp [ih]
    | succ j => simp [ih, Nat.choose_succ_succ]

lemma end_card_choose (n k : ℕ) :
    ((words (2 * n)).filter (endPred (2 * (k : ℤ)))).card = (2 * n).choose (n + k) := by
  rw [← card_count_words]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_words, endPred]
  constructor
  · rintro ⟨hw, hb⟩
    have hc := balance_count w
    rw [hw, Nat.cast_mul, Nat.cast_ofNat] at hc
    exact ⟨hw, by omega⟩
  · rintro ⟨hw, hc⟩
    rw [balance_count, hw, hc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact ⟨rfl, by ring⟩

lemma bridge_card_words (n k : ℕ) :
    ((words (2 * n)).filter fun w ↦ balance w = 0 ∧ 2 * k ≤ crossCount 0 w).card =
      (2 * n).choose (n + k) := by
  classical
  rw [← end_card_choose, ← tail_card (2 * n) _ (by positivity)]
  have ht (w : List Bool) (hw : w.length = 2 * n) :
      (balance w = 0 ∧ 2 * k ≤ crossCount 0 w) ↔ tailPred (2 * (k : ℤ)) (foldWord 0 w) := by
    rw [bridge_folded w n k hw]
    have hp := parity_balance (foldWord 0 w)
    rw [foldWord_length, hw, Nat.cast_mul, Nat.cast_ofNat] at hp
    unfold tailPred
    exact ⟨fun ⟨hs, hl⟩ ↦ ⟨hs, hl, by omega⟩, fun ⟨hs, hl, _⟩ ↦ ⟨hs, hl⟩⟩
  refine Finset.card_bij (fun w _ ↦ foldWord 0 w) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hlen, h⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨by simpa using hlen, (ht w (mem_words _ _ |>.mp hlen)).mp h⟩
  · intro w hw v hv he
    simpa using congrArg (unfoldWord 0) he
  · intro w hw
    obtain ⟨hlen, h⟩ := Finset.mem_filter.mp hw
    refine ⟨unfoldWord 0 w, Finset.mem_filter.mpr ⟨by simpa using hlen, ?_⟩, fold_unfold_word _ _⟩
    have hl : (unfoldWord 0 w).length = 2 * n := by simpa using hlen
    exact (ht _ hl).mpr (by simpa using h)

lemma walk_pos_list {m : ℕ} (s : Fin m → Bool) (t : ℕ) :
    walkPos s t = balance ((List.ofFn s).take t) := by
  induction m generalizing t with
  | zero => simp [walkPos]
  | succ m ih =>
    cases t with
    | zero => simp [walkPos]
    | succ t =>
      rw [walkPos, Fin.sum_univ_succ, List.ofFn_succ, List.take_succ_cons, balance_cons]
      rw [← ih (fun i ↦ s i.succ) t, walkPos]
      simp [step, Fin.val_succ]

lemma cross_count_sum (x : ℤ) (w : List Bool) :
    crossCount x w = ∑ t ∈ Finset.range w.length,
      if crosses (x + balance (w.take t)) (x + balance (w.take (t + 1))) then 1 else 0 := by
  induction w generalizing x with
  | nil => simp [crossCount]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ', crossCount, ih (x + step b)]
    simp only [List.take_zero, balance_nil, add_zero, List.take_succ_cons, balance_cons, ← add_assoc]
    omega

lemma crossings_list {m : ℕ} (s : Fin m → Bool) : crossings s = crossCount 0 (List.ofFn s) := by
  rw [cross_count_sum, List.length_ofFn, crossings]
  simpa only [crosses, zero_add, walk_pos_list, Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun t ↦ crosses (walkPos s t) (walkPos s (t + 1))) (Finset.range m)).symm

lemma card_fn_words (m : ℕ) (P : (Fin m → Bool) → Prop) (Q : List Bool → Prop)
    [DecidablePred P] [DecidablePred Q] (heq : ∀ s, P s ↔ Q (List.ofFn s)) :
    (Finset.univ.filter P).card = ((words m).filter Q).card := by
  refine Finset.card_bij (fun s _ ↦ List.ofFn s) ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨by simp, (heq s).mp (Finset.mem_filter.mp hs).2⟩
  · intro s hs t ht h
    exact List.ofFn_injective h
  · intro w hw
    obtain ⟨hlen, hwQ⟩ := Finset.mem_filter.mp hw
    have hl := (mem_words _ _).mp hlen
    subst m
    refine ⟨w.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq _).mpr ?_⟩, List.ofFn_get w⟩
    rwa [List.ofFn_get]

lemma bridge_exact (n k : ℕ) :
    condProb n k = ((2 * n).choose (n + k) : ℚ) / ((2 * n).choose n : ℚ) := by
  classical
  have hn : (Finset.univ.filter fun s : Fin (2 * n) → Bool ↦
      walkPos s (2 * n) = 0).card = (2 * n).choose n := by
    have hc := bridge_card_words n 0
    simp only [Nat.mul_zero, zero_le, and_true, Nat.add_zero] at hc
    rw [← hc]
    apply card_fn_words
    intro s
    simp [walk_pos_list, List.take_of_length_le]
  have hk : (Finset.univ.filter fun s : Fin (2 * n) → Bool ↦
      walkPos s (2 * n) = 0 ∧ 2 * k ≤ crossings s).card = (2 * n).choose (n + k) := by
    rw [← bridge_card_words n k]
    apply card_fn_words
    intro s
    simp [walk_pos_list, crossings_list, List.take_of_length_le]
  unfold condProb
  rw [hn, hk]

lemma choose_mono_left_half {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_grow (m j r : ℕ) (h : 2 * j ≤ m) :
    (m + r).choose j ≤ 2 ^ r * m.choose j := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases j with
    | zero => simpa using (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
    | succ j =>
      have hc : (m + r).choose j ≤ (m + r).choose (j + 1) :=
        Nat.choose_le_succ_of_lt_half_left (by omega)
      calc
        (m + (r + 1)).choose (j + 1) =
            (m + r).choose j + (m + r).choose (j + 1) := Nat.choose_succ_succ _ _
        _ ≤ 2 * (m + r).choose (j + 1) := by omega
        _ ≤ 2 ^ (r + 1) * m.choose (j + 1) := by
          simpa [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left 2 ih

open Finset in
lemma choose_half_sum (k : ℕ) (hk : 0 < k) :
    2 ^ (2 * k - 1) ≤ ∑ i ∈ range (k + 1), (2 * k).choose i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1 := Nat.sum_range_choose_halfway t
  have h2 := sum_range_succ' (f := fun i ↦ (2 * t + 1).choose i) (t + 1)
  have h3 := sum_range_succ (f := fun i ↦ (2 * t + 1).choose i) (t + 1)
  have hs : (∑ i ∈ range (t + 1), (2 * t + 1).choose (i + 1)) + 1 =
      (∑ i ∈ range (t + 1), (2 * t + 1).choose i) + (2 * t + 1).choose (t + 1) := by
    simpa only [Nat.choose_zero_right] using h2.symm.trans h3
  have hp : (2 : ℕ) ^ (2 * (t + 1) - 1) = 2 * 4 ^ t := by
    rw [show 2 * (t + 1) - 1 = (2 * t) + 1 by omega, pow_succ, pow_mul]
    ring
  rw [hp, sum_range_succ']
  have H : (∑ i ∈ range (t + 1), (2 * (t + 1)).choose (i + 1)) =
      ∑ i ∈ range (t + 1), ((2 * t + 1).choose i + (2 * t + 1).choose (i + 1)) := by
    apply sum_congr rfl
    intro i _
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.choose_succ_succ]
  rw [H, sum_add_distrib, Nat.choose_zero_right, ← h1]
  omega

open Finset in
lemma binomial_lower (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    2 ^ (2 * k - 1) * (2 * n - 2 * k).choose n ≤ (2 * n).choose (n + k) := by
  by_cases hkn : 2 * k ≤ n
  · rw [← Nat.choose_symm (show n + k ≤ 2 * n by omega)]
    rw [show 2 * n - (n + k) = n - k by omega]
    let m := 2 * n - 2 * k
    have hmn : n ≤ m := by dsimp [m]; omega
    have hm : m - n = n - 2 * k := by dsimp [m]; omega
    have hv : (2 * n).choose (n - k) =
        ∑ i ∈ range (n - k + 1), (2 * k).choose i * m.choose (n - k - i) := by
      calc
        (2 * n).choose (n - k) = (2 * k + m).choose (n - k) := by
          congr 1
          dsimp [m]
          omega
        _ = _ := by rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change 2 ^ (2 * k - 1) * m.choose n ≤ _
    rw [hv]
    refine (Nat.mul_le_mul_right _ (choose_half_sum k hk)).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ range (k + 1), (2 * k).choose i * m.choose (n - k - i) := by
        apply sum_le_sum
        intro i hi
        apply Nat.mul_le_mul_left
        rw [← Nat.choose_symm hmn, hm]
        apply choose_mono_left_half
        · have := mem_range.mp hi
          omega
        · dsimp [m]
          omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (by omega)) fun _ _ _ ↦ Nat.zero_le _
  · rw [Nat.choose_eq_zero_of_lt (show 2 * n - 2 * k < n by omega), mul_zero]
    exact Nat.zero_le _

lemma binomial_upper (n k : ℕ) : (2 * n).choose (n + k) ≤ 2 ^ k * (2 * n - k).choose n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.choose_symm (show n + k ≤ 2 * n by omega),
      ← Nat.choose_symm (show n ≤ 2 * n - k by omega)]
    rw [show 2 * n - (n + k) = n - k by omega, show 2 * n - k - n = n - k by omega]
    have h := choose_grow (2 * n - k) (n - k) k (by omega)
    rwa [show 2 * n - k + k = 2 * n by omega] at h
  · rw [Nat.choose_eq_zero_of_lt (show 2 * n < n + k by omega)]
    exact Nat.zero_le _

theorem lower_upper (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (2 : ℚ) ^ (2 * k - 1) * ((2 * n - 2 * k).choose n : ℚ) / ((2 * n).choose n : ℚ) ≤
        condProb n k ∧
      condProb n k ≤ (2 : ℚ) ^ k * ((2 * n - k).choose n : ℚ) / ((2 * n).choose n : ℚ) := by
  rw [bridge_exact]
  have hd : (0 : ℚ) ≤ ((2 * n).choose n : ℚ) := by positivity
  constructor
  · apply div_le_div_of_nonneg_right _ hd
    exact_mod_cast binomial_lower n k hn hk
  · apply div_le_div_of_nonneg_right _ hd
    exact_mod_cast binomial_upper n k

end OMA.X_arxiv_2212_00534

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := by
  exact OMA.X_arxiv_2212_00534.lower_upper
