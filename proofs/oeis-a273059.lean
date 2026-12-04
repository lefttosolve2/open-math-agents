import OMAStatements.S_oeis_a273059

namespace A273059

inductive Letter
  | a
  | b
  | c
deriving DecidableEq, Repr

open Letter

def theta : Letter → List Letter
  | a => [c, a, b, a, a, b, a]
  | b => [c, a, b, a, b, a]
  | c => [c, a, b, a]

abbrev lam (L : Letter) : ℕ := (theta L).length

lemma lam_ge (L : Letter) : 4 ≤ lam L := by
  cases L <;> decide

lemma lam_a : lam a = 7 := by decide
lemma lam_b : lam b = 6 := by decide
lemma lam_c : lam c = 4 := by decide

def thetaGet (L : Letter) (j : ℕ) : Letter := (theta L).getD j a

lemma thetaGet_of_lt (L : Letter) (j : ℕ) (hj : j < lam L) :
    thetaGet L j = (theta L)[j] := by
  simp [thetaGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma thetaGet_zero (L : Letter) : thetaGet L 0 = c := by
  cases L <;> rfl

lemma theta_caba (L : Letter) :
    thetaGet L 0 = c ∧ thetaGet L 1 = a ∧ thetaGet L 2 = b ∧ thetaGet L 3 = a := by
  cases L <;> decide

def iter : ℕ → List Letter
  | 0 => [c]
  | k + 1 => (iter k).flatMap theta

def s (n : ℕ) : Letter := (iter (n + 1)).getD n c

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap theta := by
  simp [iter]

lemma iter_succ_extends (k : ℕ) : ∃ t : List Letter, iter (k + 1) = iter k ++ t := by
  induction k with
  | zero =>
    exact ⟨[a, b, a], by simp [iter, theta]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap theta, ?_⟩
    calc
      iter (k + 2) = (iter (k + 1)).flatMap theta := iter_succ (k + 1)
      _ = (iter k ++ t).flatMap theta := by rw [ht]
      _ = (iter k).flatMap theta ++ t.flatMap theta := by rw [List.flatMap_append]
      _ = iter (k + 1) ++ t.flatMap theta := by rw [iter_succ k]

lemma iter_add_extends (k d : ℕ) : ∃ t : List Letter, iter (k + d) = iter k ++ t := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := iter_succ_extends (k + d)
    refine ⟨t ++ u, ?_⟩
    rw [Nat.add_succ, hu, ht, List.append_assoc]

lemma iter_extends {k m : ℕ} (h : k ≤ m) : ∃ t : List Letter, iter m = iter k ++ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact iter_add_extends k d

lemma iter_len_mono {k m : ℕ} (h : k ≤ m) : (iter k).length ≤ (iter m).length := by
  obtain ⟨t, ht⟩ := iter_extends h
  simp [ht]

lemma iter_get_agree {k m n : ℕ} (hkm : k ≤ m) (hn : n < (iter k).length) :
    (iter m)[n]'(Nat.lt_of_lt_of_le hn (iter_len_mono hkm)) = (iter k)[n] := by
  obtain ⟨t, ht⟩ := iter_extends hkm
  simpa [ht] using List.getElem_append_left (as := iter k) (bs := t) hn

lemma lt_four_pow (n : ℕ) : n < 4 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 4 ^ (n + 2) = 4 * 4 ^ (n + 1) := by
      simp [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
    omega

lemma length_flatMap_ge (w : List Letter) : 4 * w.length ≤ (w.flatMap theta).length := by
  induction w with
  | nil => simp
  | cons L w ih =>
    have hflat : (L :: w).flatMap theta = theta L ++ w.flatMap theta := by
      simp [List.flatMap]
    rw [hflat, List.length_append, List.length_cons]
    have hL : 4 ≤ (theta L).length := lam_ge L
    omega

lemma iter_len_ge (k : ℕ) : 4 ^ k ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have hmul : 4 * 4 ^ k ≤ 4 * (iter k).length := Nat.mul_le_mul_left 4 ih
    have hsum := length_flatMap_ge (iter k)
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
    rw [iter_succ]
    omega

lemma len_gt (n : ℕ) : n < (iter (n + 1)).length :=
  lt_of_lt_of_le (lt_four_pow n) (iter_len_ge (n + 1))

lemma getD_eq_get (l : List Letter) (i : ℕ) (d : Letter) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma s_get (n : ℕ) : s n = (iter (n + 1))[n]'(len_gt n) := by
  simpa [s] using getD_eq_get (iter (n + 1)) n c (len_gt n)

lemma s_eq_iter {k n : ℕ} (hn : n < (iter k).length) : s n = (iter k)[n] := by
  by_cases h : n + 1 ≤ k
  · have hget := iter_get_agree h (len_gt n)
    simpa [s_get] using hget.symm
  · have hkn : k ≤ n + 1 := by omega
    have hget := iter_get_agree hkn hn
    simpa [s_get] using hget

def start : ℕ → ℕ
  | 0 => 0
  | n + 1 => start n + lam (s n)

lemma start_zero : start 0 = 0 := rfl
lemma start_succ (n : ℕ) : start (n + 1) = start n + lam (s n) := rfl

lemma start_strict (n : ℕ) : start n < start (n + 1) := by
  rw [start_succ]
  have := lam_ge (s n)
  omega

lemma start_add (i d : ℕ) : start i ≤ start (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, start_succ]
    exact le_trans ih (Nat.le_add_right _ _)

lemma start_mono {i j : ℕ} (h : i ≤ j) : start i ≤ start j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact start_add i d

lemma start_ge (n : ℕ) : 4 * n ≤ start n := by
  induction n with
  | zero => simp [start_zero]
  | succ n ih =>
    rw [start_succ]
    have := lam_ge (s n)
    omega

lemma block_exists (n : ℕ) : ∃ i, i ≤ n ∧ start i ≤ n ∧ n < start (i + 1) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, by simp [start_zero], ?_⟩
    rw [start_succ, start_zero]
    have := lam_ge (s 0)
    omega
  | succ n ih =>
    obtain ⟨i, hi, hle, hlt⟩ := ih
    by_cases h : n + 1 < start (i + 1)
    · exact ⟨i, Nat.le_succ_of_le hi, le_trans hle (Nat.le_succ _), h⟩
    · have heq : start (i + 1) = n + 1 := by omega
      refine ⟨i + 1, by omega, le_of_eq heq, ?_⟩
      rw [← heq]
      exact start_strict (i + 1)

lemma block_exists' (n : ℕ) : ∃ i, start i ≤ n ∧ n < start (i + 1) := by
  obtain ⟨i, _, h1, h2⟩ := block_exists n
  exact ⟨i, h1, h2⟩

def blockIndex (n : ℕ) : ℕ := Nat.find (block_exists' n)

lemma blockIndex_spec (n : ℕ) :
    start (blockIndex n) ≤ n ∧ n < start (blockIndex n + 1) :=
  Nat.find_spec (block_exists' n)

lemma blockIndex_min {n i : ℕ} (h : start i ≤ n ∧ n < start (i + 1)) :
    blockIndex n ≤ i :=
  Nat.find_le h

lemma blockIndex_le (n : ℕ) : blockIndex n ≤ n := by
  obtain ⟨i, hi, h1, h2⟩ := block_exists n
  exact le_trans (blockIndex_min ⟨h1, h2⟩) hi

lemma block_unique {n i j : ℕ}
    (hi : start i ≤ n ∧ n < start (i + 1))
    (hj : start j ≤ n ∧ n < start (j + 1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hm := start_mono (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at hm
    omega
  · exact h
  · have hm := start_mono (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at hm
    omega

lemma blockIndex_eq_of_spec {n i : ℕ} (h : start i ≤ n ∧ n < start (i + 1)) :
    blockIndex n = i :=
  block_unique (blockIndex_spec n) h

abbrev sumLam (w : List Letter) : ℕ := (w.map lam).sum

lemma sumLam_nil : sumLam ([] : List Letter) = 0 := by simp [sumLam]
lemma sumLam_cons (L : Letter) (w : List Letter) : sumLam (L :: w) = lam L + sumLam w := by
  simp [sumLam]

lemma sumLam_append (w1 w2 : List Letter) : sumLam (w1 ++ w2) = sumLam w1 + sumLam w2 := by
  simp [sumLam]

lemma flatMap_length (w : List Letter) : (w.flatMap theta).length = sumLam w := by
  simp [List.length_flatMap, sumLam]

lemma len_sumLam (n : ℕ) : n < sumLam (iter n) := by
  have h := len_gt n
  rwa [iter_succ, flatMap_length] at h

lemma getD_append_left {α} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih _ (by simpa using hi)

lemma getD_append_right {α} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  induction l1 generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at hi ⊢
      simpa using ih i (by omega)

lemma flatMap_cons (L : Letter) (w : List Letter) :
    (L :: w).flatMap theta = theta L ++ w.flatMap theta := by
  simp [List.flatMap]

lemma flatMap_locate (w : List Letter) (n : ℕ) (hn : n < sumLam w) :
    ∃ i off, i < w.length ∧ off < lam (w.getD i a) ∧
      n = sumLam (w.take i) + off ∧
      (w.flatMap theta).getD n a = thetaGet (w.getD i a) off := by
  induction w generalizing n with
  | nil => simp [sumLam] at hn
  | cons L w ih =>
    rw [sumLam_cons] at hn
    by_cases h : n < lam L
    · refine ⟨0, n, by simp, h, by simp [sumLam], ?_⟩
      rw [flatMap_cons, getD_append_left _ _ _ _ h]
      simp [thetaGet]
    · have hge : lam L ≤ n := by omega
      have hn' : n - lam L < sumLam w := by omega
      obtain ⟨i, off, hi, ho, heq, hget⟩ := ih (n - lam L) hn'
      refine ⟨i + 1, off, by simp [hi], ?_, ?_, ?_⟩
      · simpa [List.getD_cons_succ] using ho
      · simp [List.take_succ_cons, sumLam_cons]
        omega
      · rw [flatMap_cons, getD_append_right _ _ _ _ hge]
        simpa [List.getD_cons_succ] using hget

lemma sumLam_take_start (k : ℕ) :
    ∀ i, i ≤ (iter k).length → sumLam ((iter k).take i) = start i := by
  intro i hi
  induction i with
  | zero => simp [sumLam, start_zero]
  | succ i ih =>
    have hi' : i < (iter k).length := by omega
    have ih' := ih (Nat.le_of_lt hi')
    have hs : (iter k)[i] = s i := (s_eq_iter hi').symm
    rw [List.take_succ_eq_append_getElem hi']
    rw [sumLam_append, sumLam_cons, sumLam_nil, Nat.add_zero, start_succ, hs, ih']

lemma getD_of_lt (w : List Letter) (i : ℕ) (hi : i < w.length) : w.getD i a = w[i] :=
  getD_eq_get w i a hi

lemma s_at_block (n : ℕ) :
    s n = thetaGet (s (blockIndex n)) (n - start (blockIndex n)) ∧
      n - start (blockIndex n) < lam (s (blockIndex n)) := by
  obtain ⟨i, off, hi, ho, heq, hget⟩ := flatMap_locate (iter n) n (len_sumLam n)
  have hsum := sumLam_take_start n i (Nat.le_of_lt hi)
  have hsi : s i = (iter n)[i] := s_eq_iter hi
  have hgd : (iter n).getD i a = s i := (getD_of_lt _ _ hi).trans hsi.symm
  have hpos : n = start i + off := by rw [hsum] at heq; exact heq
  have hoff0 : off < lam (s i) := by simpa only [hgd] using ho
  have hspec : start i ≤ n ∧ n < start (i + 1) := by
    refine ⟨by omega, ?_⟩
    rw [start_succ]
    omega
  have hid : blockIndex n = i := blockIndex_eq_of_spec hspec
  have hletter : s n = thetaGet (s i) off := by
    have hlen : n < ((iter n).flatMap theta).length := by
      simpa [iter_succ] using len_gt n
    rw [s, iter_succ]
    have h1 : ((iter n).flatMap theta).getD n c = ((iter n).flatMap theta).getD n a := by
      rw [getD_eq_get _ _ c hlen, getD_eq_get _ _ a hlen]
    rw [h1, hget, hgd]
  have hsub : n - start i = off := by rw [hpos]; omega
  refine ⟨?_, ?_⟩
  · rw [hid, hsub]; exact hletter
  · rw [hid, hsub]; exact hoff0

lemma s_block_letter (n : ℕ) :
    s n = thetaGet (s (blockIndex n)) (n - start (blockIndex n)) :=
  (s_at_block n).1

lemma block_off_lt (n : ℕ) :
    n - start (blockIndex n) < lam (s (blockIndex n)) :=
  (s_at_block n).2

lemma s_in_block (n j : ℕ) (hj : j < lam (s n)) :
    s (start n + j) = thetaGet (s n) j := by
  have hspec : start n ≤ start n + j ∧ start n + j < start (n + 1) := by
    constructor
    · exact Nat.le_add_right _ _
    · rw [start_succ]
      omega
  have hidx : blockIndex (start n + j) = n := blockIndex_eq_of_spec hspec
  have hlet := s_block_letter (start n + j)
  rw [hidx] at hlet
  have hsub : start n + j - start n = j := Nat.add_sub_cancel_left _ _
  rw [hsub] at hlet
  exact hlet

lemma s_zero : s 0 = c := by
  have h := s_block_letter 0
  have hidx : blockIndex 0 = 0 := by
    apply blockIndex_eq_of_spec
    refine ⟨by simp [start_zero], ?_⟩
    rw [start_succ, start_zero]
    have := lam_ge (s 0)
    omega
  have hoff : 0 - start 0 = 0 := by simp [start_zero]
  simpa [hidx, hoff, thetaGet_zero] using h

lemma s_one : s 1 = a := by
  have h := s_in_block 0 1 (by simp [s_zero, lam_c])
  simpa [start_zero, s_zero, thetaGet, theta] using h

lemma s_two : s 2 = b := by
  have h := s_in_block 0 2 (by simp [s_zero, lam_c])
  simpa [start_zero, s_zero, thetaGet, theta] using h

lemma s_three : s 3 = a := by
  have h := s_in_block 0 3 (by simp [s_zero, lam_c])
  simpa [start_zero, s_zero, thetaGet, theta] using h

lemma start_one : start 1 = 4 := by
  simp [start_succ, start_zero, s_zero, lam_c]

lemma n_block_split (n : ℕ) :
    n = start (blockIndex n) + (n - start (blockIndex n)) := by
  have h := (blockIndex_spec n).1
  omega

lemma off_cases (n : ℕ) :
    n - start (blockIndex n) + 1 < lam (s (blockIndex n)) ∨
      n + 1 = start (blockIndex n + 1) := by
  by_cases h : n - start (blockIndex n) + 1 < lam (s (blockIndex n))
  · exact Or.inl h
  · right
    have hlt := block_off_lt n
    have hpos := n_block_split n
    rw [start_succ]
    omega

lemma s_next_in (n : ℕ) (h : n - start (blockIndex n) + 1 < lam (s (blockIndex n))) :
    s (n + 1) = thetaGet (s (blockIndex n)) (n - start (blockIndex n) + 1) := by
  have hs := s_in_block (blockIndex n) (n - start (blockIndex n) + 1) h
  have he : start (blockIndex n) + (n - start (blockIndex n) + 1) = n + 1 := by
    have := (blockIndex_spec n).1
    omega
  simpa [he] using hs

lemma s_at_boundary (n : ℕ) (h : n + 1 = start (blockIndex n + 1)) : s (n + 1) = c := by
  have hlam : 0 < lam (s (blockIndex n + 1)) := by
    have := lam_ge (s (blockIndex n + 1))
    omega
  have hs := s_in_block (blockIndex n + 1) 0 hlam
  simpa [h, thetaGet_zero] using hs

lemma theta_b_next (L : Letter) (j : ℕ) (hj : j < lam L) (hb : thetaGet L j = b) :
    j + 1 < lam L ∧ thetaGet L (j + 1) = a := by
  cases L with
  | a =>
    have hj' : j < 7 := by simpa [lam_a] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_a] at hb ⊢
  | b =>
    have hj' : j < 6 := by simpa [lam_b] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_b] at hb ⊢
  | c =>
    have hj' : j < 4 := by simpa [lam_c] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_c] at hb ⊢

lemma theta_c_iff (L : Letter) (j : ℕ) (hj : j < lam L) :
    thetaGet L j = c ↔ j = 0 := by
  cases L with
  | a =>
    have hj' : j < 7 := by simpa [lam_a] using hj
    interval_cases j <;> decide
  | b =>
    have hj' : j < 6 := by simpa [lam_b] using hj
    interval_cases j <;> decide
  | c =>
    have hj' : j < 4 := by simpa [lam_c] using hj
    interval_cases j <;> decide

lemma b_next (n : ℕ) (hb : s n = b) : s (n + 1) = a := by
  have hoff := block_off_lt n
  have htheta : thetaGet (s (blockIndex n)) (n - start (blockIndex n)) = b := by
    rw [← s_block_letter n, hb]
  obtain ⟨hlt, hget⟩ := theta_b_next _ _ hoff htheta
  rw [s_next_in n hlt, hget]

lemma c_next (n : ℕ) (hc : s n = c) : s (n + 1) = a := by
  have hoff := block_off_lt n
  have htheta : thetaGet (s (blockIndex n)) (n - start (blockIndex n)) = c := by
    rw [← s_block_letter n, hc]
  have hz : n - start (blockIndex n) = 0 := (theta_c_iff _ _ hoff).1 htheta
  have hlt : 1 < lam (s (blockIndex n)) := by
    have := lam_ge (s (blockIndex n))
    omega
  rw [s_next_in n (by simpa [hz] using hlt), hz]
  exact (theta_caba _).2.1

def predL : Letter → Letter
  | a => c
  | b => a
  | c => b

def sigL : Letter → Letter
  | a => b
  | b => c
  | c => a

lemma sig_pred (L : Letter) : sigL (predL L) = L := by cases L <;> rfl
lemma pred_sig (L : Letter) : predL (sigL L) = L := by cases L <;> rfl

lemma legal_pred (L : Letter) :
    (L = a ∧ predL L = c) ∨ (L = b ∧ predL L = a) ∨ (L = c ∧ predL L = b) := by
  cases L <;> simp [predL]

def tick (L M : Letter) : ℕ := if L = M then 1 else 0

lemma tick_eq (L M : Letter) : tick L M = if L = M then 1 else 0 := rfl

lemma tick_same (L : Letter) : tick L L = 1 := by simp [tick]
lemma tick_ne {L M : Letter} (h : L ≠ M) : tick L M = 0 := by simp [tick, h]

def cnt : Letter → ℕ → ℕ
  | _, 0 => 0
  | L, n + 1 => cnt L n + tick L (s n)

lemma cnt_zero (L : Letter) : cnt L 0 = 0 := rfl
lemma cnt_succ (L : Letter) (n : ℕ) : cnt L (n + 1) = cnt L n + tick L (s n) := rfl

lemma cnt_total (n : ℕ) : cnt a n + cnt b n + cnt c n = n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, cnt_succ]
    cases h : s n <;> simp [tick] <;> omega

lemma cnt_le (L : Letter) (n : ℕ) : cnt L n ≤ n := by
  have h := cnt_total n
  cases L <;> omega

lemma lam_tick (L : Letter) :
    lam L = 7 * tick a L + 6 * tick b L + 4 * tick c L := by
  cases L <;> simp [tick, lam_a, lam_b, lam_c]

lemma start_counts (n : ℕ) :
    start n = 7 * cnt a n + 6 * cnt b n + 4 * cnt c n := by
  induction n with
  | zero => simp [start_zero, cnt]
  | succ n ih =>
    rw [start_succ, cnt_succ, cnt_succ, cnt_succ, ih, lam_tick (s n)]
    cases h : s n <;> simp [tick] <;> omega

def alpha : Letter → ℕ
  | a => 4
  | b => 3
  | c => 2

def beta : Letter → ℕ
  | a => 2
  | b => 2
  | c => 1

def listCnt (L : Letter) : List Letter → ℕ
  | [] => 0
  | x :: xs => tick L x + listCnt L xs

lemma listCnt_nil (L : Letter) : listCnt L [] = 0 := rfl
lemma listCnt_cons (L : Letter) (x : Letter) (xs : List Letter) :
    listCnt L (x :: xs) = tick L x + listCnt L xs := rfl

lemma listCnt_append (L : Letter) (w1 w2 : List Letter) :
    listCnt L (w1 ++ w2) = listCnt L w1 + listCnt L w2 := by
  induction w1 with
  | nil => simp [listCnt]
  | cons x xs ih =>
    simp only [List.cons_append, listCnt_cons, ih]
    omega

lemma listCnt_a_theta (L : Letter) : listCnt a (theta L) = alpha L := by
  cases L <;> simp [listCnt, theta, tick, alpha]

lemma listCnt_b_theta (L : Letter) : listCnt b (theta L) = beta L := by
  cases L <;> simp [listCnt, theta, tick, beta]

lemma listCnt_c_theta (L : Letter) : listCnt c (theta L) = 1 := by
  cases L <;> simp [listCnt, theta, tick]

lemma cnt_block (L : Letter) (n j : ℕ) (hj : j ≤ lam (s n)) :
    cnt L (start n + j) = cnt L (start n) + listCnt L ((theta (s n)).take j) := by
  induction j with
  | zero => simp [listCnt, List.take_zero]
  | succ j ih =>
    have hj' : j < lam (s n) := by omega
    have ih' := ih (Nat.le_of_lt hj')
    have hlen : j < (theta (s n)).length := by simpa [lam] using hj'
    rw [List.take_succ_eq_append_getElem hlen]
    rw [listCnt_append, listCnt_cons, listCnt_nil, Nat.add_zero]
    have hstep : cnt L (start n + (j + 1)) =
        cnt L (start n + j) + tick L (s (start n + j)) := by
      simpa [Nat.add_assoc] using cnt_succ L (start n + j)
    have hs := s_in_block n j hj'
    have hget := thetaGet_of_lt (s n) j hj'
    rw [hstep, ih', hs, hget]
    omega

lemma take_lam (L : Letter) : (theta L).take (lam L) = theta L := by
  simp [lam]

lemma cnt_a_start_succ (n : ℕ) :
    cnt a (start (n + 1)) = cnt a (start n) + alpha (s n) := by
  have h := cnt_block a n (lam (s n)) le_rfl
  have he : start n + lam (s n) = start (n + 1) := (start_succ n).symm
  rw [he] at h
  rw [take_lam, listCnt_a_theta] at h
  exact h

lemma cnt_b_start_succ (n : ℕ) :
    cnt b (start (n + 1)) = cnt b (start n) + beta (s n) := by
  have h := cnt_block b n (lam (s n)) le_rfl
  have he : start n + lam (s n) = start (n + 1) := (start_succ n).symm
  rw [he] at h
  rw [take_lam, listCnt_b_theta] at h
  exact h

lemma cnt_c_start_succ (n : ℕ) :
    cnt c (start (n + 1)) = cnt c (start n) + 1 := by
  have h := cnt_block c n (lam (s n)) le_rfl
  have he : start n + lam (s n) = start (n + 1) := (start_succ n).symm
  rw [he] at h
  rw [take_lam, listCnt_c_theta] at h
  exact h

def Na (n : ℕ) : ℕ := 4 * cnt a n + 3 * cnt b n + 2 * cnt c n
def Nb (n : ℕ) : ℕ := 2 * cnt a n + 2 * cnt b n + cnt c n

lemma A_start (n : ℕ) : cnt a (start n) = Na n := by
  induction n with
  | zero => simp [start_zero, cnt, Na]
  | succ n ih =>
    rw [cnt_a_start_succ, ih, Na, Na, cnt_succ, cnt_succ, cnt_succ]
    cases h : s n <;> simp [alpha, tick] <;> omega

lemma B_start (n : ℕ) : cnt b (start n) = Nb n := by
  induction n with
  | zero => simp [start_zero, cnt, Nb]
  | succ n ih =>
    rw [cnt_b_start_succ, ih, Nb, Nb, cnt_succ, cnt_succ, cnt_succ]
    cases h : s n <;> simp [beta, tick] <;> omega

lemma C_start (n : ℕ) : cnt c (start n) = n := by
  induction n with
  | zero => simp [start_zero, cnt]
  | succ n ih =>
    rw [cnt_c_start_succ, ih]

lemma Nb_eq (n : ℕ) : Nb n = 2 * n - cnt c n := by
  have htot := cnt_total n
  have hle : cnt c n ≤ 2 * n := by
    have := cnt_le c n
    omega
  unfold Nb
  omega

def phi (n : ℕ) : ℕ := 2 * n - cnt c n

lemma phi_Nb (n : ℕ) : phi n = Nb n := by
  simp [phi, Nb_eq]

lemma blockIndex_lt (n : ℕ) (hn : 0 < n) : blockIndex n < n := by
  have h4 := start_ge (blockIndex n)
  have hle := (blockIndex_spec n).1
  omega

lemma cnt_hit {M : Letter} (p : ℕ) (h : s p = M) : cnt M (p + 1) = cnt M p + 1 := by
  rw [cnt_succ, h, tick_same]

lemma cnt_skip {M : Letter} (p : ℕ) (h : s p ≠ M) : cnt M (p + 1) = cnt M p := by
  rw [cnt_succ, tick_ne h.symm]
  simp

lemma Na_succ (n : ℕ) : Na (n + 1) = Na n + alpha (s n) := by
  unfold Na
  rw [cnt_succ, cnt_succ, cnt_succ]
  cases h : s n <;> simp [alpha, tick] <;> omega

lemma tg_a4 : thetaGet a 4 = a := by simp [thetaGet, theta]
lemma tg_a5 : thetaGet a 5 = b := by simp [thetaGet, theta]
lemma tg_a6 : thetaGet a 6 = a := by simp [thetaGet, theta]
lemma tg_b4 : thetaGet b 4 = b := by simp [thetaGet, theta]
lemma tg_b5 : thetaGet b 5 = a := by simp [thetaGet, theta]

lemma next4 (b0 : ℕ) :
    s (start (b0 + 1)) = c ∧ s (start (b0 + 1) + 1) = a ∧
    s (start (b0 + 1) + 2) = b ∧ s (start (b0 + 1) + 3) = a := by
  have hge := lam_ge (s (b0 + 1))
  have h0 := s_in_block (b0 + 1) 0 (by omega)
  have h1 := s_in_block (b0 + 1) 1 (by omega)
  have h2 := s_in_block (b0 + 1) 2 (by omega)
  have h3 := s_in_block (b0 + 1) 3 (by omega)
  have hc := theta_caba (s (b0 + 1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [thetaGet_zero] using h0
  · rw [h1, hc.2.1]
  · rw [h2, hc.2.2.1]
  · rw [h3, hc.2.2.2]

def legal (ch anc : Letter) (δ : ℕ) : Prop :=
  (ch = b ∧ anc = a ∧ δ = 2) ∨
  (ch = c ∧ anc = b ∧ δ = 2) ∨
  (ch = a ∧ anc = a ∧ δ = 5) ∨
  (ch = a ∧ anc = b ∧ δ = 4) ∨
  (ch = a ∧ anc = c ∧ δ = 2)

lemma legal_b {anc : Letter} {δ : ℕ} (h : legal b anc δ) : anc = a ∧ δ = 2 := by
  rcases h with ⟨-, hanc, hδ⟩ | ⟨hch, -, -⟩ | ⟨hch, -, -⟩ | ⟨hch, -, -⟩ | ⟨hch, -, -⟩
  · exact ⟨hanc, hδ⟩
  · cases hch
  · cases hch
  · cases hch
  · cases hch

lemma legal_c {anc : Letter} {δ : ℕ} (h : legal c anc δ) : anc = b ∧ δ = 2 := by
  rcases h with ⟨hch, -, -⟩ | ⟨-, hanc, hδ⟩ | ⟨hch, -, -⟩ | ⟨hch, -, -⟩ | ⟨hch, -, -⟩
  · cases hch
  · exact ⟨hanc, hδ⟩
  · cases hch
  · cases hch
  · cases hch

lemma legal_a {anc : Letter} {δ : ℕ} (h : legal a anc δ) :
    (anc = a ∧ δ = 5) ∨ (anc = b ∧ δ = 4) ∨ (anc = c ∧ δ = 2) := by
  rcases h with ⟨hch, -, -⟩ | ⟨hch, -, -⟩ | ⟨-, hanc, hδ⟩ | ⟨-, hanc, hδ⟩ | ⟨-, hanc, hδ⟩
  · cases hch
  · cases hch
  · exact Or.inl ⟨hanc, hδ⟩
  · exact Or.inr (Or.inl ⟨hanc, hδ⟩)
  · exact Or.inr (Or.inr ⟨hanc, hδ⟩)

lemma legal_at_two (L : Letter) : legal L (predL L) 2 := by
  cases L with
  | a => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  | b => exact Or.inl ⟨rfl, rfl, rfl⟩
  | c => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

lemma a_span (b0 δ : ℕ) (hleg : legal a (s b0) δ) :
    s (start b0 + δ) = b ∧
    s (start b0 + δ + 1) = a ∧
    s (start b0 + δ + 2) = c ∧
    s (start b0 + δ + 3) = a ∧
    start b0 + δ + 4 = start (b0 + 1) + 2 := by
  rcases legal_a hleg with ⟨hanc, hδ⟩ | ⟨hanc, hδ⟩ | ⟨hanc, hδ⟩
  · rw [hδ]
    have hl : lam (s b0) = 7 := by rw [hanc, lam_a]
    have hst : start (b0 + 1) = start b0 + 7 := by rw [start_succ, hl]
    have hn := next4 b0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s_in_block b0 5 (by simp [hl]), hanc, tg_a5]
    · rw [s_in_block b0 6 (by simp [hl]), hanc, tg_a6]
    · have he : start b0 + 5 + 2 = start (b0 + 1) := by rw [hst]
      simpa [he] using hn.1
    · have he : start b0 + 5 + 3 = start (b0 + 1) + 1 := by rw [hst]
      simpa [he] using hn.2.1
    · rw [hst]
  · rw [hδ]
    have hl : lam (s b0) = 6 := by rw [hanc, lam_b]
    have hst : start (b0 + 1) = start b0 + 6 := by rw [start_succ, hl]
    have hn := next4 b0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s_in_block b0 4 (by simp [hl]), hanc, tg_b4]
    · rw [s_in_block b0 5 (by simp [hl]), hanc, tg_b5]
    · have he : start b0 + 4 + 2 = start (b0 + 1) := by rw [hst]
      simpa [he] using hn.1
    · have he : start b0 + 4 + 3 = start (b0 + 1) + 1 := by rw [hst]
      simpa [he] using hn.2.1
    · rw [hst]
  · rw [hδ]
    have hl : lam (s b0) = 4 := by rw [hanc, lam_c]
    have hst : start (b0 + 1) = start b0 + 4 := by rw [start_succ, hl]
    have hn := next4 b0
    have hc := theta_caba c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s_in_block b0 2 (by simp [hl]), hanc, hc.2.2.1]
    · rw [s_in_block b0 3 (by simp [hl]), hanc, hc.2.2.2]
    · have he : start b0 + 2 + 2 = start (b0 + 1) := by rw [hst]
      simpa [he] using hn.1
    · have he : start b0 + 2 + 3 = start (b0 + 1) + 1 := by rw [hst]
      simpa [he] using hn.2.1
    · rw [hst]

def J (i : ℕ) : Prop :=
  start (cnt a i) ≤ Na i ∧
  Na i < start (cnt a i + 1) ∧
  legal (s i) (s (cnt a i)) (Na i - start (cnt a i)) ∧
  cnt c (Na i) = cnt a i + 1

lemma cnt_c_baca (p : ℕ) (h0 : s p = b) (h1 : s (p + 1) = a) (h2 : s (p + 2) = c)
    (h3 : s (p + 3) = a) : cnt c (p + 4) = cnt c p + 1 := by
  have e1 : cnt c (p + 1) = cnt c p := cnt_skip (p) (by rw [h0]; decide)
  have e2 : cnt c (p + 2) = cnt c (p + 1) := by
    rw [show p + 2 = p + 1 + 1 by omega]
    exact cnt_skip (p + 1) (by rw [h1]; decide)
  have e3 : cnt c (p + 3) = cnt c (p + 2) + 1 := by
    rw [show p + 3 = p + 2 + 1 by omega]
    exact cnt_hit (p + 2) h2
  have e4 : cnt c (p + 4) = cnt c (p + 3) := by
    rw [show p + 4 = p + 3 + 1 by omega]
    exact cnt_skip (p + 3) (by rw [h3]; decide)
  rw [e4, e3, e2, e1]

lemma cnt_c_skip2 (p : ℕ) (h0 : s p ≠ c) (h1 : s (p + 1) ≠ c) :
    cnt c (p + 2) = cnt c p := by
  have e1 := cnt_skip (M := c) p h0
  have e2 : cnt c (p + 2) = cnt c (p + 1) := by
    rw [show p + 2 = p + 1 + 1 by omega]
    exact cnt_skip (p + 1) h1
  rw [e2, e1]

lemma cnt_c_skip3 (p : ℕ) (h0 : s p ≠ c) (h1 : s (p + 1) ≠ c) (h2 : s (p + 2) ≠ c) :
    cnt c (p + 3) = cnt c p := by
  have e2 := cnt_c_skip2 p h0 h1
  have e3 : cnt c (p + 3) = cnt c (p + 2) := by
    rw [show p + 3 = p + 2 + 1 by omega]
    exact cnt_skip (p + 2) h2
  rw [e3, e2]

lemma J_one : J 1 := by
  have hA : cnt a 1 = 0 := by simp [cnt, s_zero, tick]
  have hC : cnt c 1 = 1 := by simp [cnt, s_zero, tick]
  have hB : cnt b 1 = 0 := by simp [cnt, s_zero, tick]
  have hN : Na 1 = 2 := by simp [Na, hA, hB, hC]
  have hS : start (cnt a 1) = 0 := by simp [hA, start_zero]
  have hS1 : start (cnt a 1 + 1) = 4 := by simp [hA, start_one]
  have hC2 : cnt c 2 = 1 := by simp [cnt, s_zero, s_one, tick]
  have hδ : Na 1 - start (cnt a 1) = 2 := by simp [hN, hS]
  have hleg : legal (s 1) (s (cnt a 1)) (Na 1 - start (cnt a 1)) := by
    rw [hδ, s_one, hA, s_zero]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  refine ⟨?_, ?_, hleg, ?_⟩
  · simp [hS, hN]
  · simp [hN, hS1]
  · simp [hN, hC2, hA]

lemma read_na_b (b0 k : ℕ) (hJ : J b0) (hsb : s b0 = b) (hk : k < 5) :
    s (Na b0 + k) = thetaGet a (2 + k) := by
  have hleg := legal_b (by simpa [hsb] using hJ.2.2.1)
  have hNa : Na b0 = start (cnt a b0) + 2 := by
    have := hJ.1
    omega
  have hlt : 2 + k < lam (s (cnt a b0)) := by
    simp [hleg.1, lam_a]
    omega
  have h := s_in_block (cnt a b0) (2 + k) hlt
  have he : start (cnt a b0) + (2 + k) = Na b0 + k := by rw [hNa]; omega
  simpa [he, hleg.1] using h

lemma read_na_c (b0 k : ℕ) (hJ : J b0) (hsb : s b0 = c) (hk : k < 4) :
    s (Na b0 + k) = thetaGet b (2 + k) := by
  have hleg := legal_c (by simpa [hsb] using hJ.2.2.1)
  have hNa : Na b0 = start (cnt a b0) + 2 := by
    have := hJ.1
    omega
  have hlt : 2 + k < lam (s (cnt a b0)) := by
    simp [hleg.1, lam_b]
    omega
  have h := s_in_block (cnt a b0) (2 + k) hlt
  have he : start (cnt a b0) + (2 + k) = Na b0 + k := by rw [hNa]; omega
  simpa [he, hleg.1] using h

lemma cnt_off (i : ℕ) :
    cnt a i = Na (blockIndex i) +
      listCnt a ((theta (s (blockIndex i))).take (i - start (blockIndex i))) := by
  have hoff := block_off_lt i
  have hpos := n_block_split i
  have h := cnt_block a (blockIndex i) (i - start (blockIndex i)) (le_of_lt hoff)
  rw [← hpos, A_start] at h
  exact h

lemma lc_b1 : listCnt a ((theta b).take 1) = 0 := by decide
lemma lc_b3 : listCnt a ((theta b).take 3) = 1 := by decide
lemma lc_b5 : listCnt a ((theta b).take 5) = 2 := by decide
lemma lc_a1 : listCnt a ((theta a).take 1) = 0 := by decide
lemma lc_a3 : listCnt a ((theta a).take 3) = 1 := by decide
lemma lc_a4 : listCnt a ((theta a).take 4) = 2 := by decide
lemma lc_a6 : listCnt a ((theta a).take 6) = 3 := by decide
lemma lc_c1 : listCnt a ((theta c).take 1) = 0 := by decide
lemma lc_c3 : listCnt a ((theta c).take 3) = 1 := by decide

lemma span_letters (b0 : ℕ) (hJ : J b0) (ha : s b0 = a) :
    s (Na b0 + 1) = a ∧ s (Na b0 + 2) = c ∧ s (Na b0 + 3) = a ∧ s (Na b0 + 4) = b := by
  have hleg : legal a (s (cnt a b0)) (Na b0 - start (cnt a b0)) := by
    simpa [ha] using hJ.2.2.1
  have hsp := a_span (cnt a b0) (Na b0 - start (cnt a b0)) hleg
  have hp : Na b0 = start (cnt a b0) + (Na b0 - start (cnt a b0)) := by
    have := hJ.1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : start (cnt a b0) + (Na b0 - start (cnt a b0)) + 1 = Na b0 + 1 := by rw [hp]; omega
    simpa [he] using hsp.2.1
  · have he : start (cnt a b0) + (Na b0 - start (cnt a b0)) + 2 = Na b0 + 2 := by rw [hp]; omega
    simpa [he] using hsp.2.2.1
  · have he : start (cnt a b0) + (Na b0 - start (cnt a b0)) + 3 = Na b0 + 3 := by rw [hp]; omega
    simpa [he] using hsp.2.2.2.1
  · have he : start (cnt a b0) + (Na b0 - start (cnt a b0)) + 4 = Na b0 + 4 := by rw [hp]; omega
    have h4 := hsp.2.2.2.2
    have hs : s (start (cnt a b0 + 1) + 2) = b := (next4 (cnt a b0)).2.2.1
    rw [← h4] at hs
    simpa [he] using hs

lemma follower_from_b (i : ℕ) (hb : s (blockIndex i) = b) (ha : s i = a)
    (hJ : J (blockIndex i)) : s (cnt a i + 1) = predL (s (i + 1)) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 6 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_b] at h
    exact h
  have hth : thetaGet b off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b1]
    have hsN : s (Na b0 + 1) = a := by
      rw [read_na_b b0 1 hJ hb (by decide)]
      exact (theta_caba a).2.2.2
    have hs1 : s (i + 1) = b := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_b]; omega
      rw [s_next_in i hlt, hb0, hoff, hb]
      exact (theta_caba b).2.2.1
    rw [hidx, hsN, hs1, predL]
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b3]
    have hsN : s (Na b0 + 2) = a := by
      rw [read_na_b b0 2 hJ hb (by decide), tg_a4]
    have hs1 : s (i + 1) = b := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_b]; omega
      rw [s_next_in i hlt, hb0, hoff, hb, tg_b4]
    rw [hidx, hsN, hs1, predL]
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 3 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b5]
    have hsN : s (Na b0 + 3) = b := by
      rw [read_na_b b0 3 hJ hb (by decide), tg_a5]
    have hbd : i + 1 = start (blockIndex i + 1) := by
      have hpos := n_block_split i
      rw [hb0, hoff] at hpos
      rw [hb0, start_succ, hpos, hb, lam_b]
    rw [hidx, hsN, s_at_boundary i hbd, predL]

lemma follower_from_c (i : ℕ) (hb : s (blockIndex i) = c) (ha : s i = a)
    (hJ : J (blockIndex i)) : s (cnt a i + 1) = predL (s (i + 1)) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 4 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_c] at h
    exact h
  have hth : thetaGet c off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_c1]
    have hsN : s (Na b0 + 1) = a := by
      rw [read_na_c b0 1 hJ hb (by decide)]
      exact (theta_caba b).2.2.2
    have hs1 : s (i + 1) = b := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_c]; omega
      rw [s_next_in i hlt, hb0, hoff, hb]
      exact (theta_caba c).2.2.1
    rw [hidx, hsN, hs1, predL]
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_c3]
    have hsN : s (Na b0 + 2) = b := by
      rw [read_na_c b0 2 hJ hb (by decide), tg_b4]
    have hbd : i + 1 = start (blockIndex i + 1) := by
      have hpos := n_block_split i
      rw [hb0, hoff] at hpos
      rw [hb0, start_succ, hpos, hb, lam_c]
    rw [hidx, hsN, s_at_boundary i hbd, predL]

lemma follower_from_a (i : ℕ) (hb : s (blockIndex i) = a) (ha : s i = a)
    (hJ : J (blockIndex i)) : s (cnt a i + 1) = predL (s (i + 1)) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 7 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_a] at h
    exact h
  have hth : thetaGet a off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  have hspan := span_letters b0 hJ hb
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a1]
    have hs1 : s (i + 1) = b := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_a]; omega
      rw [s_next_in i hlt, hb0, hoff, hb]
      exact (theta_caba a).2.2.1
    rw [hidx, hspan.1, hs1, predL]
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a3]
    have hs1 : s (i + 1) = a := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_a]; omega
      rw [s_next_in i hlt, hb0, hoff, hb, tg_a4]
    rw [hidx, hspan.2.1, hs1, predL]
  · have hidx : cnt a i + 1 = Na b0 + 3 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a4]
    have hs1 : s (i + 1) = b := by
      have hlt : i - start (blockIndex i) + 1 < lam (s (blockIndex i)) := by
        rw [hb0, hoff, hb, lam_a]; omega
      rw [s_next_in i hlt, hb0, hoff, hb, tg_a5]
    rw [hidx, hspan.2.2.1, hs1, predL]
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 4 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a6]
    have hbd : i + 1 = start (blockIndex i + 1) := by
      have hpos := n_block_split i
      rw [hb0, hoff] at hpos
      rw [hb0, start_succ, hpos, hb, lam_a]
    rw [hidx, hspan.2.2.2, s_at_boundary i hbd, predL]

lemma follower_at (i : ℕ) (hi : 1 ≤ i) (ha : s i = a)
    (hJ : ∀ j, 1 ≤ j → j < i → J j) : s (cnt a i + 1) = predL (s (i + 1)) := by
  by_cases h0 : blockIndex i = 0
  · have spec := blockIndex_spec i
    rw [h0, start_zero, start_one] at spec
    have hi4 : i < 4 := spec.2
    interval_cases i
    · have hA : cnt a 1 = 0 := by simp [cnt, s_zero, tick]
      rw [hA, s_one, s_two, predL]
    · rw [s_two] at ha
      cases ha
    · have hA : cnt a 3 = 1 := by simp [cnt, s_zero, s_one, s_two, tick]
      have hs4 : s 4 = c := by
        have h := s_in_block 1 0 (by simp [s_one, lam_a])
        simpa [start_one, s_one, thetaGet_zero] using h
      rw [hA, s_two, hs4, predL]
  · have hj : 1 ≤ blockIndex i := by omega
    have hlt := blockIndex_lt i (by omega)
    have hJj := hJ (blockIndex i) hj hlt
    cases hsb : s (blockIndex i) with
    | b => exact follower_from_b i hsb ha hJj
    | c => exact follower_from_c i hsb ha hJj
    | a => exact follower_from_a i hsb ha hJj

lemma J_succ (i : ℕ) (hJ : J i)
    (hfol : s i = a → s (cnt a i + 1) = predL (s (i + 1))) : J (i + 1) := by
  rcases hJ with ⟨hlo, hhi, hleg, hC⟩
  cases hsi : s i with
  | b =>
    have hp := legal_b (by simpa [hsi] using hleg)
    have hNaP : Na i = start (cnt a i) + 2 := by omega
    have hA : cnt a (i + 1) = cnt a i := by rw [cnt_succ, hsi, tick_ne (by decide : a ≠ b)]; simp
    have hN : Na (i + 1) = Na i + 3 := by rw [Na_succ, hsi]; simp [alpha]
    have hs0 : s (Na i) = b := by
      have h := s_in_block (cnt a i) 2 (by simp [hp.1, lam_a])
      simpa [hNaP, hp.1, (theta_caba a).2.2.1] using h
    have hs1 : s (Na i + 1) = a := by
      have h := s_in_block (cnt a i) 3 (by simp [hp.1, lam_a])
      have he : start (cnt a i) + 3 = Na i + 1 := by rw [hNaP]
      simpa [he, hp.1, (theta_caba a).2.2.2] using h
    have hs2 : s (Na i + 2) = a := by
      have h := s_in_block (cnt a i) 4 (by simp [hp.1, lam_a])
      have he : start (cnt a i) + 4 = Na i + 2 := by rw [hNaP]
      simpa [he, hp.1, tg_a4] using h
    have hC3 := cnt_c_skip3 (Na i) (by rw [hs0]; decide) (by rw [hs1]; decide) (by rw [hs2]; decide)
    have hsi1 : s (i + 1) = a := b_next i hsi
    have hpos : Na (i + 1) = start (cnt a (i + 1)) + 5 := by rw [hN, hA, hNaP]
    have hδ : Na (i + 1) - start (cnt a (i + 1)) = 5 := by rw [hpos]; omega
    have hlo' : start (cnt a (i + 1)) ≤ Na (i + 1) := by rw [hpos]; omega
    have hhi' : Na (i + 1) < start (cnt a (i + 1) + 1) := by
      rw [hpos, hA, start_succ, hp.1, lam_a]; omega
    have hleg' : legal (s (i + 1)) (s (cnt a (i + 1))) (Na (i + 1) - start (cnt a (i + 1))) := by
      rw [hδ, hsi1, hA, hp.1]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hC' : cnt c (Na (i + 1)) = cnt a (i + 1) + 1 := by rw [hN, hC3, hC, hA]
    exact ⟨hlo', hhi', hleg', hC'⟩
  | c =>
    have hp := legal_c (by simpa [hsi] using hleg)
    have hNaP : Na i = start (cnt a i) + 2 := by omega
    have hA : cnt a (i + 1) = cnt a i := by rw [cnt_succ, hsi, tick_ne (by decide : a ≠ c)]; simp
    have hN : Na (i + 1) = Na i + 2 := by rw [Na_succ, hsi]; simp [alpha]
    have hs0 : s (Na i) = b := by
      have h := s_in_block (cnt a i) 2 (by simp [hp.1, lam_b])
      simpa [hNaP, hp.1, (theta_caba b).2.2.1] using h
    have hs1 : s (Na i + 1) = a := by
      have h := s_in_block (cnt a i) 3 (by simp [hp.1, lam_b])
      have he : start (cnt a i) + 3 = Na i + 1 := by rw [hNaP]
      simpa [he, hp.1, (theta_caba b).2.2.2] using h
    have hC2 := cnt_c_skip2 (Na i) (by rw [hs0]; decide) (by rw [hs1]; decide)
    have hsi1 : s (i + 1) = a := c_next i hsi
    have hpos : Na (i + 1) = start (cnt a (i + 1)) + 4 := by rw [hN, hA, hNaP]
    have hδ : Na (i + 1) - start (cnt a (i + 1)) = 4 := by rw [hpos]; omega
    have hlo' : start (cnt a (i + 1)) ≤ Na (i + 1) := by rw [hpos]; omega
    have hhi' : Na (i + 1) < start (cnt a (i + 1) + 1) := by
      rw [hpos, hA, start_succ, hp.1, lam_b]; omega
    have hleg' : legal (s (i + 1)) (s (cnt a (i + 1))) (Na (i + 1) - start (cnt a (i + 1))) := by
      rw [hδ, hsi1, hA, hp.1]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have hC' : cnt c (Na (i + 1)) = cnt a (i + 1) + 1 := by rw [hN, hC2, hC, hA]
    exact ⟨hlo', hhi', hleg', hC'⟩
  | a =>
    have hleg' : legal a (s (cnt a i)) (Na i - start (cnt a i)) := by simpa [hsi] using hleg
    have hsp := a_span (cnt a i) (Na i - start (cnt a i)) hleg'
    have hp : Na i = start (cnt a i) + (Na i - start (cnt a i)) := by omega
    have hmove : Na i + 4 = start (cnt a i + 1) + 2 := by
      have h := hsp.2.2.2.2
      have he : start (cnt a i) + (Na i - start (cnt a i)) + 4 = Na i + 4 := by rw [hp]; omega
      rw [he] at h
      exact h
    have hA : cnt a (i + 1) = cnt a i + 1 := by rw [cnt_succ, hsi, tick_same]
    have hN : Na (i + 1) = Na i + 4 := by rw [Na_succ, hsi]; simp [alpha]
    have hpos : Na (i + 1) = start (cnt a (i + 1)) + 2 := by rw [hN, hA]; exact hmove
    have hs0 : s (Na i) = b := by rw [hp]; exact hsp.1
    have hs1 : s (Na i + 1) = a := by
      have he : start (cnt a i) + (Na i - start (cnt a i)) + 1 = Na i + 1 := by rw [hp]; omega
      rw [← he]; exact hsp.2.1
    have hs2 : s (Na i + 2) = c := by
      have he : start (cnt a i) + (Na i - start (cnt a i)) + 2 = Na i + 2 := by rw [hp]; omega
      rw [← he]; exact hsp.2.2.1
    have hs3 : s (Na i + 3) = a := by
      have he : start (cnt a i) + (Na i - start (cnt a i)) + 3 = Na i + 3 := by rw [hp]; omega
      rw [← he]; exact hsp.2.2.2.1
    have hC4 := cnt_c_baca (Na i) hs0 hs1 hs2 hs3
    have hfol' := hfol hsi
    have hδ : Na (i + 1) - start (cnt a (i + 1)) = 2 := by rw [hpos]; omega
    have hlo' : start (cnt a (i + 1)) ≤ Na (i + 1) := by rw [hpos]; omega
    have hhi' : Na (i + 1) < start (cnt a (i + 1) + 1) := by
      rw [hpos, start_succ]
      have := lam_ge (s (cnt a (i + 1)))
      omega
    have hlegal : legal (s (i + 1)) (s (cnt a (i + 1))) (Na (i + 1) - start (cnt a (i + 1))) := by
      rw [hδ, hA, hfol']
      exact legal_at_two (s (i + 1))
    have hC' : cnt c (Na (i + 1)) = cnt a (i + 1) + 1 := by rw [hN, hC4, hC, hA]
    exact ⟨hlo', hhi', hlegal, hC'⟩

lemma J_all (i : ℕ) (hi : 1 ≤ i) : J i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h1 : i = 1
    · simpa [h1] using J_one
    · have hi2 : 2 ≤ i := by omega
      have hpred : 1 ≤ i - 1 := by omega
      have hJ : J (i - 1) := ih (i - 1) (by omega) hpred
      have hfol : s (i - 1) = a → s (cnt a (i - 1) + 1) = predL (s ((i - 1) + 1)) := by
        intro ha
        apply follower_at (i - 1) hpred ha
        intro j hj1 hji
        exact ih j (by omega) hj1
      have hstep := J_succ (i - 1) hJ hfol
      have hcancel : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
      simpa [hcancel] using hstep

lemma cnt_from (L : Letter) (p n : ℕ) (h : ∀ t, t < n → s (p + t) ≠ L) :
    cnt L (p + n) = cnt L p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hs : s (p + n) ≠ L := h n (Nat.lt_succ_self n)
    rw [Nat.add_succ, cnt_succ, ih', tick_ne hs.symm]
    omega

lemma cnt_add_one (L : Letter) (p n : ℕ) (hb : s p = L)
    (h : ∀ t, t < n → s (p + 1 + t) ≠ L) : cnt L (p + 1 + n) = cnt L p + 1 := by
  have h1 : cnt L (p + 1) = cnt L p + 1 := cnt_hit p hb
  have h2 := cnt_from L (p + 1) n h
  rw [h2, h1]

lemma two_Na (j : ℕ) : 2 * Na j = start j + cnt a j := by
  rw [Na, start_counts]
  omega

lemma phi_of_sum {m i : ℕ} (h : i + cnt c m = 2 * m) : i = phi m := by
  unfold phi
  omega

lemma posA_from_b (i : ℕ) (hb : s (blockIndex i) = b) (ha : s i = a)
    (hJ : J (blockIndex i)) : i + cnt c (cnt a i + 1) = 2 * (cnt a i + 1) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 6 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_b] at h
    exact h
  have hth : thetaGet b off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  have hCna : cnt c (Na b0) = cnt a b0 + 1 := hJ.2.2.2
  have hs0 : s (Na b0) = b := by
    have h := read_na_b b0 0 hJ hb (by decide)
    rw [show Na b0 + 0 = Na b0 by omega, show 2 + 0 = 2 by omega] at h
    rw [h]
    exact (theta_caba a).2.2.1
  have hs1 : s (Na b0 + 1) = a := by
    rw [read_na_b b0 1 hJ hb (by decide)]
    exact (theta_caba a).2.2.2
  have hs2 : s (Na b0 + 2) = a := by
    rw [read_na_b b0 2 hJ hb (by decide), tg_a4]
  have hskip3 : ∀ t, t < 3 → s (Na b0 + t) ≠ c := by
    intro t ht
    interval_cases t
    · rw [show Na b0 + 0 = Na b0 by omega, hs0]; decide
    · rw [hs1]; decide
    · rw [hs2]; decide
  have hpos0 := n_block_split i
  rw [hb0, hoff] at hpos0
  have h2 := two_Na b0
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b1]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 1 (fun t ht => hskip3 t (by omega)), hCna]
    omega
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b3]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 2 (fun t ht => hskip3 t (by omega)), hCna]
    omega
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 3 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_b5]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 3 hskip3, hCna]
    omega

lemma posA_from_c (i : ℕ) (hb : s (blockIndex i) = c) (ha : s i = a)
    (hJ : J (blockIndex i)) : i + cnt c (cnt a i + 1) = 2 * (cnt a i + 1) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 4 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_c] at h
    exact h
  have hth : thetaGet c off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  have hCna : cnt c (Na b0) = cnt a b0 + 1 := hJ.2.2.2
  have hs0 : s (Na b0) = b := by
    have h := read_na_c b0 0 hJ hb (by decide)
    rw [show Na b0 + 0 = Na b0 by omega, show 2 + 0 = 2 by omega] at h
    rw [h]
    exact (theta_caba b).2.2.1
  have hs1 : s (Na b0 + 1) = a := by
    rw [read_na_c b0 1 hJ hb (by decide)]
    exact (theta_caba b).2.2.2
  have hskip : ∀ t, t < 2 → s (Na b0 + t) ≠ c := by
    intro t ht
    interval_cases t
    · rw [show Na b0 + 0 = Na b0 by omega, hs0]; decide
    · rw [hs1]; decide
  have hpos0 := n_block_split i
  rw [hb0, hoff] at hpos0
  have h2 := two_Na b0
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_c1]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 1 (fun t ht => hskip t (by omega)), hCna]
    omega
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_c3]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 2 hskip, hCna]
    omega

lemma posA_from_a (i : ℕ) (hb : s (blockIndex i) = a) (ha : s i = a)
    (hJ : J (blockIndex i)) : i + cnt c (cnt a i + 1) = 2 * (cnt a i + 1) := by
  generalize hb0 : blockIndex i = b0
  rw [hb0] at hb hJ
  generalize hoff : i - start b0 = off
  have hoff_lt : off < 7 := by
    have h := block_off_lt i
    rw [hb0, hoff, hb, lam_a] at h
    exact h
  have hth : thetaGet a off = a := by
    have hs := s_block_letter i
    rw [ha, hb0, hoff, hb] at hs
    exact hs.symm
  have hspan := span_letters b0 hJ hb
  have hCna : cnt c (Na b0) = cnt a b0 + 1 := hJ.2.2.2
  have hs0 : s (Na b0) = b := by
    have hleg : legal a (s (cnt a b0)) (Na b0 - start (cnt a b0)) := by
      simpa [hb] using hJ.2.2.1
    have hsp := a_span (cnt a b0) (Na b0 - start (cnt a b0)) hleg
    have hp : Na b0 = start (cnt a b0) + (Na b0 - start (cnt a b0)) := by
      have := hJ.1
      omega
    rw [hp]
    exact hsp.1
  have hs1 : s (Na b0 + 1) = a := hspan.1
  have hs2 : s (Na b0 + 2) = c := hspan.2.1
  have hs3 : s (Na b0 + 3) = a := hspan.2.2.1
  have hpos0 := n_block_split i
  rw [hb0, hoff] at hpos0
  have h2 := two_Na b0
  interval_cases off
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 1 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a1]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 1 (fun t ht => by
        interval_cases t
        rw [show Na b0 + 0 = Na b0 by omega, hs0]; decide), hCna]
    omega
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 2 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a3]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 1 := by
      rw [hidx, cnt_from c (Na b0) 2 (fun t ht => by
        interval_cases t
        · rw [show Na b0 + 0 = Na b0 by omega, hs0]; decide
        · rw [hs1]; decide), hCna]
    omega
  · have hidx : cnt a i + 1 = Na b0 + 3 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a4]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 2 := by
      have hpre : cnt c (Na b0 + 2) = cnt c (Na b0) :=
        cnt_from c (Na b0) 2 (fun t ht => by
          interval_cases t
          · rw [show Na b0 + 0 = Na b0 by omega, hs0]; decide
          · rw [hs1]; decide)
      have hhit : cnt c (Na b0 + 3) = cnt c (Na b0 + 2) + 1 := by
        rw [show Na b0 + 3 = Na b0 + 2 + 1 by omega]
        exact cnt_hit (Na b0 + 2) hs2
      rw [hidx, hhit, hpre, hCna]
    omega
  · simp [thetaGet, theta] at hth
  · have hidx : cnt a i + 1 = Na b0 + 4 := by
      have hc := cnt_off i
      rw [hb0, hoff, hb] at hc
      rw [hc, lc_a6]
    have hCm : cnt c (cnt a i + 1) = cnt a b0 + 2 := by
      have h4 := cnt_c_baca (Na b0) hs0 hs1 hs2 hs3
      rw [hidx, h4, hCna]
    omega

lemma posA (i : ℕ) (ha : s i = a) : i = phi (cnt a i + 1) := by
  by_cases h0 : blockIndex i = 0
  · have spec := blockIndex_spec i
    rw [h0, start_zero, start_one] at spec
    have hi4 : i < 4 := spec.2
    interval_cases i
    · rw [s_zero] at ha
      cases ha
    · have hA : cnt a 1 = 0 := by simp [cnt, s_zero, tick]
      have hC : cnt c 1 = 1 := by simp [cnt, s_zero, tick]
      rw [hA]
      unfold phi
      rw [hC]
    · rw [s_two] at ha
      cases ha
    · have hA : cnt a 3 = 1 := by simp [cnt, s_zero, s_one, s_two, tick]
      have hC : cnt c 2 = 1 := by simp [cnt, s_zero, s_one, tick]
      rw [hA]
      unfold phi
      rw [hC]
  · have hj : 1 ≤ blockIndex i := by omega
    have hJ := J_all (blockIndex i) hj
    cases hsb : s (blockIndex i) with
    | b =>
      exact phi_of_sum (posA_from_b i hsb ha hJ)
    | c =>
      exact phi_of_sum (posA_from_c i hsb ha hJ)
    | a =>
      exact phi_of_sum (posA_from_a i hsb ha hJ)

lemma nthA_exists (m : ℕ) (hm : 0 < m) : ∃ i, s i = a ∧ cnt a i + 1 = m := by
  classical
  have hNa : m ≤ Na m := by
    have h := cnt_total m
    rw [Na]
    omega
  have hcnt : m ≤ cnt a (start m) := by
    rw [A_start]
    exact hNa
  have hstart : 0 < start m := by
    have := start_ge m
    omega
  have hex : ∃ i, m ≤ cnt a (i + 1) := by
    refine ⟨start m - 1, ?_⟩
    have : start m - 1 + 1 = start m := by omega
    rw [this]
    exact hcnt
  let i := Nat.find hex
  have hi : m ≤ cnt a (i + 1) := Nat.find_spec hex
  have hmin : ∀ k, k < i → cnt a (k + 1) < m := by
    intro k hk
    have := Nat.find_min hex hk
    omega
  have hlt : cnt a i < m := by
    by_cases hz : i = 0
    · rw [hz]
      simp [cnt]
      exact hm
    · have hle : 1 ≤ i := by omega
      have hpred : i - 1 < i := by omega
      have hnot := Nat.find_min hex hpred
      have hltc : cnt a (i - 1 + 1) < m := by omega
      rw [Nat.sub_add_cancel hle] at hltc
      exact hltc
  have hstep : cnt a (i + 1) = cnt a i + tick a (s i) := cnt_succ a i
  have htick : tick a (s i) = 1 := by
    have hle : tick a (s i) ≤ 1 := by
      cases hL : s i <;> simp [tick]
    omega
  have hsi : s i = a := by
    cases h : s i with
    | a => rfl
    | b => simp [tick, h] at htick
    | c => simp [tick, h] at htick
  have hcnti : cnt a i + 1 = m := by omega
  exact ⟨i, hsi, hcnti⟩

lemma s_at_phi (m : ℕ) (hm : 0 < m) : s (phi m) = a ∧ cnt a (phi m) + 1 = m := by
  obtain ⟨i, hsi, hcnt⟩ := nthA_exists m hm
  have hpos : i = phi m := by
    have h := posA i hsi
    rw [hcnt] at h
    exact h
  rw [← hpos]
  exact ⟨hsi, hcnt⟩

lemma follower_law (j : ℕ) : s (phi j + 1) = sigL (s j) := by
  cases j with
  | zero =>
    have hphi : phi 0 = 0 := by
      unfold phi
      simp [cnt]
    rw [hphi, s_one, s_zero, sigL]
  | succ j =>
    obtain ⟨i, hsi, hcnt⟩ := nthA_exists (j + 1) (by omega)
    have hi : 1 ≤ i := by
      cases i with
      | zero =>
        rw [s_zero] at hsi
        cases hsi
      | succ _ => omega
    have hfol := follower_at i hi hsi (fun k hk _ => J_all k hk)
    rw [hcnt] at hfol
    have hpos : i = phi (j + 1) := by
      have h := posA i hsi
      rw [hcnt] at h
      exact h
    have hsig : s (i + 1) = sigL (s (j + 1)) := by
      have h := congrArg sigL hfol
      rw [sig_pred] at h
      exact h.symm
    rw [hpos] at hsig
    exact hsig

lemma Nb_succ (n : ℕ) : Nb (n + 1) = Nb n + beta (s n) := by
  rw [Nb, Nb, cnt_succ a, cnt_succ b, cnt_succ c]
  cases h : s n <;> simp [beta, tick] <;> omega

lemma b_off (L : Letter) (j : ℕ) (hj : j < lam L) (hb : thetaGet L j = b) :
    j = 2 ∨ j + 2 = lam L := by
  cases L with
  | a =>
    have hj' : j < 7 := by simpa [lam_a] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_a] at hb ⊢
  | b =>
    have hj' : j < 6 := by simpa [lam_b] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_b] at hb ⊢
  | c =>
    have hj' : j < 4 := by simpa [lam_c] using hj
    interval_cases j <;> simp [thetaGet, theta, lam_c] at hb ⊢

lemma lc_b_take2 (L : Letter) : listCnt b ((theta L).take 2) = 0 := by
  cases L <;> decide

lemma lc_b_take5_a : listCnt b ((theta a).take 5) = 1 := by decide

lemma lc_b_take4_b : listCnt b ((theta b).take 4) = 1 := by decide

lemma cnt_b_at (j off : ℕ) (hoff : off ≤ lam (s j)) :
    cnt b (start j + off) = Nb j + listCnt b ((theta (s j)).take off) := by
  have h := cnt_block b j off hoff
  rw [B_start] at h
  exact h

def gapB : Letter → ℕ
  | a => 4
  | b => 3
  | c => 2

def qB (r : ℕ) : ℕ := 3 * r + cnt a r - cnt c r

lemma qB_one : qB 1 = 2 := by
  have hA : cnt a 1 = 0 := by simp [cnt, s_zero, tick]
  have hC : cnt c 1 = 1 := by simp [cnt, s_zero, tick]
  simp [qB, hA, hC]

lemma gapB_tick (L : Letter) : gapB L + tick c L = 3 + tick a L := by
  cases L <;> simp [gapB, tick]

lemma qB_succ (r : ℕ) : qB (r + 1) = qB r + gapB (s r) := by
  have hle : cnt c r ≤ 3 * r + cnt a r := by
    have := cnt_le c r
    omega
  have htick := gapB_tick (s r)
  unfold qB
  rw [cnt_succ a, cnt_succ c]
  have hnum : 3 * (r + 1) + (cnt a r + tick a (s r)) =
      (3 * r + cnt a r - cnt c r) + gapB (s r) + (cnt c r + tick c (s r)) := by
    have hcancel := Nat.sub_add_cancel hle
    omega
  rw [hnum]
  exact Nat.add_sub_cancel _ _

lemma next_b (p : ℕ) (hb : s p = b) :
    s (p + gapB (s (cnt b p + 1))) = b ∧
    cnt b (p + gapB (s (cnt b p + 1))) = cnt b p + 1 := by
  generalize hb0 : blockIndex p = b0
  generalize hoff : p - start b0 = off
  have hpos : p = start b0 + off := by
    have h := n_block_split p
    rw [hb0, hoff] at h
    exact h
  have hoff_lt : off < lam (s b0) := by
    have h := block_off_lt p
    rw [hb0, hoff] at h
    exact h
  have hth : thetaGet (s b0) off = b := by
    have hs := s_block_letter p
    rw [hb, hb0, hoff] at hs
    exact hs.symm
  by_cases hlast : off + 2 = lam (s b0)
  · have hr : cnt b p + 1 = phi (b0 + 1) := by
      have hc := cnt_b_at b0 off (le_of_lt hoff_lt)
      rw [← hpos] at hc
      cases hL : s b0 with
      | a =>
        have hoff5 : off = 5 := by rw [hL, lam_a] at hlast; omega
        have hN : Nb (b0 + 1) = Nb b0 + 2 := by rw [Nb_succ, hL]; simp [beta]
        rw [hc, hoff5, hL, lc_b_take5_a, phi_Nb, hN]
      | b =>
        have hoff4 : off = 4 := by rw [hL, lam_b] at hlast; omega
        have hN : Nb (b0 + 1) = Nb b0 + 2 := by rw [Nb_succ, hL]; simp [beta]
        rw [hc, hoff4, hL, lc_b_take4_b, phi_Nb, hN]
      | c =>
        have hoff2 : off = 2 := by rw [hL, lam_c] at hlast; omega
        have hN : Nb (b0 + 1) = Nb b0 + 1 := by rw [Nb_succ, hL]; simp [beta]
        rw [hc, hoff2, lc_b_take2 (s b0), phi_Nb, hN]
    have hsR : s (cnt b p + 1) = a := by
      rw [hr]
      exact (s_at_phi (b0 + 1) (by omega)).1
    have hgap : gapB (s (cnt b p + 1)) = 4 := by rw [hsR, gapB]
    have hbn := theta_b_next (s b0) off (by omega) hth
    have hs1 : s (p + 1) = a := by
      have he : p + 1 = start b0 + (off + 1) := by rw [hpos]; omega
      rw [he, s_in_block b0 (off + 1) hbn.1, hbn.2]
    have hs2 : s (p + 2) = c := by
      have he : p + 2 = start (b0 + 1) := by rw [hpos, start_succ]; omega
      rw [he]
      exact (next4 b0).1
    have hs3 : s (p + 3) = a := by
      have he : p + 3 = start (b0 + 1) + 1 := by rw [hpos, start_succ]; omega
      rw [he]
      exact (next4 b0).2.1
    have hs4 : s (p + 4) = b := by
      have he : p + 4 = start (b0 + 1) + 2 := by rw [hpos, start_succ]; omega
      rw [he]
      exact (next4 b0).2.2.1
    have hne : ∀ t, t < 3 → s (p + 1 + t) ≠ b := by
      intro t ht
      interval_cases t
      · rw [show p + 1 + 0 = p + 1 by omega, hs1]; decide
      · rw [show p + 1 + 1 = p + 2 by omega, hs2]; decide
      · rw [show p + 1 + 2 = p + 3 by omega, hs3]; decide
    have hcnt := cnt_add_one b p 3 hb hne
    constructor
    · rw [hgap, show p + 4 = start (b0 + 1) + 2 by rw [hpos, start_succ]; omega]
      exact (next4 b0).2.2.1
    · rw [hgap, show p + 4 = p + 1 + 3 by omega]
      exact hcnt
  · have hoff2 : off = 2 := by
      rcases b_off (s b0) off hoff_lt hth with h2 | hL
      · exact h2
      · exact absurd hL hlast
    have hr : cnt b p + 1 = phi b0 + 1 := by
      have hc := cnt_b_at b0 off (le_of_lt hoff_lt)
      rw [← hpos, hoff2, lc_b_take2 (s b0)] at hc
      rw [hc, phi_Nb]
    have hsR : s (cnt b p + 1) = sigL (s b0) := by
      rw [hr]
      exact follower_law b0
    cases hL : s b0 with
    | c =>
      have : off + 2 = lam (s b0) := by rw [hoff2, hL, lam_c]
      exact absurd this hlast
    | a =>
      have hsig : sigL (s b0) = b := by rw [hL, sigL]
      have hgap : gapB (s (cnt b p + 1)) = 3 := by rw [hsR, hsig, gapB]
      have hs3 : s (start b0 + 3) = a := by
        rw [s_in_block b0 3 (by rw [hL, lam_a]; omega), hL]
        exact (theta_caba a).2.2.2
      have hs4 : s (start b0 + 4) = a := by
        rw [s_in_block b0 4 (by rw [hL, lam_a]; omega), hL, tg_a4]
      have hs5 : s (start b0 + 5) = b := by
        rw [s_in_block b0 5 (by rw [hL, lam_a]; omega), hL, tg_a5]
      have hne : ∀ t, t < 2 → s (p + 1 + t) ≠ b := by
        intro t ht
        interval_cases t
        · rw [show p + 1 + 0 = start b0 + 3 by rw [hpos, hoff2], hs3]; decide
        · rw [show p + 1 + 1 = start b0 + 4 by rw [hpos, hoff2], hs4]; decide
      have hcnt := cnt_add_one b p 2 hb hne
      constructor
      · rw [hgap, show p + 3 = start b0 + 5 by rw [hpos, hoff2], hs5]
      · rw [hgap, show p + 3 = p + 1 + 2 by omega]
        exact hcnt
    | b =>
      have hsig : sigL (s b0) = c := by rw [hL, sigL]
      have hgap : gapB (s (cnt b p + 1)) = 2 := by rw [hsR, hsig, gapB]
      have hs3 : s (start b0 + 3) = a := by
        rw [s_in_block b0 3 (by rw [hL, lam_b]; omega), hL]
        exact (theta_caba b).2.2.2
      have hs4 : s (start b0 + 4) = b := by
        rw [s_in_block b0 4 (by rw [hL, lam_b]; omega), hL, tg_b4]
      have hne : ∀ t, t < 1 → s (p + 1 + t) ≠ b := by
        intro t ht
        interval_cases t
        · rw [show p + 1 + 0 = start b0 + 3 by rw [hpos, hoff2], hs3]; decide
      have hcnt := cnt_add_one b p 1 hb hne
      constructor
      · rw [hgap, show p + 2 = start b0 + 4 by rw [hpos, hoff2], hs4]
      · rw [hgap, show p + 2 = p + 1 + 1 by omega]
        exact hcnt

lemma posB (r : ℕ) (hr : 1 ≤ r) : s (qB r) = b ∧ cnt b (qB r) + 1 = r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h0 : r = 0
    · subst h0
      have hB : cnt b 2 = 0 := by simp [cnt, s_zero, s_one, tick]
      constructor
      · rw [qB_one]
        exact s_two
      · rw [qB_one, hB]
    · have hr1 : 1 ≤ r := by omega
      rcases ih hr1 with ⟨hs, hc⟩
      have hnext := next_b (qB r) hs
      rw [hc] at hnext
      have hq := qB_succ r
      constructor
      · rw [hq]
        exact hnext.1
      · rw [hq, hnext.2]

lemma cnt_add (L : Letter) (i d : ℕ) : cnt L i ≤ cnt L (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, cnt_succ]
    omega

lemma cnt_mono (L : Letter) {i j : ℕ} (hij : i ≤ j) : cnt L i ≤ cnt L j := by
  have hj : j = i + (j - i) := by omega
  rw [hj]
  exact cnt_add L i (j - i)

lemma cnt_unique {L : Letter} {i j : ℕ} (hi : s i = L) (hj : s j = L)
    (hc : cnt L i = cnt L j) : i = j := by
  by_cases heq : i = j
  · exact heq
  · rcases le_total i j with hij | hji
    · have hstep : cnt L (i + 1) = cnt L i + 1 := cnt_hit i hi
      have hmono : cnt L (i + 1) ≤ cnt L j := cnt_mono L (by omega)
      omega
    · have hstep : cnt L (j + 1) = cnt L j + 1 := cnt_hit j hj
      have hmono : cnt L (j + 1) ≤ cnt L i := cnt_mono L (by omega)
      omega

def Xn (n : ℕ) : ℕ := n + cnt a n
def Mn (n : ℕ) : ℕ := n + cnt b n
def Yn (n : ℕ) : ℕ := Xn n + Mn n
def Pn (n : ℕ) : ℕ := Xn n + Yn n

lemma Xn_zero : Xn 0 = 0 := by simp [Xn, cnt]
lemma Mn_zero : Mn 0 = 0 := by simp [Mn, cnt]
lemma Yn_zero : Yn 0 = 0 := by simp [Yn, Xn_zero, Mn_zero]
lemma Pn_zero : Pn 0 = 0 := by simp [Pn, Xn_zero, Yn_zero]

lemma Xn_succ (n : ℕ) : Xn (n + 1) = Xn n + 1 + tick a (s n) := by
  unfold Xn
  rw [cnt_succ]
  omega

lemma Mn_succ (n : ℕ) : Mn (n + 1) = Mn n + 1 + tick b (s n) := by
  unfold Mn
  rw [cnt_succ]
  omega

lemma Yn_succ (n : ℕ) : Yn (n + 1) = Yn n + 2 + tick a (s n) + tick b (s n) := by
  unfold Yn
  rw [Xn_succ, Mn_succ]
  omega

lemma Yn_alt (n : ℕ) : Yn n = 3 * n - cnt c n := by
  have htot := cnt_total n
  have hle : cnt c n ≤ n := cnt_le c n
  unfold Yn Xn Mn
  have hAB : cnt a n + cnt b n = n - cnt c n := by
    have hcancel := Nat.sub_add_cancel hle
    omega
  have hre : n + cnt a n + (n + cnt b n) = n + n + (cnt a n + cnt b n) := by omega
  rw [hre, hAB, ← Nat.add_sub_assoc hle (n + n)]
  omega

lemma Y_hole (n : ℕ) (ha : s n = a) : Yn (cnt a n + 1) = Xn n + 1 := by
  have hpos := posA n ha
  have hle : cnt c (cnt a n + 1) ≤ 2 * (cnt a n + 1) := by
    have := cnt_le c (cnt a n + 1)
    omega
  have hY : Yn (cnt a n + 1) = phi (cnt a n + 1) + (cnt a n + 1) := by
    rw [Yn_alt]
    have h3 : 3 * (cnt a n + 1) = 2 * (cnt a n + 1) + (cnt a n + 1) := by omega
    rw [h3]
    exact Nat.sub_add_comm hle
  rw [hY, ← hpos]
  unfold Xn
  omega

lemma nth_b_at (n : ℕ) (hb : s n = b) : n = qB (cnt b n + 1) := by
  have hr : 1 ≤ cnt b n + 1 := by omega
  have hpos := posB (cnt b n + 1) hr
  exact cnt_unique hb hpos.1 (by omega)

lemma Pn_q (r : ℕ) : Pn r = qB r + r := by
  unfold Pn Xn qB
  rw [Yn_alt]
  have hle : cnt c r ≤ 3 * r := by
    have := cnt_le c r
    omega
  have hle2 : cnt c r ≤ 3 * r + cnt a r := by omega
  have hcomm : (r + cnt a r) + (3 * r - cnt c r) =
      (3 * r - cnt c r) + (r + cnt a r) := by omega
  rw [hcomm]
  have hmove := Nat.sub_add_comm (m := r + cnt a r) hle
  rw [← hmove]
  have hre : 3 * r + (r + cnt a r) = 3 * r + cnt a r + r := by omega
  rw [hre]
  exact Nat.sub_add_comm (m := r) hle2

lemma P_hole (n : ℕ) (hb : s n = b) : Pn (cnt b n + 1) = Mn n + 1 := by
  have hn := nth_b_at n hb
  have hr := Pn_q (cnt b n + 1)
  rw [hr, ← hn]
  unfold Mn
  omega

def rho : Letter → ℕ
  | a => 6
  | b => 5
  | c => 3

def codeL : Letter → ℕ
  | c => 2
  | _ => 3

lemma code_theta (L : Letter) : (theta L).map codeL = 2 :: List.replicate (rho L) 3 := by
  cases L <;> decide

def gapOf : ℕ → List ℕ
  | 3 => [3, 6, 5, 6]
  | 5 => [3, 6, 5, 6, 5, 6]
  | 6 => [3, 6, 5, 6, 6, 5, 6]
  | _ => []

lemma gapOf_rho (L : Letter) : gapOf (rho L) = (theta L).map rho := by
  cases L <;> decide

def wordRho : ℕ → List ℕ
  | 0 => [3]
  | n + 1 => (wordRho n).flatMap gapOf

lemma map_rho_flat (w : List Letter) :
    (w.flatMap theta).map rho = w.flatMap (fun L => (theta L).map rho) := by
  induction w with
  | nil => simp
  | cons L w ih =>
    rw [flatMap_cons, List.map_append, ih]
    rfl

lemma flat_rho_gap (w : List Letter) :
    w.flatMap (fun L => (theta L).map rho) = (w.map rho).flatMap gapOf := by
  induction w with
  | nil => simp
  | cons L w ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, gapOf_rho, ih]

lemma iter_rho (k : ℕ) : (iter k).map rho = wordRho k := by
  induction k with
  | zero =>
    simp [iter, wordRho, rho]
  | succ k ih =>
    rw [iter_succ, wordRho, map_rho_flat, flat_rho_gap, ih]

lemma map_code_flat (w : List Letter) :
    (w.flatMap theta).map codeL = w.flatMap (fun L => (theta L).map codeL) := by
  induction w with
  | nil => simp
  | cons L w ih =>
    rw [flatMap_cons, List.map_append, ih]
    rfl

lemma flat_code_rho (w : List Letter) :
    w.flatMap (fun L => (theta L).map codeL) =
      (w.map rho).flatMap (fun r => 2 :: List.replicate r 3) := by
  induction w with
  | nil => simp
  | cons L w ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, code_theta, ih]

lemma iter_code (k : ℕ) :
    (iter (k + 1)).map codeL =
      (wordRho k).flatMap (fun r => 2 :: List.replicate r 3) := by
  rw [iter_succ, map_code_flat, flat_code_rho, iter_rho]

lemma range_cons (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map Nat.succ :=
  List.range_succ_eq_map

lemma range_getD (w : List Letter) :
    (List.range w.length).map (fun i => codeL (w.getD i c)) = w.map codeL := by
  induction w with
  | nil => simp
  | cons hd tl ih =>
    rw [show (hd :: tl).length = tl.length + 1 by simp, range_cons]
    simp only [List.map_cons, List.getD_cons_zero, List.map_map]
    congr 1

lemma code_prefix (k : ℕ) :
    (List.range (iter k).length).map (fun i => codeL (s i)) = (iter k).map codeL := by
  rw [← range_getD (iter k)]
  apply List.map_congr_left
  intro i hi
  have hi' : i < (iter k).length := List.mem_range.mp hi
  rw [s_eq_iter hi', getD_eq_get _ _ _ hi']

lemma dY_code (n : ℕ) : Yn (n + 1) = Yn n + codeL (s n) := by
  rw [Yn_succ]
  cases h : s n <;> simp [codeL, tick]

lemma tick_le (L M : Letter) : tick L M ≤ 1 := by
  unfold tick
  split_ifs <;> omega

lemma codeL_ge (L : Letter) : 2 ≤ codeL L := by
  cases L <;> decide

lemma Xn_mono_succ (n : ℕ) : Xn n < Xn (n + 1) := by
  rw [Xn_succ]
  have ht := tick_le a (s n)
  omega

lemma Xn_add (i d : ℕ) : Xn i ≤ Xn (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    have h := Xn_mono_succ (i + d)
    omega

lemma Xn_mono {i j : ℕ} (hij : i ≤ j) : Xn i ≤ Xn j := by
  rw [show j = i + (j - i) by omega]
  exact Xn_add i (j - i)

lemma Yn_step_ge (n : ℕ) : Yn n + 2 ≤ Yn (n + 1) := by
  rw [dY_code]
  have hc := codeL_ge (s n)
  omega

lemma Yn_add (i d : ℕ) : Yn i ≤ Yn (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    have h := Yn_step_ge (i + d)
    omega

lemma Yn_mono {i j : ℕ} (hij : i ≤ j) : Yn i ≤ Yn j := by
  rw [show j = i + (j - i) by omega]
  exact Yn_add i (j - i)

lemma Mn_mono_succ (n : ℕ) : Mn n < Mn (n + 1) := by
  rw [Mn_succ]
  have ht := tick_le b (s n)
  omega

lemma Mn_add (i d : ℕ) : Mn i ≤ Mn (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    have h := Mn_mono_succ (i + d)
    omega

lemma Mn_mono {i j : ℕ} (hij : i ≤ j) : Mn i ≤ Mn j := by
  rw [show j = i + (j - i) by omega]
  exact Mn_add i (j - i)

lemma Pn_step_ge (n : ℕ) : Pn n + 3 ≤ Pn (n + 1) := by
  unfold Pn
  rw [Xn_succ, dY_code]
  have ht := tick_le a (s n)
  have hc := codeL_ge (s n)
  omega

lemma Pn_add (i d : ℕ) : Pn i ≤ Pn (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    have h := Pn_step_ge (i + d)
    omega

lemma Pn_mono {i j : ℕ} (hij : i ≤ j) : Pn i ≤ Pn j := by
  rw [show j = i + (j - i) by omega]
  exact Pn_add i (j - i)

lemma cnt_grow (L : Letter) (i d : ℕ) : cnt L (i + d) ≤ cnt L i + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, cnt_succ]
    have ht := tick_le L (s (i + d))
    omega

lemma cnt_a_one : cnt a 1 = 0 := by
  simp [cnt, s_zero, tick]

lemma cnt_b_one : cnt b 1 = 0 := by
  simp [cnt, s_zero, tick]

lemma cnt_a_lt (n : ℕ) (hn : 1 ≤ n) : cnt a n ≤ n - 1 := by
  have h := cnt_grow a 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, cnt_a_one, Nat.zero_add] at h
  exact h

lemma cnt_b_lt (n : ℕ) (hn : 1 ≤ n) : cnt b n ≤ n - 1 := by
  have h := cnt_grow b 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, cnt_b_one, Nat.zero_add] at h
  exact h

lemma Y_at_phi (m : ℕ) (hm : 0 < m) : Yn m = Xn (phi m) + 1 := by
  have hs := s_at_phi m hm
  have h := Y_hole (phi m) hs.1
  rw [hs.2] at h
  exact h

lemma phi_ge (n : ℕ) : n ≤ phi (cnt a n + 1) := by
  have hm : 0 < cnt a n + 1 := by omega
  have hs := s_at_phi (cnt a n + 1) hm
  by_contra hlt
  have hlt' : phi (cnt a n + 1) < n := by omega
  have hstep := cnt_hit (phi (cnt a n + 1)) hs.1
  have hmono := cnt_mono a (by omega : phi (cnt a n + 1) + 1 ≤ n)
  omega

lemma Yn_big (n : ℕ) (hn : s n ≠ a) : Xn (n + 1) < Yn (cnt a n + 1) := by
  have hs := s_at_phi (cnt a n + 1) (by omega)
  have hne : phi (cnt a n + 1) ≠ n := by
    intro heq
    exact hn (by simpa [heq] using hs.1)
  have hgt : n + 1 ≤ phi (cnt a n + 1) := by
    have hge := phi_ge n
    omega
  have hY := Y_at_phi (cnt a n + 1) (by omega)
  have hmono := Xn_mono hgt
  rw [hY]
  omega

lemma y_le_x (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ cnt a n) : Yn j ≤ Xn n := by
  induction n generalizing j with
  | zero =>
    rw [cnt_zero] at hj2
    omega
  | succ n ih =>
    by_cases ha : s n = a
    · have hc : cnt a (n + 1) = cnt a n + 1 := by
        rw [cnt_succ]
        simp [tick, ha]
      by_cases hlast : j = cnt a n + 1
      · rw [hlast, Y_hole n ha]
        have hX := Xn_succ n
        simp [tick, ha] at hX
        omega
      · have hj' : j ≤ cnt a n := by
          rw [hc] at hj2
          omega
        have hih := ih hj1 hj'
        have hlt := Xn_mono_succ n
        omega
    · have hc : cnt a (n + 1) = cnt a n := by
        rw [cnt_succ, tick_ne (Ne.symm ha)]
        exact Nat.add_zero _
      have hj' : j ≤ cnt a n := by
        rw [hc] at hj2
        exact hj2
      have hih := ih hj1 hj'
      have hlt := Xn_mono_succ n
      omega

lemma k_hit (n k : ℕ) (hk : k ≤ Xn n) :
    (∃ i, i ≤ n ∧ k = Xn i) ∨ (∃ j, 1 ≤ j ∧ j ≤ cnt a n ∧ k = Yn j) := by
  induction n generalizing k with
  | zero =>
    left
    refine ⟨0, le_rfl, ?_⟩
    simp [Xn_zero] at hk
    simp [Xn_zero, hk]
  | succ n ih =>
    by_cases ha : s n = a
    · have hX := Xn_succ n
      simp [tick, ha] at hX
      have hc : cnt a (n + 1) = cnt a n + 1 := by
        rw [cnt_succ]
        simp [tick, ha]
      by_cases h1 : k ≤ Xn n
      · rcases ih k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
        · left
          exact ⟨i, Nat.le_succ_of_le hi, hk⟩
        · right
          exact ⟨j, hj1, by rw [hc]; omega, hk⟩
      · by_cases h2 : k = Xn n + 1
        · right
          refine ⟨cnt a n + 1, by omega, ?_, ?_⟩
          · rw [hc]
          · rw [h2, Y_hole n ha]
        · left
          have hk' : k = Xn (n + 1) := by
            rw [hX] at hk
            omega
          exact ⟨n + 1, le_rfl, hk'⟩
    · have hX := Xn_succ n
      rw [tick_ne (Ne.symm ha)] at hX
      have hc : cnt a (n + 1) = cnt a n := by
        rw [cnt_succ, tick_ne (Ne.symm ha)]
        exact Nat.add_zero _
      by_cases h1 : k ≤ Xn n
      · rcases ih k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
        · left
          exact ⟨i, Nat.le_succ_of_le hi, hk⟩
        · right
          exact ⟨j, hj1, by rw [hc]; exact hj2, hk⟩
      · left
        have hk' : k = Xn (n + 1) := by
          rw [hX] at hk
          omega
        exact ⟨n + 1, le_rfl, hk'⟩

lemma x_fresh (n : ℕ) {i : ℕ} (hi : i ≤ n) : Xn i ≠ Xn (n + 1) := by
  have hle := Xn_mono hi
  have hlt := Xn_mono_succ n
  omega

lemma y_fresh (n : ℕ) {i : ℕ} (hi : i ≤ n) : Yn i ≠ Xn (n + 1) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [Yn_zero]
    have hlt := Xn_mono_succ 0
    simp [Xn_zero] at hlt
    have hmono := Xn_mono (show 1 ≤ n + 1 by omega)
    omega
  · have hi1 : 1 ≤ i := by omega
    by_cases hle : i ≤ cnt a n
    · have hy := y_le_x n hi1 hle
      have hx := Xn_mono_succ n
      omega
    · have hge : cnt a n + 1 ≤ i := by omega
      by_cases ha : s n = a
      · have hY := Y_hole n ha
        have hX := Xn_succ n
        simp [tick, ha] at hX
        by_cases heq : i = cnt a n + 1
        · rw [heq, hY, hX]
          omega
        · have hge2 : cnt a n + 1 + 1 ≤ i := by omega
          have hstep := Yn_step_ge (cnt a n + 1)
          have hmono := Yn_mono hge2
          omega
      · have hbig := Yn_big n ha
        have hmono := Yn_mono hge
        omega

lemma x_covered (n k : ℕ) (hk : k < Xn (n + 1)) :
    (∃ i, i ≤ n ∧ k = Xn i) ∨ (∃ i, i ≤ n ∧ k = Yn i) := by
  by_cases ha : s n = a
  · have hX := Xn_succ n
    simp [tick, ha] at hX
    by_cases h1 : k ≤ Xn n
    · rcases k_hit n k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
      · left
        exact ⟨i, hi, hk⟩
      · right
        exact ⟨j, by have hc := cnt_le a n; omega, hk⟩
    · right
      have hn : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        simp [hn0, s_zero] at ha
      have hm : cnt a n + 1 ≤ n := by
        have hlt := cnt_a_lt n hn
        omega
      refine ⟨cnt a n + 1, hm, ?_⟩
      have hk' : k = Xn n + 1 := by
        rw [hX] at hk
        omega
      rw [hk', Y_hole n ha]
  · have hX := Xn_succ n
    rw [tick_ne (Ne.symm ha)] at hX
    have h1 : k ≤ Xn n := by
      rw [hX] at hk
      omega
    rcases k_hit n k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
    · left
      exact ⟨i, hi, hk⟩
    · right
      exact ⟨j, by have hc := cnt_le a n; omega, hk⟩

lemma P_at_q (r : ℕ) (hr : 1 ≤ r) : Pn r = Mn (qB r) + 1 := by
  have hs := posB r hr
  have h := P_hole (qB r) hs.1
  rw [hs.2] at h
  exact h

lemma qB_ge (n : ℕ) : n ≤ qB (cnt b n + 1) := by
  have hs := posB (cnt b n + 1) (by omega)
  by_contra hlt
  have hlt' : qB (cnt b n + 1) < n := by omega
  have hstep := cnt_hit (qB (cnt b n + 1)) hs.1
  have hmono := cnt_mono b (by omega : qB (cnt b n + 1) + 1 ≤ n)
  omega

lemma Pn_big (n : ℕ) (hn : s n ≠ b) : Mn (n + 1) < Pn (cnt b n + 1) := by
  have hs := posB (cnt b n + 1) (by omega)
  have hne : qB (cnt b n + 1) ≠ n := by
    intro heq
    exact hn (by simpa [heq] using hs.1)
  have hgt : n + 1 ≤ qB (cnt b n + 1) := by
    have hge := qB_ge n
    omega
  have hP := P_at_q (cnt b n + 1) (by omega)
  have hmono := Mn_mono hgt
  rw [hP]
  omega

lemma p_le_m (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ cnt b n) : Pn j ≤ Mn n := by
  induction n generalizing j with
  | zero =>
    rw [cnt_zero] at hj2
    omega
  | succ n ih =>
    by_cases hb : s n = b
    · have hc : cnt b (n + 1) = cnt b n + 1 := by
        rw [cnt_succ]
        simp [tick, hb]
      by_cases hlast : j = cnt b n + 1
      · rw [hlast, P_hole n hb]
        have hM := Mn_succ n
        simp [tick, hb] at hM
        omega
      · have hj' : j ≤ cnt b n := by
          rw [hc] at hj2
          omega
        have hih := ih hj1 hj'
        have hlt := Mn_mono_succ n
        omega
    · have hc : cnt b (n + 1) = cnt b n := by
        rw [cnt_succ, tick_ne (Ne.symm hb)]
        exact Nat.add_zero _
      have hj' : j ≤ cnt b n := by
        rw [hc] at hj2
        exact hj2
      have hih := ih hj1 hj'
      have hlt := Mn_mono_succ n
      omega

lemma k_hit_m (n k : ℕ) (hk : k ≤ Mn n) :
    (∃ i, i ≤ n ∧ k = Mn i) ∨ (∃ j, 1 ≤ j ∧ j ≤ cnt b n ∧ k = Pn j) := by
  induction n generalizing k with
  | zero =>
    left
    refine ⟨0, le_rfl, ?_⟩
    simp [Mn_zero] at hk
    simp [Mn_zero, hk]
  | succ n ih =>
    by_cases hb : s n = b
    · have hM := Mn_succ n
      simp [tick, hb] at hM
      have hc : cnt b (n + 1) = cnt b n + 1 := by
        rw [cnt_succ]
        simp [tick, hb]
      by_cases h1 : k ≤ Mn n
      · rcases ih k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
        · left
          exact ⟨i, Nat.le_succ_of_le hi, hk⟩
        · right
          exact ⟨j, hj1, by rw [hc]; omega, hk⟩
      · by_cases h2 : k = Mn n + 1
        · right
          refine ⟨cnt b n + 1, by omega, ?_, ?_⟩
          · rw [hc]
          · rw [h2, P_hole n hb]
        · left
          have hk' : k = Mn (n + 1) := by
            rw [hM] at hk
            omega
          exact ⟨n + 1, le_rfl, hk'⟩
    · have hM := Mn_succ n
      rw [tick_ne (Ne.symm hb)] at hM
      have hc : cnt b (n + 1) = cnt b n := by
        rw [cnt_succ, tick_ne (Ne.symm hb)]
        exact Nat.add_zero _
      by_cases h1 : k ≤ Mn n
      · rcases ih k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
        · left
          exact ⟨i, Nat.le_succ_of_le hi, hk⟩
        · right
          exact ⟨j, hj1, by rw [hc]; exact hj2, hk⟩
      · left
        have hk' : k = Mn (n + 1) := by
          rw [hM] at hk
          omega
        exact ⟨n + 1, le_rfl, hk'⟩

lemma m_fresh (n : ℕ) {i : ℕ} (hi : i ≤ n) : Mn i ≠ Mn (n + 1) := by
  have hle := Mn_mono hi
  have hlt := Mn_mono_succ n
  omega

lemma p_fresh (n : ℕ) {i : ℕ} (hi : i ≤ n) : Pn i ≠ Mn (n + 1) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [Pn_zero]
    have hlt := Mn_mono_succ 0
    simp [Mn_zero] at hlt
    have hmono := Mn_mono (show 1 ≤ n + 1 by omega)
    omega
  · have hi1 : 1 ≤ i := by omega
    by_cases hle : i ≤ cnt b n
    · have hp := p_le_m n hi1 hle
      have hm := Mn_mono_succ n
      omega
    · have hge : cnt b n + 1 ≤ i := by omega
      by_cases hb : s n = b
      · have hP := P_hole n hb
        have hM := Mn_succ n
        simp [tick, hb] at hM
        by_cases heq : i = cnt b n + 1
        · rw [heq, hP, hM]
          omega
        · have hge2 : cnt b n + 1 + 1 ≤ i := by omega
          have hstep := Pn_step_ge (cnt b n + 1)
          have hmono := Pn_mono hge2
          omega
      · have hbig := Pn_big n hb
        have hmono := Pn_mono hge
        omega

lemma m_covered (n k : ℕ) (hk : k < Mn (n + 1)) :
    (∃ i, i ≤ n ∧ k = Mn i) ∨ (∃ i, i ≤ n ∧ k = Pn i) := by
  by_cases hb : s n = b
  · have hM := Mn_succ n
    simp [tick, hb] at hM
    by_cases h1 : k ≤ Mn n
    · rcases k_hit_m n k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
      · left
        exact ⟨i, hi, hk⟩
      · right
        exact ⟨j, by have hc := cnt_le b n; omega, hk⟩
    · right
      have hn : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        simp [hn0, s_zero] at hb
      have hm : cnt b n + 1 ≤ n := by
        have hlt := cnt_b_lt n hn
        omega
      refine ⟨cnt b n + 1, hm, ?_⟩
      have hk' : k = Mn n + 1 := by
        rw [hM] at hk
        omega
      rw [hk', P_hole n hb]
  · have hM := Mn_succ n
    rw [tick_ne (Ne.symm hb)] at hM
    have h1 : k ≤ Mn n := by
      rw [hM] at hk
      omega
    rcases k_hit_m n k h1 with ⟨i, hi, hk⟩ | ⟨j, hj1, hj2, hk⟩
    · left
      exact ⟨i, hi, hk⟩
    · right
      exact ⟨j, by have hc := cnt_le b n; omega, hk⟩

open OMA.S_oeis_a273059

lemma mex_spec (used : List ℕ) (m : ℕ) (hlen : m ≤ used.length)
    (hbelow : ∀ k, k < m → k ∈ used) (hfresh : m ∉ used) : mex used = m := by
  unfold mex
  have hfind :
      (List.range (used.length + 1)).find? (fun k => decide (k ∉ used)) = some m := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, ⟨m, ?_, ?_, ?_⟩⟩
    · simpa using hfresh
    · simp
      omega
    · simp [List.getElem_range]
    · intro j hj
      have hidx : j < (List.range (used.length + 1)).length := by
        have hm : m ≤ used.length := hlen
        simp
        omega
      have hjv : (List.range (used.length + 1))[j] = j := List.getElem_range hidx
      simp [hjv, hbelow j hj]
  rw [hfind]
  rfl

lemma row_of_rows (n : ℕ) :
    rows (n + 1) =
      let prev := rows n
      let x := mex (prev.flatMap (fun r => [r.x, r.y]))
      let d := mex (prev.flatMap (fun r => [r.diff, r.sum]))
      let y := x + d
      ⟨x, y, d, x + y⟩ :: prev := rfl

lemma rows_length (n : ℕ) : (rows n).length = n + 1 := by
  induction n with
  | zero =>
    unfold rows
    rfl
  | succ n ih =>
    rw [row_of_rows]
    simp only [List.length_cons]
    rw [ih]

lemma row_x (n : ℕ) :
    (row (n + 1)).x = mex ((rows n).flatMap (fun r => [r.x, r.y])) := by
  unfold row
  rw [row_of_rows]
  simp [List.head?_cons]

lemma row_diff (n : ℕ) :
    (row (n + 1)).diff = mex ((rows n).flatMap (fun r => [r.diff, r.sum])) := by
  unfold row
  rw [row_of_rows]
  simp [List.head?_cons]

lemma row_y (n : ℕ) :
    (row (n + 1)).y = (row (n + 1)).x + (row (n + 1)).diff := by
  unfold row
  rw [row_of_rows]
  simp [List.head?_cons]

lemma row_sum (n : ℕ) :
    (row (n + 1)).sum = (row (n + 1)).x + (row (n + 1)).y := by
  unfold row
  rw [row_of_rows]
  simp [List.head?_cons]

lemma flat_pair_len {α : Type} (l : List α) (f g : α → ℕ) :
    (l.flatMap (fun a => [f a, g a])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp
    omega

lemma mem_pair_iff {α : Type} (l : List α) (f g : α → ℕ) (k : ℕ) :
    k ∈ l.flatMap (fun a => [f a, g a]) ↔ ∃ a ∈ l, k = f a ∨ k = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.mem_append, ih]
    constructor
    · intro h
      rcases h with hk | ⟨b, hb, hk⟩
      · simp at hk
        rcases hk with rfl | rfl
        · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
        · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨b, List.mem_cons_of_mem a hb, hk⟩
    · intro h
      rcases h with ⟨b, hb, hk⟩
      rcases (List.mem_cons.mp hb) with rfl | hb
      · rcases hk with rfl | rfl
        · left
          simp
        · left
          simp
      · right
        exact ⟨b, hb, hk⟩

lemma row_at (n i : ℕ) (hi : i ≤ n) : row i ∈ rows n := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [rows, row]
  | succ n ih =>
    rw [row_of_rows]
    by_cases hlast : i = n + 1
    · subst hlast
      have hhead : row (n + 1) =
          let prev := rows n
          let x := mex (prev.flatMap (fun r => [r.x, r.y]))
          let d := mex (prev.flatMap (fun r => [r.diff, r.sum]))
          let y := x + d
          ⟨x, y, d, x + y⟩ := by
        unfold row
        rw [row_of_rows]
        simp [List.head?_cons]
      rw [hhead]
      exact List.mem_cons_self
    · have hi' : i ≤ n := by omega
      exact List.mem_cons_of_mem _ (ih i hi')

lemma rows_of_mem {n : ℕ} {r : Row} (hr : r ∈ rows n) : ∃ i, i ≤ n ∧ r = row i := by
  induction n with
  | zero =>
    unfold rows at hr
    simp at hr
    subst hr
    exact ⟨0, le_rfl, by simp [row, rows]⟩
  | succ n ih =>
    rw [row_of_rows] at hr
    simp at hr
    rcases hr with rfl | hr
    · refine ⟨n + 1, le_rfl, ?_⟩
      unfold row
      rw [row_of_rows]
      simp [List.head?_cons]
    · rcases ih hr with ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩

lemma mex_x (n : ℕ) (ih : ∀ i, i ≤ n → row i = ⟨Xn i, Yn i, Mn i, Pn i⟩) :
    mex ((rows n).flatMap (fun r => [r.x, r.y])) = Xn (n + 1) := by
  apply mex_spec
  · rw [flat_pair_len, rows_length]
    unfold Xn
    have hc := cnt_le a (n + 1)
    omega
  · intro k hk
    rcases x_covered n k hk with ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩
    · rw [mem_pair_iff]
      refine ⟨row i, row_at n i hi, Or.inl ?_⟩
      rw [ih i hi]
      simpa using hk
    · rw [mem_pair_iff]
      refine ⟨row i, row_at n i hi, Or.inr ?_⟩
      rw [ih i hi]
      simpa using hk
  · intro hmem
    rw [mem_pair_iff] at hmem
    rcases hmem with ⟨r, hr, hk⟩
    rcases rows_of_mem hr with ⟨i, hi, rfl⟩
    rw [ih i hi] at hk
    rcases hk with hk | hk
    · exact x_fresh n hi hk.symm
    · exact y_fresh n hi hk.symm

lemma mex_m (n : ℕ) (ih : ∀ i, i ≤ n → row i = ⟨Xn i, Yn i, Mn i, Pn i⟩) :
    mex ((rows n).flatMap (fun r => [r.diff, r.sum])) = Mn (n + 1) := by
  apply mex_spec
  · rw [flat_pair_len, rows_length]
    unfold Mn
    have hc := cnt_le b (n + 1)
    omega
  · intro k hk
    rcases m_covered n k hk with ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩
    · rw [mem_pair_iff]
      refine ⟨row i, row_at n i hi, Or.inl ?_⟩
      rw [ih i hi]
      simpa using hk
    · rw [mem_pair_iff]
      refine ⟨row i, row_at n i hi, Or.inr ?_⟩
      rw [ih i hi]
      simpa using hk
  · intro hmem
    rw [mem_pair_iff] at hmem
    rcases hmem with ⟨r, hr, hk⟩
    rcases rows_of_mem hr with ⟨i, hi, rfl⟩
    rw [ih i hi] at hk
    rcases hk with hk | hk
    · exact m_fresh n hi hk.symm
    · exact p_fresh n hi hk.symm

lemma row_form (n : ℕ) : row n = ⟨Xn n, Yn n, Mn n, Pn n⟩ := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero =>
    simp [row, rows, Xn_zero, Yn_zero, Mn_zero, Pn_zero]
  | succ n =>
    have ih' : ∀ i, i ≤ n → row i = ⟨Xn i, Yn i, Mn i, Pn i⟩ := by
      intro i hi
      exact ih i (by omega)
    have hx : (row (n + 1)).x = Xn (n + 1) := by
      rw [row_x]
      exact mex_x n ih'
    have hd : (row (n + 1)).diff = Mn (n + 1) := by
      rw [row_diff]
      exact mex_m n ih'
    have hy : (row (n + 1)).y = Yn (n + 1) := by
      rw [row_y, hx, hd]
      rfl
    have hs : (row (n + 1)).sum = Pn (n + 1) := by
      rw [row_sum, hx, hy]
      rfl
    have hpack : row (n + 1) =
        ⟨(row (n + 1)).x, (row (n + 1)).y, (row (n + 1)).diff, (row (n + 1)).sum⟩ := by
      cases row (n + 1)
      rfl
    rw [hpack, hx, hy, hd, hs]

lemma gapOf_image (t : ℕ) : gapOf t = gapImage t := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | _ + 7 => rfl

lemma flat_gap (w : List ℕ) : w.flatMap gapOf = w.flatMap gapImage := by
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.flatMap_cons, List.flatMap_cons, gapOf_image, ih]

lemma word_gap (k : ℕ) : wordRho k = gapWord k := by
  induction k with
  | zero =>
    simp [wordRho, gapWord]
  | succ k ih =>
    show (wordRho k).flatMap gapOf = (gapWord k).flatMap gapImage
    rw [ih, flat_gap]

lemma diff_code (depth : ℕ) : differences depth = (iter (depth + 1)).map codeL := by
  unfold differences
  rw [← word_gap depth]
  exact (iter_code depth).symm

lemma dY_sub (n : ℕ) : Yn (n + 1) - Yn n = codeL (s n) := by
  rw [dY_code]
  exact Nat.add_sub_cancel_left (Yn n) (codeL (s n))

lemma dy_row (n : ℕ) : (row (n + 1)).y - (row n).y = codeL (s n) := by
  rw [row_form (n + 1), row_form n, dY_sub]

lemma diff_rows (depth : ℕ) :
    (List.range (differences depth).length).map
      (fun n => (row (n + 1)).y - (row n).y) = differences depth := by
  rw [diff_code]
  have hfun : (fun n => (row (n + 1)).y - (row n).y) = fun n => codeL (s n) := by
    funext n
    exact dy_row n
  rw [hfun, List.length_map]
  exact code_prefix (depth + 1)

lemma x_pos (m : ℕ) (hm : 0 < m) : 0 < Xn m := by
  have h := Xn_mono_succ 0
  simp [Xn_zero] at h
  have h2 := Xn_mono (show 1 ≤ m by omega)
  omega

lemma m_pos (m : ℕ) (hm : 0 < m) : 0 < Mn m := by
  have h := Mn_mono_succ 0
  simp [Mn_zero] at h
  have h2 := Mn_mono (show 1 ≤ m by omega)
  omega

lemma y_gt_x (m : ℕ) (hm : 0 < m) : Xn m < Yn m := by
  unfold Yn
  have := m_pos m hm
  omega

lemma y_pos (m : ℕ) (hm : 0 < m) : 0 < Yn m := by
  have hx := x_pos m hm
  have hy := y_gt_x m hm
  omega

lemma p_gt_m (m : ℕ) (hm : 0 < m) : Mn m < Pn m := by
  unfold Pn Yn
  have hx := x_pos m hm
  omega

lemma Yn_ge_two (n : ℕ) : 2 * n ≤ Yn n := by
  induction n with
  | zero => simp [Yn_zero]
  | succ n ih =>
    have h := Yn_step_ge n
    omega

lemma Yn_large (k : ℕ) : k ≤ Yn k := by
  have h := Yn_ge_two k
  omega

lemma shell_row (k : ℕ) (hk : 0 < k) :
    ∃ m, 0 < m ∧ Yn (m - 1) < k ∧ k ≤ Yn m := by
  have hex : ∃ m, k ≤ Yn m := ⟨k, Yn_large k⟩
  let m := Nat.find hex
  have hm : k ≤ Yn m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro hz
    have h0 : k ≤ Yn 0 := by simpa [hz] using hm
    simp [Yn_zero] at h0
    omega
  have hmin : ¬ k ≤ Yn (m - 1) := Nat.find_min hex (by omega : m - 1 < m)
  exact ⟨m, by omega, by omega, hm⟩

lemma sq_succ (a : ℕ) : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
  ring

lemma sq_add2 (a : ℕ) : (a + 2) * (a + 2) = a * a + 4 * a + 4 := by
  ring

lemma shell_span (k : ℕ) (hk : 0 < k) :
    (2 * k - 1) ^ 2 + 8 * k = (2 * k + 1) ^ 2 := by
  have ha : (2 * k - 1) + 2 = 2 * k + 1 := by omega
  have h4 : 4 * (2 * k - 1) + 4 = 8 * k := by omega
  calc
    (2 * k - 1) ^ 2 + 8 * k
        = (2 * k - 1) * (2 * k - 1) + 8 * k := by rw [Nat.pow_two]
    _ = (2 * k - 1) * (2 * k - 1) + (4 * (2 * k - 1) + 4) := by rw [← h4]
    _ = (2 * k - 1) * (2 * k - 1) + 4 * (2 * k - 1) + 4 := by omega
    _ = ((2 * k - 1) + 2) * ((2 * k - 1) + 2) := by
        rw [← sq_add2 (2 * k - 1)]
    _ = (2 * k + 1) * (2 * k + 1) := by rw [ha]
    _ = (2 * k + 1) ^ 2 := by rw [Nat.pow_two]

lemma mid_le_span (k : ℕ) (hk : 0 < k) :
    (2 * k) * (2 * k) ≤ (2 * k - 1) * (2 * k - 1) + 8 * k := by
  have ha : (2 * k - 1) + 1 = 2 * k := by omega
  have hsq := sq_succ (2 * k - 1)
  have hlin : 2 * (2 * k - 1) + 1 ≤ 8 * k := by omega
  calc
    (2 * k) * (2 * k) = ((2 * k - 1) + 1) * ((2 * k - 1) + 1) := by rw [ha]
    _ = (2 * k - 1) * (2 * k - 1) + 2 * (2 * k - 1) + 1 := by rw [hsq]
    _ = (2 * k - 1) * (2 * k - 1) + (2 * (2 * k - 1) + 1) := Nat.add_assoc _ _ _
    _ ≤ (2 * k - 1) * (2 * k - 1) + 8 * k := Nat.add_le_add_left hlin _

lemma sqrt_pos (i : ℕ) (hi : 0 < i) : 0 < Nat.sqrt i := by
  by_contra h
  have hs : Nat.sqrt i = 0 := by omega
  have hlt := Nat.lt_succ_sqrt i
  rw [hs] at hlt
  simp at hlt
  omega

lemma radius_of (k j : ℕ) (hk : 0 < k) (hj : j < 8 * k) :
    (Nat.sqrt ((2 * k - 1) ^ 2 + j) + 1) / 2 = k := by
  generalize hn : (2 * k - 1) ^ 2 + j = n
  let s := Nat.sqrt n
  have hlo : (2 * k - 1) * (2 * k - 1) ≤ n := by
    rw [← hn, Nat.pow_two]
    exact Nat.le_add_right _ _
  have hhi : n < (2 * k + 1) * (2 * k + 1) := by
    rw [← hn]
    calc
      (2 * k - 1) ^ 2 + j < (2 * k - 1) ^ 2 + 8 * k := by omega
      _ = (2 * k + 1) ^ 2 := shell_span k hk
      _ = (2 * k + 1) * (2 * k + 1) := by rw [Nat.pow_two]
  have hslo : 2 * k - 1 ≤ s := by
    by_contra h
    have hsucc : s + 1 ≤ 2 * k - 1 := by omega
    have hsq := Nat.mul_le_mul hsucc hsucc
    have : n < n := by
      calc
        n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
        _ ≤ (2 * k - 1) * (2 * k - 1) := hsq
        _ ≤ n := hlo
    omega
  have hshi : s ≤ 2 * k := by
    by_contra h
    have hge : 2 * k + 1 ≤ s := by omega
    have hsq := Nat.mul_le_mul hge hge
    have : n < n := by
      calc
        n < (2 * k + 1) * (2 * k + 1) := hhi
        _ ≤ s * s := hsq
        _ ≤ n := Nat.sqrt_le n
    omega
  have hsval : s = 2 * k - 1 ∨ s = 2 * k := by omega
  rcases hsval with hs | hs
  · have hdiv : (2 * k - 1 + 1) / 2 = k := by
      have he : 2 * k - 1 + 1 = 2 * k := by omega
      rw [he]
      exact Nat.mul_div_cancel_left k (by decide : 0 < 2)
    have hs' : Nat.sqrt n = 2 * k - 1 := hs
    rw [hs']
    exact hdiv
  · have hdiv : (2 * k + 1) / 2 = k :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hs' : Nat.sqrt n = 2 * k := hs
    rw [hs']
    exact hdiv

def onShell (k side w : ℕ) : ℤ × ℤ :=
  let s : ℤ := k
  let t : ℤ := s - 1 - (w : ℤ)
  if side = 0 then (t, s)
  else if side = 1 then (-s, t)
  else if side = 2 then (-t, -s)
  else (s, -t)

lemma onShell0 (k w : ℕ) :
    onShell k 0 w = ((k : ℤ) - 1 - (w : ℤ), (k : ℤ)) := by
  unfold onShell
  simp

lemma onShell1 (k w : ℕ) :
    onShell k 1 w = (-(k : ℤ), (k : ℤ) - 1 - (w : ℤ)) := by
  unfold onShell
  simp

lemma onShell2 (k w : ℕ) :
    onShell k 2 w = (-((k : ℤ) - 1 - (w : ℤ)), -(k : ℤ)) := by
  unfold onShell
  simp

lemma onShellGe (k w side : ℕ) (h1 : side ≠ 0) (h2 : side ≠ 1) (h3 : side ≠ 2) :
    onShell k side w = ((k : ℤ), -((k : ℤ) - 1 - (w : ℤ))) := by
  unfold onShell
  simp [h1, h2, h3]

lemma decode (i : ℕ) (hi : 0 < i) :
    ∃ r side w,
      r = (Nat.sqrt i + 1) / 2 ∧
      side = (i - (2 * r - 1) ^ 2) / (2 * r) ∧
      w = (i - (2 * r - 1) ^ 2) % (2 * r) ∧
      0 < r ∧ side < 4 ∧ w < 2 * r ∧
      (2 * r - 1) ^ 2 ≤ i ∧
      i - (2 * r - 1) ^ 2 = side * (2 * r) + w ∧
      spiralPoint i = onShell r side w := by
  let s := Nat.sqrt i
  have hspos : 0 < s := sqrt_pos i hi
  let r := (s + 1) / 2
  have heq := Nat.div_add_mod (s + 1) 2
  have hmod : (s + 1) % 2 < 2 := Nat.mod_lt (s + 1) (by decide : 0 < 2)
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    have hr0exp : (s + 1) / 2 = 0 := hr0
    rw [hr0exp] at heq
    omega
  have hpar : (s + 1) % 2 = 0 ∨ (s + 1) % 2 = 1 := by omega
  have hbounds : (2 * r - 1) ^ 2 ≤ i ∧ i < (2 * r - 1) ^ 2 + 8 * r := by
    rcases hpar with hpar | hpar
    · have hs1 : s + 1 = 2 * r := by omega
      have hsEq : s = 2 * r - 1 := by omega
      have hss : s * s ≤ i := Nat.sqrt_le i
      have hlt : i < (s + 1) * (s + 1) := Nat.lt_succ_sqrt i
      have hbase : (2 * r - 1) ^ 2 ≤ i := by
        rw [Nat.pow_two, ← hsEq]
        exact hss
      have hmid := mid_le_span r hrpos
      have hlt' : i < (2 * r) * (2 * r) := by
        simpa [hs1] using hlt
      have hupper : i < (2 * r - 1) ^ 2 + 8 * r := by
        rw [Nat.pow_two]
        omega
      exact ⟨hbase, hupper⟩
    · have hs1 : s + 1 = 2 * r + 1 := by omega
      have hsEq : s = 2 * r := by omega
      have hle : 2 * r - 1 ≤ s := by omega
      have hsq := Nat.mul_le_mul hle hle
      have hss : s * s ≤ i := Nat.sqrt_le i
      have hbase : (2 * r - 1) ^ 2 ≤ i := by
        rw [Nat.pow_two]
        omega
      have hlt : i < (s + 1) * (s + 1) := Nat.lt_succ_sqrt i
      have hlt' : i < (2 * r + 1) * (2 * r + 1) := by
        simpa [hs1] using hlt
      have hspan := shell_span r hrpos
      have hupper : i < (2 * r - 1) ^ 2 + 8 * r := by
        calc
          i < (2 * r + 1) * (2 * r + 1) := hlt'
          _ = (2 * r + 1) ^ 2 := (Nat.pow_two _).symm
          _ = (2 * r - 1) ^ 2 + 8 * r := (shell_span r hrpos).symm
      exact ⟨hbase, hupper⟩
  have hbase := hbounds.1
  have hupper := hbounds.2
  let offset := i - (2 * r - 1) ^ 2
  have hoff_lt : offset < 8 * r := by omega
  let side := offset / (2 * r)
  let w := offset % (2 * r)
  have h2r : 0 < 2 * r := by omega
  have hw_lt : w < 2 * r := Nat.mod_lt offset h2r
  have hoff : offset = side * (2 * r) + w := by
    have hsplit := Nat.div_add_mod offset (2 * r)
    have h1 : (2 * r) * side + w = offset := hsplit
    calc
      offset = (2 * r) * side + w := h1.symm
      _ = side * (2 * r) + w := by ring
  have hside : side < 4 := by
    by_contra h
    have hge : 4 ≤ offset / (2 * r) := by
      exact (by omega : 4 ≤ side)
    have hmul := Nat.mul_le_mul_right (2 * r) hge
    have hdiv := Nat.div_mul_le_self offset (2 * r)
    have h8 : 4 * (2 * r) = 8 * r := by ring
    have hle : 8 * r ≤ offset := by
      calc
        8 * r = 4 * (2 * r) := h8.symm
        _ ≤ (offset / (2 * r)) * (2 * r) := hmul
        _ ≤ offset := hdiv
    exact Nat.lt_irrefl _ (lt_of_le_of_lt hle hoff_lt)
  have hpoint : spiralPoint i = onShell r side w := by
    unfold spiralPoint
    rw [if_neg (by omega : ¬ i = 0)]
    rfl
  exact ⟨r, side, w, rfl, rfl, rfl, hrpos, hside, hw_lt, hbase, hoff, hpoint⟩

def inV (n : ℕ) (z : ℤ) : Prop :=
  ∃ i, i ≤ n ∧ (z = (Xn i : ℤ) ∨ z = -(Xn i : ℤ) ∨ z = (Yn i : ℤ) ∨ z = -(Yn i : ℤ))

def inD (n : ℕ) (z : ℤ) : Prop :=
  ∃ i, i ≤ n ∧ (z = (Mn i : ℤ) ∨ z = -(Mn i : ℤ) ∨ z = (Pn i : ℤ) ∨ z = -(Pn i : ℤ))

lemma inV_of_neg (n : ℕ) {z : ℤ} (h : inV n (-z)) : inV n z := by
  rcases h with ⟨i, hi, h⟩
  rcases h with h | h | h | h
  · exact ⟨i, hi, Or.inr (Or.inl (by omega))⟩
  · exact ⟨i, hi, Or.inl (by omega)⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inr (by omega)))⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inl (by omega)))⟩

lemma inV_neg (n : ℕ) (z : ℤ) : inV n (-z) ↔ inV n z := by
  constructor
  · exact fun h => inV_of_neg n h
  · intro h
    exact inV_of_neg n (z := -z) (by simpa using h)

lemma inD_of_neg (n : ℕ) {z : ℤ} (h : inD n (-z)) : inD n z := by
  rcases h with ⟨i, hi, h⟩
  rcases h with h | h | h | h
  · exact ⟨i, hi, Or.inr (Or.inl (by omega))⟩
  · exact ⟨i, hi, Or.inl (by omega)⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inr (by omega)))⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inl (by omega)))⟩

lemma inD_neg (n : ℕ) (z : ℤ) : inD n (-z) ↔ inD n z := by
  constructor
  · exact fun h => inD_of_neg n h
  · intro h
    exact inD_of_neg n (z := -z) (by simpa using h)

lemma inV_mono {a b : ℕ} {z : ℤ} (hab : a ≤ b) (h : inV a z) : inV b z := by
  rcases h with ⟨i, hi, hz⟩
  exact ⟨i, le_trans hi hab, hz⟩

lemma inD_mono {a b : ℕ} {z : ℤ} (hab : a ≤ b) (h : inD a z) : inD b z := by
  rcases h with ⟨i, hi, hz⟩
  exact ⟨i, le_trans hi hab, hz⟩

lemma covered_inV (n tN : ℕ)
    (h : (∃ i, i ≤ n ∧ tN = Xn i) ∨ (∃ i, i ≤ n ∧ tN = Yn i)) :
    inV n (tN : ℤ) := by
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨i, hi, Or.inl (by omega)⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inl (by omega)))⟩

lemma covered_inV_neg (n sN : ℕ)
    (h : (∃ i, i ≤ n ∧ sN = Xn i) ∨ (∃ i, i ≤ n ∧ sN = Yn i)) :
    inV n (-(sN : ℤ)) :=
  (inV_neg n (sN : ℤ)).mpr (covered_inV n sN h)

lemma small_inD (n d : ℕ) (hd : d < Mn (n + 1)) : inD n (d : ℤ) := by
  rcases m_covered n d hd with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨i, hi, Or.inl (by omega)⟩
  · exact ⟨i, hi, Or.inr (Or.inr (Or.inl (by omega)))⟩

def attOld (n : ℕ) (u v : ℤ) : Prop :=
  inV n u ∨ inV n v ∨ inD n (u + v) ∨ inD n (v - u)

lemma side0_gap (n k w : ℕ) (hn : Yn n < k) (hk : k < Yn (n + 1)) (hw : w < 2 * k) :
    attOld n (onShell k 0 w).1 (onShell k 0 w).2 := by
  rw [onShell0]
  by_cases hwle : w ≤ k - 1
  · have ht : (k : ℤ) - 1 - (w : ℤ) = ((k - 1 - w : ℕ) : ℤ) := by omega
    rw [ht]
    by_cases hmem : (∃ i, i ≤ n ∧ k - 1 - w = Xn i) ∨ (∃ i, i ≤ n ∧ k - 1 - w = Yn i)
    · exact Or.inl (covered_inV n (k - 1 - w) hmem)
    · have hge : Xn (n + 1) ≤ k - 1 - w := by
        by_contra hlt
        exact hmem (x_covered n (k - 1 - w) (by omega))
      have hY : Yn (n + 1) = Xn (n + 1) + Mn (n + 1) := rfl
      have hstep : w + 1 < Mn (n + 1) := by omega
      have hsub : (k : ℤ) - ((k - 1 - w : ℕ) : ℤ) = ((w + 1 : ℕ) : ℤ) := by omega
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [hsub]
      exact small_inD n (w + 1) hstep
  · have hge : k ≤ w := by omega
    have hs1 : 1 ≤ w + 1 - k := by omega
    have hsK : w + 1 - k ≤ k := by omega
    have ht : (k : ℤ) - 1 - (w : ℤ) = -((w + 1 - k : ℕ) : ℤ) := by omega
    rw [ht]
    by_cases hmem : (∃ i, i ≤ n ∧ w + 1 - k = Xn i) ∨ (∃ i, i ≤ n ∧ w + 1 - k = Yn i)
    · exact Or.inl (covered_inV_neg n (w + 1 - k) hmem)
    · have hgeX : Xn (n + 1) ≤ w + 1 - k := by
        by_contra hlt
        exact hmem (x_covered n (w + 1 - k) (by omega))
      have hY : Yn (n + 1) = Xn (n + 1) + Mn (n + 1) := rfl
      have hsumN : k - (w + 1 - k) < Mn (n + 1) := by omega
      have hsum : (-((w + 1 - k : ℕ) : ℤ)) + (k : ℤ) = ((k - (w + 1 - k) : ℕ) : ℤ) := by omega
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [hsum]
      exact small_inD n (k - (w + 1 - k)) hsumN

lemma side0_pre (n w : ℕ) (hw : w < Yn (n + 1) - 1 - Xn (n + 1)) :
    attOld n (onShell (Yn (n + 1)) 0 w).1 (onShell (Yn (n + 1)) 0 w).2 := by
  have hm : 0 < n + 1 := by omega
  have hx := y_gt_x (n + 1) hm
  have hlt : Yn n < Yn (n + 1) := by
    have := Yn_step_ge n
    omega
  rw [onShell0]
  have hw2 : w < 2 * Yn (n + 1) := by omega
  have hwle : w ≤ Yn (n + 1) - 1 := by omega
  have ht : (Yn (n + 1) : ℤ) - 1 - (w : ℤ) =
      ((Yn (n + 1) - 1 - w : ℕ) : ℤ) := by omega
  rw [ht]
  by_cases hmem :
      (∃ i, i ≤ n ∧ Yn (n + 1) - 1 - w = Xn i) ∨
      (∃ i, i ≤ n ∧ Yn (n + 1) - 1 - w = Yn i)
  · exact Or.inl (covered_inV n (Yn (n + 1) - 1 - w) hmem)
  · have hY : Yn (n + 1) = Xn (n + 1) + Mn (n + 1) := rfl
    have hstep : w + 1 < Mn (n + 1) := by omega
    have hsub : (Yn (n + 1) : ℤ) - ((Yn (n + 1) - 1 - w : ℕ) : ℤ) =
        ((w + 1 : ℕ) : ℤ) := by omega
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsub]
    exact small_inD n (w + 1) hstep

lemma att_rot_mp (n : ℕ) {u v : ℤ} (h : attOld n u v) : attOld n (-v) u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl ((inV_neg n v).mpr h)
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hdiff : u - (-v) = u + v := by omega
    simpa [hdiff] using h
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hsum : (-v) + u = -(v - u) := by omega
    have h' := (inD_neg n (v - u)).mpr h
    simpa [hsum] using h'

lemma att_rot (n : ℕ) (u v : ℤ) : attOld n u v ↔ attOld n (-v) u := by
  constructor
  · exact fun h => att_rot_mp n h
  · intro h
    have h2 := att_rot_mp n h
    have h3 := att_rot_mp n h2
    have h4 := att_rot_mp n h3
    simpa using h4

lemma att_onShell (n k w side : ℕ) :
    attOld n (onShell k side w).1 (onShell k side w).2 ↔
      attOld n (onShell k 0 w).1 (onShell k 0 w).2 := by
  by_cases hs0 : side = 0
  · simp [hs0]
  by_cases hs1 : side = 1
  · subst hs1
    rw [onShell1, onShell0]
    exact (att_rot n ((k : ℤ) - 1 - (w : ℤ)) (k : ℤ)).symm
  by_cases hs2 : side = 2
  · subst hs2
    rw [onShell2, onShell0]
    exact (att_rot n (-(k : ℤ)) ((k : ℤ) - 1 - (w : ℤ))).symm.trans
      (att_rot n ((k : ℤ) - 1 - (w : ℤ)) (k : ℤ)).symm
  · rw [onShellGe k w side hs0 hs1 hs2, onShell0]
    change attOld n (k : ℤ) (-((k : ℤ) - 1 - (w : ℤ))) ↔
      attOld n ((k : ℤ) - 1 - (w : ℤ)) (k : ℤ)
    simpa [Int.neg_neg] using
      ((att_rot n (-((k : ℤ) - 1 - (w : ℤ))) (-(k : ℤ))).symm.trans
        ((att_rot n (-(k : ℤ)) ((k : ℤ) - 1 - (w : ℤ))).symm.trans
          (att_rot n ((k : ℤ) - 1 - (w : ℤ)) (k : ℤ)).symm))

def queenAt (m : ℕ) (side : Fin 4) : ℤ × ℤ :=
  if side.val = 0 then ((Xn m : ℤ), (Yn m : ℤ))
  else if side.val = 1 then (-(Yn m : ℤ), (Xn m : ℤ))
  else if side.val = 2 then (-(Xn m : ℤ), -(Yn m : ℤ))
  else ((Yn m : ℤ), -(Xn m : ℤ))

lemma pos_ne_neg {a b : ℕ} (ha : 0 < a) : (a : ℤ) ≠ -(b : ℤ) := by
  omega

lemma not_inV_Xn (n : ℕ) : ¬ inV n (Xn (n + 1) : ℤ) := by
  intro ⟨i, hi, h⟩
  have hpos := x_pos (n + 1) (by omega)
  rcases h with h | h | h | h
  · exact x_fresh n hi (by omega)
  · exact pos_ne_neg hpos h
  · exact y_fresh n hi (by omega)
  · exact pos_ne_neg hpos h

lemma not_inV_Yn (n : ℕ) : ¬ inV n (Yn (n + 1) : ℤ) := by
  intro ⟨i, hi, h⟩
  have hpos := y_pos (n + 1) (by omega)
  have hxlt : Xn i < Yn (n + 1) := by
    have h1 := Xn_mono hi
    have h2 := Xn_mono_succ n
    have h3 := y_gt_x (n + 1) (by omega)
    omega
  have hylt : Yn i < Yn (n + 1) := by
    have h1 := Yn_mono hi
    have h2 := Yn_step_ge n
    omega
  rcases h with h | h | h | h
  · omega
  · exact pos_ne_neg hpos h
  · omega
  · exact pos_ne_neg hpos h

lemma not_inD_Mn (n : ℕ) : ¬ inD n (Mn (n + 1) : ℤ) := by
  intro ⟨i, hi, h⟩
  have hpos := m_pos (n + 1) (by omega)
  rcases h with h | h | h | h
  · exact m_fresh n hi (by omega)
  · exact pos_ne_neg hpos h
  · exact p_fresh n hi (by omega)
  · exact pos_ne_neg hpos h

lemma not_inD_Pn (n : ℕ) : ¬ inD n (Pn (n + 1) : ℤ) := by
  intro ⟨i, hi, h⟩
  have hpos : 0 < Pn (n + 1) := by
    have h1 := p_gt_m (n + 1) (by omega)
    have h2 := m_pos (n + 1) (by omega)
    omega
  have hMlt : Mn i < Pn (n + 1) := by
    have h1 := Mn_mono hi
    have h2 := Mn_mono_succ n
    have h3 := p_gt_m (n + 1) (by omega)
    omega
  have hPlt : Pn i < Pn (n + 1) := by
    have h1 := Pn_mono hi
    have h2 := Pn_step_ge n
    omega
  rcases h with h | h | h | h
  · omega
  · exact pos_ne_neg hpos h
  · omega
  · exact pos_ne_neg hpos h

lemma sum_cast (m : ℕ) : (Xn m : ℤ) + (Yn m : ℤ) = (Pn m : ℤ) := by
  unfold Pn
  omega

lemma diff_cast (m : ℕ) : (Yn m : ℤ) - (Xn m : ℤ) = (Mn m : ℤ) := by
  have h : Yn m = Xn m + Mn m := rfl
  omega

lemma queen_not_old (n : ℕ) (side : Fin 4) :
    ¬ attOld n (queenAt (n + 1) side).1 (queenAt (n + 1) side).2 := by
  intro h
  fin_cases side
  · dsimp [queenAt] at h
    rcases h with h | h | h | h
    · exact not_inV_Xn n h
    · exact not_inV_Yn n h
    · rw [sum_cast] at h
      exact not_inD_Pn n h
    · rw [diff_cast] at h
      exact not_inD_Mn n h
  · dsimp [queenAt] at h
    rcases h with h | h | h | h
    · exact not_inV_Yn n ((inV_neg n _).mp h)
    · exact not_inV_Xn n h
    · have hsum : -(Yn (n + 1) : ℤ) + (Xn (n + 1) : ℤ) = -(Mn (n + 1) : ℤ) := by
        have hdiff := diff_cast (n + 1)
        omega
      rw [hsum] at h
      exact not_inD_Mn n ((inD_neg n _).mp h)
    · have hdiff : (Xn (n + 1) : ℤ) - -(Yn (n + 1) : ℤ) = (Pn (n + 1) : ℤ) := by
        have hsum := sum_cast (n + 1)
        omega
      rw [hdiff] at h
      exact not_inD_Pn n h
  · dsimp [queenAt] at h
    rcases h with h | h | h | h
    · exact not_inV_Xn n ((inV_neg n _).mp h)
    · exact not_inV_Yn n ((inV_neg n _).mp h)
    · have hsum : -(Xn (n + 1) : ℤ) + -(Yn (n + 1) : ℤ) = -(Pn (n + 1) : ℤ) := by
        have h := sum_cast (n + 1)
        omega
      rw [hsum] at h
      exact not_inD_Pn n ((inD_neg n _).mp h)
    · have hdiff : -(Yn (n + 1) : ℤ) - -(Xn (n + 1) : ℤ) = -(Mn (n + 1) : ℤ) := by
        have h := diff_cast (n + 1)
        omega
      rw [hdiff] at h
      exact not_inD_Mn n ((inD_neg n _).mp h)
  · dsimp [queenAt] at h
    rcases h with h | h | h | h
    · exact not_inV_Yn n h
    · exact not_inV_Xn n ((inV_neg n _).mp h)
    · have hsum : (Yn (n + 1) : ℤ) + -(Xn (n + 1) : ℤ) = (Mn (n + 1) : ℤ) := by
        have h := diff_cast (n + 1)
        omega
      rw [hsum] at h
      exact not_inD_Mn n h
    · have hdiff : -(Xn (n + 1) : ℤ) - (Yn (n + 1) : ℤ) = -(Pn (n + 1) : ℤ) := by
        have h := sum_cast (n + 1)
        omega
      rw [hdiff] at h
      exact not_inD_Pn n ((inD_neg n _).mp h)

lemma label_index (m : ℕ) (hm : 0 < m) (side : Fin 4) :
    queenLabel (row m) side =
      (2 * Yn m - 1) ^ 2 + (side.val * (2 * Yn m) + (Yn m - 1 - Xn m)) := by
  have hc : (row m).x = Xn m ∧ (row m).y = Yn m := by
    rw [row_form m]
    exact ⟨rfl, rfl⟩
  unfold queenLabel
  rw [hc.1, hc.2]
  have hmul : 2 * Yn m * side.val = side.val * (2 * Yn m) := by ring
  rw [hmul, Nat.add_assoc, Nat.add_comm (Yn m - 1 - Xn m)]

lemma label_offset_lt (m : ℕ) (hm : 0 < m) (side : Fin 4) :
    side.val * (2 * Yn m) + (Yn m - 1 - Xn m) < 8 * Yn m := by
  have hx := y_gt_x m hm
  have hy := y_pos m hm
  have hs : side.val ≤ 3 := by omega
  have hmul := Nat.mul_le_mul_right (2 * Yn m) hs
  have h3 : 3 * (2 * Yn m) = 6 * Yn m := by ring
  have hw : Yn m - 1 - Xn m ≤ Yn m - 1 := by omega
  have hsum : 6 * Yn m + (Yn m - 1) < 8 * Yn m := by omega
  omega

lemma label_pos (m : ℕ) (hm : 0 < m) (side : Fin 4) : 0 < queenLabel (row m) side := by
  have hidx := label_index m hm side
  have hy := y_pos m hm
  have ha : 1 ≤ 2 * Yn m - 1 := by omega
  have hsq : 1 ≤ (2 * Yn m - 1) ^ 2 := by
    rw [Nat.pow_two]
    have := Nat.mul_le_mul ha ha
    omega
  rw [hidx]
  omega

lemma label_shell (m : ℕ) (hm : 0 < m) (side : Fin 4) :
    (Nat.sqrt (queenLabel (row m) side) + 1) / 2 = Yn m ∧
    queenLabel (row m) side - (2 * Yn m - 1) ^ 2 =
      side.val * (2 * Yn m) + (Yn m - 1 - Xn m) := by
  have hidx := label_index m hm side
  have hy := y_pos m hm
  have hj := label_offset_lt m hm side
  have hr := radius_of (Yn m) (side.val * (2 * Yn m) + (Yn m - 1 - Xn m)) hy hj
  constructor
  · rw [hidx]
    exact hr
  · rw [hidx]
    omega

lemma div_slot (q d r : ℕ) (hd : 0 < d) (hr : r < d) : (q * d + r) / d = q := by
  have hcomm : q * d + r = r + d * q := by ring
  rw [hcomm, Nat.add_mul_div_left r q hd, Nat.div_eq_of_lt hr]
  omega

lemma onShell_queen (m : ℕ) (hm : 0 < m) (side : Fin 4) :
    onShell (Yn m) side.val (Yn m - 1 - Xn m) = queenAt m side := by
  have hx := y_gt_x m hm
  have ht : (Yn m : ℤ) - 1 - ((Yn m - 1 - Xn m : ℕ) : ℤ) = (Xn m : ℤ) := by omega
  fin_cases side <;> simp [onShell, queenAt, ht]

lemma spiral_label (m : ℕ) (hm : 0 < m) (side : Fin 4) :
    spiralPoint (queenLabel (row m) side) = queenAt m side := by
  have hpos := label_pos m hm side
  obtain ⟨r, sideN, w, hr, _hside, _hw, hrpos, _hside_lt, hw_lt, _hbase, hoff, hpoint⟩ :=
    decode (queenLabel (row m) side) hpos
  have hs := label_shell m hm side
  have hrY : r = Yn m := by rw [hr, hs.1]
  have hy := y_pos m hm
  have hx := y_gt_x m hm
  have hwq : Yn m - 1 - Xn m < 2 * Yn m := by omega
  have hdiv1 := div_slot sideN (2 * r) w (by omega) hw_lt
  have hdiv2 := div_slot side.val (2 * Yn m) (Yn m - 1 - Xn m) (by omega) hwq
  have hsum : sideN * (2 * r) + w = side.val * (2 * Yn m) + (Yn m - 1 - Xn m) := by
    rw [hrY]
    have h1 : queenLabel (row m) side - (2 * Yn m - 1) ^ 2 = sideN * (2 * Yn m) + w := by
      simpa [hrY] using hoff
    have h2 := hs.2
    rw [h1] at h2
    exact h2
  have hsideN : sideN = side.val := by
    rw [hrY] at hdiv1 hsum
    rw [← hdiv1, hsum, hdiv2]
  have hwEq : w = Yn m - 1 - Xn m := by
    rw [hsideN, hrY] at hsum
    exact Nat.add_left_cancel hsum
  rw [hpoint, hrY, hsideN, hwEq]
  exact onShell_queen m hm side

def shareLine (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.2 - p.1 = q.2 - q.1

lemma attacks_true (p q : ℤ × ℤ) : attacks p q = true ↔ shareLine p q := by
  simp [attacks, shareLine]

lemma share_attacks (p q : ℤ × ℤ) (h : shareLine p q) : attacks p q = true :=
  (attacks_true p q).mpr h

lemma shareLine_comm (p q : ℤ × ℤ) : shareLine p q ↔ shareLine q p := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))

lemma queen_with_south (i0 : ℕ) (z : ℤ)
    (hz : z = (Xn i0 : ℤ) ∨ z = -(Xn i0 : ℤ) ∨ z = (Yn i0 : ℤ) ∨ z = -(Yn i0 : ℤ)) :
    ∃ side : Fin 4, (queenAt i0 side).1 = z := by
  rcases hz with hz | hz | hz | hz
  · exact ⟨0, by simp [queenAt, hz]⟩
  · exact ⟨2, by simp [queenAt, hz]⟩
  · exact ⟨3, by simp [queenAt, hz]⟩
  · exact ⟨1, by simp [queenAt, hz]⟩

lemma queen_with_east (i0 : ℕ) (z : ℤ)
    (hz : z = (Xn i0 : ℤ) ∨ z = -(Xn i0 : ℤ) ∨ z = (Yn i0 : ℤ) ∨ z = -(Yn i0 : ℤ)) :
    ∃ side : Fin 4, (queenAt i0 side).2 = z := by
  rcases hz with hz | hz | hz | hz
  · exact ⟨1, by simp [queenAt, hz]⟩
  · exact ⟨3, by simp [queenAt, hz]⟩
  · exact ⟨0, by simp [queenAt, hz]⟩
  · exact ⟨2, by simp [queenAt, hz]⟩

lemma queen_with_sum (i0 : ℕ) (z : ℤ)
    (hz : z = (Mn i0 : ℤ) ∨ z = -(Mn i0 : ℤ) ∨ z = (Pn i0 : ℤ) ∨ z = -(Pn i0 : ℤ)) :
    ∃ side : Fin 4, (queenAt i0 side).1 + (queenAt i0 side).2 = z := by
  rcases hz with hz | hz | hz | hz
  · refine ⟨3, ?_⟩
    simp [queenAt]
    have h := diff_cast i0
    omega
  · refine ⟨1, ?_⟩
    simp [queenAt]
    have h := diff_cast i0
    omega
  · refine ⟨0, ?_⟩
    simp [queenAt]
    have h := sum_cast i0
    omega
  · refine ⟨2, ?_⟩
    simp [queenAt]
    have h := sum_cast i0
    omega

lemma queen_with_diff (i0 : ℕ) (z : ℤ)
    (hz : z = (Mn i0 : ℤ) ∨ z = -(Mn i0 : ℤ) ∨ z = (Pn i0 : ℤ) ∨ z = -(Pn i0 : ℤ)) :
    ∃ side : Fin 4, (queenAt i0 side).2 - (queenAt i0 side).1 = z := by
  rcases hz with hz | hz | hz | hz
  · refine ⟨0, ?_⟩
    simp [queenAt]
    have h := diff_cast i0
    omega
  · refine ⟨2, ?_⟩
    simp [queenAt]
    have h := diff_cast i0
    omega
  · refine ⟨1, ?_⟩
    simp [queenAt]
    have h := sum_cast i0
    omega
  · refine ⟨3, ?_⟩
    simp [queenAt]
    have h := sum_cast i0
    omega

lemma base_pos (r : ℕ) (hr : 0 < r) : 0 < (2 * r - 1) ^ 2 := by
  have ha : 1 ≤ 2 * r - 1 := by omega
  rw [Nat.pow_two]
  have h := Nat.mul_le_mul ha ha
  omega

lemma queen_before_shell (m r : ℕ) (hm : 0 < m) (hr : Yn m < r) (side : Fin 4) :
    queenLabel (row m) side < (2 * r - 1) ^ 2 := by
  have hidx := label_index m hm side
  have hy := y_pos m hm
  have hoff := label_offset_lt m hm side
  have hnext : queenLabel (row m) side < (2 * (Yn m + 1) - 1) ^ 2 := by
    have he : 2 * (Yn m + 1) - 1 = 2 * Yn m + 1 := by omega
    rw [hidx, he]
    calc
      (2 * Yn m - 1) ^ 2 + (side.val * (2 * Yn m) + (Yn m - 1 - Xn m))
          < (2 * Yn m - 1) ^ 2 + 8 * Yn m := Nat.add_lt_add_left hoff _
      _ = (2 * Yn m + 1) ^ 2 := shell_span (Yn m) hy
  have hle : 2 * (Yn m + 1) - 1 ≤ 2 * r - 1 := by omega
  have hsq : (2 * (Yn m + 1) - 1) ^ 2 ≤ (2 * r - 1) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul hle hle
  exact lt_of_lt_of_le hnext hsq

def closedIdx (i : ℕ) : Prop :=
  i = 0 ∨ ∃ n : ℕ, ∃ side : Fin 4, i = queenLabel (row (n + 1)) side

lemma spiral_zero : spiralPoint 0 = (0, 0) := by
  simp [spiralPoint]

lemma place_queen (i0 : ℕ) (side : Fin 4) (r : ℕ) (hr : Yn i0 < r) :
    ∃ k, k < (2 * r - 1) ^ 2 ∧ closedIdx k ∧ spiralPoint k = queenAt i0 side := by
  by_cases hi0 : i0 = 0
  · subst hi0
    refine ⟨0, base_pos r (by omega), Or.inl rfl, ?_⟩
    simp [spiral_zero, queenAt, Xn_zero, Yn_zero]
  · have hi0' : 0 < i0 := by omega
    refine ⟨queenLabel (row i0) side, queen_before_shell i0 r hi0' hr side, ?_, spiral_label i0 hi0' side⟩
    exact Or.inr ⟨i0 - 1, side, by
      have h : i0 - 1 + 1 = i0 := by omega
      rw [h]⟩

lemma att_witness (n : ℕ) (u v : ℤ) (r : ℕ) (hr : Yn n < r) (hatt : attOld n u v) :
    ∃ k, k < (2 * r - 1) ^ 2 ∧ closedIdx k ∧ attacks (spiralPoint k) (u, v) = true := by
  rcases hatt with hu | hv | hs | hd
  · rcases hu with ⟨i0, hi0, hz⟩
    obtain ⟨side, hs⟩ := queen_with_south i0 u hz
    have hY : Yn i0 < r := by
      have hmono := Yn_mono hi0
      omega
    obtain ⟨k, hk, hc, hp⟩ := place_queen i0 side r hY
    refine ⟨k, hk, hc, share_attacks _ _ ?_⟩
    rw [hp]
    exact Or.inl hs
  · rcases hv with ⟨i0, hi0, hz⟩
    obtain ⟨side, hs⟩ := queen_with_east i0 v hz
    have hY : Yn i0 < r := by
      have hmono := Yn_mono hi0
      omega
    obtain ⟨k, hk, hc, hp⟩ := place_queen i0 side r hY
    refine ⟨k, hk, hc, share_attacks _ _ ?_⟩
    rw [hp]
    exact Or.inr (Or.inl hs)
  · rcases hs with ⟨i0, hi0, hz⟩
    obtain ⟨side, hs⟩ := queen_with_sum i0 (u + v) hz
    have hY : Yn i0 < r := by
      have hmono := Yn_mono hi0
      omega
    obtain ⟨k, hk, hc, hp⟩ := place_queen i0 side r hY
    refine ⟨k, hk, hc, share_attacks _ _ ?_⟩
    rw [hp]
    exact Or.inr (Or.inr (Or.inl hs))
  · rcases hd with ⟨i0, hi0, hz⟩
    obtain ⟨side, hs⟩ := queen_with_diff i0 (v - u) hz
    have hY : Yn i0 < r := by
      have hmono := Yn_mono hi0
      omega
    obtain ⟨k, hk, hc, hp⟩ := place_queen i0 side r hY
    refine ⟨k, hk, hc, share_attacks _ _ ?_⟩
    rw [hp]
    exact Or.inr (Or.inr (Or.inr hs))

lemma later_share (m : ℕ) (hm : 0 < m) (side : Fin 4) (w : ℕ) :
    shareLine (onShell (Yn m) side.val w) (queenAt m side) := by
  fin_cases side <;> simp [onShell, queenAt, shareLine]

lemma queen_step (i : ℕ) :
    queenIndices (i + 1) =
      if (queenIndices i).any (fun k => attacks (spiralPoint k) (spiralPoint i)) then
        queenIndices i
      else i :: queenIndices i := rfl

lemma queen_lt (i : ℕ) : ∀ k ∈ queenIndices i, k < i := by
  induction i with
  | zero =>
    intro k hk
    simp [queenIndices] at hk
  | succ i ih =>
    intro k hk
    rw [queen_step] at hk
    by_cases hany : (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) = true
    · simp [hany] at hk
      have := ih k hk
      omega
    · have hfalse :
          (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) = false := by
        cases h : (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) with
        | false => rfl
        | true => exact absurd h hany
      simp [hfalse, List.mem_cons] at hk
      rcases hk with rfl | hk
      · omega
      · have := ih k hk
        omega

lemma mem_queen_succ {k i : ℕ} (hk : k < i) :
    k ∈ queenIndices (i + 1) ↔ k ∈ queenIndices i := by
  rw [queen_step]
  by_cases hany : (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) = true
  · simp [hany]
  · have hfalse :
        (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) = false := by
      cases h : (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) with
      | false => rfl
      | true => exact absurd h hany
    have hite :
        (if (queenIndices i).any (fun t => attacks (spiralPoint t) (spiralPoint i)) then
          queenIndices i else i :: queenIndices i) = i :: queenIndices i := by
      simp [hfalse]
    rw [hite, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | h
      · omega
      · exact h
    · intro h
      exact Or.inr h

lemma queen_stable {k i : ℕ} (hk : k < i) :
    k ∈ queenIndices i ↔ k ∈ queenIndices (k + 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hk' : k < i
    · rw [mem_queen_succ hk', ih hk']
    · have heq : i = k := by omega
      simp [heq]

lemma placed_iff (i : ℕ) :
    i ∈ queenIndices (i + 1) ↔
      ∀ k, k ∈ queenIndices i → attacks (spiralPoint k) (spiralPoint i) = false := by
  rw [queen_step]
  by_cases hany : (queenIndices i).any (fun k => attacks (spiralPoint k) (spiralPoint i)) = true
  · simp [hany]
    constructor
    · intro hi
      have hlt := queen_lt i i hi
      omega
    · intro hall
      obtain ⟨k, hk, hatt⟩ :=
        (List.any_eq_true (p := fun k => attacks (spiralPoint k) (spiralPoint i))).mp hany
      have hf := hall k hk
      rw [hf] at hatt
      cases hatt
  · have hfalse :
        (queenIndices i).any (fun k => attacks (spiralPoint k) (spiralPoint i)) = false := by
      cases h : (queenIndices i).any (fun k => attacks (spiralPoint k) (spiralPoint i)) with
      | false => rfl
      | true => exact absurd h hany
    have hite :
        (if (queenIndices i).any (fun k => attacks (spiralPoint k) (spiralPoint i)) then
          queenIndices i else i :: queenIndices i) = i :: queenIndices i := by
      simp [hfalse]
    rw [hite, List.mem_cons]
    constructor
    · intro _
      intro k hk
      have hall := (List.any_eq_false (p := fun k => attacks (spiralPoint k) (spiralPoint i))).mp hfalse
      have hnot := hall k hk
      cases h : attacks (spiralPoint k) (spiralPoint i) with
      | false => rfl
      | true => exact absurd h hnot
    · intro _
      exact Or.inl rfl

lemma label_side_lt (m : ℕ) (hm : 0 < m) (s1 s2 : Fin 4) (hs : s1.val < s2.val) :
    queenLabel (row m) s1 < queenLabel (row m) s2 := by
  rw [label_index m hm s1, label_index m hm s2]
  have hy := y_pos m hm
  have hstep : (s1.val + 1) * (2 * Yn m) = s1.val * (2 * Yn m) + 2 * Yn m := by ring
  have hle : s1.val + 1 ≤ s2.val := by omega
  have hmul := Nat.mul_le_mul_right (2 * Yn m) hle
  omega

lemma label_row_lt (m1 m2 : ℕ) (hm1 : 0 < m1) (hlt : m1 < m2) (s1 s2 : Fin 4) :
    queenLabel (row m1) s1 < queenLabel (row m2) s2 := by
  have hY : Yn m1 < Yn m2 := by
    have hstep := Yn_step_ge m1
    have hmono := Yn_mono (show m1 + 1 ≤ m2 by omega)
    omega
  have h1 := queen_before_shell m1 (Yn m2) hm1 hY s1
  have hm2 : 0 < m2 := by omega
  have h2 : (2 * Yn m2 - 1) ^ 2 ≤ queenLabel (row m2) s2 := by
    rw [label_index m2 hm2 s2]
    omega
  exact lt_of_lt_of_le h1 h2

lemma label_lt_of_earlier (m s : Fin 4) (m1 m2 : ℕ)
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hlt : queenLabel (row m2) s < queenLabel (row m1) (m)) :
    m2 < m1 ∨ m2 = m1 ∧ s.val < m.val := by
  by_cases hltm : m2 < m1
  · exact Or.inl hltm
  · have hge : m1 ≤ m2 := by omega
    by_cases heq : m2 = m1
    · rw [heq] at hlt
      have hval : s.val < m.val := by
        by_contra h
        have hge' : m.val ≤ s.val := by omega
        by_cases heqv : m.val = s.val
        · have hsides : m = s := Fin.ext heqv
          rw [hsides] at hlt
          omega
        · have hltv : m.val < s.val := by omega
          have := label_side_lt m1 hm1 m s hltv
          omega
      exact Or.inr ⟨heq, hval⟩
    · have hgt : m1 < m2 := by omega
      have := label_row_lt m1 m2 hm1 hgt m s
      omega

lemma queen_south_inV (m : ℕ) (side : Fin 4) : inV m (queenAt m side).1 := by
  fin_cases side <;> simp [queenAt, inV]
  · exact ⟨m, le_rfl, Or.inl rfl⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inl rfl))⟩

lemma queen_east_inV (m : ℕ) (side : Fin 4) : inV m (queenAt m side).2 := by
  fin_cases side <;> simp [queenAt, inV]
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨m, le_rfl, Or.inl rfl⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inl rfl)⟩

lemma queen_sum_inD (m : ℕ) (side : Fin 4) :
    inD m ((queenAt m side).1 + (queenAt m side).2) := by
  fin_cases side <;> simp [queenAt, inD]
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inl (sum_cast m)))⟩
  · have h : -(Yn m : ℤ) + (Xn m : ℤ) = -(Mn m : ℤ) := by
      have := diff_cast m
      omega
    exact ⟨m, le_rfl, Or.inr (Or.inl h)⟩
  · have h : -(Xn m : ℤ) + -(Yn m : ℤ) = -(Pn m : ℤ) := by
      have := sum_cast m
      omega
    exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inr h))⟩
  · have h : (Yn m : ℤ) + -(Xn m : ℤ) = (Mn m : ℤ) := by
      have := diff_cast m
      omega
    exact ⟨m, le_rfl, Or.inl h⟩

lemma queen_diff_inD (m : ℕ) (side : Fin 4) :
    inD m ((queenAt m side).2 - (queenAt m side).1) := by
  fin_cases side <;> simp [queenAt, inD]
  · exact ⟨m, le_rfl, Or.inl (diff_cast m)⟩
  · exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inl (sum_cast m)))⟩
  · have h : -(Yn m : ℤ) + (Xn m : ℤ) = -(Mn m : ℤ) := by
      have := diff_cast m
      omega
    exact ⟨m, le_rfl, Or.inr (Or.inl h)⟩
  · have h : -(Xn m : ℤ) - (Yn m : ℤ) = -(Pn m : ℤ) := by
      have := sum_cast m
      omega
    exact ⟨m, le_rfl, Or.inr (Or.inr (Or.inr h))⟩

lemma share_old (m' m : ℕ) (hm : m' ≤ m - 1) (s1 s2 : Fin 4)
    (h : shareLine (queenAt m' s1) (queenAt m s2)) :
    attOld (m - 1) (queenAt m s2).1 (queenAt m s2).2 := by
  rcases h with h | h | h | h
  · exact Or.inl (inV_mono hm (by simpa [h] using queen_south_inV m' s1))
  · exact Or.inr (Or.inl (inV_mono hm (by simpa [h] using queen_east_inV m' s1)))
  · exact Or.inr (Or.inr (Or.inl (inD_mono hm (by simpa [h] using queen_sum_inD m' s1))))
  · exact Or.inr (Or.inr (Or.inr (inD_mono hm (by simpa [h] using queen_diff_inD m' s1))))

set_option maxHeartbeats 2000000 in
lemma no_mutual (m : ℕ) (hm : 0 < m) (s1 s2 : Fin 4) (hne : s1 ≠ s2) :
    attacks (queenAt m s1) (queenAt m s2) = false := by
  have hx := x_pos m hm
  have hy := y_gt_x m hm
  fin_cases s1 <;> fin_cases s2 <;> try contradiction
  case «0».«1» =>
    change attacks ((Xn m : ℤ), (Yn m : ℤ)) (-(Yn m : ℤ), (Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «0».«2» =>
    change attacks ((Xn m : ℤ), (Yn m : ℤ)) (-(Xn m : ℤ), -(Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «0».«3» =>
    change attacks ((Xn m : ℤ), (Yn m : ℤ)) ((Yn m : ℤ), -(Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «1».«0» =>
    change attacks (-(Yn m : ℤ), (Xn m : ℤ)) ((Xn m : ℤ), (Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «1».«2» =>
    change attacks (-(Yn m : ℤ), (Xn m : ℤ)) (-(Xn m : ℤ), -(Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «1».«3» =>
    change attacks (-(Yn m : ℤ), (Xn m : ℤ)) ((Yn m : ℤ), -(Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «2».«0» =>
    change attacks (-(Xn m : ℤ), -(Yn m : ℤ)) ((Xn m : ℤ), (Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «2».«1» =>
    change attacks (-(Xn m : ℤ), -(Yn m : ℤ)) (-(Yn m : ℤ), (Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «2».«3» =>
    change attacks (-(Xn m : ℤ), -(Yn m : ℤ)) ((Yn m : ℤ), -(Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «3».«0» =>
    change attacks ((Yn m : ℤ), -(Xn m : ℤ)) ((Xn m : ℤ), (Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «3».«1» =>
    change attacks ((Yn m : ℤ), -(Xn m : ℤ)) (-(Yn m : ℤ), (Xn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
  case «3».«2» =>
    change attacks ((Yn m : ℤ), -(Xn m : ℤ)) (-(Xn m : ℤ), -(Yn m : ℤ)) = false
    unfold attacks
    apply decide_eq_false
    intro h
    rcases h with h | h | h | h <;> omega
lemma safe_if_closed (i : ℕ) (hclosed : closedIdx i) :
    ∀ k, k < i → closedIdx k → attacks (spiralPoint k) (spiralPoint i) = false := by
  intro k hk hc
  rcases hclosed with rfl | ⟨n, side, rfl⟩
  · omega
  · have hm : 0 < n + 1 := by omega
    have hp := spiral_label (n + 1) hm side
    rcases hc with rfl | ⟨n', side', rfl⟩
    · rw [spiral_zero, hp]
      unfold attacks
      apply decide_eq_false
      intro hshare
      apply queen_not_old n side
      rcases hshare with h | h | h | h
      · exact Or.inl ⟨0, by omega, Or.inl (by simp [Xn_zero]; omega)⟩
      · exact Or.inr (Or.inl ⟨0, by omega, Or.inl (by simp [Xn_zero]; omega)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, Or.inl (by simp [Mn_zero]; omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, Or.inl (by simp [Mn_zero]; omega)⟩))
    · have hm' : 0 < n' + 1 := by omega
      have hcmp := label_lt_of_earlier side side' (n + 1) (n' + 1) hm hm' hk
      rcases hcmp with hlt | ⟨heq, hval⟩
      · have hfalse : attacks (spiralPoint (queenLabel (row (n' + 1)) side'))
            (spiralPoint (queenLabel (row (n + 1)) side)) ≠ true := by
          intro ht
          have hsh := (attacks_true _ _).mp ht
          rw [spiral_label (n' + 1) hm' side', hp] at hsh
          have hold := share_old (n' + 1) (n + 1) (by omega) side' side hsh
          exact queen_not_old n side hold
        cases h : attacks (spiralPoint (queenLabel (row (n' + 1)) side'))
            (spiralPoint (queenLabel (row (n + 1)) side)) with
        | false => rfl
        | true => exact absurd h hfalse
      · have hp' := spiral_label (n + 1) hm side'
        have hne : side' ≠ side := by
          intro h
          have : side'.val = side.val := by rw [h]
          omega
        rw [heq, hp, hp']
        exact no_mutual (n + 1) hm side' side hne

lemma attacked_if_open (i : ℕ) (hi : 0 < i) (hopen : ¬ closedIdx i) :
    ∃ k, k < i ∧ closedIdx k ∧ attacks (spiralPoint k) (spiralPoint i) = true := by
  obtain ⟨r, side, w, _hr, _hside, _hw, hrpos, hside_lt, hw_lt, hbase, hoff, hpoint⟩ :=
    decode i hi
  obtain ⟨m, hmpos, hbefore, hafter⟩ := shell_row r hrpos
  have hnm : m - 1 + 1 = m := by omega
  by_cases hgap : r < Yn m
  · have hatt0 : attOld (m - 1) (onShell r 0 w).1 (onShell r 0 w).2 :=
      side0_gap (m - 1) r w hbefore (by simpa [hnm] using hgap) hw_lt
    have hatt := (att_onShell (m - 1) r w side).mpr hatt0
    rw [← hpoint] at hatt
    obtain ⟨k, hk, hc, ha⟩ := att_witness (m - 1) (spiralPoint i).1 (spiralPoint i).2 r hbefore hatt
    refine ⟨k, ?_, hc, ?_⟩
    · exact lt_of_lt_of_le hk hbase
    · simpa using ha
  · have hrEq : r = Yn m := by omega
    let wq := Yn m - 1 - Xn m
    have hx := y_gt_x m hmpos
    by_cases hpre : w < wq
    · have hw' : w < Yn ((m - 1) + 1) - 1 - Xn ((m - 1) + 1) := by
        simpa [hnm, wq] using hpre
      have hatt0 := side0_pre (m - 1) w hw'
      have hattS : attOld (m - 1) (onShell r 0 w).1 (onShell r 0 w).2 := by
        simpa [hrEq, hnm] using hatt0
      have hatt := (att_onShell (m - 1) r w side).mpr hattS
      rw [← hpoint] at hatt
      obtain ⟨k, hk, hc, ha⟩ :=
        att_witness (m - 1) (spiralPoint i).1 (spiralPoint i).2 r hbefore hatt
      refine ⟨k, ?_, hc, ?_⟩
      · exact lt_of_lt_of_le hk hbase
      · simpa using ha
    · by_cases heq : w = wq
      · let sideF : Fin 4 := ⟨side, hside_lt⟩
        have hi_eq : i = queenLabel (row m) sideF := by
          have hrec : (2 * r - 1) ^ 2 + (i - (2 * r - 1) ^ 2) = i :=
            Nat.add_sub_of_le hbase
          rw [hoff] at hrec
          rw [← hrec, label_index m hmpos sideF, hrEq, heq]
        exact False.elim (hopen (Or.inr ⟨m - 1, sideF, by simpa [hnm] using hi_eq⟩))
      · have hgt : wq < w := by omega
        let sideF : Fin 4 := ⟨side, hside_lt⟩
        have hlab := label_index m hmpos sideF
        have hsplit : i = (2 * r - 1) ^ 2 + (side * (2 * r) + w) := by
          have hrec : (2 * r - 1) ^ 2 + (i - (2 * r - 1) ^ 2) = i :=
            Nat.add_sub_of_le hbase
          rw [hoff] at hrec
          exact hrec.symm
        have hi_gt : queenLabel (row m) sideF < i := by
          rw [hlab, hsplit, hrEq]
          exact Nat.add_lt_add_left
            (Nat.add_lt_add_left hgt (side * (2 * Yn m))) ((2 * Yn m - 1) ^ 2)
        refine ⟨queenLabel (row m) sideF, hi_gt, ?_, ?_⟩
        · exact Or.inr ⟨m - 1, sideF, by simp [hnm]⟩
        · have hsh := later_share m hmpos sideF w
          have hp := spiral_label m hmpos sideF
          have hsh' : shareLine (queenAt m sideF) (spiralPoint i) := by
            rw [hpoint, hrEq]
            exact (shareLine_comm _ _).mp hsh
          rw [← hp] at hsh'
          exact share_attacks _ _ hsh'

lemma greedy_iff (i : ℕ) :
    i ∈ queenIndices (i + 1) ↔ closedIdx i := by
  refine Nat.strongRecOn i ?_
  intro i ih
  rw [placed_iff]
  constructor
  · intro hall
    by_contra hopen
    have hi : 0 < i := by
      by_contra h0
      exact hopen (by
        have : i = 0 := by omega
        simp [this, closedIdx])
    obtain ⟨k, hk, hc, ha⟩ := attacked_if_open i hi hopen
    have hmem : k ∈ queenIndices i := by
      have hkq := (ih k hk).mpr hc
      exact (queen_stable hk).mpr hkq
    have hf := hall k hmem
    rw [hf] at ha
    cases ha
  · intro hclosed k hkmem
    have hk : k < i := queen_lt i k hkmem
    have hc : closedIdx k := by
      have hmem := (queen_stable hk).mp hkmem
      exact (ih k hk).mp hmem
    exact safe_if_closed i hclosed k hk hc

end A273059

theorem OMA.solution : type_of% @OMA.S_oeis_a273059.main := by
  constructor
  · intro i
    exact A273059.greedy_iff i
  · intro depth
    exact A273059.diff_rows depth
