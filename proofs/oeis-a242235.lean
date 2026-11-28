import OMAStatements.S_oeis_a242235
import Mathlib

namespace A242235P
open OMA.S_oeis_a242235 Finset

abbrev Valid {m : ℕ} (x : Fin m → Fin 5) : Prop := AllInWindows x ∧ NewInOrder x

theorem bound_aux {m : ℕ} (x : Fin m → Fin 5) (h : NewInOrder x) (n : ℕ) :
    ∀ i : Fin m, i.val = n → (x i).val ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    by_cases h0 : (x i).val = 0
    · omega
    · have hw : (⟨(x i).val - 1, by omega⟩ : Fin 5) < x i := by
        rw [Fin.lt_def]; simp only; omega
      obtain ⟨k, hk, hxk⟩ := h i _ hw
      rw [Fin.lt_def] at hk
      have h2 := ih k.val (by omega) k rfl
      rw [hxk] at h2
      simp only at h2
      omega

theorem bound {m : ℕ} (x : Fin m → Fin 5) (h : NewInOrder x) (i : Fin m) : (x i).val ≤ i.val :=
  bound_aux x h i.val i rfl

def cls5 (s : Fin 5 → Fin 5) : ℕ :=
  if s 0 = s 1 ∨ s 0 = s 2 ∨ s 0 = s 3 ∨ s 0 = s 4 then 1
  else if s 1 = s 2 ∨ s 1 = s 3 ∨ s 1 = s 4 then 2
  else if s 2 = s 3 ∨ s 2 = s 4 then 3
  else if s 3 = s 4 then 4 else 0

theorem cls5_lt (s : Fin 5 → Fin 5) : cls5 s < 5 := by
  unfold cls5; split_ifs <;> norm_num

def lastOK (s : Fin 5 → Fin 5) (c : Fin 5) : Prop := ∀ v : Fin 5, v = c ∨ ∃ i : Fin 5, s i = v
def cover (s : Fin 5 → Fin 5) : Prop := ∃ u : Fin 5, ∀ v : Fin 5, v = u ∨ ∃ i : Fin 5, s i = v
def shift (s : Fin 5 → Fin 5) (c : Fin 5) : Fin 5 → Fin 5 := ![s 1, s 2, s 3, s 4, c]

instance (s : Fin 5 → Fin 5) (c : Fin 5) : Decidable (lastOK s c) := by unfold lastOK; infer_instance
instance (s : Fin 5 → Fin 5) : Decidable (cover s) := by unfold cover; infer_instance

def Pq (a b c d e : Fin 5) : Prop := cover ![a, b, c, d, e] → ∀ t : Fin 5,
  (Finset.univ.filter (fun y => lastOK ![a, b, c, d, e] y ∧ cls5 (shift ![a, b, c, d, e] y) = t.val)).card
   = (if cls5 ![a, b, c, d, e] = 0 then 1 else 0) + (if cls5 ![a, b, c, d, e] = t.val + 1 then 1 else 0)

instance (a b c d e : Fin 5) : Decidable (Pq a b c d e) := by unfold Pq; infer_instance

set_option maxRecDepth 100000 in
theorem P0 : ∀ b c d e : Fin 5, Pq 0 b c d e := by decide +kernel
set_option maxRecDepth 100000 in
theorem P1 : ∀ b c d e : Fin 5, Pq 1 b c d e := by decide +kernel
set_option maxRecDepth 100000 in
theorem P2 : ∀ b c d e : Fin 5, Pq 2 b c d e := by decide +kernel
set_option maxRecDepth 100000 in
theorem P3 : ∀ b c d e : Fin 5, Pq 3 b c d e := by decide +kernel
set_option maxRecDepth 100000 in
theorem P4 : ∀ b c d e : Fin 5, Pq 4 b c d e := by decide +kernel

theorem Pall : ∀ a b c d e : Fin 5, Pq a b c d e := by
  intro a; fin_cases a
  exacts [P0, P1, P2, P3, P4]

def suf {k : ℕ} (x : Fin (k + 6) → Fin 5) : Fin 5 → Fin 5 := fun i => x ⟨k + 1 + i.val, by omega⟩

abbrev sn {n : ℕ} (x : Fin n → Fin 5) (c : Fin 5) : Fin (n + 1) → Fin 5 :=
  Fin.snoc (α := fun _ => Fin 5) x c

theorem snoc_lt {n : ℕ} (x : Fin n → Fin 5) (c : Fin 5) (j : Fin (n + 1)) (h : j.val < n) :
    sn x c j = x ⟨j.val, h⟩ := by
  rw [show sn x c j = sn x c (Fin.castSucc ⟨j.val, h⟩) from congrArg _ (Fin.ext rfl), sn,
    Fin.snoc_castSucc]

theorem snoc_eq {n : ℕ} (x : Fin n → Fin 5) (c : Fin 5) (j : Fin (n + 1)) (h : j.val = n) :
    sn x c j = c := by
  have : j = Fin.last n := Fin.ext h
  rw [this, sn, Fin.snoc_last]

theorem valid_snoc {k : ℕ} (x : Fin (k + 6) → Fin 5) (c : Fin 5) :
    Valid (sn x c) ↔ Valid x ∧ lastOK (suf x) c := by
  constructor
  · rintro ⟨hw, hn⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi v
      obtain ⟨j, h1, h2, h3⟩ := hw ⟨i.val, by omega⟩ (by simp only; omega) v
      have hj : j.val < k + 6 := by simp only at h2; omega
      refine ⟨⟨j.val, hj⟩, h1, h2, ?_⟩
      rw [snoc_lt x c j hj] at h3; exact h3
    · intro j w hw'
      obtain ⟨k', hk', hx⟩ := hn ⟨j.val, by omega⟩ w (by rw [snoc_lt x c _ j.isLt]; exact hw')
      rw [Fin.lt_def] at hk'
      have hk2 : k'.val < k + 6 := by simp only at hk'; omega
      refine ⟨⟨k'.val, hk2⟩, by rw [Fin.lt_def]; simp only at hk' ⊢; omega, ?_⟩
      rw [snoc_lt x c k' hk2] at hx; exact hx
    · intro v
      obtain ⟨j, h1, h2, h3⟩ := hw ⟨k + 1, by omega⟩ (by simp only; omega) v
      simp only at h1 h2
      by_cases hj : j.val < k + 6
      · right
        refine ⟨⟨j.val - (k + 1), by omega⟩, ?_⟩
        rw [snoc_lt x c j hj] at h3; rw [← h3]; simp only [suf]; congr 1; ext; simp only; omega
      · left; rw [snoc_eq x c j (by omega)] at h3; exact h3.symm
  · rintro ⟨⟨hw, hn⟩, hl⟩
    refine ⟨?_, ?_⟩
    · intro i hi v
      by_cases hi2 : i.val + 6 ≤ k + 6
      · obtain ⟨j, h1, h2, h3⟩ := hw ⟨i.val, by omega⟩ hi2 v
        refine ⟨Fin.castSucc j, h1, h2, ?_⟩
        rw [sn, Fin.snoc_castSucc]; exact h3
      · rcases hl v with h | ⟨idx, hidx⟩
        · refine ⟨Fin.last _, by simp only [Fin.val_last]; omega, by simp only [Fin.val_last]; omega, ?_⟩
          rw [sn, Fin.snoc_last]; exact h.symm
        · refine ⟨Fin.castSucc ⟨k + 1 + idx.val, by omega⟩, by simp only [Fin.val_castSucc]; omega,
            by simp only [Fin.val_castSucc]; omega, ?_⟩
          rw [sn, Fin.snoc_castSucc]; exact hidx
    · intro j w hw'
      by_cases hj : j.val < k + 6
      · rw [snoc_lt x c j hj] at hw'
        obtain ⟨k', hk', hx⟩ := hn _ w hw'
        refine ⟨Fin.castSucc k', ?_, ?_⟩
        · rw [Fin.lt_def] at hk' ⊢; simp only [Fin.val_castSucc] at hk' ⊢; exact hk'
        · rw [sn, Fin.snoc_castSucc]; exact hx
      · obtain ⟨j0, -, -, h3⟩ := hw ⟨0, by omega⟩ (by simp only; omega) w
        refine ⟨Fin.castSucc j0, ?_, ?_⟩
        · rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
        · rw [sn, Fin.snoc_castSucc]; exact h3

theorem suf_snoc {k : ℕ} (x : Fin (k + 6) → Fin 5) (c : Fin 5) :
    @suf (k + 1) (sn x c) = shift (suf x) c := by
  funext i
  fin_cases i
  · simp only [suf, shift]; rw [snoc_lt x c _ (by simp only; omega)]; rfl
  · simp only [suf, shift]; rw [snoc_lt x c _ (by simp only; omega)]; rfl
  · simp only [suf, shift]; rw [snoc_lt x c _ (by simp only; omega)]; rfl
  · simp only [suf, shift]; rw [snoc_lt x c _ (by simp only; omega)]; rfl
  · simp only [suf, shift]; rw [snoc_eq x c _ (by simp)]; rfl

theorem cover_of_valid {k : ℕ} (x : Fin (k + 6) → Fin 5) (hx : Valid x) : cover (suf x) := by
  refine ⟨x ⟨k, by omega⟩, fun v => ?_⟩
  obtain ⟨j, h1, h2, h3⟩ := hx.1 ⟨k, by omega⟩ (by simp only; omega) v
  simp only at h1 h2
  by_cases hj : j.val = k
  · left; rw [← h3]; congr 1; ext; simp only; omega
  · right
    refine ⟨⟨j.val - (k + 1), by omega⟩, ?_⟩
    rw [← h3]; simp only [suf]; congr 1; ext; simp only; omega

def N (k t : ℕ) : ℕ :=
  (univ.filter (fun x : Fin (k + 6) → Fin 5 => Valid x ∧ cls5 (suf x) = t)).card

theorem inner {k : ℕ} (x : Fin (k + 6) → Fin 5) (hx : Valid x) (t : ℕ) (ht : t < 5) :
    (univ.filter (fun c => lastOK (suf x) c ∧ cls5 (shift (suf x) c) = t)).card =
      (if cls5 (suf x) = 0 then 1 else 0) + (if cls5 (suf x) = t + 1 then 1 else 0) := by
  have hs : suf x = ![suf x 0, suf x 1, suf x 2, suf x 3, suf x 4] := by
    funext i; fin_cases i <;> rfl
  have hc := cover_of_valid x hx
  rw [hs] at hc ⊢
  exact Pall _ _ _ _ _ hc ⟨t, ht⟩

theorem step (k t : ℕ) (ht : t < 5) : N (k + 1) t = N k 0 + N k (t + 1) := by
  unfold N
  rw [card_filter, card_filter, card_filter]
  show (∑ x : Fin (k + 6 + 1) → Fin 5, if Valid x ∧ cls5 (@suf (k + 1) x) = t then 1 else 0) = _
  rw [← (Fin.snocEquiv (fun _ => Fin 5)).sum_comp, Fintype.sum_prod_type_right, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  show (∑ c : Fin 5, if Valid (sn x c) ∧ cls5 (@suf (k + 1) (sn x c)) = t then 1 else 0) = _
  rw [Finset.sum_congr rfl (g := fun c => if Valid x ∧ (lastOK (suf x) c ∧ cls5 (shift (suf x) c) = t)
      then 1 else 0) (fun c _ => by
    have h1 := valid_snoc x c
    have h2 := suf_snoc x c
    by_cases hh : Valid x ∧ (lastOK (suf x) c ∧ cls5 (shift (suf x) c) = t)
    · rw [if_pos hh, if_pos]
      exact ⟨h1.2 ⟨hh.1, hh.2.1⟩, by rw [h2]; exact hh.2.2⟩
    · rw [if_neg hh, if_neg]
      rintro ⟨hv, hc⟩
      rw [h2] at hc
      exact hh ⟨(h1.1 hv).1, (h1.1 hv).2, hc⟩)]
  by_cases hx : Valid x
  · simp only [show Valid x ↔ True from iff_true_intro hx, true_and]
    rw [← card_filter]
    exact inner x hx t ht
  · simp only [show Valid x ↔ False from iff_false_intro hx, false_and, if_false, sum_const_zero,
      add_zero]

theorem N5 (k : ℕ) : N k 5 = 0 := by
  unfold N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have := cls5_lt (suf x)
  omega

theorem a_eq (k : ℕ) : a (k + 1) = N k 0 + N k 1 + N k 2 + N k 3 + N k 4 := by
  unfold a N
  show (univ.filter (fun x : Fin (k + 6) → Fin 5 => Valid x)).card = _
  rw [card_eq_sum_card_fiberwise (f := fun x => cls5 (suf x)) (t := range 5)
    (fun x _ => mem_range.2 (cls5_lt _))]
  simp only [sum_range_succ, sum_range_zero, zero_add, filter_filter]

def L6 : List (Fin 6 → Fin 5) := [![0, 0, 1, 2, 3, 4], ![0, 1, 0, 2, 3, 4], ![0, 1, 1, 2, 3, 4],
  ![0, 1, 2, 0, 3, 4], ![0, 1, 2, 1, 3, 4], ![0, 1, 2, 2, 3, 4], ![0, 1, 2, 3, 0, 4],
  ![0, 1, 2, 3, 1, 4], ![0, 1, 2, 3, 2, 4], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 0],
  ![0, 1, 2, 3, 4, 1], ![0, 1, 2, 3, 4, 2], ![0, 1, 2, 3, 4, 3], ![0, 1, 2, 3, 4, 4]]

set_option maxRecDepth 100000 in
theorem enum6 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5, a0.val ≤ 0 → a1.val ≤ 1 → a2.val ≤ 2 → a3.val ≤ 3 →
    a4.val ≤ 4 → (AllInWindows ![a0, a1, a2, a3, a4, a5] ∧ NewInOrder ![a0, a1, a2, a3, a4, a5]) →
    ![a0, a1, a2, a3, a4, a5] ∈ L6 := by
  decide +kernel

theorem L6_valid : ∀ x ∈ L6, AllInWindows x ∧ NewInOrder x := by
  simp only [L6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem L6_nodup : L6.Nodup := by decide +kernel

theorem V6 : (univ.filter (fun x : Fin 6 → Fin 5 => Valid x)) = L6.toFinset := by
  ext x
  simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
  constructor
  · intro hx
    have hb := bound x hx.2
    have e : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by funext i; fin_cases i <;> rfl
    rw [e] at hx ⊢
    exact enum6 _ _ _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hx
  · exact L6_valid x

theorem N0 (t : ℕ) : N 0 t = (L6.filter (fun x => decide (cls5 (@suf 0 x) = t))).length := by
  unfold N
  show ((univ : Finset (Fin 6 → Fin 5)).filter (fun x => Valid x ∧ cls5 (@suf 0 x) = t)).card = _
  rw [← filter_filter, V6, ← List.toFinset_card_of_nodup (L6_nodup.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

theorem N00 : N 0 0 = 5 := by rw [N0]; decide +kernel
theorem N01 : N 0 1 = 4 := by rw [N0]; decide +kernel
theorem N02 : N 0 2 = 3 := by rw [N0]; decide +kernel
theorem N03 : N 0 3 = 2 := by rw [N0]; decide +kernel
theorem N04 : N 0 4 = 1 := by rw [N0]; decide +kernel

theorem rec_nat (j : ℕ) : a (j + 6) = a (j + 5) + a (j + 4) + a (j + 3) + a (j + 2) + a (j + 1) := by
  have a6 : a (j + 6) = _ := a_eq (j + 5)
  have a5 : a (j + 5) = _ := a_eq (j + 4)
  have a4 : a (j + 4) = _ := a_eq (j + 3)
  have a3 : a (j + 3) = _ := a_eq (j + 2)
  have a2 : a (j + 2) = _ := a_eq (j + 1)
  have a1 : a (j + 1) = _ := a_eq j
  have e : j + 0 = j := rfl
  have e00 : N (j + 1) 0 = N j 0 + N j 1 := step (j + 0) 0 (by norm_num)
  have e01 : N (j + 1) 1 = N j 0 + N j 2 := step (j + 0) 1 (by norm_num)
  have e02 : N (j + 1) 2 = N j 0 + N j 3 := step (j + 0) 2 (by norm_num)
  have e03 : N (j + 1) 3 = N j 0 + N j 4 := step (j + 0) 3 (by norm_num)
  have e04 : N (j + 1) 4 = N j 0 + N j 5 := step (j + 0) 4 (by norm_num)
  have z0 : N j 5 = 0 := N5 _
  have e10 : N (j + 2) 0 = N (j + 1) 0 + N (j + 1) 1 := step (j + 1) 0 (by norm_num)
  have e11 : N (j + 2) 1 = N (j + 1) 0 + N (j + 1) 2 := step (j + 1) 1 (by norm_num)
  have e12 : N (j + 2) 2 = N (j + 1) 0 + N (j + 1) 3 := step (j + 1) 2 (by norm_num)
  have e13 : N (j + 2) 3 = N (j + 1) 0 + N (j + 1) 4 := step (j + 1) 3 (by norm_num)
  have e14 : N (j + 2) 4 = N (j + 1) 0 + N (j + 1) 5 := step (j + 1) 4 (by norm_num)
  have z1 : N (j + 1) 5 = 0 := N5 _
  have e20 : N (j + 3) 0 = N (j + 2) 0 + N (j + 2) 1 := step (j + 2) 0 (by norm_num)
  have e21 : N (j + 3) 1 = N (j + 2) 0 + N (j + 2) 2 := step (j + 2) 1 (by norm_num)
  have e22 : N (j + 3) 2 = N (j + 2) 0 + N (j + 2) 3 := step (j + 2) 2 (by norm_num)
  have e23 : N (j + 3) 3 = N (j + 2) 0 + N (j + 2) 4 := step (j + 2) 3 (by norm_num)
  have e24 : N (j + 3) 4 = N (j + 2) 0 + N (j + 2) 5 := step (j + 2) 4 (by norm_num)
  have z2 : N (j + 2) 5 = 0 := N5 _
  have e30 : N (j + 4) 0 = N (j + 3) 0 + N (j + 3) 1 := step (j + 3) 0 (by norm_num)
  have e31 : N (j + 4) 1 = N (j + 3) 0 + N (j + 3) 2 := step (j + 3) 1 (by norm_num)
  have e32 : N (j + 4) 2 = N (j + 3) 0 + N (j + 3) 3 := step (j + 3) 2 (by norm_num)
  have e33 : N (j + 4) 3 = N (j + 3) 0 + N (j + 3) 4 := step (j + 3) 3 (by norm_num)
  have e34 : N (j + 4) 4 = N (j + 3) 0 + N (j + 3) 5 := step (j + 3) 4 (by norm_num)
  have z3 : N (j + 3) 5 = 0 := N5 _
  have e40 : N (j + 5) 0 = N (j + 4) 0 + N (j + 4) 1 := step (j + 4) 0 (by norm_num)
  have e41 : N (j + 5) 1 = N (j + 4) 0 + N (j + 4) 2 := step (j + 4) 1 (by norm_num)
  have e42 : N (j + 5) 2 = N (j + 4) 0 + N (j + 4) 3 := step (j + 4) 2 (by norm_num)
  have e43 : N (j + 5) 3 = N (j + 4) 0 + N (j + 4) 4 := step (j + 4) 3 (by norm_num)
  have e44 : N (j + 5) 4 = N (j + 4) 0 + N (j + 4) 5 := step (j + 4) 4 (by norm_num)
  have z4 : N (j + 4) 5 = 0 := N5 _
  omega

theorem base_gen (j : ℕ) (hj : j = 0) :
    a (j + 1) = 15 ∧ a (j + 2) = 35 ∧ a (j + 3) = 71 ∧ a (j + 4) = 139 ∧ a (j + 5) = 271 := by
  have h0 : N j 0 = 5 ∧ N j 1 = 4 ∧ N j 2 = 3 ∧ N j 3 = 2 ∧ N j 4 = 1 := by
    subst hj; exact ⟨N00, N01, N02, N03, N04⟩
  obtain ⟨h00, h01, h02, h03, h04⟩ := h0
  have a1 : a (j + 1) = _ := a_eq j
  have a2 : a (j + 2) = _ := a_eq (j + 1)
  have a3 : a (j + 3) = _ := a_eq (j + 2)
  have a4 : a (j + 4) = _ := a_eq (j + 3)
  have a5 : a (j + 5) = _ := a_eq (j + 4)
  have e00 : N (j + 1) 0 = N j 0 + N j 1 := step j 0 (by norm_num)
  have e01 : N (j + 1) 1 = N j 0 + N j 2 := step j 1 (by norm_num)
  have e02 : N (j + 1) 2 = N j 0 + N j 3 := step j 2 (by norm_num)
  have e03 : N (j + 1) 3 = N j 0 + N j 4 := step j 3 (by norm_num)
  have e04 : N (j + 1) 4 = N j 0 + N j 5 := step j 4 (by norm_num)
  have z0 : N j 5 = 0 := N5 _
  have e10 : N (j + 2) 0 = N (j + 1) 0 + N (j + 1) 1 := step (j + 1) 0 (by norm_num)
  have e11 : N (j + 2) 1 = N (j + 1) 0 + N (j + 1) 2 := step (j + 1) 1 (by norm_num)
  have e12 : N (j + 2) 2 = N (j + 1) 0 + N (j + 1) 3 := step (j + 1) 2 (by norm_num)
  have e13 : N (j + 2) 3 = N (j + 1) 0 + N (j + 1) 4 := step (j + 1) 3 (by norm_num)
  have e14 : N (j + 2) 4 = N (j + 1) 0 + N (j + 1) 5 := step (j + 1) 4 (by norm_num)
  have z1 : N (j + 1) 5 = 0 := N5 _
  have e20 : N (j + 3) 0 = N (j + 2) 0 + N (j + 2) 1 := step (j + 2) 0 (by norm_num)
  have e21 : N (j + 3) 1 = N (j + 2) 0 + N (j + 2) 2 := step (j + 2) 1 (by norm_num)
  have e22 : N (j + 3) 2 = N (j + 2) 0 + N (j + 2) 3 := step (j + 2) 2 (by norm_num)
  have e23 : N (j + 3) 3 = N (j + 2) 0 + N (j + 2) 4 := step (j + 2) 3 (by norm_num)
  have e24 : N (j + 3) 4 = N (j + 2) 0 + N (j + 2) 5 := step (j + 2) 4 (by norm_num)
  have z2 : N (j + 2) 5 = 0 := N5 _
  have e30 : N (j + 4) 0 = N (j + 3) 0 + N (j + 3) 1 := step (j + 3) 0 (by norm_num)
  have e31 : N (j + 4) 1 = N (j + 3) 0 + N (j + 3) 2 := step (j + 3) 1 (by norm_num)
  have e32 : N (j + 4) 2 = N (j + 3) 0 + N (j + 3) 3 := step (j + 3) 2 (by norm_num)
  have e33 : N (j + 4) 3 = N (j + 3) 0 + N (j + 3) 4 := step (j + 3) 3 (by norm_num)
  have e34 : N (j + 4) 4 = N (j + 3) 0 + N (j + 3) 5 := step (j + 3) 4 (by norm_num)
  have z3 : N (j + 3) 5 = 0 := N5 _
  omega

theorem base : a 1 = 15 ∧ a 2 = 35 ∧ a 3 = 71 ∧ a 4 = 139 ∧ a 5 = 271 := base_gen 0 rfl

end A242235P

open OMA.S_oeis_a242235 A242235P PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a242235.main := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := base
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    have e1 : j + 6 - 1 = j + 5 := by omega
    have e2 : j + 6 - 2 = j + 4 := by omega
    have e3 : j + 6 - 3 = j + 3 := by omega
    have e4 : j + 6 - 4 = j + 2 := by omega
    have e5 : j + 6 - 5 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5]
    exact_mod_cast rec_nat j
  · have hX : ∀ p : ℤ⟦X⟧, ∀ m, coeff m (p * X) = if 1 ≤ m then coeff (m - 1) p else 0 :=
      fun p m => by rw [← coeff_mul_X_pow' p 1 m, pow_one]
    have hR : (X * (15 + 20 * X + 21 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) : ℤ⟦X⟧) =
        C 15 * X ^ 1 + C 20 * X ^ 2 + C 21 * X ^ 3 + C 18 * X ^ 4 + C 11 * X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [hR]
    ext n
    simp only [mul_sub, mul_one, map_sub, map_add, coeff_mul_X_pow', hX, coeff_mk, coeff_C]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · simp
    · simp [b1]
    · simp [b1, b2]
    · simp [b1, b2, b3]
    · simp [b1, b2, b3, b4]
    · simp [b1, b2, b3, b4, b5]
    · have h := rec_nat n
      simp only [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by ring, show ¬ (n + 6 = 0) by omega,
        show 1 ≤ n + 6 by omega, show 2 ≤ n + 6 by omega, show 3 ≤ n + 6 by omega,
        show 4 ≤ n + 6 by omega, show 5 ≤ n + 6 by omega, show n + 6 - 1 = n + 5 by omega,
        show n + 6 - 2 = n + 4 by omega, show n + 6 - 3 = n + 3 by omega,
        show n + 6 - 4 = n + 2 by omega, show n + 6 - 5 = n + 1 by omega,
        show ¬ (n + 5 = 0) by omega, show ¬ (n + 4 = 0) by omega, show ¬ (n + 3 = 0) by omega,
        show ¬ (n + 2 = 0) by omega, show ¬ (n + 1 = 0) by omega, if_true,
        if_false]
      push_cast [h]
      ring
