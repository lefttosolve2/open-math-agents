-- Upstream: statements/mo-63324.lean (declaration OMA.S_mo_63324.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_63324
import Mathlib

open OMA.S_mo_63324

namespace SB63324

lemma ns (f : ℕ → ℕ) (m : ℕ) : natSum f m = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSum, ih, Finset.sum_range_succ]

lemma tri2 (e : ℕ) : tri e * 2 = e * (e + 1) := by
  unfold tri; exact Nat.div_mul_cancel (Nat.even_mul_succ_self e).two_dvd

lemma tri_ge (e : ℕ) : e ≤ tri e := by
  have := tri2 e; nlinarith

lemma tri_add (a b : ℕ) : tri a + tri b ≤ tri (a + b) := by
  have := tri2 a; have := tri2 b; have := tri2 (a + b); nlinarith

lemma tri_sum (m : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, tri (g i) ≤ tri (∑ i ∈ Finset.range m, g i) := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact le_trans (Nat.add_le_add_right ih _) (tri_add _ _)

lemma gauss (d : ℕ) : ∑ j ∈ Finset.range d, (j + 1) = tri d := by
  have h : (∑ j ∈ Finset.range d, (j + 1)) * 2 = d * (d + 1) := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have := tri2 d; omega

lemma colen (T : List ℕ) : hsColength T = ∑ j ∈ Finset.range T.length, hsGet T j := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    rw [hsColength, ih, List.length_cons, Finset.sum_range_succ']
    simp [hsGet]; ring

lemma get_out (T : List ℕ) (j : ℕ) (h : T.length ≤ j) : hsGet T j = 0 := by
  unfold hsGet; exact List.getD_eq_default _ _ h

lemma len_ge {T : List ℕ} {d : ℕ} (hv : ValidHS T d) : d ≤ T.length := by
  by_contra h
  have h1 := hv.2.1 (d - 1) (by have := hv.1; omega)
  rw [get_out T (d - 1) (by omega)] at h1
  omega

lemma tele {T : List ℕ} {d : ℕ} (hv : ValidHS T d) (m : ℕ) :
    (∑ k ∈ Finset.range m, hsJump T (d + k)) + hsGet T (d - 1 + m) = d := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hv
  induction m with
  | zero =>
    have := h2 (d - 1) (by omega)
    simp only [Finset.sum_range_zero, add_zero, zero_add]; rw [this]; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hj : hsJump T (d + m) = hsGet T (d - 1 + m) - hsGet T (d - 1 + (m + 1)) := by
      unfold hsJump
      rw [show d + m - 1 = d - 1 + m by omega, show d + m = d - 1 + (m + 1) by omega]
    have hle : hsGet T (d - 1 + (m + 1)) ≤ hsGet T (d - 1 + m) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have := h2 (d - 1) (by omega)
        rw [add_zero, this, show d - 1 + (0 + 1) = d by omega]
        exact h3
      · have := h4 (d - 1 + m) (by omega)
        rwa [show d - 1 + m + 1 = d - 1 + (m + 1) by omega] at this
    rw [hj]; omega

lemma jsum {T : List ℕ} {d : ℕ} (hv : ValidHS T d) :
    ∑ k ∈ Finset.range (T.length + 1 - d), hsJump T (d + k) = d := by
  have h := tele hv (T.length + 1 - d)
  have hl := len_ge hv
  have hd1 := hv.1
  rw [show d - 1 + (T.length + 1 - d) = T.length by omega, get_out T _ le_rfl] at h
  omega

lemma def_ge {T : List ℕ} {d : ℕ} (hv : ValidHS T d) : d ≤ hsDefect T d := by
  unfold hsDefect; rw [ns]
  calc d = _ := (jsum hv).symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => tri_ge _)

lemma def_le {T : List ℕ} {d : ℕ} (hv : ValidHS T d) : hsDefect T d ≤ tri d := by
  unfold hsDefect; rw [ns]
  have := tri_sum (T.length + 1 - d) (fun k => hsJump T (d + k))
  rwa [jsum hv] at this

lemma col_ge {T : List ℕ} {d : ℕ} (hv : ValidHS T d) : tri d ≤ hsColength T := by
  rw [colen, ← gauss]
  calc ∑ j ∈ Finset.range d, (j + 1) = ∑ j ∈ Finset.range d, hsGet T j :=
        Finset.sum_congr rfl (fun j hj => (hv.2.1 j (Finset.mem_range.1 hj)).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (len_ge hv))

lemma tri_two {d : ℕ} (h : 2 ≤ d) : 3 ≤ tri d := by
  have := tri2 d; nlinarith

lemma tri_three {d : ℕ} (h : 3 ≤ d) : 6 ≤ tri d := by
  have := tri2 d; nlinarith

lemma rep_get (k i : ℕ) : (List.replicate k 1).getD i 0 = if i < k then 1 else 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]
  · exact List.getD_eq_default _ _ (by simp; omega)

lemma bget (n i : ℕ) : hsGet (brianconSeq n) i =
    if i = 0 then 1 else if i = 1 then 2 else if i < n - 1 then 1 else 0 := by
  unfold hsGet brianconSeq
  rcases i with _ | _ | i
  · simp
  · simp
  · simp only [List.getD_cons_succ, rep_get]
    split_ifs <;> omega

lemma rep_col (k : ℕ) : hsColength (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, hsColength, ih]; omega

lemma bvalid (n : ℕ) (hn : 4 ≤ n) : ValidHS (brianconSeq n) 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [bget]; interval_cases j <;> simp
  · rw [bget]; split_ifs <;> omega
  · intro j hj
    rw [bget n (j + 1), bget n j, if_neg (show ¬ (j + 1 = 0) by omega),
      if_neg (show ¬ (j + 1 = 1) by omega), if_neg (show ¬ (j = 0) by omega),
      if_neg (show ¬ (j = 1) by omega)]
    by_cases h : j + 1 < n - 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]; exact Nat.zero_le _
  · intro x hx; simp [brianconSeq, List.mem_replicate] at hx; omega

lemma bdef (n : ℕ) (hn : 4 ≤ n) : hsDefect (brianconSeq n) 2 = 2 := by
  have hv := bvalid n hn
  have hj := jsum hv
  unfold hsDefect; rw [ns]
  have hk : ∀ k ∈ Finset.range ((brianconSeq n).length + 1 - 2),
      tri (hsJump (brianconSeq n) (2 + k)) = hsJump (brianconSeq n) (2 + k) := by
    intro k _
    have hle : hsJump (brianconSeq n) (2 + k) ≤ 1 := by
      unfold hsJump; simp only [bget]; split_ifs <;> omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h <;> rw [h] <;> rfl
  rw [Finset.sum_congr rfl hk, hj]

end SB63324

open SB63324 in
theorem OMA.solution : type_of% @OMA.S_mo_63324.main := by
  have P1 : ∀ (T : List Nat) (d : Nat), ValidHS T d →
      d ≤ hsDefect T d ∧ hsDefect T d ≤ hsColength T ∧
      hsDim T d ≤ hsColength T - 1 ∧ (hsDim T d = hsColength T - 1 ↔ d = 1) := by
    intro T d hv
    have a := def_ge hv; have b := def_le hv; have c := col_ge hv; have d1 := hv.1
    refine ⟨a, b.trans c, ?_, ?_⟩
    · unfold hsDim; omega
    · unfold hsDim
      constructor
      · intro h
        by_contra hd
        have := tri_two (show 2 ≤ d by omega)
        omega
      · intro h; subst h
        have : tri 1 = 1 := rfl
        omega
  refine ⟨P1, ?_, ?_, ?_, ?_⟩
  · intro T d hv h
    have c := col_ge hv
    by_contra hd
    have := tri_two (show 2 ≤ d by have := hv.1; omega)
    omega
  · refine ⟨?_, rfl, rfl, rfl, ?_⟩
    · refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
      · intro j hj; interval_cases j <;> rfl
      · rw [get_out [1, 2] 2 (by simp)]; omega
      · intro j hj; rw [get_out _ _ (by simp; omega), get_out _ _ (by simp; omega)]
      · intro x hx; simp at hx; omega
    · intro T d hv hd hc
      have c := col_ge hv
      have hd2 : d = 2 := by
        by_contra h; have := tri_three (show 3 ≤ d by omega); omega
      subst hd2
      have h0 := hv.2.1 0 (by norm_num)
      have h1 := hv.2.1 1 (by norm_num)
      have hl := len_ge hv
      match T, hv, hc, h0, h1, hl with
      | [a, b], _, _, h0, h1, _ =>
        simp [hsGet] at h0 h1; subst h0; subst h1
        exact ⟨rfl, rfl, rfl, rfl⟩
      | a :: b :: c :: r, hv, hc, h0, h1, _ =>
        simp [hsGet] at h0 h1
        have := hv.2.2.2.2 c (by simp)
        simp [hsColength] at hc
        omega
  · intro n hn
    have hv := bvalid n hn
    have hdf := bdef n hn
    have hcol : hsColength (brianconSeq n) = n := by
      unfold brianconSeq; simp only [hsColength, rep_col]; omega
    refine ⟨hv, hcol, ?_, ?_, ?_⟩
    · unfold hsDim; rw [hcol, hdf]
    · unfold hsCodim hsDim; rw [hcol, hdf]; omega
    · intro T d hv' hd hc
      have a := def_ge hv'; have b := def_le hv'; have c := col_ge hv'
      unfold hsCodim hsDim; omega
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro a a' b b' ha hb h
      unfold InStaircase at *; omega
    · intro a b; unfold InStaircase; omega
    · intro j
      unfold staircaseDegCount
      rw [ns, Finset.sum_range_succ, bget]
      have hz : ∑ x ∈ Finset.range j,
          (if (j - x = 0 ∧ x < n - 1) ∨ (x = 0 ∧ j - x = 1) then 1 else 0) =
          if j = 1 then 1 else 0 := by
        rcases Nat.lt_or_ge j 2 with h | h
        · interval_cases j
          · simp
          · rw [Finset.sum_range_one]; simp
        · rw [if_neg (by omega)]
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rw [Finset.mem_range] at hx
          rw [if_neg (by omega)]
      rw [hz]
      split_ifs <;> omega
