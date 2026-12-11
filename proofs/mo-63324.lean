import OMAStatements.S_mo_63324
import Mathlib

open OMA.S_mo_63324

namespace OMA.P_mo_63324

lemma tri_twice (a : Nat) : 2 * tri a = a * (a + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)

lemma tri_succ (a : Nat) : tri (a+1) = tri a + a + 1 := by
  nlinarith [tri_twice a, tri_twice (a+1)]

lemma ge_tri (a : Nat) : a ≤ tri a := by
  induction a with
  | zero => decide
  | succ a ih => rw [tri_succ]; omega

lemma tri_diff (a b : Nat) (h : b ≤ a) : tri (a-b) + tri b ≤ tri a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+c-b=c by omega]
  nlinarith [tri_twice c, tri_twice b, tri_twice (b+c), Nat.zero_le (b*c)]

lemma sum_congr (f g : Nat → Nat) (m : Nat) (h : ∀ k < m, f k = g k) :
    natSum f m = natSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSum, natSum, ih (fun k hk => h k (by omega)), h m (by omega)]

lemma jump_bounds (f : Nat → Nat) (m : Nat) (h : ∀ k < m, f (k+1) ≤ f k) :
    f 0 ≤ natSum (fun k => tri (f k - f (k+1))) m + f m ∧
    natSum (fun k => tri (f k - f (k+1))) m + tri (f m) ≤ tri (f 0) := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    obtain ⟨hl, hu⟩ := ih (fun k hk => h k (by omega))
    have hm := h m (by omega)
    have hl' := ge_tri (f m - f (m+1))
    have hu' := tri_diff (f m) (f (m+1)) hm
    simp only [natSum]
    omega

lemma jump_exact (f : Nat → Nat) (m : Nat)
    (h : ∀ k < m, f (k+1) ≤ f k ∧ f k - f (k+1) ≤ 1) :
    natSum (fun k => tri (f k - f (k+1))) m + f m = f 0 := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    have hi := ih (fun k hk => h k (by omega))
    obtain ⟨h1,h2⟩ := h m (by omega)
    have ht : tri (f m - f (m+1)) = f m - f (m+1) := by
      interval_cases (f m - f (m+1)) <;> decide
    simp only [natSum, ht]; omega

lemma prefix_bound (T : List Nat) (m a : Nat) (ha : 0 < a)
    (h : ∀ j < m, hsGet T j = a+j) : tri (a+m-1) ≤ hsColength T + tri (a-1) := by
  induction m generalizing T a with
  | zero => simp
  | succ m ih =>
    cases T with
    | nil => have hz := h 0 (by omega); simp [hsGet] at hz; omega
    | cons x xs =>
      have hx : x = a := by simpa [hsGet] using h 0 (by omega)
      have htail : ∀ j < m, hsGet xs j = (a+1)+j := by
        intro j hj
        have hj' := h (j+1) (by omega)
        simp only [hsGet, List.getD_cons_succ] at hj' ⊢
        omega
      have hh := ih xs (a+1) (by omega) htail
      have ht := tri_succ (a-1)
      have ha' : a-1+1=a := by omega
      rw [ha'] at ht
      have he : a+1+m-1 = a+(m+1)-1 := by omega
      rw [he] at hh
      simp only [hsColength, hx]
      have he' : a+1-1=a := by omega
      rw [he'] at hh
      omega

lemma valid_start {T : List Nat} {d : Nat} (h : ValidHS T d) :
    d ≤ T.length ∧ hsGet T (d-1) = d ∧ tri d ≤ hsColength T := by
  obtain ⟨hd,hpre,_,_,_⟩ := h
  have hlen : d ≤ T.length := by
    by_contra hc
    have hh := hpre T.length (by omega)
    rw [hsGet, List.getD_eq_default T 0 (Nat.le_refl _)] at hh
    omega
  have hs := hpre (d-1) (by omega)
  have hp := prefix_bound T d 1 (by omega) (fun j hj => by rw [hpre j hj]; omega)
  simp only [Nat.add_zero, Nat.reduceSub, Nat.zero_add] at hp
  have ht : 1+d-1=d := by omega
  rw [ht] at hp
  have hzero : tri 0 = 0 := rfl
  rw [hzero, Nat.add_zero] at hp
  exact ⟨hlen, by omega, hp⟩

lemma defect_form {T : List Nat} {d : Nat} (hd : 1 ≤ d) :
    hsDefect T d = natSum (fun k => tri (hsGet T (d-1+k) - hsGet T (d-1+(k+1))))
      (T.length+1-d) := by
  unfold hsDefect
  apply sum_congr
  intro k hk
  simp only [hsJump]
  rw [show d+k-1=d-1+k by omega, show d+k=d-1+(k+1) by omega]

lemma valid_mono {T : List Nat} {d : Nat} (h : ValidHS T d) (k : Nat) :
    hsGet T (d-1+(k+1)) ≤ hsGet T (d-1+k) := by
  have hs := (valid_start h).2.1
  obtain ⟨hd,_,hfirst,hmono,_⟩ := h
  cases k with
  | zero => rw [show d-1+(0+1)=d by omega, Nat.add_zero, hs]; exact hfirst
  | succ k => rw [show d-1+(k+1+1)=(d-1+(k+1))+1 by omega]; exact hmono _ (by omega)

lemma bounds {T : List Nat} {d : Nat} (h : ValidHS T d) :
    d ≤ hsDefect T d ∧ hsDefect T d ≤ tri d ∧ tri d ≤ hsColength T := by
  obtain ⟨hlen,hstart,htri⟩ := valid_start h
  have hd := h.1
  have he : hsGet T (d-1+(T.length+1-d)) = 0 := by
    rw [show d-1+(T.length+1-d)=T.length by omega, hsGet, List.getD_eq_default T 0 (Nat.le_refl _)]
  have hh := jump_bounds (fun k => hsGet T (d-1+k)) (T.length+1-d) (fun k _ => valid_mono h k)
  rw [Nat.add_zero, hstart, he] at hh
  rw [defect_form hd]
  have hz : tri 0 = 0 := rfl
  rw [hz] at hh
  omega

lemma seq_get (n j : Nat) (hn : 4 ≤ n) : hsGet (brianconSeq n) j =
    if j=0 then 1 else if j=1 then 2 else if j<n-1 then 1 else 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [hsGet, brianconSeq, List.getD_cons_succ, Nat.succ_ne_zero, if_false]
      have hne : j+1+1 ≠ 1 := by omega
      split <;> rename_i h
      · omega
      · split <;> rename_i h'
        · apply List.getD_replicate; omega
        · apply List.getD_eq_default; simp; omega

lemma seq_len (n : Nat) (hn : 4 ≤ n) : (brianconSeq n).length = n-1 := by
  simp [brianconSeq]; omega

lemma seq_valid (n : Nat) (hn : 4 ≤ n) : ValidHS (brianconSeq n) 2 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj; interval_cases j <;> rfl
  · rw [seq_get n 2 hn]; simp; split <;> omega
  · intro j hj
    rw [seq_get n j hn, seq_get n (j+1) hn]
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j+1 ≠ 0 by omega,
      show j+1 ≠ 1 by omega, if_false]
    by_cases hlt : j+1 < n-1
    · simp [hlt, show j < n-1 by omega]
    · simp [hlt]
  · intro x hx; simp [brianconSeq] at hx; grind

lemma colrep (m : Nat) : hsColength (List.replicate m 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, hsColength, ih]; omega

lemma seq_col (n : Nat) (hn : 4 ≤ n) : hsColength (brianconSeq n) = n := by
  simp [brianconSeq, hsColength, colrep]; omega

lemma seq_def (n : Nat) (hn : 4 ≤ n) : hsDefect (brianconSeq n) 2 = 2 := by
  rw [defect_form (by omega : 1 ≤ 2)]
  rw [seq_len n hn]
  have hh := jump_exact (fun k => hsGet (brianconSeq n) (2-1+k)) (n-1+1-2) (by
    intro k hk
    simp only [seq_get n _ hn]
    split_ifs <;> omega)
  have hfirst : hsGet (brianconSeq n) (2-1+0) = 2 := rfl
  have hlast : hsGet (brianconSeq n) (2-1+(n-1+1-2)) = 0 := by
    rw [seq_get n _ hn]
    split_ifs <;> omega
  rw [hfirst, hlast, Nat.add_zero] at hh
  exact hh

lemma zero_sum (m : Nat) : natSum (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natSum, ih]

lemma staircase_count (n j : Nat) (hn : 4 ≤ n) : staircaseDegCount n j = hsGet (brianconSeq n) j := by
  rw [seq_get n j hn]
  by_cases h0 : j=0
  · subst j; simp [staircaseDegCount, natSum, show 0 < n-1 by omega, show 1 < n-1 by omega]
  by_cases h1 : j=1
  · subst j; simp [staircaseDegCount, natSum, show 0 < n-1 by omega, show 1 < n-1 by omega]
  have hsum : natSum (fun a => if (j-a=0 ∧ a<n-1) ∨ (a=0 ∧ j-a=1) then 1 else 0) j = 0 := by
    rw [sum_congr _ (fun _ => 0) j (by intro k hk; split <;> omega)]
    exact zero_sum j
  simp [staircaseDegCount, natSum, hsum, h0, h1]

lemma unique_three (T : List Nat) (d : Nat) (h : ValidHS T d) (hd : 2 ≤ d)
    (hc : hsColength T = 3) : T = [1,2] ∧ d=2 := by
  have ⟨_,_,ht⟩ := bounds h
  have h2 : d=2 := by
    have ht' := tri_succ (d-1)
    rw [show d-1+1=d by omega] at ht'
    have hg := ge_tri (d-1)
    omega
  have h0 := h.2.1 0 (by omega)
  have h1 := h.2.1 1 (by omega)
  cases T with
  | nil => simp [hsGet] at h0
  | cons x xs =>
    cases xs with
    | nil => simp [hsGet] at h1
    | cons y ys =>
      simp [hsGet] at h0 h1
      simp [hsColength, h0, h1] at hc
      cases ys with
      | nil => simp [h0,h1,h2]
      | cons z zs =>
        have hz := h.2.2.2.2 z (by simp)
        simp [hsColength] at hc; omega

lemma base_valid : ValidHS [1,2] 2 := by
  refine ⟨by omega, ?_, by decide, ?_, by simp⟩
  · intro j hj; interval_cases j <;> rfl
  · intro j hj
    have hd1 : hsGet [1,2] j = 0 := List.getD_eq_default _ _ (by simp; omega)
    have hd2 : hsGet [1,2] (j+1) = 0 := List.getD_eq_default _ _ (by simp; omega)
    rw [hd1,hd2]

end OMA.P_mo_63324

open OMA.P_mo_63324

theorem OMA.solution : type_of% @OMA.S_mo_63324.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T d h
    obtain ⟨hl,hu,hc⟩ := bounds h
    have hd := h.1
    refine ⟨hl, by omega, ?_, ?_⟩
    · unfold hsDim; omega
    · unfold hsDim; constructor
      · intro he; omega
      · intro he; subst d; have ht : tri 1 = 1 := rfl; omega
  · intro T d h hc
    have ⟨_,_,ht⟩ := bounds h
    have h1 := h.1
    have hh := tri_succ (d-1)
    rw [show d-1+1=d by omega] at hh
    have hg := ge_tri (d-1)
    omega
  · refine ⟨base_valid, by decide, by decide, by decide, ?_⟩
    intro T d h hd hc
    obtain ⟨rfl,rfl⟩ := unique_three T d h hd hc
    decide
  · intro n hn
    have hc := seq_col n hn
    have hf := seq_def n hn
    refine ⟨seq_valid n hn,hc,?_,?_,?_⟩
    · simp [hsDim,hc,hf]
    · simp [hsCodim,hsDim,hc,hf]; omega
    · intro T d h hd hc'
      have ⟨hl,hu,ht⟩ := bounds h
      unfold hsCodim hsDim; omega
  · intro n hn
    refine ⟨?_, ?_, fun j => staircase_count n j hn⟩
    · intro a a' b b' ha hb h; simp [InStaircase] at h ⊢; omega
    · intro a b; simp [InStaircase]; omega
