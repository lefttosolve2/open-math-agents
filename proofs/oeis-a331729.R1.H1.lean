import OMAReductions.R_oeis_a331729_R1

-- Credit: @leo-cheung-itlger

open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

private def sumCount (l : List ℕ) (m : ℕ) : ℕ :=
  ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card

-- The comparison with sInf checks uniqueness at m and rejects the entire gap below m.
private theorem next_eq_first (l : List ℕ) (m : ℕ) (hm : l.headD 0 < m)
    (hu : sumCount l m = 1)
    (hgap : ∀ i : Fin (m - l.headD 0 - 1), sumCount l (l.headD 0 + 1 + i.val) ≠ 1) :
    next l = m := by
  change sInf {k : ℕ | l.headD 0 < k ∧ sumCount l k = 1} = m
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hu⟩
  · refine le_csInf ?_ ?_
    · exact ⟨m, hm, hu⟩
    · rintro k ⟨hk, hku⟩
      by_contra! hlt
      have hi : k - (l.headD 0 + 1) < m - l.headD 0 - 1 := by omega
      have he : l.headD 0 + 1 + (k - (l.headD 0 + 1)) = k := by omega
      apply hgap ⟨_, hi⟩
      change sumCount l (l.headD 0 + 1 + (k - (l.headD 0 + 1))) = 1
      rwa [he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  -- Check the Ulam prefix once, in order, using the finite gaps at each step.
  have t4 : terms 4 = [8, 6, 4, 3, 2, 1] := by
    change next (terms 3) :: terms 3 = _
    rw [terms3]
    exact congrArg (fun a => a :: [6, 4, 3, 2, 1])
      (next_eq_first _ 8 (by decide) (by decide) (by decide))
  have t5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 4) :: terms 4 = _
    rw [t4]
    exact congrArg (fun a => a :: [8, 6, 4, 3, 2, 1])
      (next_eq_first _ 11 (by decide) (by decide) (by decide))
  have t6 : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 5) :: terms 5 = _
    rw [t5]
    exact congrArg (fun a => a :: [11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 13 (by decide) (by decide) (by decide))
  have t7 : terms 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 6) :: terms 6 = _
    rw [t6]
    exact congrArg (fun a => a :: [13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 16 (by decide) (by decide) (by decide))
  have t8 : terms 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 7) :: terms 7 = _
    rw [t7]
    exact congrArg (fun a => a :: [16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 18 (by decide) (by decide) (by decide))
  have t9 : terms 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 8) :: terms 8 = _
    rw [t8]
    exact congrArg (fun a => a :: [18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 26 (by decide) (by decide) (by decide))
  have t10 : terms 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 9) :: terms 9 = _
    rw [t9]
    exact congrArg (fun a => a :: [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 28 (by decide) (by decide) (by decide))
  have t11 : terms 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 10) :: terms 10 = _
    rw [t10]
    exact congrArg (fun a => a :: [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 36 (by decide) (by decide) (by decide))
  have t12 : terms 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 11) :: terms 11 = _
    rw [t11]
    exact congrArg (fun a => a :: [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 38 (by decide) (by decide) (by decide))
  have t13 : terms 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 12) :: terms 12 = _
    rw [t12]
    exact congrArg (fun a => a :: [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 47 (by decide) (by decide) (by decide))
  have t14 : terms 14 = [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 13) :: terms 13 = _
    rw [t13]
    exact congrArg (fun a => a :: [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 48 (by decide) (by decide) (by decide))
  have t15 : terms 15 = [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 14) :: terms 14 = _
    rw [t14]
    exact congrArg (fun a => a :: [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 53 (by decide) (by decide) (by decide))
  have t16 : terms 16 = [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 15) :: terms 15 = _
    rw [t15]
    exact congrArg (fun a => a :: [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 57 (by decide) (by decide) (by decide))
  have t17 : terms 17 = [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 16) :: terms 16 = _
    rw [t16]
    exact congrArg (fun a => a :: [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 62 (by decide) (by decide) (by decide))
  have t18 : terms 18 = [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 17) :: terms 17 = _
    rw [t17]
    exact congrArg (fun a => a :: [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 69 (by decide) (by decide) (by decide))
  have t19 : terms 19 = [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 18) :: terms 18 = _
    rw [t18]
    exact congrArg (fun a => a :: [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 72 (by decide) (by decide) (by decide))
  have t20 : terms 20 = [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 19) :: terms 19 = _
    rw [t19]
    exact congrArg (fun a => a :: [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1])
      (next_eq_first _ 77 (by decide) (by decide) (by decide))
  have h7 : u 7 = 11 :=
    (u_head 5 11 8 _ t5 (by decide)).1
  have h8 : u 8 = 13 :=
    (u_head 6 13 11 _ t6 (by decide)).1
  have h9 : u 9 = 16 :=
    (u_head 7 16 13 _ t7 (by decide)).1
  have h10 : u 10 = 18 :=
    (u_head 8 18 16 _ t8 (by decide)).1
  have h11 : u 11 = 26 :=
    (u_head 9 26 18 _ t9 (by decide)).1
  have h12 : u 12 = 28 :=
    (u_head 10 28 26 _ t10 (by decide)).1
  have h13 : u 13 = 36 :=
    (u_head 11 36 28 _ t11 (by decide)).1
  have h14 : u 14 = 38 :=
    (u_head 12 38 36 _ t12 (by decide)).1
  have h15 : u 15 = 47 :=
    (u_head 13 47 38 _ t13 (by decide)).1
  have h16 : u 16 = 48 :=
    (u_head 14 48 47 _ t14 (by decide)).1
  have h17 : u 17 = 53 :=
    (u_head 15 53 48 _ t15 (by decide)).1
  have h18 : u 18 = 57 :=
    (u_head 16 57 53 _ t16 (by decide)).1
  have h19 : u 19 = 62 :=
    (u_head 17 62 57 _ t17 (by decide)).1
  have h20 : u 20 = 69 :=
    (u_head 18 69 62 _ t18 (by decide)).1
  have h21 : u 21 = 72 :=
    (u_head 19 72 69 _ t19 (by decide)).1
  have h22 : u 22 = 77 :=
    (u_head 20 77 72 _ t20 (by decide)).1
  intro n hlo hhi
  interval_cases n <;>
    norm_num [u_five, u_six, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
