import OMAReductions.R_oeis_a232443_R1

-- Credit: @dogaozden

theorem OMA.PiA232443.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.PiA232443.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.PiA232443.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.PiA232443.pc1 : Nat.primeCounting 1 = 0 := OMA.PiA232443.sN 0 1 0 rfl (by norm_num) OMA.PiA232443.pc0
theorem OMA.PiA232443.pc2 : Nat.primeCounting 2 = 1 := OMA.PiA232443.sP 1 2 0 rfl (by norm_num) OMA.PiA232443.pc1
theorem OMA.PiA232443.pc3 : Nat.primeCounting 3 = 2 := OMA.PiA232443.sP 2 3 1 rfl (by norm_num) OMA.PiA232443.pc2
theorem OMA.PiA232443.pc4 : Nat.primeCounting 4 = 2 := OMA.PiA232443.sN 3 4 2 rfl (by norm_num) OMA.PiA232443.pc3
theorem OMA.PiA232443.pc5 : Nat.primeCounting 5 = 3 := OMA.PiA232443.sP 4 5 2 rfl (by norm_num) OMA.PiA232443.pc4
theorem OMA.PiA232443.pc6 : Nat.primeCounting 6 = 3 := OMA.PiA232443.sN 5 6 3 rfl (by norm_num) OMA.PiA232443.pc5
theorem OMA.PiA232443.pc7 : Nat.primeCounting 7 = 4 := OMA.PiA232443.sP 6 7 3 rfl (by norm_num) OMA.PiA232443.pc6
theorem OMA.PiA232443.pc8 : Nat.primeCounting 8 = 4 := OMA.PiA232443.sN 7 8 4 rfl (by norm_num) OMA.PiA232443.pc7
theorem OMA.PiA232443.pc9 : Nat.primeCounting 9 = 4 := OMA.PiA232443.sN 8 9 4 rfl (by norm_num) OMA.PiA232443.pc8
theorem OMA.PiA232443.pc10 : Nat.primeCounting 10 = 4 := OMA.PiA232443.sN 9 10 4 rfl (by norm_num) OMA.PiA232443.pc9
theorem OMA.PiA232443.pc11 : Nat.primeCounting 11 = 5 := OMA.PiA232443.sP 10 11 4 rfl (by norm_num) OMA.PiA232443.pc10
theorem OMA.PiA232443.pc12 : Nat.primeCounting 12 = 5 := OMA.PiA232443.sN 11 12 5 rfl (by norm_num) OMA.PiA232443.pc11
theorem OMA.PiA232443.pc13 : Nat.primeCounting 13 = 6 := OMA.PiA232443.sP 12 13 5 rfl (by norm_num) OMA.PiA232443.pc12
theorem OMA.PiA232443.pc14 : Nat.primeCounting 14 = 6 := OMA.PiA232443.sN 13 14 6 rfl (by norm_num) OMA.PiA232443.pc13
theorem OMA.PiA232443.pc15 : Nat.primeCounting 15 = 6 := OMA.PiA232443.sN 14 15 6 rfl (by norm_num) OMA.PiA232443.pc14
theorem OMA.PiA232443.pc16 : Nat.primeCounting 16 = 6 := OMA.PiA232443.sN 15 16 6 rfl (by norm_num) OMA.PiA232443.pc15
theorem OMA.PiA232443.pc17 : Nat.primeCounting 17 = 7 := OMA.PiA232443.sP 16 17 6 rfl (by norm_num) OMA.PiA232443.pc16
theorem OMA.PiA232443.pc18 : Nat.primeCounting 18 = 7 := OMA.PiA232443.sN 17 18 7 rfl (by norm_num) OMA.PiA232443.pc17
theorem OMA.PiA232443.pc19 : Nat.primeCounting 19 = 8 := OMA.PiA232443.sP 18 19 7 rfl (by norm_num) OMA.PiA232443.pc18
theorem OMA.PiA232443.pc20 : Nat.primeCounting 20 = 8 := OMA.PiA232443.sN 19 20 8 rfl (by norm_num) OMA.PiA232443.pc19
theorem OMA.PiA232443.pc21 : Nat.primeCounting 21 = 8 := OMA.PiA232443.sN 20 21 8 rfl (by norm_num) OMA.PiA232443.pc20
theorem OMA.PiA232443.pc22 : Nat.primeCounting 22 = 8 := OMA.PiA232443.sN 21 22 8 rfl (by norm_num) OMA.PiA232443.pc21
theorem OMA.PiA232443.pc23 : Nat.primeCounting 23 = 9 := OMA.PiA232443.sP 22 23 8 rfl (by norm_num) OMA.PiA232443.pc22
theorem OMA.PiA232443.pc24 : Nat.primeCounting 24 = 9 := OMA.PiA232443.sN 23 24 9 rfl (by norm_num) OMA.PiA232443.pc23
theorem OMA.PiA232443.pc25 : Nat.primeCounting 25 = 9 := OMA.PiA232443.sN 24 25 9 rfl (by norm_num) OMA.PiA232443.pc24
theorem OMA.PiA232443.pc26 : Nat.primeCounting 26 = 9 := OMA.PiA232443.sN 25 26 9 rfl (by norm_num) OMA.PiA232443.pc25
theorem OMA.PiA232443.pc27 : Nat.primeCounting 27 = 9 := OMA.PiA232443.sN 26 27 9 rfl (by norm_num) OMA.PiA232443.pc26
theorem OMA.PiA232443.pc28 : Nat.primeCounting 28 = 9 := OMA.PiA232443.sN 27 28 9 rfl (by norm_num) OMA.PiA232443.pc27
theorem OMA.PiA232443.pc29 : Nat.primeCounting 29 = 10 := OMA.PiA232443.sP 28 29 9 rfl (by norm_num) OMA.PiA232443.pc28
theorem OMA.PiA232443.pc30 : Nat.primeCounting 30 = 10 := OMA.PiA232443.sN 29 30 10 rfl (by norm_num) OMA.PiA232443.pc29
theorem OMA.PiA232443.pc31 : Nat.primeCounting 31 = 11 := OMA.PiA232443.sP 30 31 10 rfl (by norm_num) OMA.PiA232443.pc30
theorem OMA.PiA232443.pc32 : Nat.primeCounting 32 = 11 := OMA.PiA232443.sN 31 32 11 rfl (by norm_num) OMA.PiA232443.pc31
theorem OMA.PiA232443.pc33 : Nat.primeCounting 33 = 11 := OMA.PiA232443.sN 32 33 11 rfl (by norm_num) OMA.PiA232443.pc32
theorem OMA.PiA232443.pc34 : Nat.primeCounting 34 = 11 := OMA.PiA232443.sN 33 34 11 rfl (by norm_num) OMA.PiA232443.pc33
theorem OMA.PiA232443.pc35 : Nat.primeCounting 35 = 11 := OMA.PiA232443.sN 34 35 11 rfl (by norm_num) OMA.PiA232443.pc34
theorem OMA.PiA232443.pc36 : Nat.primeCounting 36 = 11 := OMA.PiA232443.sN 35 36 11 rfl (by norm_num) OMA.PiA232443.pc35
theorem OMA.PiA232443.pc37 : Nat.primeCounting 37 = 12 := OMA.PiA232443.sP 36 37 11 rfl (by norm_num) OMA.PiA232443.pc36
theorem OMA.PiA232443.pc38 : Nat.primeCounting 38 = 12 := OMA.PiA232443.sN 37 38 12 rfl (by norm_num) OMA.PiA232443.pc37
theorem OMA.PiA232443.pc39 : Nat.primeCounting 39 = 12 := OMA.PiA232443.sN 38 39 12 rfl (by norm_num) OMA.PiA232443.pc38
theorem OMA.PiA232443.pc40 : Nat.primeCounting 40 = 12 := OMA.PiA232443.sN 39 40 12 rfl (by norm_num) OMA.PiA232443.pc39
theorem OMA.PiA232443.pc41 : Nat.primeCounting 41 = 13 := OMA.PiA232443.sP 40 41 12 rfl (by norm_num) OMA.PiA232443.pc40
theorem OMA.PiA232443.pc42 : Nat.primeCounting 42 = 13 := OMA.PiA232443.sN 41 42 13 rfl (by norm_num) OMA.PiA232443.pc41
theorem OMA.PiA232443.pc43 : Nat.primeCounting 43 = 14 := OMA.PiA232443.sP 42 43 13 rfl (by norm_num) OMA.PiA232443.pc42
theorem OMA.PiA232443.pc44 : Nat.primeCounting 44 = 14 := OMA.PiA232443.sN 43 44 14 rfl (by norm_num) OMA.PiA232443.pc43
theorem OMA.PiA232443.pc45 : Nat.primeCounting 45 = 14 := OMA.PiA232443.sN 44 45 14 rfl (by norm_num) OMA.PiA232443.pc44
theorem OMA.PiA232443.pc46 : Nat.primeCounting 46 = 14 := OMA.PiA232443.sN 45 46 14 rfl (by norm_num) OMA.PiA232443.pc45
theorem OMA.PiA232443.pc47 : Nat.primeCounting 47 = 15 := OMA.PiA232443.sP 46 47 14 rfl (by norm_num) OMA.PiA232443.pc46
theorem OMA.PiA232443.pc48 : Nat.primeCounting 48 = 15 := OMA.PiA232443.sN 47 48 15 rfl (by norm_num) OMA.PiA232443.pc47
theorem OMA.PiA232443.pc49 : Nat.primeCounting 49 = 15 := OMA.PiA232443.sN 48 49 15 rfl (by norm_num) OMA.PiA232443.pc48
theorem OMA.PiA232443.pc50 : Nat.primeCounting 50 = 15 := OMA.PiA232443.sN 49 50 15 rfl (by norm_num) OMA.PiA232443.pc49
theorem OMA.PiA232443.pc51 : Nat.primeCounting 51 = 15 := OMA.PiA232443.sN 50 51 15 rfl (by norm_num) OMA.PiA232443.pc50
theorem OMA.PiA232443.pc52 : Nat.primeCounting 52 = 15 := OMA.PiA232443.sN 51 52 15 rfl (by norm_num) OMA.PiA232443.pc51
theorem OMA.PiA232443.pc53 : Nat.primeCounting 53 = 16 := OMA.PiA232443.sP 52 53 15 rfl (by norm_num) OMA.PiA232443.pc52
theorem OMA.PiA232443.pc54 : Nat.primeCounting 54 = 16 := OMA.PiA232443.sN 53 54 16 rfl (by norm_num) OMA.PiA232443.pc53
theorem OMA.PiA232443.pc55 : Nat.primeCounting 55 = 16 := OMA.PiA232443.sN 54 55 16 rfl (by norm_num) OMA.PiA232443.pc54
theorem OMA.PiA232443.pc56 : Nat.primeCounting 56 = 16 := OMA.PiA232443.sN 55 56 16 rfl (by norm_num) OMA.PiA232443.pc55
theorem OMA.PiA232443.pc57 : Nat.primeCounting 57 = 16 := OMA.PiA232443.sN 56 57 16 rfl (by norm_num) OMA.PiA232443.pc56
theorem OMA.PiA232443.pc58 : Nat.primeCounting 58 = 16 := OMA.PiA232443.sN 57 58 16 rfl (by norm_num) OMA.PiA232443.pc57
theorem OMA.PiA232443.pc59 : Nat.primeCounting 59 = 17 := OMA.PiA232443.sP 58 59 16 rfl (by norm_num) OMA.PiA232443.pc58
theorem OMA.PiA232443.pc60 : Nat.primeCounting 60 = 17 := OMA.PiA232443.sN 59 60 17 rfl (by norm_num) OMA.PiA232443.pc59
theorem OMA.PiA232443.pc61 : Nat.primeCounting 61 = 18 := OMA.PiA232443.sP 60 61 17 rfl (by norm_num) OMA.PiA232443.pc60
theorem OMA.PiA232443.pc62 : Nat.primeCounting 62 = 18 := OMA.PiA232443.sN 61 62 18 rfl (by norm_num) OMA.PiA232443.pc61
theorem OMA.PiA232443.pc63 : Nat.primeCounting 63 = 18 := OMA.PiA232443.sN 62 63 18 rfl (by norm_num) OMA.PiA232443.pc62
theorem OMA.PiA232443.pc64 : Nat.primeCounting 64 = 18 := OMA.PiA232443.sN 63 64 18 rfl (by norm_num) OMA.PiA232443.pc63
theorem OMA.PiA232443.pc65 : Nat.primeCounting 65 = 18 := OMA.PiA232443.sN 64 65 18 rfl (by norm_num) OMA.PiA232443.pc64
theorem OMA.PiA232443.pc66 : Nat.primeCounting 66 = 18 := OMA.PiA232443.sN 65 66 18 rfl (by norm_num) OMA.PiA232443.pc65
theorem OMA.PiA232443.pc67 : Nat.primeCounting 67 = 19 := OMA.PiA232443.sP 66 67 18 rfl (by norm_num) OMA.PiA232443.pc66
theorem OMA.PiA232443.pc68 : Nat.primeCounting 68 = 19 := OMA.PiA232443.sN 67 68 19 rfl (by norm_num) OMA.PiA232443.pc67
theorem OMA.PiA232443.pc69 : Nat.primeCounting 69 = 19 := OMA.PiA232443.sN 68 69 19 rfl (by norm_num) OMA.PiA232443.pc68
theorem OMA.PiA232443.pc70 : Nat.primeCounting 70 = 19 := OMA.PiA232443.sN 69 70 19 rfl (by norm_num) OMA.PiA232443.pc69
theorem OMA.PiA232443.pc71 : Nat.primeCounting 71 = 20 := OMA.PiA232443.sP 70 71 19 rfl (by norm_num) OMA.PiA232443.pc70
theorem OMA.PiA232443.pc72 : Nat.primeCounting 72 = 20 := OMA.PiA232443.sN 71 72 20 rfl (by norm_num) OMA.PiA232443.pc71
theorem OMA.PiA232443.pc73 : Nat.primeCounting 73 = 21 := OMA.PiA232443.sP 72 73 20 rfl (by norm_num) OMA.PiA232443.pc72
theorem OMA.PiA232443.pc74 : Nat.primeCounting 74 = 21 := OMA.PiA232443.sN 73 74 21 rfl (by norm_num) OMA.PiA232443.pc73
theorem OMA.PiA232443.pc75 : Nat.primeCounting 75 = 21 := OMA.PiA232443.sN 74 75 21 rfl (by norm_num) OMA.PiA232443.pc74
theorem OMA.PiA232443.pc76 : Nat.primeCounting 76 = 21 := OMA.PiA232443.sN 75 76 21 rfl (by norm_num) OMA.PiA232443.pc75
theorem OMA.PiA232443.pc77 : Nat.primeCounting 77 = 21 := OMA.PiA232443.sN 76 77 21 rfl (by norm_num) OMA.PiA232443.pc76
theorem OMA.PiA232443.pc78 : Nat.primeCounting 78 = 21 := OMA.PiA232443.sN 77 78 21 rfl (by norm_num) OMA.PiA232443.pc77
theorem OMA.PiA232443.pc79 : Nat.primeCounting 79 = 22 := OMA.PiA232443.sP 78 79 21 rfl (by norm_num) OMA.PiA232443.pc78
theorem OMA.PiA232443.pc80 : Nat.primeCounting 80 = 22 := OMA.PiA232443.sN 79 80 22 rfl (by norm_num) OMA.PiA232443.pc79
theorem OMA.PiA232443.pc81 : Nat.primeCounting 81 = 22 := OMA.PiA232443.sN 80 81 22 rfl (by norm_num) OMA.PiA232443.pc80
theorem OMA.PiA232443.pc82 : Nat.primeCounting 82 = 22 := OMA.PiA232443.sN 81 82 22 rfl (by norm_num) OMA.PiA232443.pc81
theorem OMA.PiA232443.pc83 : Nat.primeCounting 83 = 23 := OMA.PiA232443.sP 82 83 22 rfl (by norm_num) OMA.PiA232443.pc82
theorem OMA.PiA232443.pc84 : Nat.primeCounting 84 = 23 := OMA.PiA232443.sN 83 84 23 rfl (by norm_num) OMA.PiA232443.pc83
theorem OMA.PiA232443.pc85 : Nat.primeCounting 85 = 23 := OMA.PiA232443.sN 84 85 23 rfl (by norm_num) OMA.PiA232443.pc84
theorem OMA.PiA232443.pc86 : Nat.primeCounting 86 = 23 := OMA.PiA232443.sN 85 86 23 rfl (by norm_num) OMA.PiA232443.pc85
theorem OMA.PiA232443.pc87 : Nat.primeCounting 87 = 23 := OMA.PiA232443.sN 86 87 23 rfl (by norm_num) OMA.PiA232443.pc86
theorem OMA.PiA232443.pc88 : Nat.primeCounting 88 = 23 := OMA.PiA232443.sN 87 88 23 rfl (by norm_num) OMA.PiA232443.pc87
theorem OMA.PiA232443.pc89 : Nat.primeCounting 89 = 24 := OMA.PiA232443.sP 88 89 23 rfl (by norm_num) OMA.PiA232443.pc88

open OMA.S_oeis_a232443 in
theorem OMA.R_oeis_a232443_R1.H1_holds : OMA.R_oeis_a232443_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨5, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨7, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨7, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨11, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨11, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨13, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨13, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨13, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨17, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨17, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨19, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨19, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨19, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨17, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨23, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨23, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨23, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨23, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨29, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨29, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨31, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨31, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨31, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨29, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨29, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨31, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨37, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨37, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨37, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨31, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨41, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨41, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨43, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨43, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨43, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨41, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨47, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨47, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨47, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨41, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨41, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨47, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨53, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨53, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨53, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨47, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨47, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨53, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨59, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨59, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨61, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨61, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨61, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨59, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨59, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨61, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨67, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨67, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨67, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨61, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨71, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨71, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨73, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨73, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨73, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨71, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨71, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨73, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨79, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨79, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨79, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨73, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨83, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨83, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨83, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨73, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨59, 43, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc43] <;> norm_num⟩
  · intro _; exact ⟨83, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨89, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨89, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨89, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨83, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨83, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨89, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨89, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨83, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨97, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨97, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨97, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨73, 41, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc41] <;> norm_num⟩
  · intro _; exact ⟨101, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨101, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨103, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨103, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨103, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨101, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨107, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨107, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨109, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨109, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨109, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨107, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨113, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨113, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨113, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨107, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨107, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨113, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨113, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨107, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨103, 29, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc29] <;> norm_num⟩
  · intro _; exact ⟨113, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨113, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨97, 41, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc41] <;> norm_num⟩
  · intro _; exact ⟨107, 29, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc29] <;> norm_num⟩
  · intro _; exact ⟨113, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨127, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨127, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨127, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨103, 41, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc41] <;> norm_num⟩
  · intro _; exact ⟨131, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨131, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨131, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨107, 41, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc41] <;> norm_num⟩
  · intro _; exact ⟨107, 43, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc43] <;> norm_num⟩
  · intro _; exact ⟨131, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨137, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨137, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨139, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨139, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨139, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨137, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨137, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨139, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨139, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨137, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨137, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨139, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨149, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨149, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨151, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨151, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨151, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨149, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨149, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨151, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨157, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨157, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨151, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨151, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨157, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨163, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨163, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨157, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨167, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨167, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨167, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨157, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨107, 89, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc89] <;> norm_num⟩
  · intro _; exact ⟨167, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨173, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨173, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨173, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨167, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨167, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨173, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨179, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨179, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨181, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨181, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨181, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨179, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨179, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨181, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨181, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨179, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨179, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨181, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨191, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨191, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨193, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨193, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨191, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨197, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨197, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨199, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨199, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨199, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨197, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨197, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨199, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨199, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨197, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨197, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨199, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨199, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨197, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨211, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨211, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨211, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨173, 59, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc59] <;> norm_num⟩
  · intro _; exact ⟨197, 29, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc29] <;> norm_num⟩
  · intro _; exact ⟨211, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨211, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨199, 31, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc31] <;> norm_num⟩
  · intro _; exact ⟨191, 43, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc43] <;> norm_num⟩
  · intro _; exact ⟨211, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨211, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨191, 47, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc47] <;> norm_num⟩
  · intro _; exact ⟨223, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨223, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨223, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨199, 41, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc41] <;> norm_num⟩
  · intro _; exact ⟨227, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨227, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨229, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨229, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨229, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨227, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨233, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨233, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨233, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨227, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨227, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨233, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨239, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨239, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨241, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨241, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨241, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨239, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨239, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨241, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨241, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨239, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨239, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨241, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨251, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨251, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨251, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨241, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨227, 43, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc43] <;> norm_num⟩
  · intro _; exact ⟨251, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨257, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨257, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨257, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨251, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨251, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨257, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨263, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨263, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨263, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨257, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨257, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨263, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨269, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨269, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨271, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨271, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨271, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨269, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨269, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨271, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨277, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨277, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨271, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨281, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨281, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨283, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨283, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨283, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨281, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨281, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨283, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨283, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
  · intro _; exact ⟨281, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨281, 19, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc19] <;> norm_num⟩
  · intro _; exact ⟨283, 17, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc17] <;> norm_num⟩
  · intro _; exact ⟨293, 3, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc3] <;> norm_num⟩
  · intro _; exact ⟨293, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc5] <;> norm_num⟩
  · intro _; exact ⟨293, 7, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc7] <;> norm_num⟩
  · intro _; exact ⟨283, 23, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc23] <;> norm_num⟩
  · intro _; exact ⟨269, 43, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc43] <;> norm_num⟩
  · intro _; exact ⟨293, 11, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc11] <;> norm_num⟩
  · intro _; exact ⟨293, 13, by norm_num, by norm_num, by norm_num, by norm_num, by rw [OMA.PiA232443.pc13] <;> norm_num⟩
