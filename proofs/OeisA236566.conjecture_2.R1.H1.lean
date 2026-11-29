import OMAReductions.R_OeisA236566_conjecture_2_R1

-- Step OeisA236566.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA236566.conjecture_2.R1
-- Credit: @dogaozden

theorem OMA.A236566c2.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A236566c2.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.A236566c2.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.A236566c2.pc1 : Nat.primeCounting 1 = 0 := OMA.A236566c2.sN 0 1 0 rfl (by norm_num) OMA.A236566c2.pc0
theorem OMA.A236566c2.pc2 : Nat.primeCounting 2 = 1 := OMA.A236566c2.sP 1 2 0 rfl (by norm_num) OMA.A236566c2.pc1
theorem OMA.A236566c2.pc3 : Nat.primeCounting 3 = 2 := OMA.A236566c2.sP 2 3 1 rfl (by norm_num) OMA.A236566c2.pc2
theorem OMA.A236566c2.pc4 : Nat.primeCounting 4 = 2 := OMA.A236566c2.sN 3 4 2 rfl (by norm_num) OMA.A236566c2.pc3
theorem OMA.A236566c2.pc5 : Nat.primeCounting 5 = 3 := OMA.A236566c2.sP 4 5 2 rfl (by norm_num) OMA.A236566c2.pc4
theorem OMA.A236566c2.pc6 : Nat.primeCounting 6 = 3 := OMA.A236566c2.sN 5 6 3 rfl (by norm_num) OMA.A236566c2.pc5
theorem OMA.A236566c2.pc7 : Nat.primeCounting 7 = 4 := OMA.A236566c2.sP 6 7 3 rfl (by norm_num) OMA.A236566c2.pc6
theorem OMA.A236566c2.pc8 : Nat.primeCounting 8 = 4 := OMA.A236566c2.sN 7 8 4 rfl (by norm_num) OMA.A236566c2.pc7
theorem OMA.A236566c2.pc9 : Nat.primeCounting 9 = 4 := OMA.A236566c2.sN 8 9 4 rfl (by norm_num) OMA.A236566c2.pc8
theorem OMA.A236566c2.pc10 : Nat.primeCounting 10 = 4 := OMA.A236566c2.sN 9 10 4 rfl (by norm_num) OMA.A236566c2.pc9
theorem OMA.A236566c2.pc11 : Nat.primeCounting 11 = 5 := OMA.A236566c2.sP 10 11 4 rfl (by norm_num) OMA.A236566c2.pc10
theorem OMA.A236566c2.pc12 : Nat.primeCounting 12 = 5 := OMA.A236566c2.sN 11 12 5 rfl (by norm_num) OMA.A236566c2.pc11
theorem OMA.A236566c2.pc13 : Nat.primeCounting 13 = 6 := OMA.A236566c2.sP 12 13 5 rfl (by norm_num) OMA.A236566c2.pc12
theorem OMA.A236566c2.pc14 : Nat.primeCounting 14 = 6 := OMA.A236566c2.sN 13 14 6 rfl (by norm_num) OMA.A236566c2.pc13
theorem OMA.A236566c2.pc15 : Nat.primeCounting 15 = 6 := OMA.A236566c2.sN 14 15 6 rfl (by norm_num) OMA.A236566c2.pc14
theorem OMA.A236566c2.pc16 : Nat.primeCounting 16 = 6 := OMA.A236566c2.sN 15 16 6 rfl (by norm_num) OMA.A236566c2.pc15
theorem OMA.A236566c2.pc17 : Nat.primeCounting 17 = 7 := OMA.A236566c2.sP 16 17 6 rfl (by norm_num) OMA.A236566c2.pc16
theorem OMA.A236566c2.pc18 : Nat.primeCounting 18 = 7 := OMA.A236566c2.sN 17 18 7 rfl (by norm_num) OMA.A236566c2.pc17
theorem OMA.A236566c2.pc19 : Nat.primeCounting 19 = 8 := OMA.A236566c2.sP 18 19 7 rfl (by norm_num) OMA.A236566c2.pc18
theorem OMA.A236566c2.pc20 : Nat.primeCounting 20 = 8 := OMA.A236566c2.sN 19 20 8 rfl (by norm_num) OMA.A236566c2.pc19
theorem OMA.A236566c2.pc21 : Nat.primeCounting 21 = 8 := OMA.A236566c2.sN 20 21 8 rfl (by norm_num) OMA.A236566c2.pc20
theorem OMA.A236566c2.pc22 : Nat.primeCounting 22 = 8 := OMA.A236566c2.sN 21 22 8 rfl (by norm_num) OMA.A236566c2.pc21
theorem OMA.A236566c2.pc23 : Nat.primeCounting 23 = 9 := OMA.A236566c2.sP 22 23 8 rfl (by norm_num) OMA.A236566c2.pc22
theorem OMA.A236566c2.pc24 : Nat.primeCounting 24 = 9 := OMA.A236566c2.sN 23 24 9 rfl (by norm_num) OMA.A236566c2.pc23
theorem OMA.A236566c2.pc25 : Nat.primeCounting 25 = 9 := OMA.A236566c2.sN 24 25 9 rfl (by norm_num) OMA.A236566c2.pc24
theorem OMA.A236566c2.pc26 : Nat.primeCounting 26 = 9 := OMA.A236566c2.sN 25 26 9 rfl (by norm_num) OMA.A236566c2.pc25
theorem OMA.A236566c2.pc27 : Nat.primeCounting 27 = 9 := OMA.A236566c2.sN 26 27 9 rfl (by norm_num) OMA.A236566c2.pc26
theorem OMA.A236566c2.pc28 : Nat.primeCounting 28 = 9 := OMA.A236566c2.sN 27 28 9 rfl (by norm_num) OMA.A236566c2.pc27
theorem OMA.A236566c2.pc29 : Nat.primeCounting 29 = 10 := OMA.A236566c2.sP 28 29 9 rfl (by norm_num) OMA.A236566c2.pc28
theorem OMA.A236566c2.pc30 : Nat.primeCounting 30 = 10 := OMA.A236566c2.sN 29 30 10 rfl (by norm_num) OMA.A236566c2.pc29
theorem OMA.A236566c2.pc31 : Nat.primeCounting 31 = 11 := OMA.A236566c2.sP 30 31 10 rfl (by norm_num) OMA.A236566c2.pc30
theorem OMA.A236566c2.pc32 : Nat.primeCounting 32 = 11 := OMA.A236566c2.sN 31 32 11 rfl (by norm_num) OMA.A236566c2.pc31
theorem OMA.A236566c2.pc33 : Nat.primeCounting 33 = 11 := OMA.A236566c2.sN 32 33 11 rfl (by norm_num) OMA.A236566c2.pc32
theorem OMA.A236566c2.pc34 : Nat.primeCounting 34 = 11 := OMA.A236566c2.sN 33 34 11 rfl (by norm_num) OMA.A236566c2.pc33
theorem OMA.A236566c2.pc35 : Nat.primeCounting 35 = 11 := OMA.A236566c2.sN 34 35 11 rfl (by norm_num) OMA.A236566c2.pc34
theorem OMA.A236566c2.pc36 : Nat.primeCounting 36 = 11 := OMA.A236566c2.sN 35 36 11 rfl (by norm_num) OMA.A236566c2.pc35
theorem OMA.A236566c2.pc37 : Nat.primeCounting 37 = 12 := OMA.A236566c2.sP 36 37 11 rfl (by norm_num) OMA.A236566c2.pc36
theorem OMA.A236566c2.pc38 : Nat.primeCounting 38 = 12 := OMA.A236566c2.sN 37 38 12 rfl (by norm_num) OMA.A236566c2.pc37
theorem OMA.A236566c2.pc39 : Nat.primeCounting 39 = 12 := OMA.A236566c2.sN 38 39 12 rfl (by norm_num) OMA.A236566c2.pc38
theorem OMA.A236566c2.pc40 : Nat.primeCounting 40 = 12 := OMA.A236566c2.sN 39 40 12 rfl (by norm_num) OMA.A236566c2.pc39
theorem OMA.A236566c2.pc41 : Nat.primeCounting 41 = 13 := OMA.A236566c2.sP 40 41 12 rfl (by norm_num) OMA.A236566c2.pc40
theorem OMA.A236566c2.pc42 : Nat.primeCounting 42 = 13 := OMA.A236566c2.sN 41 42 13 rfl (by norm_num) OMA.A236566c2.pc41
theorem OMA.A236566c2.pc43 : Nat.primeCounting 43 = 14 := OMA.A236566c2.sP 42 43 13 rfl (by norm_num) OMA.A236566c2.pc42
theorem OMA.A236566c2.pc44 : Nat.primeCounting 44 = 14 := OMA.A236566c2.sN 43 44 14 rfl (by norm_num) OMA.A236566c2.pc43
theorem OMA.A236566c2.pc45 : Nat.primeCounting 45 = 14 := OMA.A236566c2.sN 44 45 14 rfl (by norm_num) OMA.A236566c2.pc44
theorem OMA.A236566c2.pc46 : Nat.primeCounting 46 = 14 := OMA.A236566c2.sN 45 46 14 rfl (by norm_num) OMA.A236566c2.pc45
theorem OMA.A236566c2.pc47 : Nat.primeCounting 47 = 15 := OMA.A236566c2.sP 46 47 14 rfl (by norm_num) OMA.A236566c2.pc46
theorem OMA.A236566c2.pc48 : Nat.primeCounting 48 = 15 := OMA.A236566c2.sN 47 48 15 rfl (by norm_num) OMA.A236566c2.pc47
theorem OMA.A236566c2.pc49 : Nat.primeCounting 49 = 15 := OMA.A236566c2.sN 48 49 15 rfl (by norm_num) OMA.A236566c2.pc48
theorem OMA.A236566c2.pc50 : Nat.primeCounting 50 = 15 := OMA.A236566c2.sN 49 50 15 rfl (by norm_num) OMA.A236566c2.pc49
theorem OMA.A236566c2.pc51 : Nat.primeCounting 51 = 15 := OMA.A236566c2.sN 50 51 15 rfl (by norm_num) OMA.A236566c2.pc50
theorem OMA.A236566c2.pc52 : Nat.primeCounting 52 = 15 := OMA.A236566c2.sN 51 52 15 rfl (by norm_num) OMA.A236566c2.pc51
theorem OMA.A236566c2.pc53 : Nat.primeCounting 53 = 16 := OMA.A236566c2.sP 52 53 15 rfl (by norm_num) OMA.A236566c2.pc52
theorem OMA.A236566c2.pc54 : Nat.primeCounting 54 = 16 := OMA.A236566c2.sN 53 54 16 rfl (by norm_num) OMA.A236566c2.pc53
theorem OMA.A236566c2.pc55 : Nat.primeCounting 55 = 16 := OMA.A236566c2.sN 54 55 16 rfl (by norm_num) OMA.A236566c2.pc54
theorem OMA.A236566c2.pc56 : Nat.primeCounting 56 = 16 := OMA.A236566c2.sN 55 56 16 rfl (by norm_num) OMA.A236566c2.pc55
theorem OMA.A236566c2.pc57 : Nat.primeCounting 57 = 16 := OMA.A236566c2.sN 56 57 16 rfl (by norm_num) OMA.A236566c2.pc56
theorem OMA.A236566c2.pc58 : Nat.primeCounting 58 = 16 := OMA.A236566c2.sN 57 58 16 rfl (by norm_num) OMA.A236566c2.pc57
theorem OMA.A236566c2.pc59 : Nat.primeCounting 59 = 17 := OMA.A236566c2.sP 58 59 16 rfl (by norm_num) OMA.A236566c2.pc58
theorem OMA.A236566c2.pc60 : Nat.primeCounting 60 = 17 := OMA.A236566c2.sN 59 60 17 rfl (by norm_num) OMA.A236566c2.pc59
theorem OMA.A236566c2.pc61 : Nat.primeCounting 61 = 18 := OMA.A236566c2.sP 60 61 17 rfl (by norm_num) OMA.A236566c2.pc60
theorem OMA.A236566c2.pc62 : Nat.primeCounting 62 = 18 := OMA.A236566c2.sN 61 62 18 rfl (by norm_num) OMA.A236566c2.pc61
theorem OMA.A236566c2.pc63 : Nat.primeCounting 63 = 18 := OMA.A236566c2.sN 62 63 18 rfl (by norm_num) OMA.A236566c2.pc62
theorem OMA.A236566c2.pc64 : Nat.primeCounting 64 = 18 := OMA.A236566c2.sN 63 64 18 rfl (by norm_num) OMA.A236566c2.pc63
theorem OMA.A236566c2.pc65 : Nat.primeCounting 65 = 18 := OMA.A236566c2.sN 64 65 18 rfl (by norm_num) OMA.A236566c2.pc64
theorem OMA.A236566c2.pc66 : Nat.primeCounting 66 = 18 := OMA.A236566c2.sN 65 66 18 rfl (by norm_num) OMA.A236566c2.pc65
theorem OMA.A236566c2.pc67 : Nat.primeCounting 67 = 19 := OMA.A236566c2.sP 66 67 18 rfl (by norm_num) OMA.A236566c2.pc66
theorem OMA.A236566c2.pc68 : Nat.primeCounting 68 = 19 := OMA.A236566c2.sN 67 68 19 rfl (by norm_num) OMA.A236566c2.pc67
theorem OMA.A236566c2.pc69 : Nat.primeCounting 69 = 19 := OMA.A236566c2.sN 68 69 19 rfl (by norm_num) OMA.A236566c2.pc68
theorem OMA.A236566c2.pc70 : Nat.primeCounting 70 = 19 := OMA.A236566c2.sN 69 70 19 rfl (by norm_num) OMA.A236566c2.pc69
theorem OMA.A236566c2.pc71 : Nat.primeCounting 71 = 20 := OMA.A236566c2.sP 70 71 19 rfl (by norm_num) OMA.A236566c2.pc70
theorem OMA.A236566c2.pc72 : Nat.primeCounting 72 = 20 := OMA.A236566c2.sN 71 72 20 rfl (by norm_num) OMA.A236566c2.pc71
theorem OMA.A236566c2.pc73 : Nat.primeCounting 73 = 21 := OMA.A236566c2.sP 72 73 20 rfl (by norm_num) OMA.A236566c2.pc72
theorem OMA.A236566c2.pc74 : Nat.primeCounting 74 = 21 := OMA.A236566c2.sN 73 74 21 rfl (by norm_num) OMA.A236566c2.pc73
theorem OMA.A236566c2.pc75 : Nat.primeCounting 75 = 21 := OMA.A236566c2.sN 74 75 21 rfl (by norm_num) OMA.A236566c2.pc74
theorem OMA.A236566c2.pc76 : Nat.primeCounting 76 = 21 := OMA.A236566c2.sN 75 76 21 rfl (by norm_num) OMA.A236566c2.pc75
theorem OMA.A236566c2.pc77 : Nat.primeCounting 77 = 21 := OMA.A236566c2.sN 76 77 21 rfl (by norm_num) OMA.A236566c2.pc76
theorem OMA.A236566c2.pc78 : Nat.primeCounting 78 = 21 := OMA.A236566c2.sN 77 78 21 rfl (by norm_num) OMA.A236566c2.pc77
theorem OMA.A236566c2.pc79 : Nat.primeCounting 79 = 22 := OMA.A236566c2.sP 78 79 21 rfl (by norm_num) OMA.A236566c2.pc78
theorem OMA.A236566c2.pc80 : Nat.primeCounting 80 = 22 := OMA.A236566c2.sN 79 80 22 rfl (by norm_num) OMA.A236566c2.pc79
theorem OMA.A236566c2.pc81 : Nat.primeCounting 81 = 22 := OMA.A236566c2.sN 80 81 22 rfl (by norm_num) OMA.A236566c2.pc80
theorem OMA.A236566c2.pc82 : Nat.primeCounting 82 = 22 := OMA.A236566c2.sN 81 82 22 rfl (by norm_num) OMA.A236566c2.pc81
theorem OMA.A236566c2.pc83 : Nat.primeCounting 83 = 23 := OMA.A236566c2.sP 82 83 22 rfl (by norm_num) OMA.A236566c2.pc82
theorem OMA.A236566c2.pc84 : Nat.primeCounting 84 = 23 := OMA.A236566c2.sN 83 84 23 rfl (by norm_num) OMA.A236566c2.pc83
theorem OMA.A236566c2.pc85 : Nat.primeCounting 85 = 23 := OMA.A236566c2.sN 84 85 23 rfl (by norm_num) OMA.A236566c2.pc84
theorem OMA.A236566c2.pc86 : Nat.primeCounting 86 = 23 := OMA.A236566c2.sN 85 86 23 rfl (by norm_num) OMA.A236566c2.pc85
theorem OMA.A236566c2.pc87 : Nat.primeCounting 87 = 23 := OMA.A236566c2.sN 86 87 23 rfl (by norm_num) OMA.A236566c2.pc86
theorem OMA.A236566c2.pc88 : Nat.primeCounting 88 = 23 := OMA.A236566c2.sN 87 88 23 rfl (by norm_num) OMA.A236566c2.pc87
theorem OMA.A236566c2.pc89 : Nat.primeCounting 89 = 24 := OMA.A236566c2.sP 88 89 23 rfl (by norm_num) OMA.A236566c2.pc88
theorem OMA.A236566c2.pc90 : Nat.primeCounting 90 = 24 := OMA.A236566c2.sN 89 90 24 rfl (by norm_num) OMA.A236566c2.pc89
theorem OMA.A236566c2.pc91 : Nat.primeCounting 91 = 24 := OMA.A236566c2.sN 90 91 24 rfl (by norm_num) OMA.A236566c2.pc90
theorem OMA.A236566c2.pc92 : Nat.primeCounting 92 = 24 := OMA.A236566c2.sN 91 92 24 rfl (by norm_num) OMA.A236566c2.pc91
theorem OMA.A236566c2.pc93 : Nat.primeCounting 93 = 24 := OMA.A236566c2.sN 92 93 24 rfl (by norm_num) OMA.A236566c2.pc92
theorem OMA.A236566c2.pc94 : Nat.primeCounting 94 = 24 := OMA.A236566c2.sN 93 94 24 rfl (by norm_num) OMA.A236566c2.pc93
theorem OMA.A236566c2.pc95 : Nat.primeCounting 95 = 24 := OMA.A236566c2.sN 94 95 24 rfl (by norm_num) OMA.A236566c2.pc94
theorem OMA.A236566c2.pc96 : Nat.primeCounting 96 = 24 := OMA.A236566c2.sN 95 96 24 rfl (by norm_num) OMA.A236566c2.pc95
theorem OMA.A236566c2.pc97 : Nat.primeCounting 97 = 25 := OMA.A236566c2.sP 96 97 24 rfl (by norm_num) OMA.A236566c2.pc96
theorem OMA.A236566c2.pc98 : Nat.primeCounting 98 = 25 := OMA.A236566c2.sN 97 98 25 rfl (by norm_num) OMA.A236566c2.pc97
theorem OMA.A236566c2.pc99 : Nat.primeCounting 99 = 25 := OMA.A236566c2.sN 98 99 25 rfl (by norm_num) OMA.A236566c2.pc98
theorem OMA.A236566c2.pc100 : Nat.primeCounting 100 = 25 := OMA.A236566c2.sN 99 100 25 rfl (by norm_num) OMA.A236566c2.pc99
theorem OMA.A236566c2.pc101 : Nat.primeCounting 101 = 26 := OMA.A236566c2.sP 100 101 25 rfl (by norm_num) OMA.A236566c2.pc100
theorem OMA.A236566c2.pc102 : Nat.primeCounting 102 = 26 := OMA.A236566c2.sN 101 102 26 rfl (by norm_num) OMA.A236566c2.pc101
theorem OMA.A236566c2.pc103 : Nat.primeCounting 103 = 27 := OMA.A236566c2.sP 102 103 26 rfl (by norm_num) OMA.A236566c2.pc102
theorem OMA.A236566c2.pc104 : Nat.primeCounting 104 = 27 := OMA.A236566c2.sN 103 104 27 rfl (by norm_num) OMA.A236566c2.pc103
theorem OMA.A236566c2.pc105 : Nat.primeCounting 105 = 27 := OMA.A236566c2.sN 104 105 27 rfl (by norm_num) OMA.A236566c2.pc104
theorem OMA.A236566c2.pc106 : Nat.primeCounting 106 = 27 := OMA.A236566c2.sN 105 106 27 rfl (by norm_num) OMA.A236566c2.pc105
theorem OMA.A236566c2.pc107 : Nat.primeCounting 107 = 28 := OMA.A236566c2.sP 106 107 27 rfl (by norm_num) OMA.A236566c2.pc106
theorem OMA.A236566c2.pc108 : Nat.primeCounting 108 = 28 := OMA.A236566c2.sN 107 108 28 rfl (by norm_num) OMA.A236566c2.pc107
theorem OMA.A236566c2.pc109 : Nat.primeCounting 109 = 29 := OMA.A236566c2.sP 108 109 28 rfl (by norm_num) OMA.A236566c2.pc108
theorem OMA.A236566c2.pc110 : Nat.primeCounting 110 = 29 := OMA.A236566c2.sN 109 110 29 rfl (by norm_num) OMA.A236566c2.pc109
theorem OMA.A236566c2.pc111 : Nat.primeCounting 111 = 29 := OMA.A236566c2.sN 110 111 29 rfl (by norm_num) OMA.A236566c2.pc110
theorem OMA.A236566c2.pc112 : Nat.primeCounting 112 = 29 := OMA.A236566c2.sN 111 112 29 rfl (by norm_num) OMA.A236566c2.pc111
theorem OMA.A236566c2.pc113 : Nat.primeCounting 113 = 30 := OMA.A236566c2.sP 112 113 29 rfl (by norm_num) OMA.A236566c2.pc112
theorem OMA.A236566c2.pc114 : Nat.primeCounting 114 = 30 := OMA.A236566c2.sN 113 114 30 rfl (by norm_num) OMA.A236566c2.pc113
theorem OMA.A236566c2.pc115 : Nat.primeCounting 115 = 30 := OMA.A236566c2.sN 114 115 30 rfl (by norm_num) OMA.A236566c2.pc114
theorem OMA.A236566c2.pc116 : Nat.primeCounting 116 = 30 := OMA.A236566c2.sN 115 116 30 rfl (by norm_num) OMA.A236566c2.pc115
theorem OMA.A236566c2.pc117 : Nat.primeCounting 117 = 30 := OMA.A236566c2.sN 116 117 30 rfl (by norm_num) OMA.A236566c2.pc116
theorem OMA.A236566c2.pc118 : Nat.primeCounting 118 = 30 := OMA.A236566c2.sN 117 118 30 rfl (by norm_num) OMA.A236566c2.pc117
theorem OMA.A236566c2.pc119 : Nat.primeCounting 119 = 30 := OMA.A236566c2.sN 118 119 30 rfl (by norm_num) OMA.A236566c2.pc118
theorem OMA.A236566c2.pc120 : Nat.primeCounting 120 = 30 := OMA.A236566c2.sN 119 120 30 rfl (by norm_num) OMA.A236566c2.pc119
theorem OMA.A236566c2.pc121 : Nat.primeCounting 121 = 30 := OMA.A236566c2.sN 120 121 30 rfl (by norm_num) OMA.A236566c2.pc120
theorem OMA.A236566c2.pc122 : Nat.primeCounting 122 = 30 := OMA.A236566c2.sN 121 122 30 rfl (by norm_num) OMA.A236566c2.pc121
theorem OMA.A236566c2.pc123 : Nat.primeCounting 123 = 30 := OMA.A236566c2.sN 122 123 30 rfl (by norm_num) OMA.A236566c2.pc122
theorem OMA.A236566c2.pc124 : Nat.primeCounting 124 = 30 := OMA.A236566c2.sN 123 124 30 rfl (by norm_num) OMA.A236566c2.pc123
theorem OMA.A236566c2.pc125 : Nat.primeCounting 125 = 30 := OMA.A236566c2.sN 124 125 30 rfl (by norm_num) OMA.A236566c2.pc124
theorem OMA.A236566c2.pc126 : Nat.primeCounting 126 = 30 := OMA.A236566c2.sN 125 126 30 rfl (by norm_num) OMA.A236566c2.pc125
theorem OMA.A236566c2.pc127 : Nat.primeCounting 127 = 31 := OMA.A236566c2.sP 126 127 30 rfl (by norm_num) OMA.A236566c2.pc126
theorem OMA.A236566c2.pc128 : Nat.primeCounting 128 = 31 := OMA.A236566c2.sN 127 128 31 rfl (by norm_num) OMA.A236566c2.pc127
theorem OMA.A236566c2.pc129 : Nat.primeCounting 129 = 31 := OMA.A236566c2.sN 128 129 31 rfl (by norm_num) OMA.A236566c2.pc128
theorem OMA.A236566c2.pc130 : Nat.primeCounting 130 = 31 := OMA.A236566c2.sN 129 130 31 rfl (by norm_num) OMA.A236566c2.pc129
theorem OMA.A236566c2.pc131 : Nat.primeCounting 131 = 32 := OMA.A236566c2.sP 130 131 31 rfl (by norm_num) OMA.A236566c2.pc130
theorem OMA.A236566c2.pc132 : Nat.primeCounting 132 = 32 := OMA.A236566c2.sN 131 132 32 rfl (by norm_num) OMA.A236566c2.pc131
theorem OMA.A236566c2.pc133 : Nat.primeCounting 133 = 32 := OMA.A236566c2.sN 132 133 32 rfl (by norm_num) OMA.A236566c2.pc132
theorem OMA.A236566c2.pc134 : Nat.primeCounting 134 = 32 := OMA.A236566c2.sN 133 134 32 rfl (by norm_num) OMA.A236566c2.pc133
theorem OMA.A236566c2.pc135 : Nat.primeCounting 135 = 32 := OMA.A236566c2.sN 134 135 32 rfl (by norm_num) OMA.A236566c2.pc134
theorem OMA.A236566c2.pc136 : Nat.primeCounting 136 = 32 := OMA.A236566c2.sN 135 136 32 rfl (by norm_num) OMA.A236566c2.pc135
theorem OMA.A236566c2.pc137 : Nat.primeCounting 137 = 33 := OMA.A236566c2.sP 136 137 32 rfl (by norm_num) OMA.A236566c2.pc136
theorem OMA.A236566c2.pc138 : Nat.primeCounting 138 = 33 := OMA.A236566c2.sN 137 138 33 rfl (by norm_num) OMA.A236566c2.pc137
theorem OMA.A236566c2.pc139 : Nat.primeCounting 139 = 34 := OMA.A236566c2.sP 138 139 33 rfl (by norm_num) OMA.A236566c2.pc138
theorem OMA.A236566c2.pc140 : Nat.primeCounting 140 = 34 := OMA.A236566c2.sN 139 140 34 rfl (by norm_num) OMA.A236566c2.pc139
theorem OMA.A236566c2.pc141 : Nat.primeCounting 141 = 34 := OMA.A236566c2.sN 140 141 34 rfl (by norm_num) OMA.A236566c2.pc140
theorem OMA.A236566c2.pc142 : Nat.primeCounting 142 = 34 := OMA.A236566c2.sN 141 142 34 rfl (by norm_num) OMA.A236566c2.pc141
theorem OMA.A236566c2.pc143 : Nat.primeCounting 143 = 34 := OMA.A236566c2.sN 142 143 34 rfl (by norm_num) OMA.A236566c2.pc142
theorem OMA.A236566c2.pc144 : Nat.primeCounting 144 = 34 := OMA.A236566c2.sN 143 144 34 rfl (by norm_num) OMA.A236566c2.pc143
theorem OMA.A236566c2.pc145 : Nat.primeCounting 145 = 34 := OMA.A236566c2.sN 144 145 34 rfl (by norm_num) OMA.A236566c2.pc144
theorem OMA.A236566c2.pc146 : Nat.primeCounting 146 = 34 := OMA.A236566c2.sN 145 146 34 rfl (by norm_num) OMA.A236566c2.pc145
theorem OMA.A236566c2.pc147 : Nat.primeCounting 147 = 34 := OMA.A236566c2.sN 146 147 34 rfl (by norm_num) OMA.A236566c2.pc146
theorem OMA.A236566c2.pc148 : Nat.primeCounting 148 = 34 := OMA.A236566c2.sN 147 148 34 rfl (by norm_num) OMA.A236566c2.pc147
theorem OMA.A236566c2.pc149 : Nat.primeCounting 149 = 35 := OMA.A236566c2.sP 148 149 34 rfl (by norm_num) OMA.A236566c2.pc148
theorem OMA.A236566c2.pc150 : Nat.primeCounting 150 = 35 := OMA.A236566c2.sN 149 150 35 rfl (by norm_num) OMA.A236566c2.pc149
theorem OMA.A236566c2.pc151 : Nat.primeCounting 151 = 36 := OMA.A236566c2.sP 150 151 35 rfl (by norm_num) OMA.A236566c2.pc150
theorem OMA.A236566c2.pc152 : Nat.primeCounting 152 = 36 := OMA.A236566c2.sN 151 152 36 rfl (by norm_num) OMA.A236566c2.pc151
theorem OMA.A236566c2.pc153 : Nat.primeCounting 153 = 36 := OMA.A236566c2.sN 152 153 36 rfl (by norm_num) OMA.A236566c2.pc152
theorem OMA.A236566c2.pc154 : Nat.primeCounting 154 = 36 := OMA.A236566c2.sN 153 154 36 rfl (by norm_num) OMA.A236566c2.pc153
theorem OMA.A236566c2.pc155 : Nat.primeCounting 155 = 36 := OMA.A236566c2.sN 154 155 36 rfl (by norm_num) OMA.A236566c2.pc154
theorem OMA.A236566c2.pc156 : Nat.primeCounting 156 = 36 := OMA.A236566c2.sN 155 156 36 rfl (by norm_num) OMA.A236566c2.pc155
theorem OMA.A236566c2.pc157 : Nat.primeCounting 157 = 37 := OMA.A236566c2.sP 156 157 36 rfl (by norm_num) OMA.A236566c2.pc156
theorem OMA.A236566c2.pc158 : Nat.primeCounting 158 = 37 := OMA.A236566c2.sN 157 158 37 rfl (by norm_num) OMA.A236566c2.pc157
theorem OMA.A236566c2.pc159 : Nat.primeCounting 159 = 37 := OMA.A236566c2.sN 158 159 37 rfl (by norm_num) OMA.A236566c2.pc158
theorem OMA.A236566c2.pc160 : Nat.primeCounting 160 = 37 := OMA.A236566c2.sN 159 160 37 rfl (by norm_num) OMA.A236566c2.pc159
theorem OMA.A236566c2.pc161 : Nat.primeCounting 161 = 37 := OMA.A236566c2.sN 160 161 37 rfl (by norm_num) OMA.A236566c2.pc160
theorem OMA.A236566c2.pc162 : Nat.primeCounting 162 = 37 := OMA.A236566c2.sN 161 162 37 rfl (by norm_num) OMA.A236566c2.pc161
theorem OMA.A236566c2.pc163 : Nat.primeCounting 163 = 38 := OMA.A236566c2.sP 162 163 37 rfl (by norm_num) OMA.A236566c2.pc162
theorem OMA.A236566c2.pc164 : Nat.primeCounting 164 = 38 := OMA.A236566c2.sN 163 164 38 rfl (by norm_num) OMA.A236566c2.pc163
theorem OMA.A236566c2.pc165 : Nat.primeCounting 165 = 38 := OMA.A236566c2.sN 164 165 38 rfl (by norm_num) OMA.A236566c2.pc164
theorem OMA.A236566c2.pc166 : Nat.primeCounting 166 = 38 := OMA.A236566c2.sN 165 166 38 rfl (by norm_num) OMA.A236566c2.pc165
theorem OMA.A236566c2.pc167 : Nat.primeCounting 167 = 39 := OMA.A236566c2.sP 166 167 38 rfl (by norm_num) OMA.A236566c2.pc166
theorem OMA.A236566c2.pc168 : Nat.primeCounting 168 = 39 := OMA.A236566c2.sN 167 168 39 rfl (by norm_num) OMA.A236566c2.pc167
theorem OMA.A236566c2.pc169 : Nat.primeCounting 169 = 39 := OMA.A236566c2.sN 168 169 39 rfl (by norm_num) OMA.A236566c2.pc168
theorem OMA.A236566c2.pc170 : Nat.primeCounting 170 = 39 := OMA.A236566c2.sN 169 170 39 rfl (by norm_num) OMA.A236566c2.pc169
theorem OMA.A236566c2.pc171 : Nat.primeCounting 171 = 39 := OMA.A236566c2.sN 170 171 39 rfl (by norm_num) OMA.A236566c2.pc170
theorem OMA.A236566c2.pc172 : Nat.primeCounting 172 = 39 := OMA.A236566c2.sN 171 172 39 rfl (by norm_num) OMA.A236566c2.pc171
theorem OMA.A236566c2.pc173 : Nat.primeCounting 173 = 40 := OMA.A236566c2.sP 172 173 39 rfl (by norm_num) OMA.A236566c2.pc172
theorem OMA.A236566c2.pc174 : Nat.primeCounting 174 = 40 := OMA.A236566c2.sN 173 174 40 rfl (by norm_num) OMA.A236566c2.pc173
theorem OMA.A236566c2.pc175 : Nat.primeCounting 175 = 40 := OMA.A236566c2.sN 174 175 40 rfl (by norm_num) OMA.A236566c2.pc174
theorem OMA.A236566c2.pc176 : Nat.primeCounting 176 = 40 := OMA.A236566c2.sN 175 176 40 rfl (by norm_num) OMA.A236566c2.pc175
theorem OMA.A236566c2.pc177 : Nat.primeCounting 177 = 40 := OMA.A236566c2.sN 176 177 40 rfl (by norm_num) OMA.A236566c2.pc176
theorem OMA.A236566c2.pc178 : Nat.primeCounting 178 = 40 := OMA.A236566c2.sN 177 178 40 rfl (by norm_num) OMA.A236566c2.pc177
theorem OMA.A236566c2.pc179 : Nat.primeCounting 179 = 41 := OMA.A236566c2.sP 178 179 40 rfl (by norm_num) OMA.A236566c2.pc178
theorem OMA.A236566c2.pc180 : Nat.primeCounting 180 = 41 := OMA.A236566c2.sN 179 180 41 rfl (by norm_num) OMA.A236566c2.pc179
theorem OMA.A236566c2.pc181 : Nat.primeCounting 181 = 42 := OMA.A236566c2.sP 180 181 41 rfl (by norm_num) OMA.A236566c2.pc180
theorem OMA.A236566c2.pc182 : Nat.primeCounting 182 = 42 := OMA.A236566c2.sN 181 182 42 rfl (by norm_num) OMA.A236566c2.pc181
theorem OMA.A236566c2.pc183 : Nat.primeCounting 183 = 42 := OMA.A236566c2.sN 182 183 42 rfl (by norm_num) OMA.A236566c2.pc182
theorem OMA.A236566c2.pc184 : Nat.primeCounting 184 = 42 := OMA.A236566c2.sN 183 184 42 rfl (by norm_num) OMA.A236566c2.pc183
theorem OMA.A236566c2.pc185 : Nat.primeCounting 185 = 42 := OMA.A236566c2.sN 184 185 42 rfl (by norm_num) OMA.A236566c2.pc184
theorem OMA.A236566c2.pc186 : Nat.primeCounting 186 = 42 := OMA.A236566c2.sN 185 186 42 rfl (by norm_num) OMA.A236566c2.pc185
theorem OMA.A236566c2.pc187 : Nat.primeCounting 187 = 42 := OMA.A236566c2.sN 186 187 42 rfl (by norm_num) OMA.A236566c2.pc186
theorem OMA.A236566c2.pc188 : Nat.primeCounting 188 = 42 := OMA.A236566c2.sN 187 188 42 rfl (by norm_num) OMA.A236566c2.pc187
theorem OMA.A236566c2.pc189 : Nat.primeCounting 189 = 42 := OMA.A236566c2.sN 188 189 42 rfl (by norm_num) OMA.A236566c2.pc188
theorem OMA.A236566c2.pc190 : Nat.primeCounting 190 = 42 := OMA.A236566c2.sN 189 190 42 rfl (by norm_num) OMA.A236566c2.pc189
theorem OMA.A236566c2.pc191 : Nat.primeCounting 191 = 43 := OMA.A236566c2.sP 190 191 42 rfl (by norm_num) OMA.A236566c2.pc190
theorem OMA.A236566c2.pc192 : Nat.primeCounting 192 = 43 := OMA.A236566c2.sN 191 192 43 rfl (by norm_num) OMA.A236566c2.pc191
theorem OMA.A236566c2.pc193 : Nat.primeCounting 193 = 44 := OMA.A236566c2.sP 192 193 43 rfl (by norm_num) OMA.A236566c2.pc192
theorem OMA.A236566c2.pc194 : Nat.primeCounting 194 = 44 := OMA.A236566c2.sN 193 194 44 rfl (by norm_num) OMA.A236566c2.pc193
theorem OMA.A236566c2.pc195 : Nat.primeCounting 195 = 44 := OMA.A236566c2.sN 194 195 44 rfl (by norm_num) OMA.A236566c2.pc194
theorem OMA.A236566c2.pc196 : Nat.primeCounting 196 = 44 := OMA.A236566c2.sN 195 196 44 rfl (by norm_num) OMA.A236566c2.pc195
theorem OMA.A236566c2.pc197 : Nat.primeCounting 197 = 45 := OMA.A236566c2.sP 196 197 44 rfl (by norm_num) OMA.A236566c2.pc196
theorem OMA.A236566c2.pc198 : Nat.primeCounting 198 = 45 := OMA.A236566c2.sN 197 198 45 rfl (by norm_num) OMA.A236566c2.pc197
theorem OMA.A236566c2.pc199 : Nat.primeCounting 199 = 46 := OMA.A236566c2.sP 198 199 45 rfl (by norm_num) OMA.A236566c2.pc198
theorem OMA.A236566c2.pc200 : Nat.primeCounting 200 = 46 := OMA.A236566c2.sN 199 200 46 rfl (by norm_num) OMA.A236566c2.pc199
theorem OMA.A236566c2.pc201 : Nat.primeCounting 201 = 46 := OMA.A236566c2.sN 200 201 46 rfl (by norm_num) OMA.A236566c2.pc200
theorem OMA.A236566c2.pc202 : Nat.primeCounting 202 = 46 := OMA.A236566c2.sN 201 202 46 rfl (by norm_num) OMA.A236566c2.pc201
theorem OMA.A236566c2.pc203 : Nat.primeCounting 203 = 46 := OMA.A236566c2.sN 202 203 46 rfl (by norm_num) OMA.A236566c2.pc202
theorem OMA.A236566c2.pc204 : Nat.primeCounting 204 = 46 := OMA.A236566c2.sN 203 204 46 rfl (by norm_num) OMA.A236566c2.pc203
theorem OMA.A236566c2.pc205 : Nat.primeCounting 205 = 46 := OMA.A236566c2.sN 204 205 46 rfl (by norm_num) OMA.A236566c2.pc204
theorem OMA.A236566c2.pc206 : Nat.primeCounting 206 = 46 := OMA.A236566c2.sN 205 206 46 rfl (by norm_num) OMA.A236566c2.pc205
theorem OMA.A236566c2.pc207 : Nat.primeCounting 207 = 46 := OMA.A236566c2.sN 206 207 46 rfl (by norm_num) OMA.A236566c2.pc206
theorem OMA.A236566c2.pc208 : Nat.primeCounting 208 = 46 := OMA.A236566c2.sN 207 208 46 rfl (by norm_num) OMA.A236566c2.pc207
theorem OMA.A236566c2.pc209 : Nat.primeCounting 209 = 46 := OMA.A236566c2.sN 208 209 46 rfl (by norm_num) OMA.A236566c2.pc208
theorem OMA.A236566c2.pc210 : Nat.primeCounting 210 = 46 := OMA.A236566c2.sN 209 210 46 rfl (by norm_num) OMA.A236566c2.pc209
theorem OMA.A236566c2.pc211 : Nat.primeCounting 211 = 47 := OMA.A236566c2.sP 210 211 46 rfl (by norm_num) OMA.A236566c2.pc210
theorem OMA.A236566c2.pc212 : Nat.primeCounting 212 = 47 := OMA.A236566c2.sN 211 212 47 rfl (by norm_num) OMA.A236566c2.pc211
theorem OMA.A236566c2.pc213 : Nat.primeCounting 213 = 47 := OMA.A236566c2.sN 212 213 47 rfl (by norm_num) OMA.A236566c2.pc212
theorem OMA.A236566c2.pc214 : Nat.primeCounting 214 = 47 := OMA.A236566c2.sN 213 214 47 rfl (by norm_num) OMA.A236566c2.pc213
theorem OMA.A236566c2.pc215 : Nat.primeCounting 215 = 47 := OMA.A236566c2.sN 214 215 47 rfl (by norm_num) OMA.A236566c2.pc214
theorem OMA.A236566c2.pc216 : Nat.primeCounting 216 = 47 := OMA.A236566c2.sN 215 216 47 rfl (by norm_num) OMA.A236566c2.pc215
theorem OMA.A236566c2.pc217 : Nat.primeCounting 217 = 47 := OMA.A236566c2.sN 216 217 47 rfl (by norm_num) OMA.A236566c2.pc216
theorem OMA.A236566c2.pc218 : Nat.primeCounting 218 = 47 := OMA.A236566c2.sN 217 218 47 rfl (by norm_num) OMA.A236566c2.pc217
theorem OMA.A236566c2.pc219 : Nat.primeCounting 219 = 47 := OMA.A236566c2.sN 218 219 47 rfl (by norm_num) OMA.A236566c2.pc218
theorem OMA.A236566c2.pc220 : Nat.primeCounting 220 = 47 := OMA.A236566c2.sN 219 220 47 rfl (by norm_num) OMA.A236566c2.pc219
theorem OMA.A236566c2.pc221 : Nat.primeCounting 221 = 47 := OMA.A236566c2.sN 220 221 47 rfl (by norm_num) OMA.A236566c2.pc220
theorem OMA.A236566c2.pc222 : Nat.primeCounting 222 = 47 := OMA.A236566c2.sN 221 222 47 rfl (by norm_num) OMA.A236566c2.pc221
theorem OMA.A236566c2.pc223 : Nat.primeCounting 223 = 48 := OMA.A236566c2.sP 222 223 47 rfl (by norm_num) OMA.A236566c2.pc222
theorem OMA.A236566c2.pc224 : Nat.primeCounting 224 = 48 := OMA.A236566c2.sN 223 224 48 rfl (by norm_num) OMA.A236566c2.pc223
theorem OMA.A236566c2.pc225 : Nat.primeCounting 225 = 48 := OMA.A236566c2.sN 224 225 48 rfl (by norm_num) OMA.A236566c2.pc224
theorem OMA.A236566c2.pc226 : Nat.primeCounting 226 = 48 := OMA.A236566c2.sN 225 226 48 rfl (by norm_num) OMA.A236566c2.pc225
theorem OMA.A236566c2.pc227 : Nat.primeCounting 227 = 49 := OMA.A236566c2.sP 226 227 48 rfl (by norm_num) OMA.A236566c2.pc226
theorem OMA.A236566c2.pc228 : Nat.primeCounting 228 = 49 := OMA.A236566c2.sN 227 228 49 rfl (by norm_num) OMA.A236566c2.pc227
theorem OMA.A236566c2.pc229 : Nat.primeCounting 229 = 50 := OMA.A236566c2.sP 228 229 49 rfl (by norm_num) OMA.A236566c2.pc228
theorem OMA.A236566c2.pc230 : Nat.primeCounting 230 = 50 := OMA.A236566c2.sN 229 230 50 rfl (by norm_num) OMA.A236566c2.pc229
theorem OMA.A236566c2.pc231 : Nat.primeCounting 231 = 50 := OMA.A236566c2.sN 230 231 50 rfl (by norm_num) OMA.A236566c2.pc230
theorem OMA.A236566c2.pc232 : Nat.primeCounting 232 = 50 := OMA.A236566c2.sN 231 232 50 rfl (by norm_num) OMA.A236566c2.pc231
theorem OMA.A236566c2.pc233 : Nat.primeCounting 233 = 51 := OMA.A236566c2.sP 232 233 50 rfl (by norm_num) OMA.A236566c2.pc232
theorem OMA.A236566c2.pc234 : Nat.primeCounting 234 = 51 := OMA.A236566c2.sN 233 234 51 rfl (by norm_num) OMA.A236566c2.pc233
theorem OMA.A236566c2.pc235 : Nat.primeCounting 235 = 51 := OMA.A236566c2.sN 234 235 51 rfl (by norm_num) OMA.A236566c2.pc234
theorem OMA.A236566c2.pc236 : Nat.primeCounting 236 = 51 := OMA.A236566c2.sN 235 236 51 rfl (by norm_num) OMA.A236566c2.pc235
theorem OMA.A236566c2.pc237 : Nat.primeCounting 237 = 51 := OMA.A236566c2.sN 236 237 51 rfl (by norm_num) OMA.A236566c2.pc236
theorem OMA.A236566c2.pc238 : Nat.primeCounting 238 = 51 := OMA.A236566c2.sN 237 238 51 rfl (by norm_num) OMA.A236566c2.pc237
theorem OMA.A236566c2.pc239 : Nat.primeCounting 239 = 52 := OMA.A236566c2.sP 238 239 51 rfl (by norm_num) OMA.A236566c2.pc238
theorem OMA.A236566c2.pc240 : Nat.primeCounting 240 = 52 := OMA.A236566c2.sN 239 240 52 rfl (by norm_num) OMA.A236566c2.pc239
theorem OMA.A236566c2.pc241 : Nat.primeCounting 241 = 53 := OMA.A236566c2.sP 240 241 52 rfl (by norm_num) OMA.A236566c2.pc240
theorem OMA.A236566c2.pc242 : Nat.primeCounting 242 = 53 := OMA.A236566c2.sN 241 242 53 rfl (by norm_num) OMA.A236566c2.pc241
theorem OMA.A236566c2.pc243 : Nat.primeCounting 243 = 53 := OMA.A236566c2.sN 242 243 53 rfl (by norm_num) OMA.A236566c2.pc242
theorem OMA.A236566c2.pc244 : Nat.primeCounting 244 = 53 := OMA.A236566c2.sN 243 244 53 rfl (by norm_num) OMA.A236566c2.pc243
theorem OMA.A236566c2.pc245 : Nat.primeCounting 245 = 53 := OMA.A236566c2.sN 244 245 53 rfl (by norm_num) OMA.A236566c2.pc244
theorem OMA.A236566c2.pc246 : Nat.primeCounting 246 = 53 := OMA.A236566c2.sN 245 246 53 rfl (by norm_num) OMA.A236566c2.pc245
theorem OMA.A236566c2.pc247 : Nat.primeCounting 247 = 53 := OMA.A236566c2.sN 246 247 53 rfl (by norm_num) OMA.A236566c2.pc246
theorem OMA.A236566c2.pc248 : Nat.primeCounting 248 = 53 := OMA.A236566c2.sN 247 248 53 rfl (by norm_num) OMA.A236566c2.pc247
theorem OMA.A236566c2.pc249 : Nat.primeCounting 249 = 53 := OMA.A236566c2.sN 248 249 53 rfl (by norm_num) OMA.A236566c2.pc248
theorem OMA.A236566c2.pc250 : Nat.primeCounting 250 = 53 := OMA.A236566c2.sN 249 250 53 rfl (by norm_num) OMA.A236566c2.pc249
theorem OMA.A236566c2.pc251 : Nat.primeCounting 251 = 54 := OMA.A236566c2.sP 250 251 53 rfl (by norm_num) OMA.A236566c2.pc250
theorem OMA.A236566c2.pc252 : Nat.primeCounting 252 = 54 := OMA.A236566c2.sN 251 252 54 rfl (by norm_num) OMA.A236566c2.pc251
theorem OMA.A236566c2.pc253 : Nat.primeCounting 253 = 54 := OMA.A236566c2.sN 252 253 54 rfl (by norm_num) OMA.A236566c2.pc252
theorem OMA.A236566c2.pc254 : Nat.primeCounting 254 = 54 := OMA.A236566c2.sN 253 254 54 rfl (by norm_num) OMA.A236566c2.pc253
theorem OMA.A236566c2.pc255 : Nat.primeCounting 255 = 54 := OMA.A236566c2.sN 254 255 54 rfl (by norm_num) OMA.A236566c2.pc254
theorem OMA.A236566c2.pc256 : Nat.primeCounting 256 = 54 := OMA.A236566c2.sN 255 256 54 rfl (by norm_num) OMA.A236566c2.pc255
theorem OMA.A236566c2.pc257 : Nat.primeCounting 257 = 55 := OMA.A236566c2.sP 256 257 54 rfl (by norm_num) OMA.A236566c2.pc256
theorem OMA.A236566c2.pc258 : Nat.primeCounting 258 = 55 := OMA.A236566c2.sN 257 258 55 rfl (by norm_num) OMA.A236566c2.pc257
theorem OMA.A236566c2.pc259 : Nat.primeCounting 259 = 55 := OMA.A236566c2.sN 258 259 55 rfl (by norm_num) OMA.A236566c2.pc258
theorem OMA.A236566c2.pc260 : Nat.primeCounting 260 = 55 := OMA.A236566c2.sN 259 260 55 rfl (by norm_num) OMA.A236566c2.pc259
theorem OMA.A236566c2.pc261 : Nat.primeCounting 261 = 55 := OMA.A236566c2.sN 260 261 55 rfl (by norm_num) OMA.A236566c2.pc260
theorem OMA.A236566c2.pc262 : Nat.primeCounting 262 = 55 := OMA.A236566c2.sN 261 262 55 rfl (by norm_num) OMA.A236566c2.pc261
theorem OMA.A236566c2.pc263 : Nat.primeCounting 263 = 56 := OMA.A236566c2.sP 262 263 55 rfl (by norm_num) OMA.A236566c2.pc262
theorem OMA.A236566c2.pc264 : Nat.primeCounting 264 = 56 := OMA.A236566c2.sN 263 264 56 rfl (by norm_num) OMA.A236566c2.pc263
theorem OMA.A236566c2.pc265 : Nat.primeCounting 265 = 56 := OMA.A236566c2.sN 264 265 56 rfl (by norm_num) OMA.A236566c2.pc264
theorem OMA.A236566c2.pc266 : Nat.primeCounting 266 = 56 := OMA.A236566c2.sN 265 266 56 rfl (by norm_num) OMA.A236566c2.pc265
theorem OMA.A236566c2.pc267 : Nat.primeCounting 267 = 56 := OMA.A236566c2.sN 266 267 56 rfl (by norm_num) OMA.A236566c2.pc266
theorem OMA.A236566c2.pc268 : Nat.primeCounting 268 = 56 := OMA.A236566c2.sN 267 268 56 rfl (by norm_num) OMA.A236566c2.pc267
theorem OMA.A236566c2.pc269 : Nat.primeCounting 269 = 57 := OMA.A236566c2.sP 268 269 56 rfl (by norm_num) OMA.A236566c2.pc268
theorem OMA.A236566c2.pc270 : Nat.primeCounting 270 = 57 := OMA.A236566c2.sN 269 270 57 rfl (by norm_num) OMA.A236566c2.pc269
theorem OMA.A236566c2.pc271 : Nat.primeCounting 271 = 58 := OMA.A236566c2.sP 270 271 57 rfl (by norm_num) OMA.A236566c2.pc270
theorem OMA.A236566c2.pc272 : Nat.primeCounting 272 = 58 := OMA.A236566c2.sN 271 272 58 rfl (by norm_num) OMA.A236566c2.pc271
theorem OMA.A236566c2.pc273 : Nat.primeCounting 273 = 58 := OMA.A236566c2.sN 272 273 58 rfl (by norm_num) OMA.A236566c2.pc272
theorem OMA.A236566c2.pc274 : Nat.primeCounting 274 = 58 := OMA.A236566c2.sN 273 274 58 rfl (by norm_num) OMA.A236566c2.pc273
theorem OMA.A236566c2.pc275 : Nat.primeCounting 275 = 58 := OMA.A236566c2.sN 274 275 58 rfl (by norm_num) OMA.A236566c2.pc274
theorem OMA.A236566c2.pc276 : Nat.primeCounting 276 = 58 := OMA.A236566c2.sN 275 276 58 rfl (by norm_num) OMA.A236566c2.pc275
theorem OMA.A236566c2.pc277 : Nat.primeCounting 277 = 59 := OMA.A236566c2.sP 276 277 58 rfl (by norm_num) OMA.A236566c2.pc276
theorem OMA.A236566c2.pc278 : Nat.primeCounting 278 = 59 := OMA.A236566c2.sN 277 278 59 rfl (by norm_num) OMA.A236566c2.pc277
theorem OMA.A236566c2.pc279 : Nat.primeCounting 279 = 59 := OMA.A236566c2.sN 278 279 59 rfl (by norm_num) OMA.A236566c2.pc278
theorem OMA.A236566c2.pc280 : Nat.primeCounting 280 = 59 := OMA.A236566c2.sN 279 280 59 rfl (by norm_num) OMA.A236566c2.pc279
theorem OMA.A236566c2.pc281 : Nat.primeCounting 281 = 60 := OMA.A236566c2.sP 280 281 59 rfl (by norm_num) OMA.A236566c2.pc280
theorem OMA.A236566c2.pc282 : Nat.primeCounting 282 = 60 := OMA.A236566c2.sN 281 282 60 rfl (by norm_num) OMA.A236566c2.pc281
theorem OMA.A236566c2.pc283 : Nat.primeCounting 283 = 61 := OMA.A236566c2.sP 282 283 60 rfl (by norm_num) OMA.A236566c2.pc282
theorem OMA.A236566c2.pc284 : Nat.primeCounting 284 = 61 := OMA.A236566c2.sN 283 284 61 rfl (by norm_num) OMA.A236566c2.pc283
theorem OMA.A236566c2.pc285 : Nat.primeCounting 285 = 61 := OMA.A236566c2.sN 284 285 61 rfl (by norm_num) OMA.A236566c2.pc284
theorem OMA.A236566c2.pc286 : Nat.primeCounting 286 = 61 := OMA.A236566c2.sN 285 286 61 rfl (by norm_num) OMA.A236566c2.pc285
theorem OMA.A236566c2.pc287 : Nat.primeCounting 287 = 61 := OMA.A236566c2.sN 286 287 61 rfl (by norm_num) OMA.A236566c2.pc286
theorem OMA.A236566c2.pc288 : Nat.primeCounting 288 = 61 := OMA.A236566c2.sN 287 288 61 rfl (by norm_num) OMA.A236566c2.pc287
theorem OMA.A236566c2.pc289 : Nat.primeCounting 289 = 61 := OMA.A236566c2.sN 288 289 61 rfl (by norm_num) OMA.A236566c2.pc288
theorem OMA.A236566c2.pc290 : Nat.primeCounting 290 = 61 := OMA.A236566c2.sN 289 290 61 rfl (by norm_num) OMA.A236566c2.pc289
theorem OMA.A236566c2.pc291 : Nat.primeCounting 291 = 61 := OMA.A236566c2.sN 290 291 61 rfl (by norm_num) OMA.A236566c2.pc290
theorem OMA.A236566c2.pc292 : Nat.primeCounting 292 = 61 := OMA.A236566c2.sN 291 292 61 rfl (by norm_num) OMA.A236566c2.pc291
theorem OMA.A236566c2.pc293 : Nat.primeCounting 293 = 62 := OMA.A236566c2.sP 292 293 61 rfl (by norm_num) OMA.A236566c2.pc292
theorem OMA.A236566c2.pc294 : Nat.primeCounting 294 = 62 := OMA.A236566c2.sN 293 294 62 rfl (by norm_num) OMA.A236566c2.pc293
theorem OMA.A236566c2.pc295 : Nat.primeCounting 295 = 62 := OMA.A236566c2.sN 294 295 62 rfl (by norm_num) OMA.A236566c2.pc294
theorem OMA.A236566c2.pc296 : Nat.primeCounting 296 = 62 := OMA.A236566c2.sN 295 296 62 rfl (by norm_num) OMA.A236566c2.pc295
theorem OMA.A236566c2.pc297 : Nat.primeCounting 297 = 62 := OMA.A236566c2.sN 296 297 62 rfl (by norm_num) OMA.A236566c2.pc296
theorem OMA.A236566c2.pc298 : Nat.primeCounting 298 = 62 := OMA.A236566c2.sN 297 298 62 rfl (by norm_num) OMA.A236566c2.pc297
theorem OMA.A236566c2.pc299 : Nat.primeCounting 299 = 62 := OMA.A236566c2.sN 298 299 62 rfl (by norm_num) OMA.A236566c2.pc298
theorem OMA.A236566c2.pc300 : Nat.primeCounting 300 = 62 := OMA.A236566c2.sN 299 300 62 rfl (by norm_num) OMA.A236566c2.pc299
theorem OMA.A236566c2.pc301 : Nat.primeCounting 301 = 62 := OMA.A236566c2.sN 300 301 62 rfl (by norm_num) OMA.A236566c2.pc300
theorem OMA.A236566c2.pc302 : Nat.primeCounting 302 = 62 := OMA.A236566c2.sN 301 302 62 rfl (by norm_num) OMA.A236566c2.pc301
theorem OMA.A236566c2.pc303 : Nat.primeCounting 303 = 62 := OMA.A236566c2.sN 302 303 62 rfl (by norm_num) OMA.A236566c2.pc302
theorem OMA.A236566c2.pc304 : Nat.primeCounting 304 = 62 := OMA.A236566c2.sN 303 304 62 rfl (by norm_num) OMA.A236566c2.pc303
theorem OMA.A236566c2.pc305 : Nat.primeCounting 305 = 62 := OMA.A236566c2.sN 304 305 62 rfl (by norm_num) OMA.A236566c2.pc304
theorem OMA.A236566c2.pc306 : Nat.primeCounting 306 = 62 := OMA.A236566c2.sN 305 306 62 rfl (by norm_num) OMA.A236566c2.pc305
theorem OMA.A236566c2.pc307 : Nat.primeCounting 307 = 63 := OMA.A236566c2.sP 306 307 62 rfl (by norm_num) OMA.A236566c2.pc306
theorem OMA.A236566c2.pc308 : Nat.primeCounting 308 = 63 := OMA.A236566c2.sN 307 308 63 rfl (by norm_num) OMA.A236566c2.pc307
theorem OMA.A236566c2.pc309 : Nat.primeCounting 309 = 63 := OMA.A236566c2.sN 308 309 63 rfl (by norm_num) OMA.A236566c2.pc308
theorem OMA.A236566c2.pc310 : Nat.primeCounting 310 = 63 := OMA.A236566c2.sN 309 310 63 rfl (by norm_num) OMA.A236566c2.pc309
theorem OMA.A236566c2.pc311 : Nat.primeCounting 311 = 64 := OMA.A236566c2.sP 310 311 63 rfl (by norm_num) OMA.A236566c2.pc310
theorem OMA.A236566c2.pc312 : Nat.primeCounting 312 = 64 := OMA.A236566c2.sN 311 312 64 rfl (by norm_num) OMA.A236566c2.pc311
theorem OMA.A236566c2.pc313 : Nat.primeCounting 313 = 65 := OMA.A236566c2.sP 312 313 64 rfl (by norm_num) OMA.A236566c2.pc312
theorem OMA.A236566c2.pc314 : Nat.primeCounting 314 = 65 := OMA.A236566c2.sN 313 314 65 rfl (by norm_num) OMA.A236566c2.pc313
theorem OMA.A236566c2.pc315 : Nat.primeCounting 315 = 65 := OMA.A236566c2.sN 314 315 65 rfl (by norm_num) OMA.A236566c2.pc314
theorem OMA.A236566c2.pc316 : Nat.primeCounting 316 = 65 := OMA.A236566c2.sN 315 316 65 rfl (by norm_num) OMA.A236566c2.pc315
theorem OMA.A236566c2.pc317 : Nat.primeCounting 317 = 66 := OMA.A236566c2.sP 316 317 65 rfl (by norm_num) OMA.A236566c2.pc316
theorem OMA.A236566c2.pc318 : Nat.primeCounting 318 = 66 := OMA.A236566c2.sN 317 318 66 rfl (by norm_num) OMA.A236566c2.pc317
theorem OMA.A236566c2.pc319 : Nat.primeCounting 319 = 66 := OMA.A236566c2.sN 318 319 66 rfl (by norm_num) OMA.A236566c2.pc318
theorem OMA.A236566c2.pc320 : Nat.primeCounting 320 = 66 := OMA.A236566c2.sN 319 320 66 rfl (by norm_num) OMA.A236566c2.pc319
theorem OMA.A236566c2.pc321 : Nat.primeCounting 321 = 66 := OMA.A236566c2.sN 320 321 66 rfl (by norm_num) OMA.A236566c2.pc320
theorem OMA.A236566c2.pc322 : Nat.primeCounting 322 = 66 := OMA.A236566c2.sN 321 322 66 rfl (by norm_num) OMA.A236566c2.pc321
theorem OMA.A236566c2.pc323 : Nat.primeCounting 323 = 66 := OMA.A236566c2.sN 322 323 66 rfl (by norm_num) OMA.A236566c2.pc322
theorem OMA.A236566c2.pc324 : Nat.primeCounting 324 = 66 := OMA.A236566c2.sN 323 324 66 rfl (by norm_num) OMA.A236566c2.pc323
theorem OMA.A236566c2.pc325 : Nat.primeCounting 325 = 66 := OMA.A236566c2.sN 324 325 66 rfl (by norm_num) OMA.A236566c2.pc324
theorem OMA.A236566c2.pc326 : Nat.primeCounting 326 = 66 := OMA.A236566c2.sN 325 326 66 rfl (by norm_num) OMA.A236566c2.pc325
theorem OMA.A236566c2.pc327 : Nat.primeCounting 327 = 66 := OMA.A236566c2.sN 326 327 66 rfl (by norm_num) OMA.A236566c2.pc326
theorem OMA.A236566c2.pc328 : Nat.primeCounting 328 = 66 := OMA.A236566c2.sN 327 328 66 rfl (by norm_num) OMA.A236566c2.pc327
theorem OMA.A236566c2.pc329 : Nat.primeCounting 329 = 66 := OMA.A236566c2.sN 328 329 66 rfl (by norm_num) OMA.A236566c2.pc328
theorem OMA.A236566c2.pc330 : Nat.primeCounting 330 = 66 := OMA.A236566c2.sN 329 330 66 rfl (by norm_num) OMA.A236566c2.pc329
theorem OMA.A236566c2.pc331 : Nat.primeCounting 331 = 67 := OMA.A236566c2.sP 330 331 66 rfl (by norm_num) OMA.A236566c2.pc330
theorem OMA.A236566c2.pc332 : Nat.primeCounting 332 = 67 := OMA.A236566c2.sN 331 332 67 rfl (by norm_num) OMA.A236566c2.pc331
theorem OMA.A236566c2.pc333 : Nat.primeCounting 333 = 67 := OMA.A236566c2.sN 332 333 67 rfl (by norm_num) OMA.A236566c2.pc332
theorem OMA.A236566c2.pc334 : Nat.primeCounting 334 = 67 := OMA.A236566c2.sN 333 334 67 rfl (by norm_num) OMA.A236566c2.pc333
theorem OMA.A236566c2.pc335 : Nat.primeCounting 335 = 67 := OMA.A236566c2.sN 334 335 67 rfl (by norm_num) OMA.A236566c2.pc334
theorem OMA.A236566c2.pc336 : Nat.primeCounting 336 = 67 := OMA.A236566c2.sN 335 336 67 rfl (by norm_num) OMA.A236566c2.pc335
theorem OMA.A236566c2.pc337 : Nat.primeCounting 337 = 68 := OMA.A236566c2.sP 336 337 67 rfl (by norm_num) OMA.A236566c2.pc336
theorem OMA.A236566c2.pc338 : Nat.primeCounting 338 = 68 := OMA.A236566c2.sN 337 338 68 rfl (by norm_num) OMA.A236566c2.pc337
theorem OMA.A236566c2.pc339 : Nat.primeCounting 339 = 68 := OMA.A236566c2.sN 338 339 68 rfl (by norm_num) OMA.A236566c2.pc338
theorem OMA.A236566c2.pc340 : Nat.primeCounting 340 = 68 := OMA.A236566c2.sN 339 340 68 rfl (by norm_num) OMA.A236566c2.pc339
theorem OMA.A236566c2.pc341 : Nat.primeCounting 341 = 68 := OMA.A236566c2.sN 340 341 68 rfl (by norm_num) OMA.A236566c2.pc340
theorem OMA.A236566c2.pc342 : Nat.primeCounting 342 = 68 := OMA.A236566c2.sN 341 342 68 rfl (by norm_num) OMA.A236566c2.pc341
theorem OMA.A236566c2.pc343 : Nat.primeCounting 343 = 68 := OMA.A236566c2.sN 342 343 68 rfl (by norm_num) OMA.A236566c2.pc342
theorem OMA.A236566c2.pc344 : Nat.primeCounting 344 = 68 := OMA.A236566c2.sN 343 344 68 rfl (by norm_num) OMA.A236566c2.pc343
theorem OMA.A236566c2.pc345 : Nat.primeCounting 345 = 68 := OMA.A236566c2.sN 344 345 68 rfl (by norm_num) OMA.A236566c2.pc344
theorem OMA.A236566c2.pc346 : Nat.primeCounting 346 = 68 := OMA.A236566c2.sN 345 346 68 rfl (by norm_num) OMA.A236566c2.pc345
theorem OMA.A236566c2.pc347 : Nat.primeCounting 347 = 69 := OMA.A236566c2.sP 346 347 68 rfl (by norm_num) OMA.A236566c2.pc346
theorem OMA.A236566c2.pc348 : Nat.primeCounting 348 = 69 := OMA.A236566c2.sN 347 348 69 rfl (by norm_num) OMA.A236566c2.pc347
theorem OMA.A236566c2.pc349 : Nat.primeCounting 349 = 70 := OMA.A236566c2.sP 348 349 69 rfl (by norm_num) OMA.A236566c2.pc348
theorem OMA.A236566c2.pc350 : Nat.primeCounting 350 = 70 := OMA.A236566c2.sN 349 350 70 rfl (by norm_num) OMA.A236566c2.pc349
theorem OMA.A236566c2.pc351 : Nat.primeCounting 351 = 70 := OMA.A236566c2.sN 350 351 70 rfl (by norm_num) OMA.A236566c2.pc350
theorem OMA.A236566c2.pc352 : Nat.primeCounting 352 = 70 := OMA.A236566c2.sN 351 352 70 rfl (by norm_num) OMA.A236566c2.pc351
theorem OMA.A236566c2.pc353 : Nat.primeCounting 353 = 71 := OMA.A236566c2.sP 352 353 70 rfl (by norm_num) OMA.A236566c2.pc352
theorem OMA.A236566c2.pc354 : Nat.primeCounting 354 = 71 := OMA.A236566c2.sN 353 354 71 rfl (by norm_num) OMA.A236566c2.pc353
theorem OMA.A236566c2.pc355 : Nat.primeCounting 355 = 71 := OMA.A236566c2.sN 354 355 71 rfl (by norm_num) OMA.A236566c2.pc354
theorem OMA.A236566c2.pc356 : Nat.primeCounting 356 = 71 := OMA.A236566c2.sN 355 356 71 rfl (by norm_num) OMA.A236566c2.pc355
theorem OMA.A236566c2.pc357 : Nat.primeCounting 357 = 71 := OMA.A236566c2.sN 356 357 71 rfl (by norm_num) OMA.A236566c2.pc356
theorem OMA.A236566c2.pc358 : Nat.primeCounting 358 = 71 := OMA.A236566c2.sN 357 358 71 rfl (by norm_num) OMA.A236566c2.pc357
theorem OMA.A236566c2.pc359 : Nat.primeCounting 359 = 72 := OMA.A236566c2.sP 358 359 71 rfl (by norm_num) OMA.A236566c2.pc358
theorem OMA.A236566c2.pc360 : Nat.primeCounting 360 = 72 := OMA.A236566c2.sN 359 360 72 rfl (by norm_num) OMA.A236566c2.pc359
theorem OMA.A236566c2.pc361 : Nat.primeCounting 361 = 72 := OMA.A236566c2.sN 360 361 72 rfl (by norm_num) OMA.A236566c2.pc360
theorem OMA.A236566c2.pc362 : Nat.primeCounting 362 = 72 := OMA.A236566c2.sN 361 362 72 rfl (by norm_num) OMA.A236566c2.pc361
theorem OMA.A236566c2.pc363 : Nat.primeCounting 363 = 72 := OMA.A236566c2.sN 362 363 72 rfl (by norm_num) OMA.A236566c2.pc362
theorem OMA.A236566c2.pc364 : Nat.primeCounting 364 = 72 := OMA.A236566c2.sN 363 364 72 rfl (by norm_num) OMA.A236566c2.pc363
theorem OMA.A236566c2.pc365 : Nat.primeCounting 365 = 72 := OMA.A236566c2.sN 364 365 72 rfl (by norm_num) OMA.A236566c2.pc364
theorem OMA.A236566c2.pc366 : Nat.primeCounting 366 = 72 := OMA.A236566c2.sN 365 366 72 rfl (by norm_num) OMA.A236566c2.pc365
theorem OMA.A236566c2.pc367 : Nat.primeCounting 367 = 73 := OMA.A236566c2.sP 366 367 72 rfl (by norm_num) OMA.A236566c2.pc366
theorem OMA.A236566c2.pc368 : Nat.primeCounting 368 = 73 := OMA.A236566c2.sN 367 368 73 rfl (by norm_num) OMA.A236566c2.pc367
theorem OMA.A236566c2.pc369 : Nat.primeCounting 369 = 73 := OMA.A236566c2.sN 368 369 73 rfl (by norm_num) OMA.A236566c2.pc368
theorem OMA.A236566c2.pc370 : Nat.primeCounting 370 = 73 := OMA.A236566c2.sN 369 370 73 rfl (by norm_num) OMA.A236566c2.pc369
theorem OMA.A236566c2.pc371 : Nat.primeCounting 371 = 73 := OMA.A236566c2.sN 370 371 73 rfl (by norm_num) OMA.A236566c2.pc370
theorem OMA.A236566c2.pc372 : Nat.primeCounting 372 = 73 := OMA.A236566c2.sN 371 372 73 rfl (by norm_num) OMA.A236566c2.pc371
theorem OMA.A236566c2.pc373 : Nat.primeCounting 373 = 74 := OMA.A236566c2.sP 372 373 73 rfl (by norm_num) OMA.A236566c2.pc372
theorem OMA.A236566c2.pc374 : Nat.primeCounting 374 = 74 := OMA.A236566c2.sN 373 374 74 rfl (by norm_num) OMA.A236566c2.pc373
theorem OMA.A236566c2.pc375 : Nat.primeCounting 375 = 74 := OMA.A236566c2.sN 374 375 74 rfl (by norm_num) OMA.A236566c2.pc374
theorem OMA.A236566c2.pc376 : Nat.primeCounting 376 = 74 := OMA.A236566c2.sN 375 376 74 rfl (by norm_num) OMA.A236566c2.pc375
theorem OMA.A236566c2.pc377 : Nat.primeCounting 377 = 74 := OMA.A236566c2.sN 376 377 74 rfl (by norm_num) OMA.A236566c2.pc376
theorem OMA.A236566c2.pc378 : Nat.primeCounting 378 = 74 := OMA.A236566c2.sN 377 378 74 rfl (by norm_num) OMA.A236566c2.pc377
theorem OMA.A236566c2.pc379 : Nat.primeCounting 379 = 75 := OMA.A236566c2.sP 378 379 74 rfl (by norm_num) OMA.A236566c2.pc378
theorem OMA.A236566c2.pc380 : Nat.primeCounting 380 = 75 := OMA.A236566c2.sN 379 380 75 rfl (by norm_num) OMA.A236566c2.pc379
theorem OMA.A236566c2.pc381 : Nat.primeCounting 381 = 75 := OMA.A236566c2.sN 380 381 75 rfl (by norm_num) OMA.A236566c2.pc380
theorem OMA.A236566c2.pc382 : Nat.primeCounting 382 = 75 := OMA.A236566c2.sN 381 382 75 rfl (by norm_num) OMA.A236566c2.pc381
theorem OMA.A236566c2.pc383 : Nat.primeCounting 383 = 76 := OMA.A236566c2.sP 382 383 75 rfl (by norm_num) OMA.A236566c2.pc382
theorem OMA.A236566c2.pc384 : Nat.primeCounting 384 = 76 := OMA.A236566c2.sN 383 384 76 rfl (by norm_num) OMA.A236566c2.pc383
theorem OMA.A236566c2.pc385 : Nat.primeCounting 385 = 76 := OMA.A236566c2.sN 384 385 76 rfl (by norm_num) OMA.A236566c2.pc384
theorem OMA.A236566c2.pc386 : Nat.primeCounting 386 = 76 := OMA.A236566c2.sN 385 386 76 rfl (by norm_num) OMA.A236566c2.pc385
theorem OMA.A236566c2.pc387 : Nat.primeCounting 387 = 76 := OMA.A236566c2.sN 386 387 76 rfl (by norm_num) OMA.A236566c2.pc386
theorem OMA.A236566c2.pc388 : Nat.primeCounting 388 = 76 := OMA.A236566c2.sN 387 388 76 rfl (by norm_num) OMA.A236566c2.pc387
theorem OMA.A236566c2.pc389 : Nat.primeCounting 389 = 77 := OMA.A236566c2.sP 388 389 76 rfl (by norm_num) OMA.A236566c2.pc388
theorem OMA.A236566c2.pc390 : Nat.primeCounting 390 = 77 := OMA.A236566c2.sN 389 390 77 rfl (by norm_num) OMA.A236566c2.pc389
theorem OMA.A236566c2.pc391 : Nat.primeCounting 391 = 77 := OMA.A236566c2.sN 390 391 77 rfl (by norm_num) OMA.A236566c2.pc390
theorem OMA.A236566c2.pc392 : Nat.primeCounting 392 = 77 := OMA.A236566c2.sN 391 392 77 rfl (by norm_num) OMA.A236566c2.pc391
theorem OMA.A236566c2.pc393 : Nat.primeCounting 393 = 77 := OMA.A236566c2.sN 392 393 77 rfl (by norm_num) OMA.A236566c2.pc392
theorem OMA.A236566c2.pc394 : Nat.primeCounting 394 = 77 := OMA.A236566c2.sN 393 394 77 rfl (by norm_num) OMA.A236566c2.pc393
theorem OMA.A236566c2.pc395 : Nat.primeCounting 395 = 77 := OMA.A236566c2.sN 394 395 77 rfl (by norm_num) OMA.A236566c2.pc394
theorem OMA.A236566c2.pc396 : Nat.primeCounting 396 = 77 := OMA.A236566c2.sN 395 396 77 rfl (by norm_num) OMA.A236566c2.pc395
theorem OMA.A236566c2.pc397 : Nat.primeCounting 397 = 78 := OMA.A236566c2.sP 396 397 77 rfl (by norm_num) OMA.A236566c2.pc396
theorem OMA.A236566c2.pc398 : Nat.primeCounting 398 = 78 := OMA.A236566c2.sN 397 398 78 rfl (by norm_num) OMA.A236566c2.pc397
theorem OMA.A236566c2.pc399 : Nat.primeCounting 399 = 78 := OMA.A236566c2.sN 398 399 78 rfl (by norm_num) OMA.A236566c2.pc398
theorem OMA.A236566c2.pc400 : Nat.primeCounting 400 = 78 := OMA.A236566c2.sN 399 400 78 rfl (by norm_num) OMA.A236566c2.pc399
theorem OMA.A236566c2.pc401 : Nat.primeCounting 401 = 79 := OMA.A236566c2.sP 400 401 78 rfl (by norm_num) OMA.A236566c2.pc400
theorem OMA.A236566c2.pc402 : Nat.primeCounting 402 = 79 := OMA.A236566c2.sN 401 402 79 rfl (by norm_num) OMA.A236566c2.pc401
theorem OMA.A236566c2.pc403 : Nat.primeCounting 403 = 79 := OMA.A236566c2.sN 402 403 79 rfl (by norm_num) OMA.A236566c2.pc402
theorem OMA.A236566c2.pc404 : Nat.primeCounting 404 = 79 := OMA.A236566c2.sN 403 404 79 rfl (by norm_num) OMA.A236566c2.pc403
theorem OMA.A236566c2.pc405 : Nat.primeCounting 405 = 79 := OMA.A236566c2.sN 404 405 79 rfl (by norm_num) OMA.A236566c2.pc404
theorem OMA.A236566c2.pc406 : Nat.primeCounting 406 = 79 := OMA.A236566c2.sN 405 406 79 rfl (by norm_num) OMA.A236566c2.pc405
theorem OMA.A236566c2.pc407 : Nat.primeCounting 407 = 79 := OMA.A236566c2.sN 406 407 79 rfl (by norm_num) OMA.A236566c2.pc406
theorem OMA.A236566c2.pc408 : Nat.primeCounting 408 = 79 := OMA.A236566c2.sN 407 408 79 rfl (by norm_num) OMA.A236566c2.pc407
theorem OMA.A236566c2.pc409 : Nat.primeCounting 409 = 80 := OMA.A236566c2.sP 408 409 79 rfl (by norm_num) OMA.A236566c2.pc408
theorem OMA.A236566c2.pc410 : Nat.primeCounting 410 = 80 := OMA.A236566c2.sN 409 410 80 rfl (by norm_num) OMA.A236566c2.pc409
theorem OMA.A236566c2.pc411 : Nat.primeCounting 411 = 80 := OMA.A236566c2.sN 410 411 80 rfl (by norm_num) OMA.A236566c2.pc410
theorem OMA.A236566c2.pc412 : Nat.primeCounting 412 = 80 := OMA.A236566c2.sN 411 412 80 rfl (by norm_num) OMA.A236566c2.pc411
theorem OMA.A236566c2.pc413 : Nat.primeCounting 413 = 80 := OMA.A236566c2.sN 412 413 80 rfl (by norm_num) OMA.A236566c2.pc412
theorem OMA.A236566c2.pc414 : Nat.primeCounting 414 = 80 := OMA.A236566c2.sN 413 414 80 rfl (by norm_num) OMA.A236566c2.pc413
theorem OMA.A236566c2.pc415 : Nat.primeCounting 415 = 80 := OMA.A236566c2.sN 414 415 80 rfl (by norm_num) OMA.A236566c2.pc414
theorem OMA.A236566c2.pc416 : Nat.primeCounting 416 = 80 := OMA.A236566c2.sN 415 416 80 rfl (by norm_num) OMA.A236566c2.pc415
theorem OMA.A236566c2.pc417 : Nat.primeCounting 417 = 80 := OMA.A236566c2.sN 416 417 80 rfl (by norm_num) OMA.A236566c2.pc416
theorem OMA.A236566c2.pc418 : Nat.primeCounting 418 = 80 := OMA.A236566c2.sN 417 418 80 rfl (by norm_num) OMA.A236566c2.pc417
theorem OMA.A236566c2.pc419 : Nat.primeCounting 419 = 81 := OMA.A236566c2.sP 418 419 80 rfl (by norm_num) OMA.A236566c2.pc418
theorem OMA.A236566c2.pc420 : Nat.primeCounting 420 = 81 := OMA.A236566c2.sN 419 420 81 rfl (by norm_num) OMA.A236566c2.pc419
theorem OMA.A236566c2.pc421 : Nat.primeCounting 421 = 82 := OMA.A236566c2.sP 420 421 81 rfl (by norm_num) OMA.A236566c2.pc420
theorem OMA.A236566c2.pc422 : Nat.primeCounting 422 = 82 := OMA.A236566c2.sN 421 422 82 rfl (by norm_num) OMA.A236566c2.pc421
theorem OMA.A236566c2.pc423 : Nat.primeCounting 423 = 82 := OMA.A236566c2.sN 422 423 82 rfl (by norm_num) OMA.A236566c2.pc422
theorem OMA.A236566c2.pc424 : Nat.primeCounting 424 = 82 := OMA.A236566c2.sN 423 424 82 rfl (by norm_num) OMA.A236566c2.pc423
theorem OMA.A236566c2.pc425 : Nat.primeCounting 425 = 82 := OMA.A236566c2.sN 424 425 82 rfl (by norm_num) OMA.A236566c2.pc424
theorem OMA.A236566c2.pc426 : Nat.primeCounting 426 = 82 := OMA.A236566c2.sN 425 426 82 rfl (by norm_num) OMA.A236566c2.pc425
theorem OMA.A236566c2.pc427 : Nat.primeCounting 427 = 82 := OMA.A236566c2.sN 426 427 82 rfl (by norm_num) OMA.A236566c2.pc426
theorem OMA.A236566c2.pc428 : Nat.primeCounting 428 = 82 := OMA.A236566c2.sN 427 428 82 rfl (by norm_num) OMA.A236566c2.pc427
theorem OMA.A236566c2.pc429 : Nat.primeCounting 429 = 82 := OMA.A236566c2.sN 428 429 82 rfl (by norm_num) OMA.A236566c2.pc428
theorem OMA.A236566c2.pc430 : Nat.primeCounting 430 = 82 := OMA.A236566c2.sN 429 430 82 rfl (by norm_num) OMA.A236566c2.pc429
theorem OMA.A236566c2.pc431 : Nat.primeCounting 431 = 83 := OMA.A236566c2.sP 430 431 82 rfl (by norm_num) OMA.A236566c2.pc430
theorem OMA.A236566c2.pc432 : Nat.primeCounting 432 = 83 := OMA.A236566c2.sN 431 432 83 rfl (by norm_num) OMA.A236566c2.pc431
theorem OMA.A236566c2.pc433 : Nat.primeCounting 433 = 84 := OMA.A236566c2.sP 432 433 83 rfl (by norm_num) OMA.A236566c2.pc432
theorem OMA.A236566c2.pc434 : Nat.primeCounting 434 = 84 := OMA.A236566c2.sN 433 434 84 rfl (by norm_num) OMA.A236566c2.pc433
theorem OMA.A236566c2.pc435 : Nat.primeCounting 435 = 84 := OMA.A236566c2.sN 434 435 84 rfl (by norm_num) OMA.A236566c2.pc434
theorem OMA.A236566c2.pc436 : Nat.primeCounting 436 = 84 := OMA.A236566c2.sN 435 436 84 rfl (by norm_num) OMA.A236566c2.pc435
theorem OMA.A236566c2.pc437 : Nat.primeCounting 437 = 84 := OMA.A236566c2.sN 436 437 84 rfl (by norm_num) OMA.A236566c2.pc436
theorem OMA.A236566c2.pc438 : Nat.primeCounting 438 = 84 := OMA.A236566c2.sN 437 438 84 rfl (by norm_num) OMA.A236566c2.pc437
theorem OMA.A236566c2.pc439 : Nat.primeCounting 439 = 85 := OMA.A236566c2.sP 438 439 84 rfl (by norm_num) OMA.A236566c2.pc438
theorem OMA.A236566c2.pc440 : Nat.primeCounting 440 = 85 := OMA.A236566c2.sN 439 440 85 rfl (by norm_num) OMA.A236566c2.pc439
theorem OMA.A236566c2.pc441 : Nat.primeCounting 441 = 85 := OMA.A236566c2.sN 440 441 85 rfl (by norm_num) OMA.A236566c2.pc440
theorem OMA.A236566c2.pc442 : Nat.primeCounting 442 = 85 := OMA.A236566c2.sN 441 442 85 rfl (by norm_num) OMA.A236566c2.pc441
theorem OMA.A236566c2.pc443 : Nat.primeCounting 443 = 86 := OMA.A236566c2.sP 442 443 85 rfl (by norm_num) OMA.A236566c2.pc442
theorem OMA.A236566c2.pc444 : Nat.primeCounting 444 = 86 := OMA.A236566c2.sN 443 444 86 rfl (by norm_num) OMA.A236566c2.pc443
theorem OMA.A236566c2.pc445 : Nat.primeCounting 445 = 86 := OMA.A236566c2.sN 444 445 86 rfl (by norm_num) OMA.A236566c2.pc444
theorem OMA.A236566c2.pc446 : Nat.primeCounting 446 = 86 := OMA.A236566c2.sN 445 446 86 rfl (by norm_num) OMA.A236566c2.pc445
theorem OMA.A236566c2.pc447 : Nat.primeCounting 447 = 86 := OMA.A236566c2.sN 446 447 86 rfl (by norm_num) OMA.A236566c2.pc446
theorem OMA.A236566c2.pc448 : Nat.primeCounting 448 = 86 := OMA.A236566c2.sN 447 448 86 rfl (by norm_num) OMA.A236566c2.pc447
theorem OMA.A236566c2.pc449 : Nat.primeCounting 449 = 87 := OMA.A236566c2.sP 448 449 86 rfl (by norm_num) OMA.A236566c2.pc448
theorem OMA.A236566c2.pc450 : Nat.primeCounting 450 = 87 := OMA.A236566c2.sN 449 450 87 rfl (by norm_num) OMA.A236566c2.pc449
theorem OMA.A236566c2.pc451 : Nat.primeCounting 451 = 87 := OMA.A236566c2.sN 450 451 87 rfl (by norm_num) OMA.A236566c2.pc450
theorem OMA.A236566c2.pc452 : Nat.primeCounting 452 = 87 := OMA.A236566c2.sN 451 452 87 rfl (by norm_num) OMA.A236566c2.pc451
theorem OMA.A236566c2.pc453 : Nat.primeCounting 453 = 87 := OMA.A236566c2.sN 452 453 87 rfl (by norm_num) OMA.A236566c2.pc452
theorem OMA.A236566c2.pc454 : Nat.primeCounting 454 = 87 := OMA.A236566c2.sN 453 454 87 rfl (by norm_num) OMA.A236566c2.pc453
theorem OMA.A236566c2.pc455 : Nat.primeCounting 455 = 87 := OMA.A236566c2.sN 454 455 87 rfl (by norm_num) OMA.A236566c2.pc454
theorem OMA.A236566c2.pc456 : Nat.primeCounting 456 = 87 := OMA.A236566c2.sN 455 456 87 rfl (by norm_num) OMA.A236566c2.pc455
theorem OMA.A236566c2.pc457 : Nat.primeCounting 457 = 88 := OMA.A236566c2.sP 456 457 87 rfl (by norm_num) OMA.A236566c2.pc456
theorem OMA.A236566c2.pc458 : Nat.primeCounting 458 = 88 := OMA.A236566c2.sN 457 458 88 rfl (by norm_num) OMA.A236566c2.pc457
theorem OMA.A236566c2.pc459 : Nat.primeCounting 459 = 88 := OMA.A236566c2.sN 458 459 88 rfl (by norm_num) OMA.A236566c2.pc458
theorem OMA.A236566c2.pc460 : Nat.primeCounting 460 = 88 := OMA.A236566c2.sN 459 460 88 rfl (by norm_num) OMA.A236566c2.pc459
theorem OMA.A236566c2.pc461 : Nat.primeCounting 461 = 89 := OMA.A236566c2.sP 460 461 88 rfl (by norm_num) OMA.A236566c2.pc460
theorem OMA.A236566c2.pc462 : Nat.primeCounting 462 = 89 := OMA.A236566c2.sN 461 462 89 rfl (by norm_num) OMA.A236566c2.pc461
theorem OMA.A236566c2.pc463 : Nat.primeCounting 463 = 90 := OMA.A236566c2.sP 462 463 89 rfl (by norm_num) OMA.A236566c2.pc462
theorem OMA.A236566c2.pc464 : Nat.primeCounting 464 = 90 := OMA.A236566c2.sN 463 464 90 rfl (by norm_num) OMA.A236566c2.pc463
theorem OMA.A236566c2.pc465 : Nat.primeCounting 465 = 90 := OMA.A236566c2.sN 464 465 90 rfl (by norm_num) OMA.A236566c2.pc464
theorem OMA.A236566c2.pc466 : Nat.primeCounting 466 = 90 := OMA.A236566c2.sN 465 466 90 rfl (by norm_num) OMA.A236566c2.pc465
theorem OMA.A236566c2.pc467 : Nat.primeCounting 467 = 91 := OMA.A236566c2.sP 466 467 90 rfl (by norm_num) OMA.A236566c2.pc466
theorem OMA.A236566c2.pc468 : Nat.primeCounting 468 = 91 := OMA.A236566c2.sN 467 468 91 rfl (by norm_num) OMA.A236566c2.pc467
theorem OMA.A236566c2.pc469 : Nat.primeCounting 469 = 91 := OMA.A236566c2.sN 468 469 91 rfl (by norm_num) OMA.A236566c2.pc468
theorem OMA.A236566c2.pc470 : Nat.primeCounting 470 = 91 := OMA.A236566c2.sN 469 470 91 rfl (by norm_num) OMA.A236566c2.pc469
theorem OMA.A236566c2.pc471 : Nat.primeCounting 471 = 91 := OMA.A236566c2.sN 470 471 91 rfl (by norm_num) OMA.A236566c2.pc470
theorem OMA.A236566c2.pc472 : Nat.primeCounting 472 = 91 := OMA.A236566c2.sN 471 472 91 rfl (by norm_num) OMA.A236566c2.pc471
theorem OMA.A236566c2.pc473 : Nat.primeCounting 473 = 91 := OMA.A236566c2.sN 472 473 91 rfl (by norm_num) OMA.A236566c2.pc472
theorem OMA.A236566c2.pc474 : Nat.primeCounting 474 = 91 := OMA.A236566c2.sN 473 474 91 rfl (by norm_num) OMA.A236566c2.pc473
theorem OMA.A236566c2.pc475 : Nat.primeCounting 475 = 91 := OMA.A236566c2.sN 474 475 91 rfl (by norm_num) OMA.A236566c2.pc474
theorem OMA.A236566c2.pc476 : Nat.primeCounting 476 = 91 := OMA.A236566c2.sN 475 476 91 rfl (by norm_num) OMA.A236566c2.pc475
theorem OMA.A236566c2.pc477 : Nat.primeCounting 477 = 91 := OMA.A236566c2.sN 476 477 91 rfl (by norm_num) OMA.A236566c2.pc476
theorem OMA.A236566c2.pc478 : Nat.primeCounting 478 = 91 := OMA.A236566c2.sN 477 478 91 rfl (by norm_num) OMA.A236566c2.pc477
theorem OMA.A236566c2.pc479 : Nat.primeCounting 479 = 92 := OMA.A236566c2.sP 478 479 91 rfl (by norm_num) OMA.A236566c2.pc478
theorem OMA.A236566c2.pc480 : Nat.primeCounting 480 = 92 := OMA.A236566c2.sN 479 480 92 rfl (by norm_num) OMA.A236566c2.pc479
theorem OMA.A236566c2.pc481 : Nat.primeCounting 481 = 92 := OMA.A236566c2.sN 480 481 92 rfl (by norm_num) OMA.A236566c2.pc480
theorem OMA.A236566c2.pc482 : Nat.primeCounting 482 = 92 := OMA.A236566c2.sN 481 482 92 rfl (by norm_num) OMA.A236566c2.pc481
theorem OMA.A236566c2.pc483 : Nat.primeCounting 483 = 92 := OMA.A236566c2.sN 482 483 92 rfl (by norm_num) OMA.A236566c2.pc482
theorem OMA.A236566c2.pc484 : Nat.primeCounting 484 = 92 := OMA.A236566c2.sN 483 484 92 rfl (by norm_num) OMA.A236566c2.pc483
theorem OMA.A236566c2.pc485 : Nat.primeCounting 485 = 92 := OMA.A236566c2.sN 484 485 92 rfl (by norm_num) OMA.A236566c2.pc484
theorem OMA.A236566c2.pc486 : Nat.primeCounting 486 = 92 := OMA.A236566c2.sN 485 486 92 rfl (by norm_num) OMA.A236566c2.pc485
theorem OMA.A236566c2.pc487 : Nat.primeCounting 487 = 93 := OMA.A236566c2.sP 486 487 92 rfl (by norm_num) OMA.A236566c2.pc486
theorem OMA.A236566c2.pc488 : Nat.primeCounting 488 = 93 := OMA.A236566c2.sN 487 488 93 rfl (by norm_num) OMA.A236566c2.pc487
theorem OMA.A236566c2.pc489 : Nat.primeCounting 489 = 93 := OMA.A236566c2.sN 488 489 93 rfl (by norm_num) OMA.A236566c2.pc488
theorem OMA.A236566c2.pc490 : Nat.primeCounting 490 = 93 := OMA.A236566c2.sN 489 490 93 rfl (by norm_num) OMA.A236566c2.pc489
theorem OMA.A236566c2.pc491 : Nat.primeCounting 491 = 94 := OMA.A236566c2.sP 490 491 93 rfl (by norm_num) OMA.A236566c2.pc490
theorem OMA.A236566c2.pc492 : Nat.primeCounting 492 = 94 := OMA.A236566c2.sN 491 492 94 rfl (by norm_num) OMA.A236566c2.pc491
theorem OMA.A236566c2.pc493 : Nat.primeCounting 493 = 94 := OMA.A236566c2.sN 492 493 94 rfl (by norm_num) OMA.A236566c2.pc492
theorem OMA.A236566c2.pc494 : Nat.primeCounting 494 = 94 := OMA.A236566c2.sN 493 494 94 rfl (by norm_num) OMA.A236566c2.pc493
theorem OMA.A236566c2.pc495 : Nat.primeCounting 495 = 94 := OMA.A236566c2.sN 494 495 94 rfl (by norm_num) OMA.A236566c2.pc494
theorem OMA.A236566c2.pc496 : Nat.primeCounting 496 = 94 := OMA.A236566c2.sN 495 496 94 rfl (by norm_num) OMA.A236566c2.pc495
theorem OMA.A236566c2.pc497 : Nat.primeCounting 497 = 94 := OMA.A236566c2.sN 496 497 94 rfl (by norm_num) OMA.A236566c2.pc496
theorem OMA.A236566c2.pc498 : Nat.primeCounting 498 = 94 := OMA.A236566c2.sN 497 498 94 rfl (by norm_num) OMA.A236566c2.pc497
theorem OMA.A236566c2.pc499 : Nat.primeCounting 499 = 95 := OMA.A236566c2.sP 498 499 94 rfl (by norm_num) OMA.A236566c2.pc498
theorem OMA.A236566c2.pc500 : Nat.primeCounting 500 = 95 := OMA.A236566c2.sN 499 500 95 rfl (by norm_num) OMA.A236566c2.pc499
theorem OMA.A236566c2.pc501 : Nat.primeCounting 501 = 95 := OMA.A236566c2.sN 500 501 95 rfl (by norm_num) OMA.A236566c2.pc500
theorem OMA.A236566c2.pc502 : Nat.primeCounting 502 = 95 := OMA.A236566c2.sN 501 502 95 rfl (by norm_num) OMA.A236566c2.pc501
theorem OMA.A236566c2.pc503 : Nat.primeCounting 503 = 96 := OMA.A236566c2.sP 502 503 95 rfl (by norm_num) OMA.A236566c2.pc502
theorem OMA.A236566c2.pc504 : Nat.primeCounting 504 = 96 := OMA.A236566c2.sN 503 504 96 rfl (by norm_num) OMA.A236566c2.pc503
theorem OMA.A236566c2.pc505 : Nat.primeCounting 505 = 96 := OMA.A236566c2.sN 504 505 96 rfl (by norm_num) OMA.A236566c2.pc504
theorem OMA.A236566c2.pc506 : Nat.primeCounting 506 = 96 := OMA.A236566c2.sN 505 506 96 rfl (by norm_num) OMA.A236566c2.pc505
theorem OMA.A236566c2.pc507 : Nat.primeCounting 507 = 96 := OMA.A236566c2.sN 506 507 96 rfl (by norm_num) OMA.A236566c2.pc506
theorem OMA.A236566c2.pc508 : Nat.primeCounting 508 = 96 := OMA.A236566c2.sN 507 508 96 rfl (by norm_num) OMA.A236566c2.pc507
theorem OMA.A236566c2.pc509 : Nat.primeCounting 509 = 97 := OMA.A236566c2.sP 508 509 96 rfl (by norm_num) OMA.A236566c2.pc508
theorem OMA.A236566c2.pc510 : Nat.primeCounting 510 = 97 := OMA.A236566c2.sN 509 510 97 rfl (by norm_num) OMA.A236566c2.pc509
theorem OMA.A236566c2.pc511 : Nat.primeCounting 511 = 97 := OMA.A236566c2.sN 510 511 97 rfl (by norm_num) OMA.A236566c2.pc510
theorem OMA.A236566c2.pc512 : Nat.primeCounting 512 = 97 := OMA.A236566c2.sN 511 512 97 rfl (by norm_num) OMA.A236566c2.pc511
theorem OMA.A236566c2.pc513 : Nat.primeCounting 513 = 97 := OMA.A236566c2.sN 512 513 97 rfl (by norm_num) OMA.A236566c2.pc512
theorem OMA.A236566c2.pc514 : Nat.primeCounting 514 = 97 := OMA.A236566c2.sN 513 514 97 rfl (by norm_num) OMA.A236566c2.pc513
theorem OMA.A236566c2.pc515 : Nat.primeCounting 515 = 97 := OMA.A236566c2.sN 514 515 97 rfl (by norm_num) OMA.A236566c2.pc514
theorem OMA.A236566c2.pc516 : Nat.primeCounting 516 = 97 := OMA.A236566c2.sN 515 516 97 rfl (by norm_num) OMA.A236566c2.pc515
theorem OMA.A236566c2.pc517 : Nat.primeCounting 517 = 97 := OMA.A236566c2.sN 516 517 97 rfl (by norm_num) OMA.A236566c2.pc516
theorem OMA.A236566c2.pc518 : Nat.primeCounting 518 = 97 := OMA.A236566c2.sN 517 518 97 rfl (by norm_num) OMA.A236566c2.pc517
theorem OMA.A236566c2.pc519 : Nat.primeCounting 519 = 97 := OMA.A236566c2.sN 518 519 97 rfl (by norm_num) OMA.A236566c2.pc518
theorem OMA.A236566c2.pc520 : Nat.primeCounting 520 = 97 := OMA.A236566c2.sN 519 520 97 rfl (by norm_num) OMA.A236566c2.pc519
theorem OMA.A236566c2.pc521 : Nat.primeCounting 521 = 98 := OMA.A236566c2.sP 520 521 97 rfl (by norm_num) OMA.A236566c2.pc520
theorem OMA.A236566c2.pc522 : Nat.primeCounting 522 = 98 := OMA.A236566c2.sN 521 522 98 rfl (by norm_num) OMA.A236566c2.pc521
theorem OMA.A236566c2.pc523 : Nat.primeCounting 523 = 99 := OMA.A236566c2.sP 522 523 98 rfl (by norm_num) OMA.A236566c2.pc522
theorem OMA.A236566c2.pc524 : Nat.primeCounting 524 = 99 := OMA.A236566c2.sN 523 524 99 rfl (by norm_num) OMA.A236566c2.pc523
theorem OMA.A236566c2.pc525 : Nat.primeCounting 525 = 99 := OMA.A236566c2.sN 524 525 99 rfl (by norm_num) OMA.A236566c2.pc524
theorem OMA.A236566c2.pc526 : Nat.primeCounting 526 = 99 := OMA.A236566c2.sN 525 526 99 rfl (by norm_num) OMA.A236566c2.pc525
theorem OMA.A236566c2.pc527 : Nat.primeCounting 527 = 99 := OMA.A236566c2.sN 526 527 99 rfl (by norm_num) OMA.A236566c2.pc526
theorem OMA.A236566c2.pc528 : Nat.primeCounting 528 = 99 := OMA.A236566c2.sN 527 528 99 rfl (by norm_num) OMA.A236566c2.pc527
theorem OMA.A236566c2.pc529 : Nat.primeCounting 529 = 99 := OMA.A236566c2.sN 528 529 99 rfl (by norm_num) OMA.A236566c2.pc528
theorem OMA.A236566c2.pc530 : Nat.primeCounting 530 = 99 := OMA.A236566c2.sN 529 530 99 rfl (by norm_num) OMA.A236566c2.pc529
theorem OMA.A236566c2.pc531 : Nat.primeCounting 531 = 99 := OMA.A236566c2.sN 530 531 99 rfl (by norm_num) OMA.A236566c2.pc530
theorem OMA.A236566c2.pc532 : Nat.primeCounting 532 = 99 := OMA.A236566c2.sN 531 532 99 rfl (by norm_num) OMA.A236566c2.pc531
theorem OMA.A236566c2.pc533 : Nat.primeCounting 533 = 99 := OMA.A236566c2.sN 532 533 99 rfl (by norm_num) OMA.A236566c2.pc532
theorem OMA.A236566c2.pc534 : Nat.primeCounting 534 = 99 := OMA.A236566c2.sN 533 534 99 rfl (by norm_num) OMA.A236566c2.pc533
theorem OMA.A236566c2.pc535 : Nat.primeCounting 535 = 99 := OMA.A236566c2.sN 534 535 99 rfl (by norm_num) OMA.A236566c2.pc534
theorem OMA.A236566c2.pc536 : Nat.primeCounting 536 = 99 := OMA.A236566c2.sN 535 536 99 rfl (by norm_num) OMA.A236566c2.pc535
theorem OMA.A236566c2.pc537 : Nat.primeCounting 537 = 99 := OMA.A236566c2.sN 536 537 99 rfl (by norm_num) OMA.A236566c2.pc536
theorem OMA.A236566c2.pc538 : Nat.primeCounting 538 = 99 := OMA.A236566c2.sN 537 538 99 rfl (by norm_num) OMA.A236566c2.pc537
theorem OMA.A236566c2.pc539 : Nat.primeCounting 539 = 99 := OMA.A236566c2.sN 538 539 99 rfl (by norm_num) OMA.A236566c2.pc538
theorem OMA.A236566c2.pc540 : Nat.primeCounting 540 = 99 := OMA.A236566c2.sN 539 540 99 rfl (by norm_num) OMA.A236566c2.pc539
theorem OMA.A236566c2.pc541 : Nat.primeCounting 541 = 100 := OMA.A236566c2.sP 540 541 99 rfl (by norm_num) OMA.A236566c2.pc540
theorem OMA.A236566c2.pc542 : Nat.primeCounting 542 = 100 := OMA.A236566c2.sN 541 542 100 rfl (by norm_num) OMA.A236566c2.pc541
theorem OMA.A236566c2.pc543 : Nat.primeCounting 543 = 100 := OMA.A236566c2.sN 542 543 100 rfl (by norm_num) OMA.A236566c2.pc542
theorem OMA.A236566c2.pc544 : Nat.primeCounting 544 = 100 := OMA.A236566c2.sN 543 544 100 rfl (by norm_num) OMA.A236566c2.pc543
theorem OMA.A236566c2.pc545 : Nat.primeCounting 545 = 100 := OMA.A236566c2.sN 544 545 100 rfl (by norm_num) OMA.A236566c2.pc544
theorem OMA.A236566c2.pc546 : Nat.primeCounting 546 = 100 := OMA.A236566c2.sN 545 546 100 rfl (by norm_num) OMA.A236566c2.pc545
theorem OMA.A236566c2.pc547 : Nat.primeCounting 547 = 101 := OMA.A236566c2.sP 546 547 100 rfl (by norm_num) OMA.A236566c2.pc546
theorem OMA.A236566c2.pc548 : Nat.primeCounting 548 = 101 := OMA.A236566c2.sN 547 548 101 rfl (by norm_num) OMA.A236566c2.pc547
theorem OMA.A236566c2.pc549 : Nat.primeCounting 549 = 101 := OMA.A236566c2.sN 548 549 101 rfl (by norm_num) OMA.A236566c2.pc548
theorem OMA.A236566c2.pc550 : Nat.primeCounting 550 = 101 := OMA.A236566c2.sN 549 550 101 rfl (by norm_num) OMA.A236566c2.pc549
theorem OMA.A236566c2.pc551 : Nat.primeCounting 551 = 101 := OMA.A236566c2.sN 550 551 101 rfl (by norm_num) OMA.A236566c2.pc550
theorem OMA.A236566c2.pc552 : Nat.primeCounting 552 = 101 := OMA.A236566c2.sN 551 552 101 rfl (by norm_num) OMA.A236566c2.pc551
theorem OMA.A236566c2.pc553 : Nat.primeCounting 553 = 101 := OMA.A236566c2.sN 552 553 101 rfl (by norm_num) OMA.A236566c2.pc552
theorem OMA.A236566c2.pc554 : Nat.primeCounting 554 = 101 := OMA.A236566c2.sN 553 554 101 rfl (by norm_num) OMA.A236566c2.pc553
theorem OMA.A236566c2.pc555 : Nat.primeCounting 555 = 101 := OMA.A236566c2.sN 554 555 101 rfl (by norm_num) OMA.A236566c2.pc554
theorem OMA.A236566c2.pc556 : Nat.primeCounting 556 = 101 := OMA.A236566c2.sN 555 556 101 rfl (by norm_num) OMA.A236566c2.pc555
theorem OMA.A236566c2.pc557 : Nat.primeCounting 557 = 102 := OMA.A236566c2.sP 556 557 101 rfl (by norm_num) OMA.A236566c2.pc556
theorem OMA.A236566c2.pc558 : Nat.primeCounting 558 = 102 := OMA.A236566c2.sN 557 558 102 rfl (by norm_num) OMA.A236566c2.pc557
theorem OMA.A236566c2.pc559 : Nat.primeCounting 559 = 102 := OMA.A236566c2.sN 558 559 102 rfl (by norm_num) OMA.A236566c2.pc558
theorem OMA.A236566c2.pc560 : Nat.primeCounting 560 = 102 := OMA.A236566c2.sN 559 560 102 rfl (by norm_num) OMA.A236566c2.pc559
theorem OMA.A236566c2.pc561 : Nat.primeCounting 561 = 102 := OMA.A236566c2.sN 560 561 102 rfl (by norm_num) OMA.A236566c2.pc560
theorem OMA.A236566c2.pc562 : Nat.primeCounting 562 = 102 := OMA.A236566c2.sN 561 562 102 rfl (by norm_num) OMA.A236566c2.pc561
theorem OMA.A236566c2.pc563 : Nat.primeCounting 563 = 103 := OMA.A236566c2.sP 562 563 102 rfl (by norm_num) OMA.A236566c2.pc562
theorem OMA.A236566c2.pc564 : Nat.primeCounting 564 = 103 := OMA.A236566c2.sN 563 564 103 rfl (by norm_num) OMA.A236566c2.pc563
theorem OMA.A236566c2.pc565 : Nat.primeCounting 565 = 103 := OMA.A236566c2.sN 564 565 103 rfl (by norm_num) OMA.A236566c2.pc564
theorem OMA.A236566c2.pc566 : Nat.primeCounting 566 = 103 := OMA.A236566c2.sN 565 566 103 rfl (by norm_num) OMA.A236566c2.pc565
theorem OMA.A236566c2.pc567 : Nat.primeCounting 567 = 103 := OMA.A236566c2.sN 566 567 103 rfl (by norm_num) OMA.A236566c2.pc566
theorem OMA.A236566c2.pc568 : Nat.primeCounting 568 = 103 := OMA.A236566c2.sN 567 568 103 rfl (by norm_num) OMA.A236566c2.pc567
theorem OMA.A236566c2.pc569 : Nat.primeCounting 569 = 104 := OMA.A236566c2.sP 568 569 103 rfl (by norm_num) OMA.A236566c2.pc568
theorem OMA.A236566c2.pc570 : Nat.primeCounting 570 = 104 := OMA.A236566c2.sN 569 570 104 rfl (by norm_num) OMA.A236566c2.pc569
theorem OMA.A236566c2.pc571 : Nat.primeCounting 571 = 105 := OMA.A236566c2.sP 570 571 104 rfl (by norm_num) OMA.A236566c2.pc570
theorem OMA.A236566c2.pc572 : Nat.primeCounting 572 = 105 := OMA.A236566c2.sN 571 572 105 rfl (by norm_num) OMA.A236566c2.pc571
theorem OMA.A236566c2.pc573 : Nat.primeCounting 573 = 105 := OMA.A236566c2.sN 572 573 105 rfl (by norm_num) OMA.A236566c2.pc572
theorem OMA.A236566c2.pc574 : Nat.primeCounting 574 = 105 := OMA.A236566c2.sN 573 574 105 rfl (by norm_num) OMA.A236566c2.pc573
theorem OMA.A236566c2.pc575 : Nat.primeCounting 575 = 105 := OMA.A236566c2.sN 574 575 105 rfl (by norm_num) OMA.A236566c2.pc574
theorem OMA.A236566c2.pc576 : Nat.primeCounting 576 = 105 := OMA.A236566c2.sN 575 576 105 rfl (by norm_num) OMA.A236566c2.pc575
theorem OMA.A236566c2.pc577 : Nat.primeCounting 577 = 106 := OMA.A236566c2.sP 576 577 105 rfl (by norm_num) OMA.A236566c2.pc576
theorem OMA.A236566c2.pc578 : Nat.primeCounting 578 = 106 := OMA.A236566c2.sN 577 578 106 rfl (by norm_num) OMA.A236566c2.pc577
theorem OMA.A236566c2.pc579 : Nat.primeCounting 579 = 106 := OMA.A236566c2.sN 578 579 106 rfl (by norm_num) OMA.A236566c2.pc578
theorem OMA.A236566c2.pc580 : Nat.primeCounting 580 = 106 := OMA.A236566c2.sN 579 580 106 rfl (by norm_num) OMA.A236566c2.pc579
theorem OMA.A236566c2.pc581 : Nat.primeCounting 581 = 106 := OMA.A236566c2.sN 580 581 106 rfl (by norm_num) OMA.A236566c2.pc580
theorem OMA.A236566c2.pc582 : Nat.primeCounting 582 = 106 := OMA.A236566c2.sN 581 582 106 rfl (by norm_num) OMA.A236566c2.pc581
theorem OMA.A236566c2.pc583 : Nat.primeCounting 583 = 106 := OMA.A236566c2.sN 582 583 106 rfl (by norm_num) OMA.A236566c2.pc582
theorem OMA.A236566c2.pc584 : Nat.primeCounting 584 = 106 := OMA.A236566c2.sN 583 584 106 rfl (by norm_num) OMA.A236566c2.pc583
theorem OMA.A236566c2.pc585 : Nat.primeCounting 585 = 106 := OMA.A236566c2.sN 584 585 106 rfl (by norm_num) OMA.A236566c2.pc584
theorem OMA.A236566c2.pc586 : Nat.primeCounting 586 = 106 := OMA.A236566c2.sN 585 586 106 rfl (by norm_num) OMA.A236566c2.pc585
theorem OMA.A236566c2.pc587 : Nat.primeCounting 587 = 107 := OMA.A236566c2.sP 586 587 106 rfl (by norm_num) OMA.A236566c2.pc586
theorem OMA.A236566c2.pc588 : Nat.primeCounting 588 = 107 := OMA.A236566c2.sN 587 588 107 rfl (by norm_num) OMA.A236566c2.pc587
theorem OMA.A236566c2.pc589 : Nat.primeCounting 589 = 107 := OMA.A236566c2.sN 588 589 107 rfl (by norm_num) OMA.A236566c2.pc588
theorem OMA.A236566c2.pc590 : Nat.primeCounting 590 = 107 := OMA.A236566c2.sN 589 590 107 rfl (by norm_num) OMA.A236566c2.pc589
theorem OMA.A236566c2.pc591 : Nat.primeCounting 591 = 107 := OMA.A236566c2.sN 590 591 107 rfl (by norm_num) OMA.A236566c2.pc590
theorem OMA.A236566c2.pc592 : Nat.primeCounting 592 = 107 := OMA.A236566c2.sN 591 592 107 rfl (by norm_num) OMA.A236566c2.pc591
theorem OMA.A236566c2.pc593 : Nat.primeCounting 593 = 108 := OMA.A236566c2.sP 592 593 107 rfl (by norm_num) OMA.A236566c2.pc592
theorem OMA.A236566c2.pc594 : Nat.primeCounting 594 = 108 := OMA.A236566c2.sN 593 594 108 rfl (by norm_num) OMA.A236566c2.pc593
theorem OMA.A236566c2.pc595 : Nat.primeCounting 595 = 108 := OMA.A236566c2.sN 594 595 108 rfl (by norm_num) OMA.A236566c2.pc594
theorem OMA.A236566c2.pc596 : Nat.primeCounting 596 = 108 := OMA.A236566c2.sN 595 596 108 rfl (by norm_num) OMA.A236566c2.pc595
theorem OMA.A236566c2.pc597 : Nat.primeCounting 597 = 108 := OMA.A236566c2.sN 596 597 108 rfl (by norm_num) OMA.A236566c2.pc596
theorem OMA.A236566c2.pc598 : Nat.primeCounting 598 = 108 := OMA.A236566c2.sN 597 598 108 rfl (by norm_num) OMA.A236566c2.pc597

theorem OMA.A236566c2.nthP (q i : ℕ) (hq : q.Prime) (h : Nat.primeCounting (q - 1) = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 53, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 59, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 61, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 59, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 61, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 67, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 53, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 71, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 73, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 71, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 73, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 79, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 191 42 (by norm_num) OMA.A236566c2.pc190; exact ⟨41, 5, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 83, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 29, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 83, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 89, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 11, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 89, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 79, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 97, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 83, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 101, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 103, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 101, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 107, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 109, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 107, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 113, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 59, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 113, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 103, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 41, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 107, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 109, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 127, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 113, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 131, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 53, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 131, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 137, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 139, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 137, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 139, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 89, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 131, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 149, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 151, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 149, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 151, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 157, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 103, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 157, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 163, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 149, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 167, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 113, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 167, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 173, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 347 68 (by norm_num) OMA.A236566c2.pc346; exact ⟨67, 47, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 173, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 179, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 181, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 179, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 181, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 131, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 173, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 191, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 193, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 191, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 197, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 199, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 197, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 199, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 149, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 191, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 193, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 211, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 197, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 211, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 137, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 163, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 599 108 (by norm_num) OMA.A236566c2.pc598; exact ⟨107, 13, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 223, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 191 42 (by norm_num) OMA.A236566c2.pc190; exact ⟨41, 149, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 227, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 229, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 227, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 233, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 179, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 233, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 239, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 241, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 239, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 241, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 191, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 233, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 251, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 197, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 251, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 257, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 179, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 257, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 263, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 347 68 (by norm_num) OMA.A236566c2.pc346; exact ⟨67, 137, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 263, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 269, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 271, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 269, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 271, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 277, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 41 12 (by norm_num) OMA.A236566c2.pc40; exact ⟨11, 263, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 281, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 283, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 281, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 17 6 (by norm_num) OMA.A236566c2.pc16; exact ⟨5, 283, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 233, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 197 44 (by norm_num) OMA.A236566c2.pc196; exact ⟨43, 211, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 11 4 (by norm_num) OMA.A236566c2.pc10; exact ⟨3, 293, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
  · have e0 := OMA.A236566c2.nthP 137 32 (by norm_num) OMA.A236566c2.pc136; exact ⟨31, 239, by norm_num, by norm_num, by norm_num [e0], by norm_num⟩
