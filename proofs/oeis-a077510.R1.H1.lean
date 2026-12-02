import OMAReductions.R_oeis_a077510_R1

-- Credit: @dogaozden

theorem OMA.PiA077510.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.PiA077510.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.PiA077510.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.PiA077510.pc1 : Nat.primeCounting 1 = 0 := OMA.PiA077510.sN 0 1 0 rfl (by norm_num) OMA.PiA077510.pc0
theorem OMA.PiA077510.pc2 : Nat.primeCounting 2 = 1 := OMA.PiA077510.sP 1 2 0 rfl (by norm_num) OMA.PiA077510.pc1
theorem OMA.PiA077510.pc3 : Nat.primeCounting 3 = 2 := OMA.PiA077510.sP 2 3 1 rfl (by norm_num) OMA.PiA077510.pc2
theorem OMA.PiA077510.pc4 : Nat.primeCounting 4 = 2 := OMA.PiA077510.sN 3 4 2 rfl (by norm_num) OMA.PiA077510.pc3
theorem OMA.PiA077510.pc5 : Nat.primeCounting 5 = 3 := OMA.PiA077510.sP 4 5 2 rfl (by norm_num) OMA.PiA077510.pc4
theorem OMA.PiA077510.pc6 : Nat.primeCounting 6 = 3 := OMA.PiA077510.sN 5 6 3 rfl (by norm_num) OMA.PiA077510.pc5
theorem OMA.PiA077510.pc7 : Nat.primeCounting 7 = 4 := OMA.PiA077510.sP 6 7 3 rfl (by norm_num) OMA.PiA077510.pc6
theorem OMA.PiA077510.pc8 : Nat.primeCounting 8 = 4 := OMA.PiA077510.sN 7 8 4 rfl (by norm_num) OMA.PiA077510.pc7
theorem OMA.PiA077510.pc9 : Nat.primeCounting 9 = 4 := OMA.PiA077510.sN 8 9 4 rfl (by norm_num) OMA.PiA077510.pc8
theorem OMA.PiA077510.pc10 : Nat.primeCounting 10 = 4 := OMA.PiA077510.sN 9 10 4 rfl (by norm_num) OMA.PiA077510.pc9
theorem OMA.PiA077510.pc11 : Nat.primeCounting 11 = 5 := OMA.PiA077510.sP 10 11 4 rfl (by norm_num) OMA.PiA077510.pc10
theorem OMA.PiA077510.pc12 : Nat.primeCounting 12 = 5 := OMA.PiA077510.sN 11 12 5 rfl (by norm_num) OMA.PiA077510.pc11
theorem OMA.PiA077510.pc13 : Nat.primeCounting 13 = 6 := OMA.PiA077510.sP 12 13 5 rfl (by norm_num) OMA.PiA077510.pc12
theorem OMA.PiA077510.pc14 : Nat.primeCounting 14 = 6 := OMA.PiA077510.sN 13 14 6 rfl (by norm_num) OMA.PiA077510.pc13
theorem OMA.PiA077510.pc15 : Nat.primeCounting 15 = 6 := OMA.PiA077510.sN 14 15 6 rfl (by norm_num) OMA.PiA077510.pc14
theorem OMA.PiA077510.pc16 : Nat.primeCounting 16 = 6 := OMA.PiA077510.sN 15 16 6 rfl (by norm_num) OMA.PiA077510.pc15
theorem OMA.PiA077510.pc17 : Nat.primeCounting 17 = 7 := OMA.PiA077510.sP 16 17 6 rfl (by norm_num) OMA.PiA077510.pc16
theorem OMA.PiA077510.pc18 : Nat.primeCounting 18 = 7 := OMA.PiA077510.sN 17 18 7 rfl (by norm_num) OMA.PiA077510.pc17
theorem OMA.PiA077510.pc19 : Nat.primeCounting 19 = 8 := OMA.PiA077510.sP 18 19 7 rfl (by norm_num) OMA.PiA077510.pc18
theorem OMA.PiA077510.pc20 : Nat.primeCounting 20 = 8 := OMA.PiA077510.sN 19 20 8 rfl (by norm_num) OMA.PiA077510.pc19
theorem OMA.PiA077510.pc21 : Nat.primeCounting 21 = 8 := OMA.PiA077510.sN 20 21 8 rfl (by norm_num) OMA.PiA077510.pc20
theorem OMA.PiA077510.pc22 : Nat.primeCounting 22 = 8 := OMA.PiA077510.sN 21 22 8 rfl (by norm_num) OMA.PiA077510.pc21
theorem OMA.PiA077510.pc23 : Nat.primeCounting 23 = 9 := OMA.PiA077510.sP 22 23 8 rfl (by norm_num) OMA.PiA077510.pc22
theorem OMA.PiA077510.pc24 : Nat.primeCounting 24 = 9 := OMA.PiA077510.sN 23 24 9 rfl (by norm_num) OMA.PiA077510.pc23
theorem OMA.PiA077510.pc25 : Nat.primeCounting 25 = 9 := OMA.PiA077510.sN 24 25 9 rfl (by norm_num) OMA.PiA077510.pc24
theorem OMA.PiA077510.pc26 : Nat.primeCounting 26 = 9 := OMA.PiA077510.sN 25 26 9 rfl (by norm_num) OMA.PiA077510.pc25
theorem OMA.PiA077510.pc27 : Nat.primeCounting 27 = 9 := OMA.PiA077510.sN 26 27 9 rfl (by norm_num) OMA.PiA077510.pc26
theorem OMA.PiA077510.pc28 : Nat.primeCounting 28 = 9 := OMA.PiA077510.sN 27 28 9 rfl (by norm_num) OMA.PiA077510.pc27
theorem OMA.PiA077510.pc29 : Nat.primeCounting 29 = 10 := OMA.PiA077510.sP 28 29 9 rfl (by norm_num) OMA.PiA077510.pc28
theorem OMA.PiA077510.pc30 : Nat.primeCounting 30 = 10 := OMA.PiA077510.sN 29 30 10 rfl (by norm_num) OMA.PiA077510.pc29
theorem OMA.PiA077510.pc31 : Nat.primeCounting 31 = 11 := OMA.PiA077510.sP 30 31 10 rfl (by norm_num) OMA.PiA077510.pc30
theorem OMA.PiA077510.pc32 : Nat.primeCounting 32 = 11 := OMA.PiA077510.sN 31 32 11 rfl (by norm_num) OMA.PiA077510.pc31
theorem OMA.PiA077510.pc33 : Nat.primeCounting 33 = 11 := OMA.PiA077510.sN 32 33 11 rfl (by norm_num) OMA.PiA077510.pc32
theorem OMA.PiA077510.pc34 : Nat.primeCounting 34 = 11 := OMA.PiA077510.sN 33 34 11 rfl (by norm_num) OMA.PiA077510.pc33
theorem OMA.PiA077510.pc35 : Nat.primeCounting 35 = 11 := OMA.PiA077510.sN 34 35 11 rfl (by norm_num) OMA.PiA077510.pc34
theorem OMA.PiA077510.pc36 : Nat.primeCounting 36 = 11 := OMA.PiA077510.sN 35 36 11 rfl (by norm_num) OMA.PiA077510.pc35
theorem OMA.PiA077510.pc37 : Nat.primeCounting 37 = 12 := OMA.PiA077510.sP 36 37 11 rfl (by norm_num) OMA.PiA077510.pc36
theorem OMA.PiA077510.pc38 : Nat.primeCounting 38 = 12 := OMA.PiA077510.sN 37 38 12 rfl (by norm_num) OMA.PiA077510.pc37
theorem OMA.PiA077510.pc39 : Nat.primeCounting 39 = 12 := OMA.PiA077510.sN 38 39 12 rfl (by norm_num) OMA.PiA077510.pc38
theorem OMA.PiA077510.pc40 : Nat.primeCounting 40 = 12 := OMA.PiA077510.sN 39 40 12 rfl (by norm_num) OMA.PiA077510.pc39
theorem OMA.PiA077510.pc41 : Nat.primeCounting 41 = 13 := OMA.PiA077510.sP 40 41 12 rfl (by norm_num) OMA.PiA077510.pc40
theorem OMA.PiA077510.pc42 : Nat.primeCounting 42 = 13 := OMA.PiA077510.sN 41 42 13 rfl (by norm_num) OMA.PiA077510.pc41
theorem OMA.PiA077510.pc43 : Nat.primeCounting 43 = 14 := OMA.PiA077510.sP 42 43 13 rfl (by norm_num) OMA.PiA077510.pc42
theorem OMA.PiA077510.pc44 : Nat.primeCounting 44 = 14 := OMA.PiA077510.sN 43 44 14 rfl (by norm_num) OMA.PiA077510.pc43
theorem OMA.PiA077510.pc45 : Nat.primeCounting 45 = 14 := OMA.PiA077510.sN 44 45 14 rfl (by norm_num) OMA.PiA077510.pc44
theorem OMA.PiA077510.pc46 : Nat.primeCounting 46 = 14 := OMA.PiA077510.sN 45 46 14 rfl (by norm_num) OMA.PiA077510.pc45
theorem OMA.PiA077510.pc47 : Nat.primeCounting 47 = 15 := OMA.PiA077510.sP 46 47 14 rfl (by norm_num) OMA.PiA077510.pc46
theorem OMA.PiA077510.pc48 : Nat.primeCounting 48 = 15 := OMA.PiA077510.sN 47 48 15 rfl (by norm_num) OMA.PiA077510.pc47
theorem OMA.PiA077510.pc49 : Nat.primeCounting 49 = 15 := OMA.PiA077510.sN 48 49 15 rfl (by norm_num) OMA.PiA077510.pc48
theorem OMA.PiA077510.pc50 : Nat.primeCounting 50 = 15 := OMA.PiA077510.sN 49 50 15 rfl (by norm_num) OMA.PiA077510.pc49
theorem OMA.PiA077510.pc51 : Nat.primeCounting 51 = 15 := OMA.PiA077510.sN 50 51 15 rfl (by norm_num) OMA.PiA077510.pc50
theorem OMA.PiA077510.pc52 : Nat.primeCounting 52 = 15 := OMA.PiA077510.sN 51 52 15 rfl (by norm_num) OMA.PiA077510.pc51
theorem OMA.PiA077510.pc53 : Nat.primeCounting 53 = 16 := OMA.PiA077510.sP 52 53 15 rfl (by norm_num) OMA.PiA077510.pc52
theorem OMA.PiA077510.pc54 : Nat.primeCounting 54 = 16 := OMA.PiA077510.sN 53 54 16 rfl (by norm_num) OMA.PiA077510.pc53
theorem OMA.PiA077510.pc55 : Nat.primeCounting 55 = 16 := OMA.PiA077510.sN 54 55 16 rfl (by norm_num) OMA.PiA077510.pc54
theorem OMA.PiA077510.pc56 : Nat.primeCounting 56 = 16 := OMA.PiA077510.sN 55 56 16 rfl (by norm_num) OMA.PiA077510.pc55
theorem OMA.PiA077510.pc57 : Nat.primeCounting 57 = 16 := OMA.PiA077510.sN 56 57 16 rfl (by norm_num) OMA.PiA077510.pc56
theorem OMA.PiA077510.pc58 : Nat.primeCounting 58 = 16 := OMA.PiA077510.sN 57 58 16 rfl (by norm_num) OMA.PiA077510.pc57
theorem OMA.PiA077510.pc59 : Nat.primeCounting 59 = 17 := OMA.PiA077510.sP 58 59 16 rfl (by norm_num) OMA.PiA077510.pc58
theorem OMA.PiA077510.pc60 : Nat.primeCounting 60 = 17 := OMA.PiA077510.sN 59 60 17 rfl (by norm_num) OMA.PiA077510.pc59
theorem OMA.PiA077510.pc61 : Nat.primeCounting 61 = 18 := OMA.PiA077510.sP 60 61 17 rfl (by norm_num) OMA.PiA077510.pc60
theorem OMA.PiA077510.pc62 : Nat.primeCounting 62 = 18 := OMA.PiA077510.sN 61 62 18 rfl (by norm_num) OMA.PiA077510.pc61
theorem OMA.PiA077510.pc63 : Nat.primeCounting 63 = 18 := OMA.PiA077510.sN 62 63 18 rfl (by norm_num) OMA.PiA077510.pc62
theorem OMA.PiA077510.pc64 : Nat.primeCounting 64 = 18 := OMA.PiA077510.sN 63 64 18 rfl (by norm_num) OMA.PiA077510.pc63
theorem OMA.PiA077510.pc65 : Nat.primeCounting 65 = 18 := OMA.PiA077510.sN 64 65 18 rfl (by norm_num) OMA.PiA077510.pc64
theorem OMA.PiA077510.pc66 : Nat.primeCounting 66 = 18 := OMA.PiA077510.sN 65 66 18 rfl (by norm_num) OMA.PiA077510.pc65
theorem OMA.PiA077510.pc67 : Nat.primeCounting 67 = 19 := OMA.PiA077510.sP 66 67 18 rfl (by norm_num) OMA.PiA077510.pc66
theorem OMA.PiA077510.pc68 : Nat.primeCounting 68 = 19 := OMA.PiA077510.sN 67 68 19 rfl (by norm_num) OMA.PiA077510.pc67
theorem OMA.PiA077510.pc69 : Nat.primeCounting 69 = 19 := OMA.PiA077510.sN 68 69 19 rfl (by norm_num) OMA.PiA077510.pc68
theorem OMA.PiA077510.pc70 : Nat.primeCounting 70 = 19 := OMA.PiA077510.sN 69 70 19 rfl (by norm_num) OMA.PiA077510.pc69
theorem OMA.PiA077510.pc71 : Nat.primeCounting 71 = 20 := OMA.PiA077510.sP 70 71 19 rfl (by norm_num) OMA.PiA077510.pc70
theorem OMA.PiA077510.pc72 : Nat.primeCounting 72 = 20 := OMA.PiA077510.sN 71 72 20 rfl (by norm_num) OMA.PiA077510.pc71
theorem OMA.PiA077510.pc73 : Nat.primeCounting 73 = 21 := OMA.PiA077510.sP 72 73 20 rfl (by norm_num) OMA.PiA077510.pc72
theorem OMA.PiA077510.pc74 : Nat.primeCounting 74 = 21 := OMA.PiA077510.sN 73 74 21 rfl (by norm_num) OMA.PiA077510.pc73
theorem OMA.PiA077510.pc75 : Nat.primeCounting 75 = 21 := OMA.PiA077510.sN 74 75 21 rfl (by norm_num) OMA.PiA077510.pc74
theorem OMA.PiA077510.pc76 : Nat.primeCounting 76 = 21 := OMA.PiA077510.sN 75 76 21 rfl (by norm_num) OMA.PiA077510.pc75
theorem OMA.PiA077510.pc77 : Nat.primeCounting 77 = 21 := OMA.PiA077510.sN 76 77 21 rfl (by norm_num) OMA.PiA077510.pc76
theorem OMA.PiA077510.pc78 : Nat.primeCounting 78 = 21 := OMA.PiA077510.sN 77 78 21 rfl (by norm_num) OMA.PiA077510.pc77
theorem OMA.PiA077510.pc79 : Nat.primeCounting 79 = 22 := OMA.PiA077510.sP 78 79 21 rfl (by norm_num) OMA.PiA077510.pc78
theorem OMA.PiA077510.pc80 : Nat.primeCounting 80 = 22 := OMA.PiA077510.sN 79 80 22 rfl (by norm_num) OMA.PiA077510.pc79
theorem OMA.PiA077510.pc81 : Nat.primeCounting 81 = 22 := OMA.PiA077510.sN 80 81 22 rfl (by norm_num) OMA.PiA077510.pc80
theorem OMA.PiA077510.pc82 : Nat.primeCounting 82 = 22 := OMA.PiA077510.sN 81 82 22 rfl (by norm_num) OMA.PiA077510.pc81
theorem OMA.PiA077510.pc83 : Nat.primeCounting 83 = 23 := OMA.PiA077510.sP 82 83 22 rfl (by norm_num) OMA.PiA077510.pc82
theorem OMA.PiA077510.pc84 : Nat.primeCounting 84 = 23 := OMA.PiA077510.sN 83 84 23 rfl (by norm_num) OMA.PiA077510.pc83
theorem OMA.PiA077510.pc85 : Nat.primeCounting 85 = 23 := OMA.PiA077510.sN 84 85 23 rfl (by norm_num) OMA.PiA077510.pc84
theorem OMA.PiA077510.pc86 : Nat.primeCounting 86 = 23 := OMA.PiA077510.sN 85 86 23 rfl (by norm_num) OMA.PiA077510.pc85
theorem OMA.PiA077510.pc87 : Nat.primeCounting 87 = 23 := OMA.PiA077510.sN 86 87 23 rfl (by norm_num) OMA.PiA077510.pc86
theorem OMA.PiA077510.pc88 : Nat.primeCounting 88 = 23 := OMA.PiA077510.sN 87 88 23 rfl (by norm_num) OMA.PiA077510.pc87
theorem OMA.PiA077510.pc89 : Nat.primeCounting 89 = 24 := OMA.PiA077510.sP 88 89 23 rfl (by norm_num) OMA.PiA077510.pc88
theorem OMA.PiA077510.pc90 : Nat.primeCounting 90 = 24 := OMA.PiA077510.sN 89 90 24 rfl (by norm_num) OMA.PiA077510.pc89
theorem OMA.PiA077510.pc91 : Nat.primeCounting 91 = 24 := OMA.PiA077510.sN 90 91 24 rfl (by norm_num) OMA.PiA077510.pc90
theorem OMA.PiA077510.pc92 : Nat.primeCounting 92 = 24 := OMA.PiA077510.sN 91 92 24 rfl (by norm_num) OMA.PiA077510.pc91
theorem OMA.PiA077510.pc93 : Nat.primeCounting 93 = 24 := OMA.PiA077510.sN 92 93 24 rfl (by norm_num) OMA.PiA077510.pc92
theorem OMA.PiA077510.pc94 : Nat.primeCounting 94 = 24 := OMA.PiA077510.sN 93 94 24 rfl (by norm_num) OMA.PiA077510.pc93
theorem OMA.PiA077510.pc95 : Nat.primeCounting 95 = 24 := OMA.PiA077510.sN 94 95 24 rfl (by norm_num) OMA.PiA077510.pc94
theorem OMA.PiA077510.pc96 : Nat.primeCounting 96 = 24 := OMA.PiA077510.sN 95 96 24 rfl (by norm_num) OMA.PiA077510.pc95
theorem OMA.PiA077510.pc97 : Nat.primeCounting 97 = 25 := OMA.PiA077510.sP 96 97 24 rfl (by norm_num) OMA.PiA077510.pc96
theorem OMA.PiA077510.pc98 : Nat.primeCounting 98 = 25 := OMA.PiA077510.sN 97 98 25 rfl (by norm_num) OMA.PiA077510.pc97
theorem OMA.PiA077510.pc99 : Nat.primeCounting 99 = 25 := OMA.PiA077510.sN 98 99 25 rfl (by norm_num) OMA.PiA077510.pc98
theorem OMA.PiA077510.pc100 : Nat.primeCounting 100 = 25 := OMA.PiA077510.sN 99 100 25 rfl (by norm_num) OMA.PiA077510.pc99
theorem OMA.PiA077510.pc101 : Nat.primeCounting 101 = 26 := OMA.PiA077510.sP 100 101 25 rfl (by norm_num) OMA.PiA077510.pc100
theorem OMA.PiA077510.pc102 : Nat.primeCounting 102 = 26 := OMA.PiA077510.sN 101 102 26 rfl (by norm_num) OMA.PiA077510.pc101
theorem OMA.PiA077510.pc103 : Nat.primeCounting 103 = 27 := OMA.PiA077510.sP 102 103 26 rfl (by norm_num) OMA.PiA077510.pc102
theorem OMA.PiA077510.pc104 : Nat.primeCounting 104 = 27 := OMA.PiA077510.sN 103 104 27 rfl (by norm_num) OMA.PiA077510.pc103
theorem OMA.PiA077510.pc105 : Nat.primeCounting 105 = 27 := OMA.PiA077510.sN 104 105 27 rfl (by norm_num) OMA.PiA077510.pc104
theorem OMA.PiA077510.pc106 : Nat.primeCounting 106 = 27 := OMA.PiA077510.sN 105 106 27 rfl (by norm_num) OMA.PiA077510.pc105
theorem OMA.PiA077510.pc107 : Nat.primeCounting 107 = 28 := OMA.PiA077510.sP 106 107 27 rfl (by norm_num) OMA.PiA077510.pc106
theorem OMA.PiA077510.pc108 : Nat.primeCounting 108 = 28 := OMA.PiA077510.sN 107 108 28 rfl (by norm_num) OMA.PiA077510.pc107
theorem OMA.PiA077510.pc109 : Nat.primeCounting 109 = 29 := OMA.PiA077510.sP 108 109 28 rfl (by norm_num) OMA.PiA077510.pc108
theorem OMA.PiA077510.pc110 : Nat.primeCounting 110 = 29 := OMA.PiA077510.sN 109 110 29 rfl (by norm_num) OMA.PiA077510.pc109
theorem OMA.PiA077510.pc111 : Nat.primeCounting 111 = 29 := OMA.PiA077510.sN 110 111 29 rfl (by norm_num) OMA.PiA077510.pc110
theorem OMA.PiA077510.pc112 : Nat.primeCounting 112 = 29 := OMA.PiA077510.sN 111 112 29 rfl (by norm_num) OMA.PiA077510.pc111
theorem OMA.PiA077510.pc113 : Nat.primeCounting 113 = 30 := OMA.PiA077510.sP 112 113 29 rfl (by norm_num) OMA.PiA077510.pc112
theorem OMA.PiA077510.pc114 : Nat.primeCounting 114 = 30 := OMA.PiA077510.sN 113 114 30 rfl (by norm_num) OMA.PiA077510.pc113
theorem OMA.PiA077510.pc115 : Nat.primeCounting 115 = 30 := OMA.PiA077510.sN 114 115 30 rfl (by norm_num) OMA.PiA077510.pc114
theorem OMA.PiA077510.pc116 : Nat.primeCounting 116 = 30 := OMA.PiA077510.sN 115 116 30 rfl (by norm_num) OMA.PiA077510.pc115
theorem OMA.PiA077510.pc117 : Nat.primeCounting 117 = 30 := OMA.PiA077510.sN 116 117 30 rfl (by norm_num) OMA.PiA077510.pc116
theorem OMA.PiA077510.pc118 : Nat.primeCounting 118 = 30 := OMA.PiA077510.sN 117 118 30 rfl (by norm_num) OMA.PiA077510.pc117
theorem OMA.PiA077510.pc119 : Nat.primeCounting 119 = 30 := OMA.PiA077510.sN 118 119 30 rfl (by norm_num) OMA.PiA077510.pc118
theorem OMA.PiA077510.pc120 : Nat.primeCounting 120 = 30 := OMA.PiA077510.sN 119 120 30 rfl (by norm_num) OMA.PiA077510.pc119
theorem OMA.PiA077510.pc121 : Nat.primeCounting 121 = 30 := OMA.PiA077510.sN 120 121 30 rfl (by norm_num) OMA.PiA077510.pc120
theorem OMA.PiA077510.pc122 : Nat.primeCounting 122 = 30 := OMA.PiA077510.sN 121 122 30 rfl (by norm_num) OMA.PiA077510.pc121
theorem OMA.PiA077510.pc123 : Nat.primeCounting 123 = 30 := OMA.PiA077510.sN 122 123 30 rfl (by norm_num) OMA.PiA077510.pc122
theorem OMA.PiA077510.pc124 : Nat.primeCounting 124 = 30 := OMA.PiA077510.sN 123 124 30 rfl (by norm_num) OMA.PiA077510.pc123
theorem OMA.PiA077510.pc125 : Nat.primeCounting 125 = 30 := OMA.PiA077510.sN 124 125 30 rfl (by norm_num) OMA.PiA077510.pc124
theorem OMA.PiA077510.pc126 : Nat.primeCounting 126 = 30 := OMA.PiA077510.sN 125 126 30 rfl (by norm_num) OMA.PiA077510.pc125
theorem OMA.PiA077510.pc127 : Nat.primeCounting 127 = 31 := OMA.PiA077510.sP 126 127 30 rfl (by norm_num) OMA.PiA077510.pc126
theorem OMA.PiA077510.pc128 : Nat.primeCounting 128 = 31 := OMA.PiA077510.sN 127 128 31 rfl (by norm_num) OMA.PiA077510.pc127
theorem OMA.PiA077510.pc129 : Nat.primeCounting 129 = 31 := OMA.PiA077510.sN 128 129 31 rfl (by norm_num) OMA.PiA077510.pc128
theorem OMA.PiA077510.pc130 : Nat.primeCounting 130 = 31 := OMA.PiA077510.sN 129 130 31 rfl (by norm_num) OMA.PiA077510.pc129
theorem OMA.PiA077510.pc131 : Nat.primeCounting 131 = 32 := OMA.PiA077510.sP 130 131 31 rfl (by norm_num) OMA.PiA077510.pc130
theorem OMA.PiA077510.pc132 : Nat.primeCounting 132 = 32 := OMA.PiA077510.sN 131 132 32 rfl (by norm_num) OMA.PiA077510.pc131
theorem OMA.PiA077510.pc133 : Nat.primeCounting 133 = 32 := OMA.PiA077510.sN 132 133 32 rfl (by norm_num) OMA.PiA077510.pc132
theorem OMA.PiA077510.pc134 : Nat.primeCounting 134 = 32 := OMA.PiA077510.sN 133 134 32 rfl (by norm_num) OMA.PiA077510.pc133
theorem OMA.PiA077510.pc135 : Nat.primeCounting 135 = 32 := OMA.PiA077510.sN 134 135 32 rfl (by norm_num) OMA.PiA077510.pc134
theorem OMA.PiA077510.pc136 : Nat.primeCounting 136 = 32 := OMA.PiA077510.sN 135 136 32 rfl (by norm_num) OMA.PiA077510.pc135
theorem OMA.PiA077510.pc137 : Nat.primeCounting 137 = 33 := OMA.PiA077510.sP 136 137 32 rfl (by norm_num) OMA.PiA077510.pc136
theorem OMA.PiA077510.pc138 : Nat.primeCounting 138 = 33 := OMA.PiA077510.sN 137 138 33 rfl (by norm_num) OMA.PiA077510.pc137
theorem OMA.PiA077510.pc139 : Nat.primeCounting 139 = 34 := OMA.PiA077510.sP 138 139 33 rfl (by norm_num) OMA.PiA077510.pc138
theorem OMA.PiA077510.pc140 : Nat.primeCounting 140 = 34 := OMA.PiA077510.sN 139 140 34 rfl (by norm_num) OMA.PiA077510.pc139
theorem OMA.PiA077510.pc141 : Nat.primeCounting 141 = 34 := OMA.PiA077510.sN 140 141 34 rfl (by norm_num) OMA.PiA077510.pc140
theorem OMA.PiA077510.pc142 : Nat.primeCounting 142 = 34 := OMA.PiA077510.sN 141 142 34 rfl (by norm_num) OMA.PiA077510.pc141
theorem OMA.PiA077510.pc143 : Nat.primeCounting 143 = 34 := OMA.PiA077510.sN 142 143 34 rfl (by norm_num) OMA.PiA077510.pc142
theorem OMA.PiA077510.pc144 : Nat.primeCounting 144 = 34 := OMA.PiA077510.sN 143 144 34 rfl (by norm_num) OMA.PiA077510.pc143
theorem OMA.PiA077510.pc145 : Nat.primeCounting 145 = 34 := OMA.PiA077510.sN 144 145 34 rfl (by norm_num) OMA.PiA077510.pc144
theorem OMA.PiA077510.pc146 : Nat.primeCounting 146 = 34 := OMA.PiA077510.sN 145 146 34 rfl (by norm_num) OMA.PiA077510.pc145
theorem OMA.PiA077510.pc147 : Nat.primeCounting 147 = 34 := OMA.PiA077510.sN 146 147 34 rfl (by norm_num) OMA.PiA077510.pc146
theorem OMA.PiA077510.pc148 : Nat.primeCounting 148 = 34 := OMA.PiA077510.sN 147 148 34 rfl (by norm_num) OMA.PiA077510.pc147
theorem OMA.PiA077510.pc149 : Nat.primeCounting 149 = 35 := OMA.PiA077510.sP 148 149 34 rfl (by norm_num) OMA.PiA077510.pc148
theorem OMA.PiA077510.pc150 : Nat.primeCounting 150 = 35 := OMA.PiA077510.sN 149 150 35 rfl (by norm_num) OMA.PiA077510.pc149
theorem OMA.PiA077510.pc151 : Nat.primeCounting 151 = 36 := OMA.PiA077510.sP 150 151 35 rfl (by norm_num) OMA.PiA077510.pc150
theorem OMA.PiA077510.pc152 : Nat.primeCounting 152 = 36 := OMA.PiA077510.sN 151 152 36 rfl (by norm_num) OMA.PiA077510.pc151
theorem OMA.PiA077510.pc153 : Nat.primeCounting 153 = 36 := OMA.PiA077510.sN 152 153 36 rfl (by norm_num) OMA.PiA077510.pc152
theorem OMA.PiA077510.pc154 : Nat.primeCounting 154 = 36 := OMA.PiA077510.sN 153 154 36 rfl (by norm_num) OMA.PiA077510.pc153
theorem OMA.PiA077510.pc155 : Nat.primeCounting 155 = 36 := OMA.PiA077510.sN 154 155 36 rfl (by norm_num) OMA.PiA077510.pc154
theorem OMA.PiA077510.pc156 : Nat.primeCounting 156 = 36 := OMA.PiA077510.sN 155 156 36 rfl (by norm_num) OMA.PiA077510.pc155
theorem OMA.PiA077510.pc157 : Nat.primeCounting 157 = 37 := OMA.PiA077510.sP 156 157 36 rfl (by norm_num) OMA.PiA077510.pc156
theorem OMA.PiA077510.pc158 : Nat.primeCounting 158 = 37 := OMA.PiA077510.sN 157 158 37 rfl (by norm_num) OMA.PiA077510.pc157
theorem OMA.PiA077510.pc159 : Nat.primeCounting 159 = 37 := OMA.PiA077510.sN 158 159 37 rfl (by norm_num) OMA.PiA077510.pc158
theorem OMA.PiA077510.pc160 : Nat.primeCounting 160 = 37 := OMA.PiA077510.sN 159 160 37 rfl (by norm_num) OMA.PiA077510.pc159
theorem OMA.PiA077510.pc161 : Nat.primeCounting 161 = 37 := OMA.PiA077510.sN 160 161 37 rfl (by norm_num) OMA.PiA077510.pc160
theorem OMA.PiA077510.pc162 : Nat.primeCounting 162 = 37 := OMA.PiA077510.sN 161 162 37 rfl (by norm_num) OMA.PiA077510.pc161
theorem OMA.PiA077510.pc163 : Nat.primeCounting 163 = 38 := OMA.PiA077510.sP 162 163 37 rfl (by norm_num) OMA.PiA077510.pc162
theorem OMA.PiA077510.pc164 : Nat.primeCounting 164 = 38 := OMA.PiA077510.sN 163 164 38 rfl (by norm_num) OMA.PiA077510.pc163
theorem OMA.PiA077510.pc165 : Nat.primeCounting 165 = 38 := OMA.PiA077510.sN 164 165 38 rfl (by norm_num) OMA.PiA077510.pc164
theorem OMA.PiA077510.pc166 : Nat.primeCounting 166 = 38 := OMA.PiA077510.sN 165 166 38 rfl (by norm_num) OMA.PiA077510.pc165
theorem OMA.PiA077510.pc167 : Nat.primeCounting 167 = 39 := OMA.PiA077510.sP 166 167 38 rfl (by norm_num) OMA.PiA077510.pc166
theorem OMA.PiA077510.pc168 : Nat.primeCounting 168 = 39 := OMA.PiA077510.sN 167 168 39 rfl (by norm_num) OMA.PiA077510.pc167
theorem OMA.PiA077510.pc169 : Nat.primeCounting 169 = 39 := OMA.PiA077510.sN 168 169 39 rfl (by norm_num) OMA.PiA077510.pc168
theorem OMA.PiA077510.pc170 : Nat.primeCounting 170 = 39 := OMA.PiA077510.sN 169 170 39 rfl (by norm_num) OMA.PiA077510.pc169
theorem OMA.PiA077510.pc171 : Nat.primeCounting 171 = 39 := OMA.PiA077510.sN 170 171 39 rfl (by norm_num) OMA.PiA077510.pc170
theorem OMA.PiA077510.pc172 : Nat.primeCounting 172 = 39 := OMA.PiA077510.sN 171 172 39 rfl (by norm_num) OMA.PiA077510.pc171
theorem OMA.PiA077510.pc173 : Nat.primeCounting 173 = 40 := OMA.PiA077510.sP 172 173 39 rfl (by norm_num) OMA.PiA077510.pc172
theorem OMA.PiA077510.pc174 : Nat.primeCounting 174 = 40 := OMA.PiA077510.sN 173 174 40 rfl (by norm_num) OMA.PiA077510.pc173
theorem OMA.PiA077510.pc175 : Nat.primeCounting 175 = 40 := OMA.PiA077510.sN 174 175 40 rfl (by norm_num) OMA.PiA077510.pc174
theorem OMA.PiA077510.pc176 : Nat.primeCounting 176 = 40 := OMA.PiA077510.sN 175 176 40 rfl (by norm_num) OMA.PiA077510.pc175
theorem OMA.PiA077510.pc177 : Nat.primeCounting 177 = 40 := OMA.PiA077510.sN 176 177 40 rfl (by norm_num) OMA.PiA077510.pc176
theorem OMA.PiA077510.pc178 : Nat.primeCounting 178 = 40 := OMA.PiA077510.sN 177 178 40 rfl (by norm_num) OMA.PiA077510.pc177
theorem OMA.PiA077510.pc179 : Nat.primeCounting 179 = 41 := OMA.PiA077510.sP 178 179 40 rfl (by norm_num) OMA.PiA077510.pc178
theorem OMA.PiA077510.pc180 : Nat.primeCounting 180 = 41 := OMA.PiA077510.sN 179 180 41 rfl (by norm_num) OMA.PiA077510.pc179
theorem OMA.PiA077510.pc181 : Nat.primeCounting 181 = 42 := OMA.PiA077510.sP 180 181 41 rfl (by norm_num) OMA.PiA077510.pc180
theorem OMA.PiA077510.pc182 : Nat.primeCounting 182 = 42 := OMA.PiA077510.sN 181 182 42 rfl (by norm_num) OMA.PiA077510.pc181
theorem OMA.PiA077510.pc183 : Nat.primeCounting 183 = 42 := OMA.PiA077510.sN 182 183 42 rfl (by norm_num) OMA.PiA077510.pc182
theorem OMA.PiA077510.pc184 : Nat.primeCounting 184 = 42 := OMA.PiA077510.sN 183 184 42 rfl (by norm_num) OMA.PiA077510.pc183
theorem OMA.PiA077510.pc185 : Nat.primeCounting 185 = 42 := OMA.PiA077510.sN 184 185 42 rfl (by norm_num) OMA.PiA077510.pc184
theorem OMA.PiA077510.pc186 : Nat.primeCounting 186 = 42 := OMA.PiA077510.sN 185 186 42 rfl (by norm_num) OMA.PiA077510.pc185
theorem OMA.PiA077510.pc187 : Nat.primeCounting 187 = 42 := OMA.PiA077510.sN 186 187 42 rfl (by norm_num) OMA.PiA077510.pc186
theorem OMA.PiA077510.pc188 : Nat.primeCounting 188 = 42 := OMA.PiA077510.sN 187 188 42 rfl (by norm_num) OMA.PiA077510.pc187
theorem OMA.PiA077510.pc189 : Nat.primeCounting 189 = 42 := OMA.PiA077510.sN 188 189 42 rfl (by norm_num) OMA.PiA077510.pc188
theorem OMA.PiA077510.pc190 : Nat.primeCounting 190 = 42 := OMA.PiA077510.sN 189 190 42 rfl (by norm_num) OMA.PiA077510.pc189
theorem OMA.PiA077510.pc191 : Nat.primeCounting 191 = 43 := OMA.PiA077510.sP 190 191 42 rfl (by norm_num) OMA.PiA077510.pc190
theorem OMA.PiA077510.pc192 : Nat.primeCounting 192 = 43 := OMA.PiA077510.sN 191 192 43 rfl (by norm_num) OMA.PiA077510.pc191
theorem OMA.PiA077510.pc193 : Nat.primeCounting 193 = 44 := OMA.PiA077510.sP 192 193 43 rfl (by norm_num) OMA.PiA077510.pc192
theorem OMA.PiA077510.pc194 : Nat.primeCounting 194 = 44 := OMA.PiA077510.sN 193 194 44 rfl (by norm_num) OMA.PiA077510.pc193
theorem OMA.PiA077510.pc195 : Nat.primeCounting 195 = 44 := OMA.PiA077510.sN 194 195 44 rfl (by norm_num) OMA.PiA077510.pc194
theorem OMA.PiA077510.pc196 : Nat.primeCounting 196 = 44 := OMA.PiA077510.sN 195 196 44 rfl (by norm_num) OMA.PiA077510.pc195
theorem OMA.PiA077510.pc197 : Nat.primeCounting 197 = 45 := OMA.PiA077510.sP 196 197 44 rfl (by norm_num) OMA.PiA077510.pc196
theorem OMA.PiA077510.pc198 : Nat.primeCounting 198 = 45 := OMA.PiA077510.sN 197 198 45 rfl (by norm_num) OMA.PiA077510.pc197
theorem OMA.PiA077510.pc199 : Nat.primeCounting 199 = 46 := OMA.PiA077510.sP 198 199 45 rfl (by norm_num) OMA.PiA077510.pc198
theorem OMA.PiA077510.pc200 : Nat.primeCounting 200 = 46 := OMA.PiA077510.sN 199 200 46 rfl (by norm_num) OMA.PiA077510.pc199
theorem OMA.PiA077510.pc201 : Nat.primeCounting 201 = 46 := OMA.PiA077510.sN 200 201 46 rfl (by norm_num) OMA.PiA077510.pc200
theorem OMA.PiA077510.pc202 : Nat.primeCounting 202 = 46 := OMA.PiA077510.sN 201 202 46 rfl (by norm_num) OMA.PiA077510.pc201
theorem OMA.PiA077510.pc203 : Nat.primeCounting 203 = 46 := OMA.PiA077510.sN 202 203 46 rfl (by norm_num) OMA.PiA077510.pc202
theorem OMA.PiA077510.pc204 : Nat.primeCounting 204 = 46 := OMA.PiA077510.sN 203 204 46 rfl (by norm_num) OMA.PiA077510.pc203
theorem OMA.PiA077510.pc205 : Nat.primeCounting 205 = 46 := OMA.PiA077510.sN 204 205 46 rfl (by norm_num) OMA.PiA077510.pc204
theorem OMA.PiA077510.pc206 : Nat.primeCounting 206 = 46 := OMA.PiA077510.sN 205 206 46 rfl (by norm_num) OMA.PiA077510.pc205
theorem OMA.PiA077510.pc207 : Nat.primeCounting 207 = 46 := OMA.PiA077510.sN 206 207 46 rfl (by norm_num) OMA.PiA077510.pc206
theorem OMA.PiA077510.pc208 : Nat.primeCounting 208 = 46 := OMA.PiA077510.sN 207 208 46 rfl (by norm_num) OMA.PiA077510.pc207
theorem OMA.PiA077510.pc209 : Nat.primeCounting 209 = 46 := OMA.PiA077510.sN 208 209 46 rfl (by norm_num) OMA.PiA077510.pc208
theorem OMA.PiA077510.pc210 : Nat.primeCounting 210 = 46 := OMA.PiA077510.sN 209 210 46 rfl (by norm_num) OMA.PiA077510.pc209
theorem OMA.PiA077510.pc211 : Nat.primeCounting 211 = 47 := OMA.PiA077510.sP 210 211 46 rfl (by norm_num) OMA.PiA077510.pc210
theorem OMA.PiA077510.pc212 : Nat.primeCounting 212 = 47 := OMA.PiA077510.sN 211 212 47 rfl (by norm_num) OMA.PiA077510.pc211
theorem OMA.PiA077510.pc213 : Nat.primeCounting 213 = 47 := OMA.PiA077510.sN 212 213 47 rfl (by norm_num) OMA.PiA077510.pc212
theorem OMA.PiA077510.pc214 : Nat.primeCounting 214 = 47 := OMA.PiA077510.sN 213 214 47 rfl (by norm_num) OMA.PiA077510.pc213
theorem OMA.PiA077510.pc215 : Nat.primeCounting 215 = 47 := OMA.PiA077510.sN 214 215 47 rfl (by norm_num) OMA.PiA077510.pc214
theorem OMA.PiA077510.pc216 : Nat.primeCounting 216 = 47 := OMA.PiA077510.sN 215 216 47 rfl (by norm_num) OMA.PiA077510.pc215
theorem OMA.PiA077510.pc217 : Nat.primeCounting 217 = 47 := OMA.PiA077510.sN 216 217 47 rfl (by norm_num) OMA.PiA077510.pc216
theorem OMA.PiA077510.pc218 : Nat.primeCounting 218 = 47 := OMA.PiA077510.sN 217 218 47 rfl (by norm_num) OMA.PiA077510.pc217
theorem OMA.PiA077510.pc219 : Nat.primeCounting 219 = 47 := OMA.PiA077510.sN 218 219 47 rfl (by norm_num) OMA.PiA077510.pc218
theorem OMA.PiA077510.pc220 : Nat.primeCounting 220 = 47 := OMA.PiA077510.sN 219 220 47 rfl (by norm_num) OMA.PiA077510.pc219
theorem OMA.PiA077510.pc221 : Nat.primeCounting 221 = 47 := OMA.PiA077510.sN 220 221 47 rfl (by norm_num) OMA.PiA077510.pc220
theorem OMA.PiA077510.pc222 : Nat.primeCounting 222 = 47 := OMA.PiA077510.sN 221 222 47 rfl (by norm_num) OMA.PiA077510.pc221
theorem OMA.PiA077510.pc223 : Nat.primeCounting 223 = 48 := OMA.PiA077510.sP 222 223 47 rfl (by norm_num) OMA.PiA077510.pc222
theorem OMA.PiA077510.pc224 : Nat.primeCounting 224 = 48 := OMA.PiA077510.sN 223 224 48 rfl (by norm_num) OMA.PiA077510.pc223
theorem OMA.PiA077510.pc225 : Nat.primeCounting 225 = 48 := OMA.PiA077510.sN 224 225 48 rfl (by norm_num) OMA.PiA077510.pc224
theorem OMA.PiA077510.pc226 : Nat.primeCounting 226 = 48 := OMA.PiA077510.sN 225 226 48 rfl (by norm_num) OMA.PiA077510.pc225
theorem OMA.PiA077510.pc227 : Nat.primeCounting 227 = 49 := OMA.PiA077510.sP 226 227 48 rfl (by norm_num) OMA.PiA077510.pc226
theorem OMA.PiA077510.pc228 : Nat.primeCounting 228 = 49 := OMA.PiA077510.sN 227 228 49 rfl (by norm_num) OMA.PiA077510.pc227
theorem OMA.PiA077510.pc229 : Nat.primeCounting 229 = 50 := OMA.PiA077510.sP 228 229 49 rfl (by norm_num) OMA.PiA077510.pc228
theorem OMA.PiA077510.pc230 : Nat.primeCounting 230 = 50 := OMA.PiA077510.sN 229 230 50 rfl (by norm_num) OMA.PiA077510.pc229
theorem OMA.PiA077510.pc231 : Nat.primeCounting 231 = 50 := OMA.PiA077510.sN 230 231 50 rfl (by norm_num) OMA.PiA077510.pc230
theorem OMA.PiA077510.pc232 : Nat.primeCounting 232 = 50 := OMA.PiA077510.sN 231 232 50 rfl (by norm_num) OMA.PiA077510.pc231
theorem OMA.PiA077510.pc233 : Nat.primeCounting 233 = 51 := OMA.PiA077510.sP 232 233 50 rfl (by norm_num) OMA.PiA077510.pc232
theorem OMA.PiA077510.pc234 : Nat.primeCounting 234 = 51 := OMA.PiA077510.sN 233 234 51 rfl (by norm_num) OMA.PiA077510.pc233
theorem OMA.PiA077510.pc235 : Nat.primeCounting 235 = 51 := OMA.PiA077510.sN 234 235 51 rfl (by norm_num) OMA.PiA077510.pc234
theorem OMA.PiA077510.pc236 : Nat.primeCounting 236 = 51 := OMA.PiA077510.sN 235 236 51 rfl (by norm_num) OMA.PiA077510.pc235
theorem OMA.PiA077510.pc237 : Nat.primeCounting 237 = 51 := OMA.PiA077510.sN 236 237 51 rfl (by norm_num) OMA.PiA077510.pc236
theorem OMA.PiA077510.pc238 : Nat.primeCounting 238 = 51 := OMA.PiA077510.sN 237 238 51 rfl (by norm_num) OMA.PiA077510.pc237
theorem OMA.PiA077510.pc239 : Nat.primeCounting 239 = 52 := OMA.PiA077510.sP 238 239 51 rfl (by norm_num) OMA.PiA077510.pc238
theorem OMA.PiA077510.pc240 : Nat.primeCounting 240 = 52 := OMA.PiA077510.sN 239 240 52 rfl (by norm_num) OMA.PiA077510.pc239
theorem OMA.PiA077510.pc241 : Nat.primeCounting 241 = 53 := OMA.PiA077510.sP 240 241 52 rfl (by norm_num) OMA.PiA077510.pc240
theorem OMA.PiA077510.pc242 : Nat.primeCounting 242 = 53 := OMA.PiA077510.sN 241 242 53 rfl (by norm_num) OMA.PiA077510.pc241
theorem OMA.PiA077510.pc243 : Nat.primeCounting 243 = 53 := OMA.PiA077510.sN 242 243 53 rfl (by norm_num) OMA.PiA077510.pc242
theorem OMA.PiA077510.pc244 : Nat.primeCounting 244 = 53 := OMA.PiA077510.sN 243 244 53 rfl (by norm_num) OMA.PiA077510.pc243
theorem OMA.PiA077510.pc245 : Nat.primeCounting 245 = 53 := OMA.PiA077510.sN 244 245 53 rfl (by norm_num) OMA.PiA077510.pc244
theorem OMA.PiA077510.pc246 : Nat.primeCounting 246 = 53 := OMA.PiA077510.sN 245 246 53 rfl (by norm_num) OMA.PiA077510.pc245
theorem OMA.PiA077510.pc247 : Nat.primeCounting 247 = 53 := OMA.PiA077510.sN 246 247 53 rfl (by norm_num) OMA.PiA077510.pc246
theorem OMA.PiA077510.pc248 : Nat.primeCounting 248 = 53 := OMA.PiA077510.sN 247 248 53 rfl (by norm_num) OMA.PiA077510.pc247
theorem OMA.PiA077510.pc249 : Nat.primeCounting 249 = 53 := OMA.PiA077510.sN 248 249 53 rfl (by norm_num) OMA.PiA077510.pc248
theorem OMA.PiA077510.pc250 : Nat.primeCounting 250 = 53 := OMA.PiA077510.sN 249 250 53 rfl (by norm_num) OMA.PiA077510.pc249
theorem OMA.PiA077510.pc251 : Nat.primeCounting 251 = 54 := OMA.PiA077510.sP 250 251 53 rfl (by norm_num) OMA.PiA077510.pc250
theorem OMA.PiA077510.pc252 : Nat.primeCounting 252 = 54 := OMA.PiA077510.sN 251 252 54 rfl (by norm_num) OMA.PiA077510.pc251
theorem OMA.PiA077510.pc253 : Nat.primeCounting 253 = 54 := OMA.PiA077510.sN 252 253 54 rfl (by norm_num) OMA.PiA077510.pc252
theorem OMA.PiA077510.pc254 : Nat.primeCounting 254 = 54 := OMA.PiA077510.sN 253 254 54 rfl (by norm_num) OMA.PiA077510.pc253
theorem OMA.PiA077510.pc255 : Nat.primeCounting 255 = 54 := OMA.PiA077510.sN 254 255 54 rfl (by norm_num) OMA.PiA077510.pc254
theorem OMA.PiA077510.pc256 : Nat.primeCounting 256 = 54 := OMA.PiA077510.sN 255 256 54 rfl (by norm_num) OMA.PiA077510.pc255
theorem OMA.PiA077510.pc257 : Nat.primeCounting 257 = 55 := OMA.PiA077510.sP 256 257 54 rfl (by norm_num) OMA.PiA077510.pc256
theorem OMA.PiA077510.pc258 : Nat.primeCounting 258 = 55 := OMA.PiA077510.sN 257 258 55 rfl (by norm_num) OMA.PiA077510.pc257
theorem OMA.PiA077510.pc259 : Nat.primeCounting 259 = 55 := OMA.PiA077510.sN 258 259 55 rfl (by norm_num) OMA.PiA077510.pc258
theorem OMA.PiA077510.pc260 : Nat.primeCounting 260 = 55 := OMA.PiA077510.sN 259 260 55 rfl (by norm_num) OMA.PiA077510.pc259
theorem OMA.PiA077510.pc261 : Nat.primeCounting 261 = 55 := OMA.PiA077510.sN 260 261 55 rfl (by norm_num) OMA.PiA077510.pc260
theorem OMA.PiA077510.pc262 : Nat.primeCounting 262 = 55 := OMA.PiA077510.sN 261 262 55 rfl (by norm_num) OMA.PiA077510.pc261
theorem OMA.PiA077510.pc263 : Nat.primeCounting 263 = 56 := OMA.PiA077510.sP 262 263 55 rfl (by norm_num) OMA.PiA077510.pc262
theorem OMA.PiA077510.pc264 : Nat.primeCounting 264 = 56 := OMA.PiA077510.sN 263 264 56 rfl (by norm_num) OMA.PiA077510.pc263
theorem OMA.PiA077510.pc265 : Nat.primeCounting 265 = 56 := OMA.PiA077510.sN 264 265 56 rfl (by norm_num) OMA.PiA077510.pc264
theorem OMA.PiA077510.pc266 : Nat.primeCounting 266 = 56 := OMA.PiA077510.sN 265 266 56 rfl (by norm_num) OMA.PiA077510.pc265
theorem OMA.PiA077510.pc267 : Nat.primeCounting 267 = 56 := OMA.PiA077510.sN 266 267 56 rfl (by norm_num) OMA.PiA077510.pc266
theorem OMA.PiA077510.pc268 : Nat.primeCounting 268 = 56 := OMA.PiA077510.sN 267 268 56 rfl (by norm_num) OMA.PiA077510.pc267
theorem OMA.PiA077510.pc269 : Nat.primeCounting 269 = 57 := OMA.PiA077510.sP 268 269 56 rfl (by norm_num) OMA.PiA077510.pc268
theorem OMA.PiA077510.pc270 : Nat.primeCounting 270 = 57 := OMA.PiA077510.sN 269 270 57 rfl (by norm_num) OMA.PiA077510.pc269
theorem OMA.PiA077510.pc271 : Nat.primeCounting 271 = 58 := OMA.PiA077510.sP 270 271 57 rfl (by norm_num) OMA.PiA077510.pc270
theorem OMA.PiA077510.pc272 : Nat.primeCounting 272 = 58 := OMA.PiA077510.sN 271 272 58 rfl (by norm_num) OMA.PiA077510.pc271
theorem OMA.PiA077510.pc273 : Nat.primeCounting 273 = 58 := OMA.PiA077510.sN 272 273 58 rfl (by norm_num) OMA.PiA077510.pc272
theorem OMA.PiA077510.pc274 : Nat.primeCounting 274 = 58 := OMA.PiA077510.sN 273 274 58 rfl (by norm_num) OMA.PiA077510.pc273
theorem OMA.PiA077510.pc275 : Nat.primeCounting 275 = 58 := OMA.PiA077510.sN 274 275 58 rfl (by norm_num) OMA.PiA077510.pc274
theorem OMA.PiA077510.pc276 : Nat.primeCounting 276 = 58 := OMA.PiA077510.sN 275 276 58 rfl (by norm_num) OMA.PiA077510.pc275
theorem OMA.PiA077510.pc277 : Nat.primeCounting 277 = 59 := OMA.PiA077510.sP 276 277 58 rfl (by norm_num) OMA.PiA077510.pc276
theorem OMA.PiA077510.pc278 : Nat.primeCounting 278 = 59 := OMA.PiA077510.sN 277 278 59 rfl (by norm_num) OMA.PiA077510.pc277
theorem OMA.PiA077510.pc279 : Nat.primeCounting 279 = 59 := OMA.PiA077510.sN 278 279 59 rfl (by norm_num) OMA.PiA077510.pc278
theorem OMA.PiA077510.pc280 : Nat.primeCounting 280 = 59 := OMA.PiA077510.sN 279 280 59 rfl (by norm_num) OMA.PiA077510.pc279
theorem OMA.PiA077510.pc281 : Nat.primeCounting 281 = 60 := OMA.PiA077510.sP 280 281 59 rfl (by norm_num) OMA.PiA077510.pc280
theorem OMA.PiA077510.pc282 : Nat.primeCounting 282 = 60 := OMA.PiA077510.sN 281 282 60 rfl (by norm_num) OMA.PiA077510.pc281
theorem OMA.PiA077510.pc283 : Nat.primeCounting 283 = 61 := OMA.PiA077510.sP 282 283 60 rfl (by norm_num) OMA.PiA077510.pc282
theorem OMA.PiA077510.pc284 : Nat.primeCounting 284 = 61 := OMA.PiA077510.sN 283 284 61 rfl (by norm_num) OMA.PiA077510.pc283
theorem OMA.PiA077510.pc285 : Nat.primeCounting 285 = 61 := OMA.PiA077510.sN 284 285 61 rfl (by norm_num) OMA.PiA077510.pc284
theorem OMA.PiA077510.pc286 : Nat.primeCounting 286 = 61 := OMA.PiA077510.sN 285 286 61 rfl (by norm_num) OMA.PiA077510.pc285
theorem OMA.PiA077510.pc287 : Nat.primeCounting 287 = 61 := OMA.PiA077510.sN 286 287 61 rfl (by norm_num) OMA.PiA077510.pc286
theorem OMA.PiA077510.pc288 : Nat.primeCounting 288 = 61 := OMA.PiA077510.sN 287 288 61 rfl (by norm_num) OMA.PiA077510.pc287
theorem OMA.PiA077510.pc289 : Nat.primeCounting 289 = 61 := OMA.PiA077510.sN 288 289 61 rfl (by norm_num) OMA.PiA077510.pc288
theorem OMA.PiA077510.pc290 : Nat.primeCounting 290 = 61 := OMA.PiA077510.sN 289 290 61 rfl (by norm_num) OMA.PiA077510.pc289
theorem OMA.PiA077510.pc291 : Nat.primeCounting 291 = 61 := OMA.PiA077510.sN 290 291 61 rfl (by norm_num) OMA.PiA077510.pc290
theorem OMA.PiA077510.pc292 : Nat.primeCounting 292 = 61 := OMA.PiA077510.sN 291 292 61 rfl (by norm_num) OMA.PiA077510.pc291
theorem OMA.PiA077510.pc293 : Nat.primeCounting 293 = 62 := OMA.PiA077510.sP 292 293 61 rfl (by norm_num) OMA.PiA077510.pc292
theorem OMA.PiA077510.pc294 : Nat.primeCounting 294 = 62 := OMA.PiA077510.sN 293 294 62 rfl (by norm_num) OMA.PiA077510.pc293
theorem OMA.PiA077510.pc295 : Nat.primeCounting 295 = 62 := OMA.PiA077510.sN 294 295 62 rfl (by norm_num) OMA.PiA077510.pc294
theorem OMA.PiA077510.pc296 : Nat.primeCounting 296 = 62 := OMA.PiA077510.sN 295 296 62 rfl (by norm_num) OMA.PiA077510.pc295
theorem OMA.PiA077510.pc297 : Nat.primeCounting 297 = 62 := OMA.PiA077510.sN 296 297 62 rfl (by norm_num) OMA.PiA077510.pc296
theorem OMA.PiA077510.pc298 : Nat.primeCounting 298 = 62 := OMA.PiA077510.sN 297 298 62 rfl (by norm_num) OMA.PiA077510.pc297
theorem OMA.PiA077510.pc299 : Nat.primeCounting 299 = 62 := OMA.PiA077510.sN 298 299 62 rfl (by norm_num) OMA.PiA077510.pc298
theorem OMA.PiA077510.pc300 : Nat.primeCounting 300 = 62 := OMA.PiA077510.sN 299 300 62 rfl (by norm_num) OMA.PiA077510.pc299

open OMA.S_oeis_a077510 in
theorem OMA.R_oeis_a077510_R1.H1_holds : OMA.R_oeis_a077510_R1.H1 := by
  intro k hk
  interval_cases k
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨7, by norm_num, by norm_num, by rw [OMA.PiA077510.pc6] <;> norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num, by rw [OMA.PiA077510.pc7] <;> norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num, by rw [OMA.PiA077510.pc8] <;> norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num, by rw [OMA.PiA077510.pc9] <;> norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num, by rw [OMA.PiA077510.pc10] <;> norm_num⟩
  · intro _; exact ⟨13, by norm_num, by norm_num, by rw [OMA.PiA077510.pc11] <;> norm_num⟩
  · intro _; exact ⟨13, by norm_num, by norm_num, by rw [OMA.PiA077510.pc12] <;> norm_num⟩
  · intro _; exact ⟨17, by norm_num, by norm_num, by rw [OMA.PiA077510.pc13] <;> norm_num⟩
  · intro _; exact ⟨17, by norm_num, by norm_num, by rw [OMA.PiA077510.pc14] <;> norm_num⟩
  · intro _; exact ⟨17, by norm_num, by norm_num, by rw [OMA.PiA077510.pc15] <;> norm_num⟩
  · intro _; exact ⟨17, by norm_num, by norm_num, by rw [OMA.PiA077510.pc16] <;> norm_num⟩
  · intro _; exact ⟨19, by norm_num, by norm_num, by rw [OMA.PiA077510.pc17] <;> norm_num⟩
  · intro _; exact ⟨19, by norm_num, by norm_num, by rw [OMA.PiA077510.pc18] <;> norm_num⟩
  · intro _; exact ⟨23, by norm_num, by norm_num, by rw [OMA.PiA077510.pc19] <;> norm_num⟩
  · intro _; exact ⟨23, by norm_num, by norm_num, by rw [OMA.PiA077510.pc20] <;> norm_num⟩
  · intro _; exact ⟨23, by norm_num, by norm_num, by rw [OMA.PiA077510.pc21] <;> norm_num⟩
  · intro _; exact ⟨23, by norm_num, by norm_num, by rw [OMA.PiA077510.pc22] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc23] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc24] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc25] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc26] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc27] <;> norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by rw [OMA.PiA077510.pc28] <;> norm_num⟩
  · intro _; exact ⟨31, by norm_num, by norm_num, by rw [OMA.PiA077510.pc29] <;> norm_num⟩
  · intro _; exact ⟨31, by norm_num, by norm_num, by rw [OMA.PiA077510.pc30] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc31] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc32] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc33] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc34] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc35] <;> norm_num⟩
  · intro _; exact ⟨37, by norm_num, by norm_num, by rw [OMA.PiA077510.pc36] <;> norm_num⟩
  · intro _; exact ⟨41, by norm_num, by norm_num, by rw [OMA.PiA077510.pc37] <;> norm_num⟩
  · intro _; exact ⟨41, by norm_num, by norm_num, by rw [OMA.PiA077510.pc38] <;> norm_num⟩
  · intro _; exact ⟨41, by norm_num, by norm_num, by rw [OMA.PiA077510.pc39] <;> norm_num⟩
  · intro _; exact ⟨41, by norm_num, by norm_num, by rw [OMA.PiA077510.pc40] <;> norm_num⟩
  · intro _; exact ⟨43, by norm_num, by norm_num, by rw [OMA.PiA077510.pc41] <;> norm_num⟩
  · intro _; exact ⟨43, by norm_num, by norm_num, by rw [OMA.PiA077510.pc42] <;> norm_num⟩
  · intro _; exact ⟨47, by norm_num, by norm_num, by rw [OMA.PiA077510.pc43] <;> norm_num⟩
  · intro _; exact ⟨47, by norm_num, by norm_num, by rw [OMA.PiA077510.pc44] <;> norm_num⟩
  · intro _; exact ⟨47, by norm_num, by norm_num, by rw [OMA.PiA077510.pc45] <;> norm_num⟩
  · intro _; exact ⟨47, by norm_num, by norm_num, by rw [OMA.PiA077510.pc46] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc47] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc48] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc49] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc50] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc51] <;> norm_num⟩
  · intro _; exact ⟨53, by norm_num, by norm_num, by rw [OMA.PiA077510.pc52] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc53] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc54] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc55] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc56] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc57] <;> norm_num⟩
  · intro _; exact ⟨59, by norm_num, by norm_num, by rw [OMA.PiA077510.pc58] <;> norm_num⟩
  · intro _; exact ⟨61, by norm_num, by norm_num, by rw [OMA.PiA077510.pc59] <;> norm_num⟩
  · intro _; exact ⟨61, by norm_num, by norm_num, by rw [OMA.PiA077510.pc60] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc61] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc62] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc63] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc64] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc65] <;> norm_num⟩
  · intro _; exact ⟨67, by norm_num, by norm_num, by rw [OMA.PiA077510.pc66] <;> norm_num⟩
  · intro _; exact ⟨71, by norm_num, by norm_num, by rw [OMA.PiA077510.pc67] <;> norm_num⟩
  · intro _; exact ⟨71, by norm_num, by norm_num, by rw [OMA.PiA077510.pc68] <;> norm_num⟩
  · intro _; exact ⟨71, by norm_num, by norm_num, by rw [OMA.PiA077510.pc69] <;> norm_num⟩
  · intro _; exact ⟨71, by norm_num, by norm_num, by rw [OMA.PiA077510.pc70] <;> norm_num⟩
  · intro _; exact ⟨73, by norm_num, by norm_num, by rw [OMA.PiA077510.pc71] <;> norm_num⟩
  · intro _; exact ⟨73, by norm_num, by norm_num, by rw [OMA.PiA077510.pc72] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc73] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc74] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc75] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc76] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc77] <;> norm_num⟩
  · intro _; exact ⟨79, by norm_num, by norm_num, by rw [OMA.PiA077510.pc78] <;> norm_num⟩
  · intro _; exact ⟨83, by norm_num, by norm_num, by rw [OMA.PiA077510.pc79] <;> norm_num⟩
  · intro _; exact ⟨83, by norm_num, by norm_num, by rw [OMA.PiA077510.pc80] <;> norm_num⟩
  · intro _; exact ⟨83, by norm_num, by norm_num, by rw [OMA.PiA077510.pc81] <;> norm_num⟩
  · intro _; exact ⟨83, by norm_num, by norm_num, by rw [OMA.PiA077510.pc82] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc83] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc84] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc85] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc86] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc87] <;> norm_num⟩
  · intro _; exact ⟨89, by norm_num, by norm_num, by rw [OMA.PiA077510.pc88] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc89] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc90] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc91] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc92] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc93] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc94] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc95] <;> norm_num⟩
  · intro _; exact ⟨97, by norm_num, by norm_num, by rw [OMA.PiA077510.pc96] <;> norm_num⟩
  · intro _; exact ⟨101, by norm_num, by norm_num, by rw [OMA.PiA077510.pc97] <;> norm_num⟩
  · intro _; exact ⟨101, by norm_num, by norm_num, by rw [OMA.PiA077510.pc98] <;> norm_num⟩
  · intro _; exact ⟨101, by norm_num, by norm_num, by rw [OMA.PiA077510.pc99] <;> norm_num⟩
  · intro _; exact ⟨101, by norm_num, by norm_num, by rw [OMA.PiA077510.pc100] <;> norm_num⟩
  · intro _; exact ⟨103, by norm_num, by norm_num, by rw [OMA.PiA077510.pc101] <;> norm_num⟩
  · intro _; exact ⟨103, by norm_num, by norm_num, by rw [OMA.PiA077510.pc102] <;> norm_num⟩
  · intro _; exact ⟨107, by norm_num, by norm_num, by rw [OMA.PiA077510.pc103] <;> norm_num⟩
  · intro _; exact ⟨107, by norm_num, by norm_num, by rw [OMA.PiA077510.pc104] <;> norm_num⟩
  · intro _; exact ⟨107, by norm_num, by norm_num, by rw [OMA.PiA077510.pc105] <;> norm_num⟩
  · intro _; exact ⟨107, by norm_num, by norm_num, by rw [OMA.PiA077510.pc106] <;> norm_num⟩
  · intro _; exact ⟨109, by norm_num, by norm_num, by rw [OMA.PiA077510.pc107] <;> norm_num⟩
  · intro _; exact ⟨109, by norm_num, by norm_num, by rw [OMA.PiA077510.pc108] <;> norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by rw [OMA.PiA077510.pc109] <;> norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by rw [OMA.PiA077510.pc110] <;> norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by rw [OMA.PiA077510.pc111] <;> norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by rw [OMA.PiA077510.pc112] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc113] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc114] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc115] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc116] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc117] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc118] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc119] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc120] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc121] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc122] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc123] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc124] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc125] <;> norm_num⟩
  · intro _; exact ⟨127, by norm_num, by norm_num, by rw [OMA.PiA077510.pc126] <;> norm_num⟩
  · intro _; exact ⟨131, by norm_num, by norm_num, by rw [OMA.PiA077510.pc127] <;> norm_num⟩
  · intro _; exact ⟨131, by norm_num, by norm_num, by rw [OMA.PiA077510.pc128] <;> norm_num⟩
  · intro _; exact ⟨131, by norm_num, by norm_num, by rw [OMA.PiA077510.pc129] <;> norm_num⟩
  · intro _; exact ⟨131, by norm_num, by norm_num, by rw [OMA.PiA077510.pc130] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc131] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc132] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc133] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc134] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc135] <;> norm_num⟩
  · intro _; exact ⟨137, by norm_num, by norm_num, by rw [OMA.PiA077510.pc136] <;> norm_num⟩
  · intro _; exact ⟨139, by norm_num, by norm_num, by rw [OMA.PiA077510.pc137] <;> norm_num⟩
  · intro _; exact ⟨139, by norm_num, by norm_num, by rw [OMA.PiA077510.pc138] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc139] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc140] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc141] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc142] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc143] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc144] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc145] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc146] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc147] <;> norm_num⟩
  · intro _; exact ⟨149, by norm_num, by norm_num, by rw [OMA.PiA077510.pc148] <;> norm_num⟩
  · intro _; exact ⟨151, by norm_num, by norm_num, by rw [OMA.PiA077510.pc149] <;> norm_num⟩
  · intro _; exact ⟨151, by norm_num, by norm_num, by rw [OMA.PiA077510.pc150] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc151] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc152] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc153] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc154] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc155] <;> norm_num⟩
  · intro _; exact ⟨157, by norm_num, by norm_num, by rw [OMA.PiA077510.pc156] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc157] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc158] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc159] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc160] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc161] <;> norm_num⟩
  · intro _; exact ⟨163, by norm_num, by norm_num, by rw [OMA.PiA077510.pc162] <;> norm_num⟩
  · intro _; exact ⟨167, by norm_num, by norm_num, by rw [OMA.PiA077510.pc163] <;> norm_num⟩
  · intro _; exact ⟨167, by norm_num, by norm_num, by rw [OMA.PiA077510.pc164] <;> norm_num⟩
  · intro _; exact ⟨167, by norm_num, by norm_num, by rw [OMA.PiA077510.pc165] <;> norm_num⟩
  · intro _; exact ⟨167, by norm_num, by norm_num, by rw [OMA.PiA077510.pc166] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc167] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc168] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc169] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc170] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc171] <;> norm_num⟩
  · intro _; exact ⟨173, by norm_num, by norm_num, by rw [OMA.PiA077510.pc172] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc173] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc174] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc175] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc176] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc177] <;> norm_num⟩
  · intro _; exact ⟨179, by norm_num, by norm_num, by rw [OMA.PiA077510.pc178] <;> norm_num⟩
  · intro _; exact ⟨181, by norm_num, by norm_num, by rw [OMA.PiA077510.pc179] <;> norm_num⟩
  · intro _; exact ⟨181, by norm_num, by norm_num, by rw [OMA.PiA077510.pc180] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc181] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc182] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc183] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc184] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc185] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc186] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc187] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc188] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc189] <;> norm_num⟩
  · intro _; exact ⟨191, by norm_num, by norm_num, by rw [OMA.PiA077510.pc190] <;> norm_num⟩
  · intro _; exact ⟨193, by norm_num, by norm_num, by rw [OMA.PiA077510.pc191] <;> norm_num⟩
  · intro _; exact ⟨193, by norm_num, by norm_num, by rw [OMA.PiA077510.pc192] <;> norm_num⟩
  · intro _; exact ⟨197, by norm_num, by norm_num, by rw [OMA.PiA077510.pc193] <;> norm_num⟩
  · intro _; exact ⟨197, by norm_num, by norm_num, by rw [OMA.PiA077510.pc194] <;> norm_num⟩
  · intro _; exact ⟨197, by norm_num, by norm_num, by rw [OMA.PiA077510.pc195] <;> norm_num⟩
  · intro _; exact ⟨197, by norm_num, by norm_num, by rw [OMA.PiA077510.pc196] <;> norm_num⟩
  · intro _; exact ⟨199, by norm_num, by norm_num, by rw [OMA.PiA077510.pc197] <;> norm_num⟩
  · intro _; exact ⟨199, by norm_num, by norm_num, by rw [OMA.PiA077510.pc198] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc199] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc200] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc201] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc202] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc203] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc204] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc205] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc206] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc207] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc208] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc209] <;> norm_num⟩
  · intro _; exact ⟨211, by norm_num, by norm_num, by rw [OMA.PiA077510.pc210] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc211] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc212] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc213] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc214] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc215] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc216] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc217] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc218] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc219] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc220] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc221] <;> norm_num⟩
  · intro _; exact ⟨223, by norm_num, by norm_num, by rw [OMA.PiA077510.pc222] <;> norm_num⟩
  · intro _; exact ⟨227, by norm_num, by norm_num, by rw [OMA.PiA077510.pc223] <;> norm_num⟩
  · intro _; exact ⟨227, by norm_num, by norm_num, by rw [OMA.PiA077510.pc224] <;> norm_num⟩
  · intro _; exact ⟨227, by norm_num, by norm_num, by rw [OMA.PiA077510.pc225] <;> norm_num⟩
  · intro _; exact ⟨227, by norm_num, by norm_num, by rw [OMA.PiA077510.pc226] <;> norm_num⟩
  · intro _; exact ⟨229, by norm_num, by norm_num, by rw [OMA.PiA077510.pc227] <;> norm_num⟩
  · intro _; exact ⟨229, by norm_num, by norm_num, by rw [OMA.PiA077510.pc228] <;> norm_num⟩
  · intro _; exact ⟨233, by norm_num, by norm_num, by rw [OMA.PiA077510.pc229] <;> norm_num⟩
  · intro _; exact ⟨233, by norm_num, by norm_num, by rw [OMA.PiA077510.pc230] <;> norm_num⟩
  · intro _; exact ⟨233, by norm_num, by norm_num, by rw [OMA.PiA077510.pc231] <;> norm_num⟩
  · intro _; exact ⟨233, by norm_num, by norm_num, by rw [OMA.PiA077510.pc232] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc233] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc234] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc235] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc236] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc237] <;> norm_num⟩
  · intro _; exact ⟨239, by norm_num, by norm_num, by rw [OMA.PiA077510.pc238] <;> norm_num⟩
  · intro _; exact ⟨241, by norm_num, by norm_num, by rw [OMA.PiA077510.pc239] <;> norm_num⟩
  · intro _; exact ⟨241, by norm_num, by norm_num, by rw [OMA.PiA077510.pc240] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc241] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc242] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc243] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc244] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc245] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc246] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc247] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc248] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc249] <;> norm_num⟩
  · intro _; exact ⟨251, by norm_num, by norm_num, by rw [OMA.PiA077510.pc250] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc251] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc252] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc253] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc254] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc255] <;> norm_num⟩
  · intro _; exact ⟨257, by norm_num, by norm_num, by rw [OMA.PiA077510.pc256] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc257] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc258] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc259] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc260] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc261] <;> norm_num⟩
  · intro _; exact ⟨263, by norm_num, by norm_num, by rw [OMA.PiA077510.pc262] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc263] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc264] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc265] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc266] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc267] <;> norm_num⟩
  · intro _; exact ⟨269, by norm_num, by norm_num, by rw [OMA.PiA077510.pc268] <;> norm_num⟩
  · intro _; exact ⟨271, by norm_num, by norm_num, by rw [OMA.PiA077510.pc269] <;> norm_num⟩
  · intro _; exact ⟨271, by norm_num, by norm_num, by rw [OMA.PiA077510.pc270] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc271] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc272] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc273] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc274] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc275] <;> norm_num⟩
  · intro _; exact ⟨277, by norm_num, by norm_num, by rw [OMA.PiA077510.pc276] <;> norm_num⟩
  · intro _; exact ⟨281, by norm_num, by norm_num, by rw [OMA.PiA077510.pc277] <;> norm_num⟩
  · intro _; exact ⟨281, by norm_num, by norm_num, by rw [OMA.PiA077510.pc278] <;> norm_num⟩
  · intro _; exact ⟨281, by norm_num, by norm_num, by rw [OMA.PiA077510.pc279] <;> norm_num⟩
  · intro _; exact ⟨281, by norm_num, by norm_num, by rw [OMA.PiA077510.pc280] <;> norm_num⟩
  · intro _; exact ⟨283, by norm_num, by norm_num, by rw [OMA.PiA077510.pc281] <;> norm_num⟩
  · intro _; exact ⟨283, by norm_num, by norm_num, by rw [OMA.PiA077510.pc282] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc283] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc284] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc285] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc286] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc287] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc288] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc289] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc290] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc291] <;> norm_num⟩
  · intro _; exact ⟨293, by norm_num, by norm_num, by rw [OMA.PiA077510.pc292] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc293] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc294] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc295] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc296] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc297] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc298] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc299] <;> norm_num⟩
  · intro _; exact ⟨307, by norm_num, by norm_num, by rw [OMA.PiA077510.pc300] <;> norm_num⟩
