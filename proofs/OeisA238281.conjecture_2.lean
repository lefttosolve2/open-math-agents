import FormalConjectures.OEIS.«238281»

-- Disproof: n = 14 is a counterexample.
-- For 0 < k < 14 with 2k + 1 prime (k = 1, 2, 3, 5, 6, 8, 9, 11) the prime counts
-- π(14k) - π(14(k-1)) and π(14(k+1)) - π(14k) are (6,3), (3,4), (4,3), (3,4), (4,2), (4,1),
-- (1,4), (2,3); for k = 4, 7, 10, 12, 13 the number 2k + 1 is composite.
-- Credit: @dogaozden

theorem OMA.A238281d.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A238281d.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.A238281d.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.A238281d.pc1 : Nat.primeCounting 1 = 0 := OMA.A238281d.sN 0 1 0 rfl (by norm_num) OMA.A238281d.pc0
theorem OMA.A238281d.pc2 : Nat.primeCounting 2 = 1 := OMA.A238281d.sP 1 2 0 rfl (by norm_num) OMA.A238281d.pc1
theorem OMA.A238281d.pc3 : Nat.primeCounting 3 = 2 := OMA.A238281d.sP 2 3 1 rfl (by norm_num) OMA.A238281d.pc2
theorem OMA.A238281d.pc4 : Nat.primeCounting 4 = 2 := OMA.A238281d.sN 3 4 2 rfl (by norm_num) OMA.A238281d.pc3
theorem OMA.A238281d.pc5 : Nat.primeCounting 5 = 3 := OMA.A238281d.sP 4 5 2 rfl (by norm_num) OMA.A238281d.pc4
theorem OMA.A238281d.pc6 : Nat.primeCounting 6 = 3 := OMA.A238281d.sN 5 6 3 rfl (by norm_num) OMA.A238281d.pc5
theorem OMA.A238281d.pc7 : Nat.primeCounting 7 = 4 := OMA.A238281d.sP 6 7 3 rfl (by norm_num) OMA.A238281d.pc6
theorem OMA.A238281d.pc8 : Nat.primeCounting 8 = 4 := OMA.A238281d.sN 7 8 4 rfl (by norm_num) OMA.A238281d.pc7
theorem OMA.A238281d.pc9 : Nat.primeCounting 9 = 4 := OMA.A238281d.sN 8 9 4 rfl (by norm_num) OMA.A238281d.pc8
theorem OMA.A238281d.pc10 : Nat.primeCounting 10 = 4 := OMA.A238281d.sN 9 10 4 rfl (by norm_num) OMA.A238281d.pc9
theorem OMA.A238281d.pc11 : Nat.primeCounting 11 = 5 := OMA.A238281d.sP 10 11 4 rfl (by norm_num) OMA.A238281d.pc10
theorem OMA.A238281d.pc12 : Nat.primeCounting 12 = 5 := OMA.A238281d.sN 11 12 5 rfl (by norm_num) OMA.A238281d.pc11
theorem OMA.A238281d.pc13 : Nat.primeCounting 13 = 6 := OMA.A238281d.sP 12 13 5 rfl (by norm_num) OMA.A238281d.pc12
theorem OMA.A238281d.pc14 : Nat.primeCounting 14 = 6 := OMA.A238281d.sN 13 14 6 rfl (by norm_num) OMA.A238281d.pc13
theorem OMA.A238281d.pc15 : Nat.primeCounting 15 = 6 := OMA.A238281d.sN 14 15 6 rfl (by norm_num) OMA.A238281d.pc14
theorem OMA.A238281d.pc16 : Nat.primeCounting 16 = 6 := OMA.A238281d.sN 15 16 6 rfl (by norm_num) OMA.A238281d.pc15
theorem OMA.A238281d.pc17 : Nat.primeCounting 17 = 7 := OMA.A238281d.sP 16 17 6 rfl (by norm_num) OMA.A238281d.pc16
theorem OMA.A238281d.pc18 : Nat.primeCounting 18 = 7 := OMA.A238281d.sN 17 18 7 rfl (by norm_num) OMA.A238281d.pc17
theorem OMA.A238281d.pc19 : Nat.primeCounting 19 = 8 := OMA.A238281d.sP 18 19 7 rfl (by norm_num) OMA.A238281d.pc18
theorem OMA.A238281d.pc20 : Nat.primeCounting 20 = 8 := OMA.A238281d.sN 19 20 8 rfl (by norm_num) OMA.A238281d.pc19
theorem OMA.A238281d.pc21 : Nat.primeCounting 21 = 8 := OMA.A238281d.sN 20 21 8 rfl (by norm_num) OMA.A238281d.pc20
theorem OMA.A238281d.pc22 : Nat.primeCounting 22 = 8 := OMA.A238281d.sN 21 22 8 rfl (by norm_num) OMA.A238281d.pc21
theorem OMA.A238281d.pc23 : Nat.primeCounting 23 = 9 := OMA.A238281d.sP 22 23 8 rfl (by norm_num) OMA.A238281d.pc22
theorem OMA.A238281d.pc24 : Nat.primeCounting 24 = 9 := OMA.A238281d.sN 23 24 9 rfl (by norm_num) OMA.A238281d.pc23
theorem OMA.A238281d.pc25 : Nat.primeCounting 25 = 9 := OMA.A238281d.sN 24 25 9 rfl (by norm_num) OMA.A238281d.pc24
theorem OMA.A238281d.pc26 : Nat.primeCounting 26 = 9 := OMA.A238281d.sN 25 26 9 rfl (by norm_num) OMA.A238281d.pc25
theorem OMA.A238281d.pc27 : Nat.primeCounting 27 = 9 := OMA.A238281d.sN 26 27 9 rfl (by norm_num) OMA.A238281d.pc26
theorem OMA.A238281d.pc28 : Nat.primeCounting 28 = 9 := OMA.A238281d.sN 27 28 9 rfl (by norm_num) OMA.A238281d.pc27
theorem OMA.A238281d.pc29 : Nat.primeCounting 29 = 10 := OMA.A238281d.sP 28 29 9 rfl (by norm_num) OMA.A238281d.pc28
theorem OMA.A238281d.pc30 : Nat.primeCounting 30 = 10 := OMA.A238281d.sN 29 30 10 rfl (by norm_num) OMA.A238281d.pc29
theorem OMA.A238281d.pc31 : Nat.primeCounting 31 = 11 := OMA.A238281d.sP 30 31 10 rfl (by norm_num) OMA.A238281d.pc30
theorem OMA.A238281d.pc32 : Nat.primeCounting 32 = 11 := OMA.A238281d.sN 31 32 11 rfl (by norm_num) OMA.A238281d.pc31
theorem OMA.A238281d.pc33 : Nat.primeCounting 33 = 11 := OMA.A238281d.sN 32 33 11 rfl (by norm_num) OMA.A238281d.pc32
theorem OMA.A238281d.pc34 : Nat.primeCounting 34 = 11 := OMA.A238281d.sN 33 34 11 rfl (by norm_num) OMA.A238281d.pc33
theorem OMA.A238281d.pc35 : Nat.primeCounting 35 = 11 := OMA.A238281d.sN 34 35 11 rfl (by norm_num) OMA.A238281d.pc34
theorem OMA.A238281d.pc36 : Nat.primeCounting 36 = 11 := OMA.A238281d.sN 35 36 11 rfl (by norm_num) OMA.A238281d.pc35
theorem OMA.A238281d.pc37 : Nat.primeCounting 37 = 12 := OMA.A238281d.sP 36 37 11 rfl (by norm_num) OMA.A238281d.pc36
theorem OMA.A238281d.pc38 : Nat.primeCounting 38 = 12 := OMA.A238281d.sN 37 38 12 rfl (by norm_num) OMA.A238281d.pc37
theorem OMA.A238281d.pc39 : Nat.primeCounting 39 = 12 := OMA.A238281d.sN 38 39 12 rfl (by norm_num) OMA.A238281d.pc38
theorem OMA.A238281d.pc40 : Nat.primeCounting 40 = 12 := OMA.A238281d.sN 39 40 12 rfl (by norm_num) OMA.A238281d.pc39
theorem OMA.A238281d.pc41 : Nat.primeCounting 41 = 13 := OMA.A238281d.sP 40 41 12 rfl (by norm_num) OMA.A238281d.pc40
theorem OMA.A238281d.pc42 : Nat.primeCounting 42 = 13 := OMA.A238281d.sN 41 42 13 rfl (by norm_num) OMA.A238281d.pc41
theorem OMA.A238281d.pc43 : Nat.primeCounting 43 = 14 := OMA.A238281d.sP 42 43 13 rfl (by norm_num) OMA.A238281d.pc42
theorem OMA.A238281d.pc44 : Nat.primeCounting 44 = 14 := OMA.A238281d.sN 43 44 14 rfl (by norm_num) OMA.A238281d.pc43
theorem OMA.A238281d.pc45 : Nat.primeCounting 45 = 14 := OMA.A238281d.sN 44 45 14 rfl (by norm_num) OMA.A238281d.pc44
theorem OMA.A238281d.pc46 : Nat.primeCounting 46 = 14 := OMA.A238281d.sN 45 46 14 rfl (by norm_num) OMA.A238281d.pc45
theorem OMA.A238281d.pc47 : Nat.primeCounting 47 = 15 := OMA.A238281d.sP 46 47 14 rfl (by norm_num) OMA.A238281d.pc46
theorem OMA.A238281d.pc48 : Nat.primeCounting 48 = 15 := OMA.A238281d.sN 47 48 15 rfl (by norm_num) OMA.A238281d.pc47
theorem OMA.A238281d.pc49 : Nat.primeCounting 49 = 15 := OMA.A238281d.sN 48 49 15 rfl (by norm_num) OMA.A238281d.pc48
theorem OMA.A238281d.pc50 : Nat.primeCounting 50 = 15 := OMA.A238281d.sN 49 50 15 rfl (by norm_num) OMA.A238281d.pc49
theorem OMA.A238281d.pc51 : Nat.primeCounting 51 = 15 := OMA.A238281d.sN 50 51 15 rfl (by norm_num) OMA.A238281d.pc50
theorem OMA.A238281d.pc52 : Nat.primeCounting 52 = 15 := OMA.A238281d.sN 51 52 15 rfl (by norm_num) OMA.A238281d.pc51
theorem OMA.A238281d.pc53 : Nat.primeCounting 53 = 16 := OMA.A238281d.sP 52 53 15 rfl (by norm_num) OMA.A238281d.pc52
theorem OMA.A238281d.pc54 : Nat.primeCounting 54 = 16 := OMA.A238281d.sN 53 54 16 rfl (by norm_num) OMA.A238281d.pc53
theorem OMA.A238281d.pc55 : Nat.primeCounting 55 = 16 := OMA.A238281d.sN 54 55 16 rfl (by norm_num) OMA.A238281d.pc54
theorem OMA.A238281d.pc56 : Nat.primeCounting 56 = 16 := OMA.A238281d.sN 55 56 16 rfl (by norm_num) OMA.A238281d.pc55
theorem OMA.A238281d.pc57 : Nat.primeCounting 57 = 16 := OMA.A238281d.sN 56 57 16 rfl (by norm_num) OMA.A238281d.pc56
theorem OMA.A238281d.pc58 : Nat.primeCounting 58 = 16 := OMA.A238281d.sN 57 58 16 rfl (by norm_num) OMA.A238281d.pc57
theorem OMA.A238281d.pc59 : Nat.primeCounting 59 = 17 := OMA.A238281d.sP 58 59 16 rfl (by norm_num) OMA.A238281d.pc58
theorem OMA.A238281d.pc60 : Nat.primeCounting 60 = 17 := OMA.A238281d.sN 59 60 17 rfl (by norm_num) OMA.A238281d.pc59
theorem OMA.A238281d.pc61 : Nat.primeCounting 61 = 18 := OMA.A238281d.sP 60 61 17 rfl (by norm_num) OMA.A238281d.pc60
theorem OMA.A238281d.pc62 : Nat.primeCounting 62 = 18 := OMA.A238281d.sN 61 62 18 rfl (by norm_num) OMA.A238281d.pc61
theorem OMA.A238281d.pc63 : Nat.primeCounting 63 = 18 := OMA.A238281d.sN 62 63 18 rfl (by norm_num) OMA.A238281d.pc62
theorem OMA.A238281d.pc64 : Nat.primeCounting 64 = 18 := OMA.A238281d.sN 63 64 18 rfl (by norm_num) OMA.A238281d.pc63
theorem OMA.A238281d.pc65 : Nat.primeCounting 65 = 18 := OMA.A238281d.sN 64 65 18 rfl (by norm_num) OMA.A238281d.pc64
theorem OMA.A238281d.pc66 : Nat.primeCounting 66 = 18 := OMA.A238281d.sN 65 66 18 rfl (by norm_num) OMA.A238281d.pc65
theorem OMA.A238281d.pc67 : Nat.primeCounting 67 = 19 := OMA.A238281d.sP 66 67 18 rfl (by norm_num) OMA.A238281d.pc66
theorem OMA.A238281d.pc68 : Nat.primeCounting 68 = 19 := OMA.A238281d.sN 67 68 19 rfl (by norm_num) OMA.A238281d.pc67
theorem OMA.A238281d.pc69 : Nat.primeCounting 69 = 19 := OMA.A238281d.sN 68 69 19 rfl (by norm_num) OMA.A238281d.pc68
theorem OMA.A238281d.pc70 : Nat.primeCounting 70 = 19 := OMA.A238281d.sN 69 70 19 rfl (by norm_num) OMA.A238281d.pc69
theorem OMA.A238281d.pc71 : Nat.primeCounting 71 = 20 := OMA.A238281d.sP 70 71 19 rfl (by norm_num) OMA.A238281d.pc70
theorem OMA.A238281d.pc72 : Nat.primeCounting 72 = 20 := OMA.A238281d.sN 71 72 20 rfl (by norm_num) OMA.A238281d.pc71
theorem OMA.A238281d.pc73 : Nat.primeCounting 73 = 21 := OMA.A238281d.sP 72 73 20 rfl (by norm_num) OMA.A238281d.pc72
theorem OMA.A238281d.pc74 : Nat.primeCounting 74 = 21 := OMA.A238281d.sN 73 74 21 rfl (by norm_num) OMA.A238281d.pc73
theorem OMA.A238281d.pc75 : Nat.primeCounting 75 = 21 := OMA.A238281d.sN 74 75 21 rfl (by norm_num) OMA.A238281d.pc74
theorem OMA.A238281d.pc76 : Nat.primeCounting 76 = 21 := OMA.A238281d.sN 75 76 21 rfl (by norm_num) OMA.A238281d.pc75
theorem OMA.A238281d.pc77 : Nat.primeCounting 77 = 21 := OMA.A238281d.sN 76 77 21 rfl (by norm_num) OMA.A238281d.pc76
theorem OMA.A238281d.pc78 : Nat.primeCounting 78 = 21 := OMA.A238281d.sN 77 78 21 rfl (by norm_num) OMA.A238281d.pc77
theorem OMA.A238281d.pc79 : Nat.primeCounting 79 = 22 := OMA.A238281d.sP 78 79 21 rfl (by norm_num) OMA.A238281d.pc78
theorem OMA.A238281d.pc80 : Nat.primeCounting 80 = 22 := OMA.A238281d.sN 79 80 22 rfl (by norm_num) OMA.A238281d.pc79
theorem OMA.A238281d.pc81 : Nat.primeCounting 81 = 22 := OMA.A238281d.sN 80 81 22 rfl (by norm_num) OMA.A238281d.pc80
theorem OMA.A238281d.pc82 : Nat.primeCounting 82 = 22 := OMA.A238281d.sN 81 82 22 rfl (by norm_num) OMA.A238281d.pc81
theorem OMA.A238281d.pc83 : Nat.primeCounting 83 = 23 := OMA.A238281d.sP 82 83 22 rfl (by norm_num) OMA.A238281d.pc82
theorem OMA.A238281d.pc84 : Nat.primeCounting 84 = 23 := OMA.A238281d.sN 83 84 23 rfl (by norm_num) OMA.A238281d.pc83
theorem OMA.A238281d.pc85 : Nat.primeCounting 85 = 23 := OMA.A238281d.sN 84 85 23 rfl (by norm_num) OMA.A238281d.pc84
theorem OMA.A238281d.pc86 : Nat.primeCounting 86 = 23 := OMA.A238281d.sN 85 86 23 rfl (by norm_num) OMA.A238281d.pc85
theorem OMA.A238281d.pc87 : Nat.primeCounting 87 = 23 := OMA.A238281d.sN 86 87 23 rfl (by norm_num) OMA.A238281d.pc86
theorem OMA.A238281d.pc88 : Nat.primeCounting 88 = 23 := OMA.A238281d.sN 87 88 23 rfl (by norm_num) OMA.A238281d.pc87
theorem OMA.A238281d.pc89 : Nat.primeCounting 89 = 24 := OMA.A238281d.sP 88 89 23 rfl (by norm_num) OMA.A238281d.pc88
theorem OMA.A238281d.pc90 : Nat.primeCounting 90 = 24 := OMA.A238281d.sN 89 90 24 rfl (by norm_num) OMA.A238281d.pc89
theorem OMA.A238281d.pc91 : Nat.primeCounting 91 = 24 := OMA.A238281d.sN 90 91 24 rfl (by norm_num) OMA.A238281d.pc90
theorem OMA.A238281d.pc92 : Nat.primeCounting 92 = 24 := OMA.A238281d.sN 91 92 24 rfl (by norm_num) OMA.A238281d.pc91
theorem OMA.A238281d.pc93 : Nat.primeCounting 93 = 24 := OMA.A238281d.sN 92 93 24 rfl (by norm_num) OMA.A238281d.pc92
theorem OMA.A238281d.pc94 : Nat.primeCounting 94 = 24 := OMA.A238281d.sN 93 94 24 rfl (by norm_num) OMA.A238281d.pc93
theorem OMA.A238281d.pc95 : Nat.primeCounting 95 = 24 := OMA.A238281d.sN 94 95 24 rfl (by norm_num) OMA.A238281d.pc94
theorem OMA.A238281d.pc96 : Nat.primeCounting 96 = 24 := OMA.A238281d.sN 95 96 24 rfl (by norm_num) OMA.A238281d.pc95
theorem OMA.A238281d.pc97 : Nat.primeCounting 97 = 25 := OMA.A238281d.sP 96 97 24 rfl (by norm_num) OMA.A238281d.pc96
theorem OMA.A238281d.pc98 : Nat.primeCounting 98 = 25 := OMA.A238281d.sN 97 98 25 rfl (by norm_num) OMA.A238281d.pc97
theorem OMA.A238281d.pc99 : Nat.primeCounting 99 = 25 := OMA.A238281d.sN 98 99 25 rfl (by norm_num) OMA.A238281d.pc98
theorem OMA.A238281d.pc100 : Nat.primeCounting 100 = 25 := OMA.A238281d.sN 99 100 25 rfl (by norm_num) OMA.A238281d.pc99
theorem OMA.A238281d.pc101 : Nat.primeCounting 101 = 26 := OMA.A238281d.sP 100 101 25 rfl (by norm_num) OMA.A238281d.pc100
theorem OMA.A238281d.pc102 : Nat.primeCounting 102 = 26 := OMA.A238281d.sN 101 102 26 rfl (by norm_num) OMA.A238281d.pc101
theorem OMA.A238281d.pc103 : Nat.primeCounting 103 = 27 := OMA.A238281d.sP 102 103 26 rfl (by norm_num) OMA.A238281d.pc102
theorem OMA.A238281d.pc104 : Nat.primeCounting 104 = 27 := OMA.A238281d.sN 103 104 27 rfl (by norm_num) OMA.A238281d.pc103
theorem OMA.A238281d.pc105 : Nat.primeCounting 105 = 27 := OMA.A238281d.sN 104 105 27 rfl (by norm_num) OMA.A238281d.pc104
theorem OMA.A238281d.pc106 : Nat.primeCounting 106 = 27 := OMA.A238281d.sN 105 106 27 rfl (by norm_num) OMA.A238281d.pc105
theorem OMA.A238281d.pc107 : Nat.primeCounting 107 = 28 := OMA.A238281d.sP 106 107 27 rfl (by norm_num) OMA.A238281d.pc106
theorem OMA.A238281d.pc108 : Nat.primeCounting 108 = 28 := OMA.A238281d.sN 107 108 28 rfl (by norm_num) OMA.A238281d.pc107
theorem OMA.A238281d.pc109 : Nat.primeCounting 109 = 29 := OMA.A238281d.sP 108 109 28 rfl (by norm_num) OMA.A238281d.pc108
theorem OMA.A238281d.pc110 : Nat.primeCounting 110 = 29 := OMA.A238281d.sN 109 110 29 rfl (by norm_num) OMA.A238281d.pc109
theorem OMA.A238281d.pc111 : Nat.primeCounting 111 = 29 := OMA.A238281d.sN 110 111 29 rfl (by norm_num) OMA.A238281d.pc110
theorem OMA.A238281d.pc112 : Nat.primeCounting 112 = 29 := OMA.A238281d.sN 111 112 29 rfl (by norm_num) OMA.A238281d.pc111
theorem OMA.A238281d.pc113 : Nat.primeCounting 113 = 30 := OMA.A238281d.sP 112 113 29 rfl (by norm_num) OMA.A238281d.pc112
theorem OMA.A238281d.pc114 : Nat.primeCounting 114 = 30 := OMA.A238281d.sN 113 114 30 rfl (by norm_num) OMA.A238281d.pc113
theorem OMA.A238281d.pc115 : Nat.primeCounting 115 = 30 := OMA.A238281d.sN 114 115 30 rfl (by norm_num) OMA.A238281d.pc114
theorem OMA.A238281d.pc116 : Nat.primeCounting 116 = 30 := OMA.A238281d.sN 115 116 30 rfl (by norm_num) OMA.A238281d.pc115
theorem OMA.A238281d.pc117 : Nat.primeCounting 117 = 30 := OMA.A238281d.sN 116 117 30 rfl (by norm_num) OMA.A238281d.pc116
theorem OMA.A238281d.pc118 : Nat.primeCounting 118 = 30 := OMA.A238281d.sN 117 118 30 rfl (by norm_num) OMA.A238281d.pc117
theorem OMA.A238281d.pc119 : Nat.primeCounting 119 = 30 := OMA.A238281d.sN 118 119 30 rfl (by norm_num) OMA.A238281d.pc118
theorem OMA.A238281d.pc120 : Nat.primeCounting 120 = 30 := OMA.A238281d.sN 119 120 30 rfl (by norm_num) OMA.A238281d.pc119
theorem OMA.A238281d.pc121 : Nat.primeCounting 121 = 30 := OMA.A238281d.sN 120 121 30 rfl (by norm_num) OMA.A238281d.pc120
theorem OMA.A238281d.pc122 : Nat.primeCounting 122 = 30 := OMA.A238281d.sN 121 122 30 rfl (by norm_num) OMA.A238281d.pc121
theorem OMA.A238281d.pc123 : Nat.primeCounting 123 = 30 := OMA.A238281d.sN 122 123 30 rfl (by norm_num) OMA.A238281d.pc122
theorem OMA.A238281d.pc124 : Nat.primeCounting 124 = 30 := OMA.A238281d.sN 123 124 30 rfl (by norm_num) OMA.A238281d.pc123
theorem OMA.A238281d.pc125 : Nat.primeCounting 125 = 30 := OMA.A238281d.sN 124 125 30 rfl (by norm_num) OMA.A238281d.pc124
theorem OMA.A238281d.pc126 : Nat.primeCounting 126 = 30 := OMA.A238281d.sN 125 126 30 rfl (by norm_num) OMA.A238281d.pc125
theorem OMA.A238281d.pc127 : Nat.primeCounting 127 = 31 := OMA.A238281d.sP 126 127 30 rfl (by norm_num) OMA.A238281d.pc126
theorem OMA.A238281d.pc128 : Nat.primeCounting 128 = 31 := OMA.A238281d.sN 127 128 31 rfl (by norm_num) OMA.A238281d.pc127
theorem OMA.A238281d.pc129 : Nat.primeCounting 129 = 31 := OMA.A238281d.sN 128 129 31 rfl (by norm_num) OMA.A238281d.pc128
theorem OMA.A238281d.pc130 : Nat.primeCounting 130 = 31 := OMA.A238281d.sN 129 130 31 rfl (by norm_num) OMA.A238281d.pc129
theorem OMA.A238281d.pc131 : Nat.primeCounting 131 = 32 := OMA.A238281d.sP 130 131 31 rfl (by norm_num) OMA.A238281d.pc130
theorem OMA.A238281d.pc132 : Nat.primeCounting 132 = 32 := OMA.A238281d.sN 131 132 32 rfl (by norm_num) OMA.A238281d.pc131
theorem OMA.A238281d.pc133 : Nat.primeCounting 133 = 32 := OMA.A238281d.sN 132 133 32 rfl (by norm_num) OMA.A238281d.pc132
theorem OMA.A238281d.pc134 : Nat.primeCounting 134 = 32 := OMA.A238281d.sN 133 134 32 rfl (by norm_num) OMA.A238281d.pc133
theorem OMA.A238281d.pc135 : Nat.primeCounting 135 = 32 := OMA.A238281d.sN 134 135 32 rfl (by norm_num) OMA.A238281d.pc134
theorem OMA.A238281d.pc136 : Nat.primeCounting 136 = 32 := OMA.A238281d.sN 135 136 32 rfl (by norm_num) OMA.A238281d.pc135
theorem OMA.A238281d.pc137 : Nat.primeCounting 137 = 33 := OMA.A238281d.sP 136 137 32 rfl (by norm_num) OMA.A238281d.pc136
theorem OMA.A238281d.pc138 : Nat.primeCounting 138 = 33 := OMA.A238281d.sN 137 138 33 rfl (by norm_num) OMA.A238281d.pc137
theorem OMA.A238281d.pc139 : Nat.primeCounting 139 = 34 := OMA.A238281d.sP 138 139 33 rfl (by norm_num) OMA.A238281d.pc138
theorem OMA.A238281d.pc140 : Nat.primeCounting 140 = 34 := OMA.A238281d.sN 139 140 34 rfl (by norm_num) OMA.A238281d.pc139
theorem OMA.A238281d.pc141 : Nat.primeCounting 141 = 34 := OMA.A238281d.sN 140 141 34 rfl (by norm_num) OMA.A238281d.pc140
theorem OMA.A238281d.pc142 : Nat.primeCounting 142 = 34 := OMA.A238281d.sN 141 142 34 rfl (by norm_num) OMA.A238281d.pc141
theorem OMA.A238281d.pc143 : Nat.primeCounting 143 = 34 := OMA.A238281d.sN 142 143 34 rfl (by norm_num) OMA.A238281d.pc142
theorem OMA.A238281d.pc144 : Nat.primeCounting 144 = 34 := OMA.A238281d.sN 143 144 34 rfl (by norm_num) OMA.A238281d.pc143
theorem OMA.A238281d.pc145 : Nat.primeCounting 145 = 34 := OMA.A238281d.sN 144 145 34 rfl (by norm_num) OMA.A238281d.pc144
theorem OMA.A238281d.pc146 : Nat.primeCounting 146 = 34 := OMA.A238281d.sN 145 146 34 rfl (by norm_num) OMA.A238281d.pc145
theorem OMA.A238281d.pc147 : Nat.primeCounting 147 = 34 := OMA.A238281d.sN 146 147 34 rfl (by norm_num) OMA.A238281d.pc146
theorem OMA.A238281d.pc148 : Nat.primeCounting 148 = 34 := OMA.A238281d.sN 147 148 34 rfl (by norm_num) OMA.A238281d.pc147
theorem OMA.A238281d.pc149 : Nat.primeCounting 149 = 35 := OMA.A238281d.sP 148 149 34 rfl (by norm_num) OMA.A238281d.pc148
theorem OMA.A238281d.pc150 : Nat.primeCounting 150 = 35 := OMA.A238281d.sN 149 150 35 rfl (by norm_num) OMA.A238281d.pc149
theorem OMA.A238281d.pc151 : Nat.primeCounting 151 = 36 := OMA.A238281d.sP 150 151 35 rfl (by norm_num) OMA.A238281d.pc150
theorem OMA.A238281d.pc152 : Nat.primeCounting 152 = 36 := OMA.A238281d.sN 151 152 36 rfl (by norm_num) OMA.A238281d.pc151
theorem OMA.A238281d.pc153 : Nat.primeCounting 153 = 36 := OMA.A238281d.sN 152 153 36 rfl (by norm_num) OMA.A238281d.pc152
theorem OMA.A238281d.pc154 : Nat.primeCounting 154 = 36 := OMA.A238281d.sN 153 154 36 rfl (by norm_num) OMA.A238281d.pc153
theorem OMA.A238281d.pc155 : Nat.primeCounting 155 = 36 := OMA.A238281d.sN 154 155 36 rfl (by norm_num) OMA.A238281d.pc154
theorem OMA.A238281d.pc156 : Nat.primeCounting 156 = 36 := OMA.A238281d.sN 155 156 36 rfl (by norm_num) OMA.A238281d.pc155
theorem OMA.A238281d.pc157 : Nat.primeCounting 157 = 37 := OMA.A238281d.sP 156 157 36 rfl (by norm_num) OMA.A238281d.pc156
theorem OMA.A238281d.pc158 : Nat.primeCounting 158 = 37 := OMA.A238281d.sN 157 158 37 rfl (by norm_num) OMA.A238281d.pc157
theorem OMA.A238281d.pc159 : Nat.primeCounting 159 = 37 := OMA.A238281d.sN 158 159 37 rfl (by norm_num) OMA.A238281d.pc158
theorem OMA.A238281d.pc160 : Nat.primeCounting 160 = 37 := OMA.A238281d.sN 159 160 37 rfl (by norm_num) OMA.A238281d.pc159
theorem OMA.A238281d.pc161 : Nat.primeCounting 161 = 37 := OMA.A238281d.sN 160 161 37 rfl (by norm_num) OMA.A238281d.pc160
theorem OMA.A238281d.pc162 : Nat.primeCounting 162 = 37 := OMA.A238281d.sN 161 162 37 rfl (by norm_num) OMA.A238281d.pc161
theorem OMA.A238281d.pc163 : Nat.primeCounting 163 = 38 := OMA.A238281d.sP 162 163 37 rfl (by norm_num) OMA.A238281d.pc162
theorem OMA.A238281d.pc164 : Nat.primeCounting 164 = 38 := OMA.A238281d.sN 163 164 38 rfl (by norm_num) OMA.A238281d.pc163
theorem OMA.A238281d.pc165 : Nat.primeCounting 165 = 38 := OMA.A238281d.sN 164 165 38 rfl (by norm_num) OMA.A238281d.pc164
theorem OMA.A238281d.pc166 : Nat.primeCounting 166 = 38 := OMA.A238281d.sN 165 166 38 rfl (by norm_num) OMA.A238281d.pc165
theorem OMA.A238281d.pc167 : Nat.primeCounting 167 = 39 := OMA.A238281d.sP 166 167 38 rfl (by norm_num) OMA.A238281d.pc166
theorem OMA.A238281d.pc168 : Nat.primeCounting 168 = 39 := OMA.A238281d.sN 167 168 39 rfl (by norm_num) OMA.A238281d.pc167
theorem OMA.A238281d.pc169 : Nat.primeCounting 169 = 39 := OMA.A238281d.sN 168 169 39 rfl (by norm_num) OMA.A238281d.pc168
theorem OMA.A238281d.pc170 : Nat.primeCounting 170 = 39 := OMA.A238281d.sN 169 170 39 rfl (by norm_num) OMA.A238281d.pc169
theorem OMA.A238281d.pc171 : Nat.primeCounting 171 = 39 := OMA.A238281d.sN 170 171 39 rfl (by norm_num) OMA.A238281d.pc170
theorem OMA.A238281d.pc172 : Nat.primeCounting 172 = 39 := OMA.A238281d.sN 171 172 39 rfl (by norm_num) OMA.A238281d.pc171
theorem OMA.A238281d.pc173 : Nat.primeCounting 173 = 40 := OMA.A238281d.sP 172 173 39 rfl (by norm_num) OMA.A238281d.pc172
theorem OMA.A238281d.pc174 : Nat.primeCounting 174 = 40 := OMA.A238281d.sN 173 174 40 rfl (by norm_num) OMA.A238281d.pc173
theorem OMA.A238281d.pc175 : Nat.primeCounting 175 = 40 := OMA.A238281d.sN 174 175 40 rfl (by norm_num) OMA.A238281d.pc174
theorem OMA.A238281d.pc176 : Nat.primeCounting 176 = 40 := OMA.A238281d.sN 175 176 40 rfl (by norm_num) OMA.A238281d.pc175
theorem OMA.A238281d.pc177 : Nat.primeCounting 177 = 40 := OMA.A238281d.sN 176 177 40 rfl (by norm_num) OMA.A238281d.pc176
theorem OMA.A238281d.pc178 : Nat.primeCounting 178 = 40 := OMA.A238281d.sN 177 178 40 rfl (by norm_num) OMA.A238281d.pc177
theorem OMA.A238281d.pc179 : Nat.primeCounting 179 = 41 := OMA.A238281d.sP 178 179 40 rfl (by norm_num) OMA.A238281d.pc178
theorem OMA.A238281d.pc180 : Nat.primeCounting 180 = 41 := OMA.A238281d.sN 179 180 41 rfl (by norm_num) OMA.A238281d.pc179
theorem OMA.A238281d.pc181 : Nat.primeCounting 181 = 42 := OMA.A238281d.sP 180 181 41 rfl (by norm_num) OMA.A238281d.pc180
theorem OMA.A238281d.pc182 : Nat.primeCounting 182 = 42 := OMA.A238281d.sN 181 182 42 rfl (by norm_num) OMA.A238281d.pc181
theorem OMA.A238281d.pc183 : Nat.primeCounting 183 = 42 := OMA.A238281d.sN 182 183 42 rfl (by norm_num) OMA.A238281d.pc182
theorem OMA.A238281d.pc184 : Nat.primeCounting 184 = 42 := OMA.A238281d.sN 183 184 42 rfl (by norm_num) OMA.A238281d.pc183
theorem OMA.A238281d.pc185 : Nat.primeCounting 185 = 42 := OMA.A238281d.sN 184 185 42 rfl (by norm_num) OMA.A238281d.pc184
theorem OMA.A238281d.pc186 : Nat.primeCounting 186 = 42 := OMA.A238281d.sN 185 186 42 rfl (by norm_num) OMA.A238281d.pc185
theorem OMA.A238281d.pc187 : Nat.primeCounting 187 = 42 := OMA.A238281d.sN 186 187 42 rfl (by norm_num) OMA.A238281d.pc186
theorem OMA.A238281d.pc188 : Nat.primeCounting 188 = 42 := OMA.A238281d.sN 187 188 42 rfl (by norm_num) OMA.A238281d.pc187
theorem OMA.A238281d.pc189 : Nat.primeCounting 189 = 42 := OMA.A238281d.sN 188 189 42 rfl (by norm_num) OMA.A238281d.pc188
theorem OMA.A238281d.pc190 : Nat.primeCounting 190 = 42 := OMA.A238281d.sN 189 190 42 rfl (by norm_num) OMA.A238281d.pc189
theorem OMA.A238281d.pc191 : Nat.primeCounting 191 = 43 := OMA.A238281d.sP 190 191 42 rfl (by norm_num) OMA.A238281d.pc190
theorem OMA.A238281d.pc192 : Nat.primeCounting 192 = 43 := OMA.A238281d.sN 191 192 43 rfl (by norm_num) OMA.A238281d.pc191
theorem OMA.A238281d.pc193 : Nat.primeCounting 193 = 44 := OMA.A238281d.sP 192 193 43 rfl (by norm_num) OMA.A238281d.pc192
theorem OMA.A238281d.pc194 : Nat.primeCounting 194 = 44 := OMA.A238281d.sN 193 194 44 rfl (by norm_num) OMA.A238281d.pc193
theorem OMA.A238281d.pc195 : Nat.primeCounting 195 = 44 := OMA.A238281d.sN 194 195 44 rfl (by norm_num) OMA.A238281d.pc194
theorem OMA.A238281d.pc196 : Nat.primeCounting 196 = 44 := OMA.A238281d.sN 195 196 44 rfl (by norm_num) OMA.A238281d.pc195

theorem OMA.disproof : ¬ (type_of% @OeisA238281.conjecture_2) := by
  intro h
  obtain ⟨k, hk0, hk, hp, he⟩ := h 14 (by norm_num) (by norm_num)
  interval_cases k <;> first | (norm_num at hp; done) | (norm_num [OMA.A238281d.pc0, OMA.A238281d.pc14, OMA.A238281d.pc28, OMA.A238281d.pc42, OMA.A238281d.pc56, OMA.A238281d.pc70, OMA.A238281d.pc84, OMA.A238281d.pc98, OMA.A238281d.pc112, OMA.A238281d.pc126, OMA.A238281d.pc140, OMA.A238281d.pc154, OMA.A238281d.pc168, OMA.A238281d.pc182, OMA.A238281d.pc196] at he)
