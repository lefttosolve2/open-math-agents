import OMAReductions.R_oeis_a237712_R1
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 16384 in
section

private def fastFactorial : ℕ := 16233622041983352167656099525358431577340850093732203891546217233420933794827110493903722000039616785439338127480722200462660175017346173746998487212937743425878301417520159084451650020118937567935686728636479569799102793647792898590264080460729795627734972345355825084183881297911601964436427977357882785613895952888664266626224006094457664187547939735115975243887526032416115976054766591775327132098770422080860460521976605738367741511482701484660510516513098412293941492427545965018101319516908905655859198413893351038340821633565224626477006254346975404684885561011319709562730012933643091647746018940736962821626241038152328809458351619730426937258250747368519666281747152841555201267241007805388578941504401748513006186801213718442473920846694159745024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def quickPrime (x : ℕ) : Bool :=
  if x < 395 then decide x.Prime else Nat.gcd x fastFactorial == 1

private def countBlock (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBlock lo n + (quickPrime (lo + n)).toNat

section
section
private theorem fastFactorial_eq : fastFactorial = Nat.factorial 394 := by decide

private theorem quickPrime_eq (x : ℕ) (hx : x ≤ 155657) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · rfl
  next hlarge =>
    rw [fastFactorial_eq]
    by_cases hp : x.Prime
    · have hnot : ¬ x ∣ Nat.factorial 394 :=
        fun hd => hlarge (by have := hp.dvd_factorial.mp hd; omega)
      have hc := hp.coprime_iff_not_dvd.mpr hnot
      simp [hp, show Nat.gcd x (Nat.factorial 394) = 1 from hc]
    · have hxpos : 0 < x := by omega
      have hmin := Nat.minFac_sq_le_self hxpos hp
      have hle : x.minFac ≤ 394 := by
        by_contra! h
        have hsq : 395 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
        omega
      have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
      have hdvd := Nat.dvd_factorial hprime.pos hle
      have hne : Nat.gcd x (Nat.factorial 394) ≠ 1 := by
        intro he
        have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
        rw [he] at hd
        have h1 := Nat.dvd_one.mp hd
        exact hprime.ne_one h1
      simp [hp, hne]

private theorem countBlock_eq (lo len : ℕ) (h : lo + len ≤ 155658) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countBlock lo len := by
  induction len with
  | zero => simp [countBlock]
  | succ len ih =>
    have hbound : lo + len ≤ 155657 := by omega
    rw [Nat.add_succ, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting' (lo + len) + (if Nat.Prime (lo + len) then 1 else 0) = _
    rw [ih (by omega), countBlock, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : Nat.Prime (lo + len) <;> simp [hp, Nat.primeCounting']

private theorem step {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 155658 ∧ a + countBlock lo (hi - lo) = b := by decide) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hle, hhi, hv⟩ := check
  have he : lo + (hi - lo) = hi := by omega
  have h := countBlock_eq lo (hi - lo) (by omega)
  rw [he, prev, hv] at h
  exact h

private def claim (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * n + Nat.primeCounting (k * n)).Prime

private theorem w (n k : ℕ) {endpoint c : ℕ} (hc : Nat.primeCounting' endpoint = c)
    (check : 0 < k ∧ k < n ∧ k * n + 1 = endpoint ∧
      k * n + c ≤ 155657 ∧ quickPrime (k * n + c) = true := by decide) : claim n := by
  obtain ⟨hk, hkn, he, hbound, hp⟩ := check
  rw [quickPrime_eq _ hbound] at hp
  have hc' : Nat.primeCounting (k * n) = c := by
    change Nat.primeCounting' (k * n + 1) = c
    rwa [he]
  exact ⟨k, hk, hkn, by rw [hc']; exact of_decide_eq_true hp⟩

private theorem c0 : Nat.primeCounting' 0 = 0 := rfl
private theorem c8 : Nat.primeCounting' 8 = 4 :=
  step c0
private theorem c10 : Nat.primeCounting' 10 = 4 :=
  step c8
private theorem c13 : Nat.primeCounting' 13 = 5 :=
  step c10
private theorem c14 : Nat.primeCounting' 14 = 6 :=
  step c13
private theorem c22 : Nat.primeCounting' 22 = 8 :=
  step c14
private theorem c29 : Nat.primeCounting' 29 = 9 :=
  step c22
private theorem c33 : Nat.primeCounting' 33 = 11 :=
  step c29
private theorem c37 : Nat.primeCounting' 37 = 11 :=
  step c33
private theorem c46 : Nat.primeCounting' 46 = 14 :=
  step c37
private theorem c53 : Nat.primeCounting' 53 = 15 :=
  step c46
private theorem c56 : Nat.primeCounting' 56 = 16 :=
  step c53
private theorem c58 : Nat.primeCounting' 58 = 16 :=
  step c56
private theorem c62 : Nat.primeCounting' 62 = 18 :=
  step c58
private theorem c66 : Nat.primeCounting' 66 = 18 :=
  step c62
private theorem c71 : Nat.primeCounting' 71 = 19 :=
  step c66
private theorem c77 : Nat.primeCounting' 77 = 21 :=
  step c71
private theorem c80 : Nat.primeCounting' 80 = 22 :=
  step c77
private theorem c82 : Nat.primeCounting' 82 = 22 :=
  step c80
private theorem c85 : Nat.primeCounting' 85 = 23 :=
  step c82
private theorem c87 : Nat.primeCounting' 87 = 23 :=
  step c85
private theorem c90 : Nat.primeCounting' 90 = 24 :=
  step c87
private theorem c102 : Nat.primeCounting' 102 = 26 :=
  step c90
private theorem c105 : Nat.primeCounting' 105 = 27 :=
  step c102
private theorem c111 : Nat.primeCounting' 111 = 29 :=
  step c105
private theorem c120 : Nat.primeCounting' 120 = 30 :=
  step c111
private theorem c122 : Nat.primeCounting' 122 = 30 :=
  step c120
private theorem c132 : Nat.primeCounting' 132 = 32 :=
  step c122
private theorem c136 : Nat.primeCounting' 136 = 32 :=
  step c132
private theorem c140 : Nat.primeCounting' 140 = 34 :=
  step c136
private theorem c146 : Nat.primeCounting' 146 = 34 :=
  step c140
private theorem c148 : Nat.primeCounting' 148 = 34 :=
  step c146
private theorem c156 : Nat.primeCounting' 156 = 36 :=
  step c148
private theorem c161 : Nat.primeCounting' 161 = 37 :=
  step c156
private theorem c163 : Nat.primeCounting' 163 = 37 :=
  step c161
private theorem c173 : Nat.primeCounting' 173 = 39 :=
  step c163
private theorem c182 : Nat.primeCounting' 182 = 42 :=
  step c173
private theorem c186 : Nat.primeCounting' 186 = 42 :=
  step c182
private theorem c188 : Nat.primeCounting' 188 = 42 :=
  step c186
private theorem c196 : Nat.primeCounting' 196 = 44 :=
  step c188
private theorem c206 : Nat.primeCounting' 206 = 46 :=
  step c196
private theorem c217 : Nat.primeCounting' 217 = 47 :=
  step c206
private theorem c223 : Nat.primeCounting' 223 = 47 :=
  step c217
private theorem c224 : Nat.primeCounting' 224 = 48 :=
  step c223
private theorem c229 : Nat.primeCounting' 229 = 49 :=
  step c224
private theorem c232 : Nat.primeCounting' 232 = 50 :=
  step c229
private theorem c250 : Nat.primeCounting' 250 = 53 :=
  step c232
private theorem c254 : Nat.primeCounting' 254 = 54 :=
  step c250
private theorem c259 : Nat.primeCounting' 259 = 55 :=
  step c254
private theorem c263 : Nat.primeCounting' 263 = 55 :=
  step c259
private theorem c274 : Nat.primeCounting' 274 = 58 :=
  step c263
private theorem c279 : Nat.primeCounting' 279 = 59 :=
  step c274
private theorem c287 : Nat.primeCounting' 287 = 61 :=
  step c279
private theorem c289 : Nat.primeCounting' 289 = 61 :=
  step c287
private theorem c293 : Nat.primeCounting' 293 = 61 :=
  step c289
private theorem c298 : Nat.primeCounting' 298 = 62 :=
  step c293
private theorem c306 : Nat.primeCounting' 306 = 62 :=
  step c298
private theorem c311 : Nat.primeCounting' 311 = 63 :=
  step c306
private theorem c315 : Nat.primeCounting' 315 = 65 :=
  step c311
private theorem c318 : Nat.primeCounting' 318 = 66 :=
  step c315
private theorem c324 : Nat.primeCounting' 324 = 66 :=
  step c318
private theorem c335 : Nat.primeCounting' 335 = 67 :=
  step c324
private theorem c342 : Nat.primeCounting' 342 = 68 :=
  step c335
private theorem c350 : Nat.primeCounting' 350 = 70 :=
  step c342
private theorem c352 : Nat.primeCounting' 352 = 70 :=
  step c350
private theorem c360 : Nat.primeCounting' 360 = 72 :=
  step c352
private theorem c362 : Nat.primeCounting' 362 = 72 :=
  step c360
private theorem c371 : Nat.primeCounting' 371 = 73 :=
  step c362
private theorem c376 : Nat.primeCounting' 376 = 74 :=
  step c371
private theorem c383 : Nat.primeCounting' 383 = 75 :=
  step c376
private theorem c386 : Nat.primeCounting' 386 = 76 :=
  step c383
private theorem c388 : Nat.primeCounting' 388 = 76 :=
  step c386
private theorem c391 : Nat.primeCounting' 391 = 77 :=
  step c388
private theorem c409 : Nat.primeCounting' 409 = 79 :=
  step c391
private theorem c412 : Nat.primeCounting' 412 = 80 :=
  step c409
private theorem c422 : Nat.primeCounting' 422 = 82 :=
  step c412
private theorem c428 : Nat.primeCounting' 428 = 82 :=
  step c422
private theorem c438 : Nat.primeCounting' 438 = 84 :=
  step c428
private theorem c455 : Nat.primeCounting' 455 = 87 :=
  step c438
private theorem c460 : Nat.primeCounting' 460 = 88 :=
  step c455
private theorem c473 : Nat.primeCounting' 473 = 91 :=
  step c460
private theorem c479 : Nat.primeCounting' 479 = 91 :=
  step c473
private theorem c480 : Nat.primeCounting' 480 = 92 :=
  step c479
private theorem c486 : Nat.primeCounting' 486 = 92 :=
  step c480
private theorem c494 : Nat.primeCounting' 494 = 94 :=
  step c486
private theorem c500 : Nat.primeCounting' 500 = 95 :=
  step c494
private theorem c504 : Nat.primeCounting' 504 = 96 :=
  step c500
private theorem c506 : Nat.primeCounting' 506 = 96 :=
  step c504
private theorem c511 : Nat.primeCounting' 511 = 97 :=
  step c506
private theorem c517 : Nat.primeCounting' 517 = 97 :=
  step c511
private theorem c521 : Nat.primeCounting' 521 = 97 :=
  step c517
private theorem c522 : Nat.primeCounting' 522 = 98 :=
  step c521
private theorem c533 : Nat.primeCounting' 533 = 99 :=
  step c522
private theorem c542 : Nat.primeCounting' 542 = 100 :=
  step c533
private theorem c544 : Nat.primeCounting' 544 = 100 :=
  step c542
private theorem c553 : Nat.primeCounting' 553 = 101 :=
  step c544
private theorem c558 : Nat.primeCounting' 558 = 102 :=
  step c553
private theorem c560 : Nat.primeCounting' 560 = 102 :=
  step c558
private theorem c570 : Nat.primeCounting' 570 = 104 :=
  step c560
private theorem c573 : Nat.primeCounting' 573 = 105 :=
  step c570
private theorem c578 : Nat.primeCounting' 578 = 106 :=
  step c573
private theorem c586 : Nat.primeCounting' 586 = 106 :=
  step c578
private theorem c594 : Nat.primeCounting' 594 = 108 :=
  step c586
private theorem c601 : Nat.primeCounting' 601 = 109 :=
  step c594
private theorem c609 : Nat.primeCounting' 609 = 111 :=
  step c601
private theorem c616 : Nat.primeCounting' 616 = 112 :=
  step c609
private theorem c620 : Nat.primeCounting' 620 = 114 :=
  step c616
private theorem c626 : Nat.primeCounting' 626 = 114 :=
  step c620
private theorem c630 : Nat.primeCounting' 630 = 114 :=
  step c626
private theorem c637 : Nat.primeCounting' 637 = 115 :=
  step c630
private theorem c642 : Nat.primeCounting' 642 = 116 :=
  step c637
private theorem c645 : Nat.primeCounting' 645 = 117 :=
  step c642
private theorem c652 : Nat.primeCounting' 652 = 118 :=
  step c645
private theorem c655 : Nat.primeCounting' 655 = 119 :=
  step c652
private theorem c667 : Nat.primeCounting' 667 = 121 :=
  step c655
private theorem c676 : Nat.primeCounting' 676 = 122 :=
  step c667
private theorem c686 : Nat.primeCounting' 686 = 124 :=
  step c676
private theorem c688 : Nat.primeCounting' 688 = 124 :=
  step c686
private theorem c697 : Nat.primeCounting' 697 = 125 :=
  step c688
private theorem c699 : Nat.primeCounting' 699 = 125 :=
  step c697
private theorem c702 : Nat.primeCounting' 702 = 126 :=
  step c699
private theorem c704 : Nat.primeCounting' 704 = 126 :=
  step c702
private theorem c713 : Nat.primeCounting' 713 = 127 :=
  step c704
private theorem c726 : Nat.primeCounting' 726 = 128 :=
  step c713
private theorem c729 : Nat.primeCounting' 729 = 129 :=
  step c726
private theorem c731 : Nat.primeCounting' 731 = 129 :=
  step c729
private theorem c734 : Nat.primeCounting' 734 = 130 :=
  step c731
private theorem c746 : Nat.primeCounting' 746 = 132 :=
  step c734
private theorem c750 : Nat.primeCounting' 750 = 132 :=
  step c746
private theorem c755 : Nat.primeCounting' 755 = 133 :=
  step c750
private theorem c772 : Nat.primeCounting' 772 = 136 :=
  step c755
private theorem c775 : Nat.primeCounting' 775 = 137 :=
  step c772
private theorem c783 : Nat.primeCounting' 783 = 137 :=
  step c775
private theorem c792 : Nat.primeCounting' 792 = 138 :=
  step c783
private theorem c799 : Nat.primeCounting' 799 = 139 :=
  step c792
private theorem c803 : Nat.primeCounting' 803 = 139 :=
  step c799
private theorem c809 : Nat.primeCounting' 809 = 139 :=
  step c803
private theorem c813 : Nat.primeCounting' 813 = 141 :=
  step c809
private theorem c825 : Nat.primeCounting' 825 = 143 :=
  step c813
private theorem c828 : Nat.primeCounting' 828 = 144 :=
  step c825
private theorem c833 : Nat.primeCounting' 833 = 145 :=
  step c828
private theorem c839 : Nat.primeCounting' 839 = 145 :=
  step c833
private theorem c846 : Nat.primeCounting' 846 = 146 :=
  step c839
private theorem c852 : Nat.primeCounting' 852 = 146 :=
  step c846
private theorem c861 : Nat.primeCounting' 861 = 149 :=
  step c852
private theorem c864 : Nat.primeCounting' 864 = 150 :=
  step c861
private theorem c870 : Nat.primeCounting' 870 = 150 :=
  step c864
private theorem c872 : Nat.primeCounting' 872 = 150 :=
  step c870
private theorem c881 : Nat.primeCounting' 881 = 151 :=
  step c872
private theorem c882 : Nat.primeCounting' 882 = 152 :=
  step c881
private theorem c887 : Nat.primeCounting' 887 = 153 :=
  step c882
private theorem c896 : Nat.primeCounting' 896 = 154 :=
  step c887
private theorem c898 : Nat.primeCounting' 898 = 154 :=
  step c896
private theorem c909 : Nat.primeCounting' 909 = 155 :=
  step c898
private theorem c914 : Nat.primeCounting' 914 = 156 :=
  step c909
private theorem c930 : Nat.primeCounting' 930 = 158 :=
  step c914
private theorem c934 : Nat.primeCounting' 934 = 158 :=
  step c930
private theorem c936 : Nat.primeCounting' 936 = 158 :=
  step c934
private theorem c939 : Nat.primeCounting' 939 = 159 :=
  step c936
private theorem c944 : Nat.primeCounting' 944 = 160 :=
  step c939
private theorem c949 : Nat.primeCounting' 949 = 161 :=
  step c944
private theorem c956 : Nat.primeCounting' 956 = 162 :=
  step c949
private theorem c962 : Nat.primeCounting' 962 = 162 :=
  step c956
private theorem c986 : Nat.primeCounting' 986 = 166 :=
  step c962
private theorem c988 : Nat.primeCounting' 988 = 166 :=
  step c986
private theorem c997 : Nat.primeCounting' 997 = 167 :=
  step c988
private theorem c1000 : Nat.primeCounting' 1000 = 168 :=
  step c997
private theorem c1004 : Nat.primeCounting' 1004 = 168 :=
  step c1000
private theorem c1013 : Nat.primeCounting' 1013 = 169 :=
  step c1004
private theorem c1018 : Nat.primeCounting' 1018 = 170 :=
  step c1013
private theorem c1022 : Nat.primeCounting' 1022 = 172 :=
  step c1018
private theorem c1030 : Nat.primeCounting' 1030 = 172 :=
  step c1022
private theorem c1043 : Nat.primeCounting' 1043 = 175 :=
  step c1030
private theorem c1049 : Nat.primeCounting' 1049 = 175 :=
  step c1043
private theorem c1053 : Nat.primeCounting' 1053 = 177 :=
  step c1049
private theorem c1055 : Nat.primeCounting' 1055 = 177 :=
  step c1053
private theorem c1061 : Nat.primeCounting' 1061 = 177 :=
  step c1055
private theorem c1070 : Nat.primeCounting' 1070 = 180 :=
  step c1061
private theorem c1080 : Nat.primeCounting' 1080 = 180 :=
  step c1070
private theorem c1095 : Nat.primeCounting' 1095 = 183 :=
  step c1080
private theorem c1097 : Nat.primeCounting' 1097 = 183 :=
  step c1095
private theorem c1100 : Nat.primeCounting' 1100 = 184 :=
  step c1097
private theorem c1105 : Nat.primeCounting' 1105 = 185 :=
  step c1100
private theorem c1107 : Nat.primeCounting' 1107 = 185 :=
  step c1105
private theorem c1112 : Nat.primeCounting' 1112 = 186 :=
  step c1107
private theorem c1116 : Nat.primeCounting' 1116 = 186 :=
  step c1112
private theorem c1121 : Nat.primeCounting' 1121 = 187 :=
  step c1116
private theorem c1131 : Nat.primeCounting' 1131 = 189 :=
  step c1121
private theorem c1133 : Nat.primeCounting' 1133 = 189 :=
  step c1131
private theorem c1139 : Nat.primeCounting' 1139 = 189 :=
  step c1133
private theorem c1170 : Nat.primeCounting' 1170 = 192 :=
  step c1139
private theorem c1175 : Nat.primeCounting' 1175 = 193 :=
  step c1170
private theorem c1181 : Nat.primeCounting' 1181 = 193 :=
  step c1175
private theorem c1203 : Nat.primeCounting' 1203 = 197 :=
  step c1181
private theorem c1213 : Nat.primeCounting' 1213 = 197 :=
  step c1203
private theorem c1224 : Nat.primeCounting' 1224 = 200 :=
  step c1213
private theorem c1228 : Nat.primeCounting' 1228 = 200 :=
  step c1224
private theorem c1232 : Nat.primeCounting' 1232 = 202 :=
  step c1228
private theorem c1245 : Nat.primeCounting' 1245 = 203 :=
  step c1232
private theorem c1249 : Nat.primeCounting' 1249 = 203 :=
  step c1245
private theorem c1250 : Nat.primeCounting' 1250 = 204 :=
  step c1249
private theorem c1256 : Nat.primeCounting' 1256 = 204 :=
  step c1250
private theorem c1267 : Nat.primeCounting' 1267 = 205 :=
  step c1256
private theorem c1277 : Nat.primeCounting' 1277 = 205 :=
  step c1267
private theorem c1278 : Nat.primeCounting' 1278 = 206 :=
  step c1277
private theorem c1281 : Nat.primeCounting' 1281 = 207 :=
  step c1278
private theorem c1283 : Nat.primeCounting' 1283 = 207 :=
  step c1281
private theorem c1286 : Nat.primeCounting' 1286 = 208 :=
  step c1283
private theorem c1291 : Nat.primeCounting' 1291 = 209 :=
  step c1286
private theorem c1301 : Nat.primeCounting' 1301 = 211 :=
  step c1291
private theorem c1310 : Nat.primeCounting' 1310 = 214 :=
  step c1301
private theorem c1318 : Nat.primeCounting' 1318 = 214 :=
  step c1310
private theorem c1333 : Nat.primeCounting' 1333 = 217 :=
  step c1318
private theorem c1337 : Nat.primeCounting' 1337 = 217 :=
  step c1333
private theorem c1343 : Nat.primeCounting' 1343 = 217 :=
  step c1337
private theorem c1351 : Nat.primeCounting' 1351 = 217 :=
  step c1343
private theorem c1355 : Nat.primeCounting' 1355 = 217 :=
  step c1351
private theorem c1362 : Nat.primeCounting' 1362 = 218 :=
  step c1355
private theorem c1366 : Nat.primeCounting' 1366 = 218 :=
  step c1362
private theorem c1378 : Nat.primeCounting' 1378 = 220 :=
  step c1366
private theorem c1387 : Nat.primeCounting' 1387 = 221 :=
  step c1378
private theorem c1389 : Nat.primeCounting' 1389 = 221 :=
  step c1387
private theorem c1393 : Nat.primeCounting' 1393 = 221 :=
  step c1389
private theorem c1399 : Nat.primeCounting' 1399 = 221 :=
  step c1393
private theorem c1400 : Nat.primeCounting' 1400 = 222 :=
  step c1399
private theorem c1406 : Nat.primeCounting' 1406 = 222 :=
  step c1400
private theorem c1415 : Nat.primeCounting' 1415 = 223 :=
  step c1406
private theorem c1432 : Nat.primeCounting' 1432 = 226 :=
  step c1415
private theorem c1437 : Nat.primeCounting' 1437 = 227 :=
  step c1432
private theorem c1440 : Nat.primeCounting' 1440 = 228 :=
  step c1437
private theorem c1442 : Nat.primeCounting' 1442 = 228 :=
  step c1440
private theorem c1462 : Nat.primeCounting' 1462 = 232 :=
  step c1442
private theorem c1466 : Nat.primeCounting' 1466 = 232 :=
  step c1462
private theorem c1468 : Nat.primeCounting' 1468 = 232 :=
  step c1466
private theorem c1477 : Nat.primeCounting' 1477 = 233 :=
  step c1468
private theorem c1487 : Nat.primeCounting' 1487 = 235 :=
  step c1477
private theorem c1488 : Nat.primeCounting' 1488 = 236 :=
  step c1487
private theorem c1496 : Nat.primeCounting' 1496 = 238 :=
  step c1488
private theorem c1500 : Nat.primeCounting' 1500 = 239 :=
  step c1496
private theorem c1503 : Nat.primeCounting' 1503 = 239 :=
  step c1500
private theorem c1509 : Nat.primeCounting' 1509 = 239 :=
  step c1503
private theorem c1514 : Nat.primeCounting' 1514 = 240 :=
  step c1509
private theorem c1520 : Nat.primeCounting' 1520 = 240 :=
  step c1514
private theorem c1536 : Nat.primeCounting' 1536 = 242 :=
  step c1520
private theorem c1542 : Nat.primeCounting' 1542 = 242 :=
  step c1536
private theorem c1545 : Nat.primeCounting' 1545 = 243 :=
  step c1542
private theorem c1547 : Nat.primeCounting' 1547 = 243 :=
  step c1545
private theorem c1557 : Nat.primeCounting' 1557 = 245 :=
  step c1547
private theorem c1566 : Nat.primeCounting' 1566 = 246 :=
  step c1557
private theorem c1576 : Nat.primeCounting' 1576 = 248 :=
  step c1566
private theorem c1583 : Nat.primeCounting' 1583 = 249 :=
  step c1576
private theorem c1609 : Nat.primeCounting' 1609 = 253 :=
  step c1583
private theorem c1617 : Nat.primeCounting' 1617 = 255 :=
  step c1609
private theorem c1619 : Nat.primeCounting' 1619 = 255 :=
  step c1617
private theorem c1623 : Nat.primeCounting' 1623 = 257 :=
  step c1619
private theorem c1632 : Nat.primeCounting' 1632 = 258 :=
  step c1623
private theorem c1643 : Nat.primeCounting' 1643 = 259 :=
  step c1632
private theorem c1649 : Nat.primeCounting' 1649 = 259 :=
  step c1643
private theorem c1655 : Nat.primeCounting' 1655 = 259 :=
  step c1649
private theorem c1671 : Nat.primeCounting' 1671 = 263 :=
  step c1655
private theorem c1687 : Nat.primeCounting' 1687 = 263 :=
  step c1671
private theorem c1689 : Nat.primeCounting' 1689 = 263 :=
  step c1687
private theorem c1708 : Nat.primeCounting' 1708 = 266 :=
  step c1689
private theorem c1713 : Nat.primeCounting' 1713 = 267 :=
  step c1708
private theorem c1721 : Nat.primeCounting' 1721 = 267 :=
  step c1713
private theorem c1725 : Nat.primeCounting' 1725 = 269 :=
  step c1721
private theorem c1729 : Nat.primeCounting' 1729 = 269 :=
  step c1725
private theorem c1731 : Nat.primeCounting' 1731 = 269 :=
  step c1729
private theorem c1734 : Nat.primeCounting' 1734 = 270 :=
  step c1731
private theorem c1747 : Nat.primeCounting' 1747 = 271 :=
  step c1734
private theorem c1750 : Nat.primeCounting' 1750 = 272 :=
  step c1747
private theorem c1755 : Nat.primeCounting' 1755 = 273 :=
  step c1750
private theorem c1757 : Nat.primeCounting' 1757 = 273 :=
  step c1755
private theorem c1766 : Nat.primeCounting' 1766 = 274 :=
  step c1757
private theorem c1779 : Nat.primeCounting' 1779 = 275 :=
  step c1766
private theorem c1792 : Nat.primeCounting' 1792 = 278 :=
  step c1779
private theorem c1803 : Nat.primeCounting' 1803 = 279 :=
  step c1792
private theorem c1805 : Nat.primeCounting' 1805 = 279 :=
  step c1803
private theorem c1809 : Nat.primeCounting' 1809 = 279 :=
  step c1805
private theorem c1811 : Nat.primeCounting' 1811 = 279 :=
  step c1809
private theorem c1820 : Nat.primeCounting' 1820 = 280 :=
  step c1811
private theorem c1831 : Nat.primeCounting' 1831 = 281 :=
  step c1820
private theorem c1832 : Nat.primeCounting' 1832 = 282 :=
  step c1831
private theorem c1849 : Nat.primeCounting' 1849 = 283 :=
  step c1832
private theorem c1855 : Nat.primeCounting' 1855 = 283 :=
  step c1849
private theorem c1859 : Nat.primeCounting' 1859 = 283 :=
  step c1855
private theorem c1861 : Nat.primeCounting' 1861 = 283 :=
  step c1859
private theorem c1869 : Nat.primeCounting' 1869 = 285 :=
  step c1861
private theorem c1875 : Nat.primeCounting' 1875 = 287 :=
  step c1869
private theorem c1890 : Nat.primeCounting' 1890 = 290 :=
  step c1875
private theorem c1912 : Nat.primeCounting' 1912 = 292 :=
  step c1890
private theorem c1915 : Nat.primeCounting' 1915 = 293 :=
  step c1912
private theorem c1921 : Nat.primeCounting' 1921 = 293 :=
  step c1915
private theorem c1929 : Nat.primeCounting' 1929 = 293 :=
  step c1921
private theorem c1943 : Nat.primeCounting' 1943 = 295 :=
  step c1929
private theorem c1945 : Nat.primeCounting' 1945 = 295 :=
  step c1943
private theorem c1949 : Nat.primeCounting' 1949 = 295 :=
  step c1945
private theorem c1955 : Nat.primeCounting' 1955 = 297 :=
  step c1949
private theorem c1971 : Nat.primeCounting' 1971 = 297 :=
  step c1955
private theorem c1973 : Nat.primeCounting' 1973 = 297 :=
  step c1971
private theorem c1976 : Nat.primeCounting' 1976 = 298 :=
  step c1973
private theorem c1983 : Nat.primeCounting' 1983 = 299 :=
  step c1976
private theorem c1988 : Nat.primeCounting' 1988 = 300 :=
  step c1983
private theorem c1997 : Nat.primeCounting' 1997 = 301 :=
  step c1988
private theorem c2000 : Nat.primeCounting' 2000 = 303 :=
  step c1997
private theorem c2008 : Nat.primeCounting' 2008 = 304 :=
  step c2000
private theorem c2049 : Nat.primeCounting' 2049 = 309 :=
  step c2008
private theorem c2067 : Nat.primeCounting' 2067 = 311 :=
  step c2049
private theorem c2086 : Nat.primeCounting' 2086 = 314 :=
  step c2067
private theorem c2101 : Nat.primeCounting' 2101 = 317 :=
  step c2086
private theorem c2107 : Nat.primeCounting' 2107 = 317 :=
  step c2101
private theorem c2119 : Nat.primeCounting' 2119 = 319 :=
  step c2107
private theorem c2123 : Nat.primeCounting' 2123 = 319 :=
  step c2119
private theorem c2129 : Nat.primeCounting' 2129 = 319 :=
  step c2123
private theorem c2195 : Nat.primeCounting' 2195 = 327 :=
  step c2129
private theorem c2211 : Nat.primeCounting' 2211 = 329 :=
  step c2195
private theorem c2227 : Nat.primeCounting' 2227 = 331 :=
  step c2211
private theorem c2246 : Nat.primeCounting' 2246 = 334 :=
  step c2227
private theorem c2250 : Nat.primeCounting' 2250 = 334 :=
  step c2246
private theorem c2257 : Nat.primeCounting' 2257 = 335 :=
  step c2250
private theorem c2259 : Nat.primeCounting' 2259 = 335 :=
  step c2257
private theorem c2273 : Nat.primeCounting' 2273 = 337 :=
  step c2259
private theorem c2283 : Nat.primeCounting' 2283 = 339 :=
  step c2273
private theorem c2306 : Nat.primeCounting' 2306 = 342 :=
  step c2283
private theorem c2316 : Nat.primeCounting' 2316 = 344 :=
  step c2306
private theorem c2343 : Nat.primeCounting' 2343 = 347 :=
  step c2316
private theorem c2347 : Nat.primeCounting' 2347 = 347 :=
  step c2343
private theorem c2362 : Nat.primeCounting' 2362 = 350 :=
  step c2347
private theorem c2380 : Nat.primeCounting' 2380 = 352 :=
  step c2362
private theorem c2398 : Nat.primeCounting' 2398 = 356 :=
  step c2380
private theorem c2411 : Nat.primeCounting' 2411 = 357 :=
  step c2398
private theorem c2419 : Nat.primeCounting' 2419 = 359 :=
  step c2411
private theorem c2441 : Nat.primeCounting' 2441 = 361 :=
  step c2419
private theorem c2457 : Nat.primeCounting' 2457 = 363 :=
  step c2441
private theorem c2469 : Nat.primeCounting' 2469 = 365 :=
  step c2457
private theorem c2473 : Nat.primeCounting' 2473 = 365 :=
  step c2469
private theorem c2485 : Nat.primeCounting' 2485 = 367 :=
  step c2473
private theorem c2491 : Nat.primeCounting' 2491 = 367 :=
  step c2485
private theorem c2495 : Nat.primeCounting' 2495 = 367 :=
  step c2491
private theorem c2500 : Nat.primeCounting' 2500 = 367 :=
  step c2495
private theorem c2512 : Nat.primeCounting' 2512 = 368 :=
  step c2500
private theorem c2529 : Nat.primeCounting' 2529 = 369 :=
  step c2512
private theorem c2546 : Nat.primeCounting' 2546 = 372 :=
  step c2529
private theorem c2579 : Nat.primeCounting' 2579 = 375 :=
  step c2546
private theorem c2593 : Nat.primeCounting' 2593 = 377 :=
  step c2579
private theorem c2631 : Nat.primeCounting' 2631 = 381 :=
  step c2593
private theorem c2638 : Nat.primeCounting' 2638 = 382 :=
  step c2631
private theorem c2655 : Nat.primeCounting' 2655 = 383 :=
  step c2638
private theorem c2675 : Nat.primeCounting' 2675 = 387 :=
  step c2655
private theorem c2680 : Nat.primeCounting' 2680 = 388 :=
  step c2675
private theorem c2693 : Nat.primeCounting' 2693 = 391 :=
  step c2680
private theorem c2698 : Nat.primeCounting' 2698 = 392 :=
  step c2693
private theorem c2725 : Nat.primeCounting' 2725 = 397 :=
  step c2698
private theorem c2739 : Nat.primeCounting' 2739 = 399 :=
  step c2725
private theorem c2750 : Nat.primeCounting' 2750 = 401 :=
  step c2739
private theorem c2809 : Nat.primeCounting' 2809 = 409 :=
  step c2750
private theorem c2813 : Nat.primeCounting' 2813 = 409 :=
  step c2809
private theorem c2842 : Nat.primeCounting' 2842 = 412 :=
  step c2813
private theorem c2845 : Nat.primeCounting' 2845 = 413 :=
  step c2842
private theorem c2847 : Nat.primeCounting' 2847 = 413 :=
  step c2845
private theorem c2885 : Nat.primeCounting' 2885 = 417 :=
  step c2847
private theorem c2890 : Nat.primeCounting' 2890 = 418 :=
  step c2885
private theorem c2896 : Nat.primeCounting' 2896 = 418 :=
  step c2890
private theorem c2901 : Nat.primeCounting' 2901 = 419 :=
  step c2896
private theorem c2911 : Nat.primeCounting' 2911 = 421 :=
  step c2901
private theorem c2926 : Nat.primeCounting' 2926 = 422 :=
  step c2911
private theorem c2937 : Nat.primeCounting' 2937 = 423 :=
  step c2926
private theorem c2939 : Nat.primeCounting' 2939 = 423 :=
  step c2937
private theorem c2950 : Nat.primeCounting' 2950 = 424 :=
  step c2939
private theorem c2965 : Nat.primeCounting' 2965 = 427 :=
  step c2950
private theorem c2979 : Nat.primeCounting' 2979 = 429 :=
  step c2965
private theorem c2985 : Nat.primeCounting' 2985 = 429 :=
  step c2979
private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  step c2985
private theorem c3003 : Nat.primeCounting' 3003 = 431 :=
  step c3000
private theorem c3028 : Nat.primeCounting' 3028 = 434 :=
  step c3003
private theorem c3034 : Nat.primeCounting' 3034 = 434 :=
  step c3028
private theorem c3036 : Nat.primeCounting' 3036 = 434 :=
  step c3034
private theorem c3055 : Nat.primeCounting' 3055 = 437 :=
  step c3036
private theorem c3073 : Nat.primeCounting' 3073 = 439 :=
  step c3055
private theorem c3079 : Nat.primeCounting' 3079 = 439 :=
  step c3073
private theorem c3087 : Nat.primeCounting' 3087 = 441 :=
  step c3079
private theorem c3106 : Nat.primeCounting' 3106 = 442 :=
  step c3087
private theorem c3115 : Nat.primeCounting' 3115 = 443 :=
  step c3106
private theorem c3117 : Nat.primeCounting' 3117 = 443 :=
  step c3115
private theorem c3127 : Nat.primeCounting' 3127 = 445 :=
  step c3117
private theorem c3137 : Nat.primeCounting' 3137 = 445 :=
  step c3127
private theorem c3148 : Nat.primeCounting' 3148 = 446 :=
  step c3137
private theorem c3167 : Nat.primeCounting' 3167 = 447 :=
  step c3148
private theorem c3175 : Nat.primeCounting' 3175 = 449 :=
  step c3167
private theorem c3207 : Nat.primeCounting' 3207 = 453 :=
  step c3175
private theorem c3219 : Nat.primeCounting' 3219 = 455 :=
  step c3207
private theorem c3235 : Nat.primeCounting' 3235 = 457 :=
  step c3219
private theorem c3241 : Nat.primeCounting' 3241 = 457 :=
  step c3235
private theorem c3250 : Nat.primeCounting' 3250 = 457 :=
  step c3241
private theorem c3267 : Nat.primeCounting' 3267 = 461 :=
  step c3250
private theorem c3304 : Nat.primeCounting' 3304 = 464 :=
  step c3267
private theorem c3306 : Nat.primeCounting' 3306 = 464 :=
  step c3304
private theorem c3326 : Nat.primeCounting' 3326 = 468 :=
  step c3306
private theorem c3352 : Nat.primeCounting' 3352 = 472 :=
  step c3326
private theorem c3361 : Nat.primeCounting' 3361 = 473 :=
  step c3352
private theorem c3373 : Nat.primeCounting' 3373 = 475 :=
  step c3361
private theorem c3376 : Nat.primeCounting' 3376 = 476 :=
  step c3373
private theorem c3400 : Nat.primeCounting' 3400 = 478 :=
  step c3376
private theorem c3411 : Nat.primeCounting' 3411 = 479 :=
  step c3400
private theorem c3437 : Nat.primeCounting' 3437 = 481 :=
  step c3411
private theorem c3439 : Nat.primeCounting' 3439 = 481 :=
  step c3437
private theorem c3443 : Nat.primeCounting' 3443 = 481 :=
  step c3439
private theorem c3461 : Nat.primeCounting' 3461 = 483 :=
  step c3443
private theorem c3481 : Nat.primeCounting' 3481 = 487 :=
  step c3461
private theorem c3500 : Nat.primeCounting' 3500 = 489 :=
  step c3481
private theorem c3501 : Nat.primeCounting' 3501 = 489 :=
  step c3500
private theorem c3523 : Nat.primeCounting' 3523 = 491 :=
  step c3501
private theorem c3553 : Nat.primeCounting' 3553 = 497 :=
  step c3523
private theorem c3555 : Nat.primeCounting' 3555 = 497 :=
  step c3553
private theorem c3574 : Nat.primeCounting' 3574 = 500 :=
  step c3555
private theorem c3580 : Nat.primeCounting' 3580 = 500 :=
  step c3574
private theorem c3592 : Nat.primeCounting' 3592 = 502 :=
  step c3580
private theorem c3597 : Nat.primeCounting' 3597 = 503 :=
  step c3592
private theorem c3622 : Nat.primeCounting' 3622 = 506 :=
  step c3597
private theorem c3627 : Nat.primeCounting' 3627 = 507 :=
  step c3622
private theorem c3667 : Nat.primeCounting' 3667 = 511 :=
  step c3627
private theorem c3688 : Nat.primeCounting' 3688 = 514 :=
  step c3667
private theorem c3697 : Nat.primeCounting' 3697 = 515 :=
  step c3688
private theorem c3703 : Nat.primeCounting' 3703 = 517 :=
  step c3697
private theorem c3712 : Nat.primeCounting' 3712 = 518 :=
  step c3703
private theorem c3723 : Nat.primeCounting' 3723 = 519 :=
  step c3712
private theorem c3725 : Nat.primeCounting' 3725 = 519 :=
  step c3723
private theorem c3739 : Nat.primeCounting' 3739 = 521 :=
  step c3725
private theorem c3750 : Nat.primeCounting' 3750 = 522 :=
  step c3739
private theorem c3767 : Nat.primeCounting' 3767 = 523 :=
  step c3750
private theorem c3773 : Nat.primeCounting' 3773 = 525 :=
  step c3767
private theorem c3809 : Nat.primeCounting' 3809 = 529 :=
  step c3773
private theorem c3811 : Nat.primeCounting' 3811 = 529 :=
  step c3809
private theorem c3821 : Nat.primeCounting' 3821 = 529 :=
  step c3811
private theorem c3827 : Nat.primeCounting' 3827 = 531 :=
  step c3821
private theorem c3833 : Nat.primeCounting' 3833 = 531 :=
  step c3827
private theorem c3863 : Nat.primeCounting' 3863 = 535 :=
  step c3833
private theorem c3874 : Nat.primeCounting' 3874 = 536 :=
  step c3863
private theorem c3886 : Nat.primeCounting' 3886 = 538 :=
  step c3874
private theorem c3903 : Nat.primeCounting' 3903 = 539 :=
  step c3886
private theorem c3917 : Nat.primeCounting' 3917 = 541 :=
  step c3903
private theorem c3921 : Nat.primeCounting' 3921 = 543 :=
  step c3917
private theorem c3947 : Nat.primeCounting' 3947 = 547 :=
  step c3921
private theorem c3969 : Nat.primeCounting' 3969 = 549 :=
  step c3947
private theorem c3971 : Nat.primeCounting' 3971 = 549 :=
  step c3969
private theorem c3998 : Nat.primeCounting' 3998 = 550 :=
  step c3971
private theorem c4000 : Nat.primeCounting' 4000 = 550 :=
  step c3998
private theorem c4009 : Nat.primeCounting' 4009 = 553 :=
  step c4000
private theorem c4041 : Nat.primeCounting' 4041 = 557 :=
  step c4009
private theorem c4047 : Nat.primeCounting' 4047 = 557 :=
  step c4041
private theorem c4077 : Nat.primeCounting' 4077 = 561 :=
  step c4047
private theorem c4082 : Nat.primeCounting' 4082 = 562 :=
  step c4077
private theorem c4090 : Nat.primeCounting' 4090 = 562 :=
  step c4082
private theorem c4109 : Nat.primeCounting' 4109 = 565 :=
  step c4090
private theorem c4114 : Nat.primeCounting' 4114 = 566 :=
  step c4109
private theorem c4126 : Nat.primeCounting' 4126 = 566 :=
  step c4114
private theorem c4135 : Nat.primeCounting' 4135 = 569 :=
  step c4126
private theorem c4161 : Nat.primeCounting' 4161 = 573 :=
  step c4135
private theorem c4186 : Nat.primeCounting' 4186 = 574 :=
  step c4161
private theorem c4214 : Nat.primeCounting' 4214 = 576 :=
  step c4186
private theorem c4222 : Nat.primeCounting' 4222 = 578 :=
  step c4214
private theorem c4234 : Nat.primeCounting' 4234 = 580 :=
  step c4222
private theorem c4250 : Nat.primeCounting' 4250 = 582 :=
  step c4234
private theorem c4300 : Nat.primeCounting' 4300 = 590 :=
  step c4250
private theorem c4329 : Nat.primeCounting' 4329 = 591 :=
  step c4300
private theorem c4341 : Nat.primeCounting' 4341 = 593 :=
  step c4329
private theorem c4345 : Nat.primeCounting' 4345 = 593 :=
  step c4341
private theorem c4363 : Nat.primeCounting' 4363 = 595 :=
  step c4345
private theorem c4372 : Nat.primeCounting' 4372 = 596 :=
  step c4363
private theorem c4401 : Nat.primeCounting' 4401 = 599 :=
  step c4372
private theorem c4423 : Nat.primeCounting' 4423 = 601 :=
  step c4401
private theorem c4438 : Nat.primeCounting' 4438 = 602 :=
  step c4423
private theorem c4471 : Nat.primeCounting' 4471 = 607 :=
  step c4438
private theorem c4481 : Nat.primeCounting' 4481 = 607 :=
  step c4471
private theorem c4491 : Nat.primeCounting' 4491 = 609 :=
  step c4481
private theorem c4493 : Nat.primeCounting' 4493 = 609 :=
  step c4491
private theorem c4498 : Nat.primeCounting' 4498 = 610 :=
  step c4493
private theorem c4500 : Nat.primeCounting' 4500 = 610 :=
  step c4498
private theorem c4509 : Nat.primeCounting' 4509 = 611 :=
  step c4500
private theorem c4551 : Nat.primeCounting' 4551 = 617 :=
  step c4509
private theorem c4555 : Nat.primeCounting' 4555 = 617 :=
  step c4551
private theorem c4571 : Nat.primeCounting' 4571 = 619 :=
  step c4555
private theorem c4579 : Nat.primeCounting' 4579 = 619 :=
  step c4571
private theorem c4605 : Nat.primeCounting' 4605 = 623 :=
  step c4579
private theorem c4609 : Nat.primeCounting' 4609 = 623 :=
  step c4605
private theorem c4611 : Nat.primeCounting' 4611 = 623 :=
  step c4609
private theorem c4615 : Nat.primeCounting' 4615 = 623 :=
  step c4611
private theorem c4653 : Nat.primeCounting' 4653 = 629 :=
  step c4615
private theorem c4673 : Nat.primeCounting' 4673 = 631 :=
  step c4653
private theorem c4678 : Nat.primeCounting' 4678 = 632 :=
  step c4673
private theorem c4691 : Nat.primeCounting' 4691 = 633 :=
  step c4678
private theorem c4713 : Nat.primeCounting' 4713 = 635 :=
  step c4691
private theorem c4717 : Nat.primeCounting' 4717 = 635 :=
  step c4713
private theorem c4749 : Nat.primeCounting' 4749 = 639 :=
  step c4717
private theorem c4750 : Nat.primeCounting' 4750 = 639 :=
  step c4749
private theorem c4754 : Nat.primeCounting' 4754 = 640 :=
  step c4750
private theorem c4777 : Nat.primeCounting' 4777 = 641 :=
  step c4754
private theorem c4789 : Nat.primeCounting' 4789 = 643 :=
  step c4777
private theorem c4797 : Nat.primeCounting' 4797 = 645 :=
  step c4789
private theorem c4803 : Nat.primeCounting' 4803 = 647 :=
  step c4797
private theorem c4831 : Nat.primeCounting' 4831 = 649 :=
  step c4803
private theorem c4834 : Nat.primeCounting' 4834 = 650 :=
  step c4831
private theorem c4852 : Nat.primeCounting' 4852 = 650 :=
  step c4834
private theorem c4858 : Nat.primeCounting' 4858 = 650 :=
  step c4852
private theorem c4869 : Nat.primeCounting' 4869 = 651 :=
  step c4858
private theorem c4876 : Nat.primeCounting' 4876 = 652 :=
  step c4869
private theorem c4879 : Nat.primeCounting' 4879 = 653 :=
  step c4876
private theorem c4909 : Nat.primeCounting' 4909 = 655 :=
  step c4879
private theorem c4918 : Nat.primeCounting' 4918 = 656 :=
  step c4909
private theorem c4961 : Nat.primeCounting' 4961 = 663 :=
  step c4918
private theorem c4976 : Nat.primeCounting' 4976 = 666 :=
  step c4961
private theorem c4986 : Nat.primeCounting' 4986 = 666 :=
  step c4976
private theorem c4993 : Nat.primeCounting' 4993 = 667 :=
  step c4986
private theorem c5000 : Nat.primeCounting' 5000 = 669 :=
  step c4993
private theorem c5001 : Nat.primeCounting' 5001 = 669 :=
  step c5000
private theorem c5038 : Nat.primeCounting' 5038 = 674 :=
  step c5001
private theorem c5061 : Nat.primeCounting' 5061 = 677 :=
  step c5038
private theorem c5073 : Nat.primeCounting' 5073 = 677 :=
  step c5061
private theorem c5118 : Nat.primeCounting' 5118 = 684 :=
  step c5073
private theorem c5137 : Nat.primeCounting' 5137 = 685 :=
  step c5118
private theorem c5143 : Nat.primeCounting' 5143 = 685 :=
  step c5137
private theorem c5170 : Nat.primeCounting' 5170 = 688 :=
  step c5143
private theorem c5173 : Nat.primeCounting' 5173 = 689 :=
  step c5170
private theorem c5179 : Nat.primeCounting' 5179 = 689 :=
  step c5173
private theorem c5206 : Nat.primeCounting' 5206 = 692 :=
  step c5179
private theorem c5230 : Nat.primeCounting' 5230 = 694 :=
  step c5206
private theorem c5233 : Nat.primeCounting' 5233 = 695 :=
  step c5230
private theorem c5250 : Nat.primeCounting' 5250 = 697 :=
  step c5233
private theorem c5257 : Nat.primeCounting' 5257 = 697 :=
  step c5250
private theorem c5287 : Nat.primeCounting' 5287 = 701 :=
  step c5257
private theorem c5305 : Nat.primeCounting' 5305 = 703 :=
  step c5287
private theorem c5325 : Nat.primeCounting' 5325 = 705 :=
  step c5305
private theorem c5338 : Nat.primeCounting' 5338 = 706 :=
  step c5325
private theorem c5366 : Nat.primeCounting' 5366 = 708 :=
  step c5338
private theorem c5383 : Nat.primeCounting' 5383 = 709 :=
  step c5366
private theorem c5392 : Nat.primeCounting' 5392 = 710 :=
  step c5383
private theorem c5402 : Nat.primeCounting' 5402 = 712 :=
  step c5392
private theorem c5409 : Nat.primeCounting' 5409 = 713 :=
  step c5402
private theorem c5419 : Nat.primeCounting' 5419 = 715 :=
  step c5409
private theorem c5428 : Nat.primeCounting' 5428 = 716 :=
  step c5419
private theorem c5435 : Nat.primeCounting' 5435 = 717 :=
  step c5428
private theorem c5476 : Nat.primeCounting' 5476 = 722 :=
  step c5435
private theorem c5493 : Nat.primeCounting' 5493 = 725 :=
  step c5476
private theorem c5497 : Nat.primeCounting' 5497 = 725 :=
  step c5493
private theorem c5500 : Nat.primeCounting' 5500 = 725 :=
  step c5497
private theorem c5546 : Nat.primeCounting' 5546 = 732 :=
  step c5500
private theorem c5566 : Nat.primeCounting' 5566 = 734 :=
  step c5546
private theorem c5606 : Nat.primeCounting' 5606 = 738 :=
  step c5566
private theorem c5622 : Nat.primeCounting' 5622 = 738 :=
  step c5606
private theorem c5629 : Nat.primeCounting' 5629 = 739 :=
  step c5622
private theorem c5635 : Nat.primeCounting' 5635 = 739 :=
  step c5629
private theorem c5681 : Nat.primeCounting' 5681 = 747 :=
  step c5635
private theorem c5721 : Nat.primeCounting' 5721 = 753 :=
  step c5681
private theorem c5729 : Nat.primeCounting' 5729 = 753 :=
  step c5721
private theorem c5750 : Nat.primeCounting' 5750 = 757 :=
  step c5729
private theorem c5773 : Nat.primeCounting' 5773 = 757 :=
  step c5750
private theorem c5789 : Nat.primeCounting' 5789 = 759 :=
  step c5773
private theorem c5803 : Nat.primeCounting' 5803 = 761 :=
  step c5789
private theorem c5815 : Nat.primeCounting' 5815 = 763 :=
  step c5803
private theorem c5842 : Nat.primeCounting' 5842 = 766 :=
  step c5815
private theorem c5885 : Nat.primeCounting' 5885 = 775 :=
  step c5842
private theorem c5887 : Nat.primeCounting' 5887 = 775 :=
  step c5885
private theorem c5913 : Nat.primeCounting' 5913 = 777 :=
  step c5887
private theorem c5926 : Nat.primeCounting' 5926 = 778 :=
  step c5913
private theorem c5931 : Nat.primeCounting' 5931 = 779 :=
  step c5926
private theorem c5981 : Nat.primeCounting' 5981 = 781 :=
  step c5931
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  step c5981
private theorem c6019 : Nat.primeCounting' 6019 = 785 :=
  step c6000
private theorem c6041 : Nat.primeCounting' 6041 = 787 :=
  step c6019
private theorem c6043 : Nat.primeCounting' 6043 = 787 :=
  step c6041
private theorem c6121 : Nat.primeCounting' 6121 = 797 :=
  step c6043
private theorem c6149 : Nat.primeCounting' 6149 = 801 :=
  step c6121
private theorem c6169 : Nat.primeCounting' 6169 = 803 :=
  step c6149
private theorem c6194 : Nat.primeCounting' 6194 = 804 :=
  step c6169
private theorem c6233 : Nat.primeCounting' 6233 = 811 :=
  step c6194
private theorem c6250 : Nat.primeCounting' 6250 = 812 :=
  step c6233
private theorem c6266 : Nat.primeCounting' 6266 = 814 :=
  step c6250
private theorem c6336 : Nat.primeCounting' 6336 = 824 :=
  step c6266
private theorem c6365 : Nat.primeCounting' 6365 = 829 :=
  step c6336
private theorem c6377 : Nat.primeCounting' 6377 = 831 :=
  step c6365
private theorem c6382 : Nat.primeCounting' 6382 = 832 :=
  step c6377
private theorem c6397 : Nat.primeCounting' 6397 = 833 :=
  step c6382
private theorem c6420 : Nat.primeCounting' 6420 = 834 :=
  step c6397
private theorem c6448 : Nat.primeCounting' 6448 = 836 :=
  step c6420
private theorem c6471 : Nat.primeCounting' 6471 = 839 :=
  step c6448
private theorem c6491 : Nat.primeCounting' 6491 = 841 :=
  step c6471
private theorem c6500 : Nat.primeCounting' 6500 = 842 :=
  step c6491
private theorem c6508 : Nat.primeCounting' 6508 = 842 :=
  step c6500
private theorem c6527 : Nat.primeCounting' 6527 = 843 :=
  step c6508
private theorem c6549 : Nat.primeCounting' 6549 = 845 :=
  step c6527
private theorem c6605 : Nat.primeCounting' 6605 = 853 :=
  step c6549
private theorem c6623 : Nat.primeCounting' 6623 = 855 :=
  step c6605
private theorem c6633 : Nat.primeCounting' 6633 = 855 :=
  step c6623
private theorem c6644 : Nat.primeCounting' 6644 = 856 :=
  step c6633
private theorem c6665 : Nat.primeCounting' 6665 = 859 :=
  step c6644
private theorem c6671 : Nat.primeCounting' 6671 = 859 :=
  step c6665
private theorem c6689 : Nat.primeCounting' 6689 = 861 :=
  step c6671
private theorem c6697 : Nat.primeCounting' 6697 = 863 :=
  step c6689
private theorem c6709 : Nat.primeCounting' 6709 = 865 :=
  step c6697
private theorem c6725 : Nat.primeCounting' 6725 = 867 :=
  step c6709
private theorem c6736 : Nat.primeCounting' 6736 = 868 :=
  step c6725
private theorem c6750 : Nat.primeCounting' 6750 = 869 :=
  step c6736
private theorem c6769 : Nat.primeCounting' 6769 = 871 :=
  step c6750
private theorem c6773 : Nat.primeCounting' 6773 = 871 :=
  step c6769
private theorem c6812 : Nat.primeCounting' 6812 = 876 :=
  step c6773
private theorem c6816 : Nat.primeCounting' 6816 = 876 :=
  step c6812
private theorem c6847 : Nat.primeCounting' 6847 = 881 :=
  step c6816
private theorem c6875 : Nat.primeCounting' 6875 = 885 :=
  step c6847
private theorem c6981 : Nat.primeCounting' 6981 = 897 :=
  step c6875
private theorem c6986 : Nat.primeCounting' 6986 = 898 :=
  step c6981
private theorem c7000 : Nat.primeCounting' 7000 = 900 :=
  step c6986
private theorem c7030 : Nat.primeCounting' 7030 = 904 :=
  step c7000
private theorem c7046 : Nat.primeCounting' 7046 = 906 :=
  step c7030
private theorem c7085 : Nat.primeCounting' 7085 = 909 :=
  step c7046
private theorem c7101 : Nat.primeCounting' 7101 = 909 :=
  step c7085
private theorem c7146 : Nat.primeCounting' 7146 = 914 :=
  step c7101
private theorem c7155 : Nat.primeCounting' 7155 = 915 :=
  step c7146
private theorem c7185 : Nat.primeCounting' 7185 = 917 :=
  step c7155
private theorem c7205 : Nat.primeCounting' 7205 = 919 :=
  step c7185
private theorem c7225 : Nat.primeCounting' 7225 = 923 :=
  step c7205
private theorem c7243 : Nat.primeCounting' 7243 = 925 :=
  step c7225
private theorem c7246 : Nat.primeCounting' 7246 = 926 :=
  step c7243
private theorem c7250 : Nat.primeCounting' 7250 = 927 :=
  step c7246
private theorem c7253 : Nat.primeCounting' 7253 = 927 :=
  step c7250
private theorem c7264 : Nat.primeCounting' 7264 = 928 :=
  step c7253
private theorem c7291 : Nat.primeCounting' 7291 = 929 :=
  step c7264
private theorem c7293 : Nat.primeCounting' 7293 = 929 :=
  step c7291
private theorem c7302 : Nat.primeCounting' 7302 = 930 :=
  step c7293
private theorem c7331 : Nat.primeCounting' 7331 = 933 :=
  step c7302
private theorem c7357 : Nat.primeCounting' 7357 = 937 :=
  step c7331
private theorem c7361 : Nat.primeCounting' 7361 = 937 :=
  step c7357
private theorem c7429 : Nat.primeCounting' 7429 = 941 :=
  step c7361
private theorem c7485 : Nat.primeCounting' 7485 = 947 :=
  step c7429
private theorem c7500 : Nat.primeCounting' 7500 = 950 :=
  step c7485
private theorem c7517 : Nat.primeCounting' 7517 = 951 :=
  step c7500
private theorem c7546 : Nat.primeCounting' 7546 = 956 :=
  step c7517
private theorem c7556 : Nat.primeCounting' 7556 = 958 :=
  step c7546
private theorem c7568 : Nat.primeCounting' 7568 = 960 :=
  step c7556
private theorem c7577 : Nat.primeCounting' 7577 = 961 :=
  step c7568
private theorem c7582 : Nat.primeCounting' 7582 = 962 :=
  step c7577
private theorem c7615 : Nat.primeCounting' 7615 = 967 :=
  step c7582
private theorem c7641 : Nat.primeCounting' 7641 = 969 :=
  step c7615
private theorem c7675 : Nat.primeCounting' 7675 = 973 :=
  step c7641
private theorem c7689 : Nat.primeCounting' 7689 = 975 :=
  step c7675
private theorem c7701 : Nat.primeCounting' 7701 = 977 :=
  step c7689
private theorem c7721 : Nat.primeCounting' 7721 = 979 :=
  step c7701
private theorem c7733 : Nat.primeCounting' 7733 = 981 :=
  step c7721
private theorem c7750 : Nat.primeCounting' 7750 = 982 :=
  step c7733
private theorem c7797 : Nat.primeCounting' 7797 = 987 :=
  step c7750
private theorem c7869 : Nat.primeCounting' 7869 = 993 :=
  step c7797
private theorem c7871 : Nat.primeCounting' 7871 = 993 :=
  step c7869
private theorem c7891 : Nat.primeCounting' 7891 = 997 :=
  step c7871
private theorem c7897 : Nat.primeCounting' 7897 = 997 :=
  step c7891
private theorem c7933 : Nat.primeCounting' 7933 = 1001 :=
  step c7897
private theorem c7939 : Nat.primeCounting' 7939 = 1003 :=
  step c7933
private theorem c7966 : Nat.primeCounting' 7966 = 1006 :=
  step c7939
private theorem c7995 : Nat.primeCounting' 7995 = 1007 :=
  step c7966
private theorem c8000 : Nat.primeCounting' 8000 = 1007 :=
  step c7995
private theorem c8001 : Nat.primeCounting' 8001 = 1007 :=
  step c8000
private theorem c8020 : Nat.primeCounting' 8020 = 1010 :=
  step c8001
private theorem c8034 : Nat.primeCounting' 8034 = 1010 :=
  step c8020
private theorem c8049 : Nat.primeCounting' 8049 = 1011 :=
  step c8034
private theorem c8093 : Nat.primeCounting' 8093 = 1017 :=
  step c8049
private theorem c8114 : Nat.primeCounting' 8114 = 1020 :=
  step c8093
private theorem c8136 : Nat.primeCounting' 8136 = 1022 :=
  step c8114
private theorem c8151 : Nat.primeCounting' 8151 = 1023 :=
  step c8136
private theorem c8164 : Nat.primeCounting' 8164 = 1024 :=
  step c8151
private theorem c8200 : Nat.primeCounting' 8200 = 1028 :=
  step c8164
private theorem c8249 : Nat.primeCounting' 8249 = 1035 :=
  step c8200
private theorem c8250 : Nat.primeCounting' 8250 = 1035 :=
  step c8249
private theorem c8282 : Nat.primeCounting' 8282 = 1038 :=
  step c8250
private theorem c8286 : Nat.primeCounting' 8286 = 1038 :=
  step c8282
private theorem c8297 : Nat.primeCounting' 8297 = 1041 :=
  step c8286
private theorem c8308 : Nat.primeCounting' 8308 = 1042 :=
  step c8297
private theorem c8328 : Nat.primeCounting' 8328 = 1044 :=
  step c8308
private theorem c8347 : Nat.primeCounting' 8347 = 1045 :=
  step c8328
private theorem c8353 : Nat.primeCounting' 8353 = 1045 :=
  step c8347
private theorem c8372 : Nat.primeCounting' 8372 = 1048 :=
  step c8353
private theorem c8411 : Nat.primeCounting' 8411 = 1051 :=
  step c8372
private theorem c8413 : Nat.primeCounting' 8413 = 1051 :=
  step c8411
private theorem c8422 : Nat.primeCounting' 8422 = 1052 :=
  step c8413
private theorem c8427 : Nat.primeCounting' 8427 = 1053 :=
  step c8422
private theorem c8443 : Nat.primeCounting' 8443 = 1055 :=
  step c8427
private theorem c8475 : Nat.primeCounting' 8475 = 1059 :=
  step c8443
private theorem c8481 : Nat.primeCounting' 8481 = 1059 :=
  step c8475
private theorem c8500 : Nat.primeCounting' 8500 = 1059 :=
  step c8481
private theorem c8526 : Nat.primeCounting' 8526 = 1062 :=
  step c8500
private theorem c8548 : Nat.primeCounting' 8548 = 1066 :=
  step c8526
private theorem c8576 : Nat.primeCounting' 8576 = 1068 :=
  step c8548
private theorem c8593 : Nat.primeCounting' 8593 = 1069 :=
  step c8576
private theorem c8607 : Nat.primeCounting' 8607 = 1071 :=
  step c8593
private theorem c8609 : Nat.primeCounting' 8609 = 1071 :=
  step c8607
private theorem c8646 : Nat.primeCounting' 8646 = 1076 :=
  step c8609
private theorem c8671 : Nat.primeCounting' 8671 = 1079 :=
  step c8646
private theorem c8718 : Nat.primeCounting' 8718 = 1086 :=
  step c8671
private theorem c8741 : Nat.primeCounting' 8741 = 1089 :=
  step c8718
private theorem c8750 : Nat.primeCounting' 8750 = 1091 :=
  step c8741
private theorem c8765 : Nat.primeCounting' 8765 = 1093 :=
  step c8750
private theorem c8779 : Nat.primeCounting' 8779 = 1093 :=
  step c8765
private theorem c8793 : Nat.primeCounting' 8793 = 1095 :=
  step c8779
private theorem c8825 : Nat.primeCounting' 8825 = 1099 :=
  step c8793
private theorem c8831 : Nat.primeCounting' 8831 = 1099 :=
  step c8825
private theorem c8902 : Nat.primeCounting' 8902 = 1108 :=
  step c8831
private theorem c8929 : Nat.primeCounting' 8929 = 1109 :=
  step c8902
private theorem c8950 : Nat.primeCounting' 8950 = 1112 :=
  step c8929
private theorem c8955 : Nat.primeCounting' 8955 = 1113 :=
  step c8950
private theorem c8966 : Nat.primeCounting' 8966 = 1114 :=
  step c8955
private theorem c8976 : Nat.primeCounting' 8976 = 1116 :=
  step c8966
private theorem c8984 : Nat.primeCounting' 8984 = 1116 :=
  step c8976
private theorem c8988 : Nat.primeCounting' 8988 = 1116 :=
  step c8984
private theorem c8996 : Nat.primeCounting' 8996 = 1116 :=
  step c8988
private theorem c9000 : Nat.primeCounting' 9000 = 1117 :=
  step c8996
private theorem c9019 : Nat.primeCounting' 9019 = 1121 :=
  step c9000
private theorem c9021 : Nat.primeCounting' 9021 = 1121 :=
  step c9019
private theorem c9046 : Nat.primeCounting' 9046 = 1124 :=
  step c9021
private theorem c9085 : Nat.primeCounting' 9085 = 1127 :=
  step c9046
private theorem c9096 : Nat.primeCounting' 9096 = 1128 :=
  step c9085
private theorem c9118 : Nat.primeCounting' 9118 = 1130 :=
  step c9096
private theorem c9129 : Nat.primeCounting' 9129 = 1131 :=
  step c9118
private theorem c9136 : Nat.primeCounting' 9136 = 1132 :=
  step c9129
private theorem c9139 : Nat.primeCounting' 9139 = 1133 :=
  step c9136
private theorem c9141 : Nat.primeCounting' 9141 = 1133 :=
  step c9139
private theorem c9166 : Nat.primeCounting' 9166 = 1136 :=
  step c9141
private theorem c9177 : Nat.primeCounting' 9177 = 1137 :=
  step c9166
private theorem c9193 : Nat.primeCounting' 9193 = 1139 :=
  step c9177
private theorem c9199 : Nat.primeCounting' 9199 = 1139 :=
  step c9193
private theorem c9216 : Nat.primeCounting' 9216 = 1142 :=
  step c9199
private theorem c9227 : Nat.primeCounting' 9227 = 1143 :=
  step c9216
private theorem c9246 : Nat.primeCounting' 9246 = 1146 :=
  step c9227
private theorem c9250 : Nat.primeCounting' 9250 = 1146 :=
  step c9246
private theorem c9307 : Nat.primeCounting' 9307 = 1151 :=
  step c9250
private theorem c9334 : Nat.primeCounting' 9334 = 1154 :=
  step c9307
private theorem c9373 : Nat.primeCounting' 9373 = 1159 :=
  step c9334
private theorem c9424 : Nat.primeCounting' 9424 = 1166 :=
  step c9373
private theorem c9439 : Nat.primeCounting' 9439 = 1169 :=
  step c9424
private theorem c9444 : Nat.primeCounting' 9444 = 1170 :=
  step c9439
private theorem c9458 : Nat.primeCounting' 9458 = 1170 :=
  step c9444
private theorem c9500 : Nat.primeCounting' 9500 = 1177 :=
  step c9458
private theorem c9511 : Nat.primeCounting' 9511 = 1177 :=
  step c9500
private theorem c9514 : Nat.primeCounting' 9514 = 1178 :=
  step c9511
private theorem c9531 : Nat.primeCounting' 9531 = 1179 :=
  step c9514
private theorem c9571 : Nat.primeCounting' 9571 = 1183 :=
  step c9531
private theorem c9605 : Nat.primeCounting' 9605 = 1185 :=
  step c9571
private theorem c9675 : Nat.primeCounting' 9675 = 1193 :=
  step c9605
private theorem c9689 : Nat.primeCounting' 9689 = 1195 :=
  step c9675
private theorem c9694 : Nat.primeCounting' 9694 = 1196 :=
  step c9689
private theorem c9696 : Nat.primeCounting' 9696 = 1196 :=
  step c9694
private theorem c9713 : Nat.primeCounting' 9713 = 1197 :=
  step c9696
private theorem c9750 : Nat.primeCounting' 9750 = 1203 :=
  step c9713
private theorem c9775 : Nat.primeCounting' 9775 = 1205 :=
  step c9750
private theorem c9796 : Nat.primeCounting' 9796 = 1208 :=
  step c9775
private theorem c9846 : Nat.primeCounting' 9846 = 1214 :=
  step c9796
private theorem c9855 : Nat.primeCounting' 9855 = 1215 :=
  step c9846
private theorem c9857 : Nat.primeCounting' 9857 = 1215 :=
  step c9855
private theorem c9871 : Nat.primeCounting' 9871 = 1217 :=
  step c9857
private theorem c9927 : Nat.primeCounting' 9927 = 1223 :=
  step c9871
private theorem c9937 : Nat.primeCounting' 9937 = 1225 :=
  step c9927
private theorem c9946 : Nat.primeCounting' 9946 = 1226 :=
  step c9937
private theorem c9948 : Nat.primeCounting' 9948 = 1226 :=
  step c9946
private theorem c9951 : Nat.primeCounting' 9951 = 1227 :=
  step c9948
private theorem c10000 : Nat.primeCounting' 10000 = 1229 :=
  step c9951
private theorem c10027 : Nat.primeCounting' 10027 = 1231 :=
  step c10000
private theorem c10041 : Nat.primeCounting' 10041 = 1233 :=
  step c10027
private theorem c10081 : Nat.primeCounting' 10081 = 1237 :=
  step c10041
private theorem c10111 : Nat.primeCounting' 10111 = 1241 :=
  step c10081
private theorem c10187 : Nat.primeCounting' 10187 = 1251 :=
  step c10111
private theorem c10193 : Nat.primeCounting' 10193 = 1251 :=
  step c10187
private theorem c10219 : Nat.primeCounting' 10219 = 1253 :=
  step c10193
private theorem c10236 : Nat.primeCounting' 10236 = 1254 :=
  step c10219
private theorem c10250 : Nat.primeCounting' 10250 = 1256 :=
  step c10236
private theorem c10289 : Nat.primeCounting' 10289 = 1261 :=
  step c10250
private theorem c10352 : Nat.primeCounting' 10352 = 1270 :=
  step c10289
private theorem c10363 : Nat.primeCounting' 10363 = 1271 :=
  step c10352
private theorem c10495 : Nat.primeCounting' 10495 = 1283 :=
  step c10363
private theorem c10497 : Nat.primeCounting' 10497 = 1283 :=
  step c10495
private theorem c10500 : Nat.primeCounting' 10500 = 1284 :=
  step c10497
private theorem c10505 : Nat.primeCounting' 10505 = 1285 :=
  step c10500
private theorem c10546 : Nat.primeCounting' 10546 = 1288 :=
  step c10505
private theorem c10615 : Nat.primeCounting' 10615 = 1295 :=
  step c10546
private theorem c10655 : Nat.primeCounting' 10655 = 1299 :=
  step c10615
private theorem c10660 : Nat.primeCounting' 10660 = 1300 :=
  step c10655
private theorem c10704 : Nat.primeCounting' 10704 = 1304 :=
  step c10660
private theorem c10735 : Nat.primeCounting' 10735 = 1309 :=
  step c10704
private theorem c10750 : Nat.primeCounting' 10750 = 1310 :=
  step c10735
private theorem c10761 : Nat.primeCounting' 10761 = 1311 :=
  step c10750
private theorem c10785 : Nat.primeCounting' 10785 = 1313 :=
  step c10761
private theorem c10841 : Nat.primeCounting' 10841 = 1317 :=
  step c10785
private theorem c10847 : Nat.primeCounting' 10847 = 1317 :=
  step c10841
private theorem c10903 : Nat.primeCounting' 10903 = 1325 :=
  step c10847
private theorem c10913 : Nat.primeCounting' 10913 = 1327 :=
  step c10903
private theorem c10927 : Nat.primeCounting' 10927 = 1327 :=
  step c10913
private theorem c10937 : Nat.primeCounting' 10937 = 1327 :=
  step c10927
private theorem c10949 : Nat.primeCounting' 10949 = 1329 :=
  step c10937
private theorem c10990 : Nat.primeCounting' 10990 = 1334 :=
  step c10949
private theorem c11000 : Nat.primeCounting' 11000 = 1335 :=
  step c10990
private theorem c11012 : Nat.primeCounting' 11012 = 1336 :=
  step c11000
private theorem c11041 : Nat.primeCounting' 11041 = 1337 :=
  step c11012
private theorem c11054 : Nat.primeCounting' 11054 = 1338 :=
  step c11041
private theorem c11090 : Nat.primeCounting' 11090 = 1344 :=
  step c11054
private theorem c11113 : Nat.primeCounting' 11113 = 1345 :=
  step c11090
private theorem c11185 : Nat.primeCounting' 11185 = 1355 :=
  step c11113
private theorem c11187 : Nat.primeCounting' 11187 = 1355 :=
  step c11185
private theorem c11221 : Nat.primeCounting' 11221 = 1357 :=
  step c11187
private theorem c11233 : Nat.primeCounting' 11233 = 1357 :=
  step c11221
private theorem c11250 : Nat.primeCounting' 11250 = 1359 :=
  step c11233
private theorem c11254 : Nat.primeCounting' 11254 = 1360 :=
  step c11250
private theorem c11259 : Nat.primeCounting' 11259 = 1361 :=
  step c11254
private theorem c11289 : Nat.primeCounting' 11289 = 1365 :=
  step c11259
private theorem c11306 : Nat.primeCounting' 11306 = 1366 :=
  step c11289
private theorem c11329 : Nat.primeCounting' 11329 = 1369 :=
  step c11306
private theorem c11368 : Nat.primeCounting' 11368 = 1372 :=
  step c11329
private theorem c11371 : Nat.primeCounting' 11371 = 1373 :=
  step c11368
private theorem c11443 : Nat.primeCounting' 11443 = 1379 :=
  step c11371
private theorem c11449 : Nat.primeCounting' 11449 = 1381 :=
  step c11443
private theorem c11500 : Nat.primeCounting' 11500 = 1387 :=
  step c11449
private theorem c11503 : Nat.primeCounting' 11503 = 1387 :=
  step c11500
private theorem c11506 : Nat.primeCounting' 11506 = 1388 :=
  step c11503
private theorem c11523 : Nat.primeCounting' 11523 = 1389 :=
  step c11506
private theorem c11530 : Nat.primeCounting' 11530 = 1390 :=
  step c11523
private theorem c11551 : Nat.primeCounting' 11551 = 1391 :=
  step c11530
private theorem c11562 : Nat.primeCounting' 11562 = 1392 :=
  step c11551
private theorem c11581 : Nat.primeCounting' 11581 = 1393 :=
  step c11562
private theorem c11606 : Nat.primeCounting' 11606 = 1396 :=
  step c11581
private theorem c11612 : Nat.primeCounting' 11612 = 1396 :=
  step c11606
private theorem c11614 : Nat.primeCounting' 11614 = 1396 :=
  step c11612
private theorem c11635 : Nat.primeCounting' 11635 = 1399 :=
  step c11614
private theorem c11651 : Nat.primeCounting' 11651 = 1399 :=
  step c11635
private theorem c11697 : Nat.primeCounting' 11697 = 1403 :=
  step c11651
private theorem c11721 : Nat.primeCounting' 11721 = 1407 :=
  step c11697
private theorem c11750 : Nat.primeCounting' 11750 = 1409 :=
  step c11721
private theorem c11751 : Nat.primeCounting' 11751 = 1409 :=
  step c11750
private theorem c11755 : Nat.primeCounting' 11755 = 1409 :=
  step c11751
private theorem c11869 : Nat.primeCounting' 11869 = 1423 :=
  step c11755
private theorem c11875 : Nat.primeCounting' 11875 = 1423 :=
  step c11869
private theorem c11887 : Nat.primeCounting' 11887 = 1423 :=
  step c11875
private theorem c11890 : Nat.primeCounting' 11890 = 1424 :=
  step c11887
private theorem c11964 : Nat.primeCounting' 11964 = 1434 :=
  step c11890
private theorem c11985 : Nat.primeCounting' 11985 = 1437 :=
  step c11964
private theorem c12000 : Nat.primeCounting' 12000 = 1438 :=
  step c11985
private theorem c12024 : Nat.primeCounting' 12024 = 1440 :=
  step c12000
private theorem c12030 : Nat.primeCounting' 12030 = 1440 :=
  step c12024
private theorem c12070 : Nat.primeCounting' 12070 = 1444 :=
  step c12030
private theorem c12193 : Nat.primeCounting' 12193 = 1457 :=
  step c12070
private theorem c12211 : Nat.primeCounting' 12211 = 1459 :=
  step c12193
private theorem c12233 : Nat.primeCounting' 12233 = 1461 :=
  step c12211
private theorem c12249 : Nat.primeCounting' 12249 = 1463 :=
  step c12233
private theorem c12250 : Nat.primeCounting' 12250 = 1463 :=
  step c12249
private theorem c12401 : Nat.primeCounting' 12401 = 1479 :=
  step c12250
private theorem c12425 : Nat.primeCounting' 12425 = 1483 :=
  step c12401
private theorem c12431 : Nat.primeCounting' 12431 = 1483 :=
  step c12425
private theorem c12500 : Nat.primeCounting' 12500 = 1492 :=
  step c12431
private theorem c12538 : Nat.primeCounting' 12538 = 1496 :=
  step c12500
private theorem c12553 : Nat.primeCounting' 12553 = 1499 :=
  step c12538
private theorem c12571 : Nat.primeCounting' 12571 = 1501 :=
  step c12553
private theorem c12585 : Nat.primeCounting' 12585 = 1503 :=
  step c12571
private theorem c12636 : Nat.primeCounting' 12636 = 1508 :=
  step c12585
private theorem c12641 : Nat.primeCounting' 12641 = 1509 :=
  step c12636
private theorem c12649 : Nat.primeCounting' 12649 = 1511 :=
  step c12641
private theorem c12684 : Nat.primeCounting' 12684 = 1514 :=
  step c12649
private theorem c12705 : Nat.primeCounting' 12705 = 1517 :=
  step c12684
private theorem c12731 : Nat.primeCounting' 12731 = 1519 :=
  step c12705
private theorem c12750 : Nat.primeCounting' 12750 = 1521 :=
  step c12731
private theorem c12781 : Nat.primeCounting' 12781 = 1523 :=
  step c12750
private theorem c12802 : Nat.primeCounting' 12802 = 1526 :=
  step c12781
private theorem c12876 : Nat.primeCounting' 12876 = 1532 :=
  step c12802
private theorem c12888 : Nat.primeCounting' 12888 = 1532 :=
  step c12876
private theorem c12913 : Nat.primeCounting' 12913 = 1537 :=
  step c12888
private theorem c12923 : Nat.primeCounting' 12923 = 1539 :=
  step c12913
private theorem c12991 : Nat.primeCounting' 12991 = 1547 :=
  step c12923
private theorem c12997 : Nat.primeCounting' 12997 = 1547 :=
  step c12991
private theorem c13000 : Nat.primeCounting' 13000 = 1547 :=
  step c12997
private theorem c13011 : Nat.primeCounting' 13011 = 1551 :=
  step c13000
private theorem c13078 : Nat.primeCounting' 13078 = 1556 :=
  step c13011
private theorem c13175 : Nat.primeCounting' 13175 = 1567 :=
  step c13078
private theorem c13210 : Nat.primeCounting' 13210 = 1570 :=
  step c13175
private theorem c13226 : Nat.primeCounting' 13226 = 1572 :=
  step c13210
private theorem c13241 : Nat.primeCounting' 13241 = 1573 :=
  step c13226
private theorem c13250 : Nat.primeCounting' 13250 = 1575 :=
  step c13241
private theorem c13291 : Nat.primeCounting' 13291 = 1577 :=
  step c13250
private theorem c13301 : Nat.primeCounting' 13301 = 1579 :=
  step c13291
private theorem c13312 : Nat.primeCounting' 13312 = 1580 :=
  step c13301
private theorem c13345 : Nat.primeCounting' 13345 = 1585 :=
  step c13312
private theorem c13397 : Nat.primeCounting' 13397 = 1587 :=
  step c13345
private theorem c13500 : Nat.primeCounting' 13500 = 1600 :=
  step c13397
private theorem c13508 : Nat.primeCounting' 13508 = 1600 :=
  step c13500
private theorem c13521 : Nat.primeCounting' 13521 = 1601 :=
  step c13508
private theorem c13588 : Nat.primeCounting' 13588 = 1606 :=
  step c13521
private theorem c13593 : Nat.primeCounting' 13593 = 1607 :=
  step c13588
private theorem c13624 : Nat.primeCounting' 13624 = 1610 :=
  step c13593
private theorem c13651 : Nat.primeCounting' 13651 = 1613 :=
  step c13624
private theorem c13665 : Nat.primeCounting' 13665 = 1613 :=
  step c13651
private theorem c13700 : Nat.primeCounting' 13700 = 1620 :=
  step c13665
private theorem c13726 : Nat.primeCounting' 13726 = 1624 :=
  step c13700
private theorem c13737 : Nat.primeCounting' 13737 = 1625 :=
  step c13726
private theorem c13749 : Nat.primeCounting' 13749 = 1625 :=
  step c13737
private theorem c13750 : Nat.primeCounting' 13750 = 1625 :=
  step c13749
private theorem c13811 : Nat.primeCounting' 13811 = 1633 :=
  step c13750
private theorem c13833 : Nat.primeCounting' 13833 = 1635 :=
  step c13811
private theorem c13839 : Nat.primeCounting' 13839 = 1635 :=
  step c13833
private theorem c13861 : Nat.primeCounting' 13861 = 1637 :=
  step c13839
private theorem c13901 : Nat.primeCounting' 13901 = 1641 :=
  step c13861
private theorem c13924 : Nat.primeCounting' 13924 = 1646 :=
  step c13901
private theorem c13980 : Nat.primeCounting' 13980 = 1650 :=
  step c13924
private theorem c13994 : Nat.primeCounting' 13994 = 1650 :=
  step c13980
private theorem c14000 : Nat.primeCounting' 14000 = 1652 :=
  step c13994
private theorem c14026 : Nat.primeCounting' 14026 = 1654 :=
  step c14000
private theorem c14073 : Nat.primeCounting' 14073 = 1659 :=
  step c14026
private theorem c14081 : Nat.primeCounting' 14081 = 1659 :=
  step c14073
private theorem c14125 : Nat.primeCounting' 14125 = 1663 :=
  step c14081
private theorem c14158 : Nat.primeCounting' 14158 = 1666 :=
  step c14125
private theorem c14191 : Nat.primeCounting' 14191 = 1669 :=
  step c14158
private theorem c14250 : Nat.primeCounting' 14250 = 1674 :=
  step c14191
private theorem c14297 : Nat.primeCounting' 14297 = 1677 :=
  step c14250
private theorem c14323 : Nat.primeCounting' 14323 = 1679 :=
  step c14297
private theorem c14351 : Nat.primeCounting' 14351 = 1683 :=
  step c14323
private theorem c14374 : Nat.primeCounting' 14374 = 1684 :=
  step c14351
private theorem c14378 : Nat.primeCounting' 14378 = 1684 :=
  step c14374
private theorem c14386 : Nat.primeCounting' 14386 = 1684 :=
  step c14378
private theorem c14405 : Nat.primeCounting' 14405 = 1687 :=
  step c14386
private theorem c14410 : Nat.primeCounting' 14410 = 1688 :=
  step c14405
private theorem c14422 : Nat.primeCounting' 14422 = 1690 :=
  step c14410
private theorem c14500 : Nat.primeCounting' 14500 = 1698 :=
  step c14422
private theorem c14593 : Nat.primeCounting' 14593 = 1709 :=
  step c14500
private theorem c14731 : Nat.primeCounting' 14731 = 1723 :=
  step c14593
private theorem c14750 : Nat.primeCounting' 14750 = 1727 :=
  step c14731
private theorem c14751 : Nat.primeCounting' 14751 = 1727 :=
  step c14750
private theorem c14797 : Nat.primeCounting' 14797 = 1733 :=
  step c14751
private theorem c14831 : Nat.primeCounting' 14831 = 1737 :=
  step c14797
private theorem c14878 : Nat.primeCounting' 14878 = 1742 :=
  step c14831
private theorem c14916 : Nat.primeCounting' 14916 = 1746 :=
  step c14878
private theorem c14950 : Nat.primeCounting' 14950 = 1750 :=
  step c14916
private theorem c14953 : Nat.primeCounting' 14953 = 1751 :=
  step c14950
private theorem c15000 : Nat.primeCounting' 15000 = 1754 :=
  step c14953
private theorem c15071 : Nat.primeCounting' 15071 = 1759 :=
  step c15000
private theorem c15073 : Nat.primeCounting' 15073 = 1759 :=
  step c15071
private theorem c15137 : Nat.primeCounting' 15137 = 1767 :=
  step c15073
private theorem c15250 : Nat.primeCounting' 15250 = 1779 :=
  step c15137
private theorem c15319 : Nat.primeCounting' 15319 = 1789 :=
  step c15250
private theorem c15373 : Nat.primeCounting' 15373 = 1795 :=
  step c15319
private theorem c15500 : Nat.primeCounting' 15500 = 1810 :=
  step c15373
private theorem c15569 : Nat.primeCounting' 15569 = 1815 :=
  step c15500
private theorem c15652 : Nat.primeCounting' 15652 = 1826 :=
  step c15569
private theorem c15665 : Nat.primeCounting' 15665 = 1827 :=
  step c15652
private theorem c15670 : Nat.primeCounting' 15670 = 1828 :=
  step c15665
private theorem c15689 : Nat.primeCounting' 15689 = 1831 :=
  step c15670
private theorem c15709 : Nat.primeCounting' 15709 = 1831 :=
  step c15689
private theorem c15721 : Nat.primeCounting' 15721 = 1831 :=
  step c15709
private theorem c15750 : Nat.primeCounting' 15750 = 1837 :=
  step c15721
private theorem c15761 : Nat.primeCounting' 15761 = 1837 :=
  step c15750
private theorem c15771 : Nat.primeCounting' 15771 = 1839 :=
  step c15761
private theorem c15835 : Nat.primeCounting' 15835 = 1847 :=
  step c15771
private theorem c15991 : Nat.primeCounting' 15991 = 1861 :=
  step c15835
private theorem c16000 : Nat.primeCounting' 16000 = 1862 :=
  step c15991
private theorem c16039 : Nat.primeCounting' 16039 = 1865 :=
  step c16000
private theorem c16057 : Nat.primeCounting' 16057 = 1865 :=
  step c16039
private theorem c16171 : Nat.primeCounting' 16171 = 1879 :=
  step c16057
private theorem c16241 : Nat.primeCounting' 16241 = 1887 :=
  step c16171
private theorem c16250 : Nat.primeCounting' 16250 = 1888 :=
  step c16241
private theorem c16255 : Nat.primeCounting' 16255 = 1889 :=
  step c16250
private theorem c16325 : Nat.primeCounting' 16325 = 1893 :=
  step c16255
private theorem c16336 : Nat.primeCounting' 16336 = 1894 :=
  step c16325
private theorem c16402 : Nat.primeCounting' 16402 = 1900 :=
  step c16336
private theorem c16491 : Nat.primeCounting' 16491 = 1911 :=
  step c16402
private theorem c16500 : Nat.primeCounting' 16500 = 1912 :=
  step c16491
private theorem c16516 : Nat.primeCounting' 16516 = 1912 :=
  step c16500
private theorem c16521 : Nat.primeCounting' 16521 = 1913 :=
  step c16516
private theorem c16538 : Nat.primeCounting' 16538 = 1914 :=
  step c16521
private theorem c16661 : Nat.primeCounting' 16661 = 1927 :=
  step c16538
private theorem c16666 : Nat.primeCounting' 16666 = 1928 :=
  step c16661
private theorem c16689 : Nat.primeCounting' 16689 = 1929 :=
  step c16666
private theorem c16705 : Nat.primeCounting' 16705 = 1933 :=
  step c16689
private theorem c16729 : Nat.primeCounting' 16729 = 1933 :=
  step c16705
private theorem c16745 : Nat.primeCounting' 16745 = 1935 :=
  step c16729
private theorem c16750 : Nat.primeCounting' 16750 = 1936 :=
  step c16745
private theorem c16854 : Nat.primeCounting' 16854 = 1944 :=
  step c16750
private theorem c16945 : Nat.primeCounting' 16945 = 1955 :=
  step c16854
private theorem c16957 : Nat.primeCounting' 16957 = 1955 :=
  step c16945
private theorem c17000 : Nat.primeCounting' 17000 = 1960 :=
  step c16957
private theorem c17083 : Nat.primeCounting' 17083 = 1969 :=
  step c17000
private theorem c17110 : Nat.primeCounting' 17110 = 1972 :=
  step c17083
private theorem c17236 : Nat.primeCounting' 17236 = 1984 :=
  step c17110
private theorem c17250 : Nat.primeCounting' 17250 = 1985 :=
  step c17236
private theorem c17282 : Nat.primeCounting' 17282 = 1986 :=
  step c17250
private theorem c17389 : Nat.primeCounting' 17389 = 1999 :=
  step c17282
private theorem c17416 : Nat.primeCounting' 17416 = 2002 :=
  step c17389
private theorem c17443 : Nat.primeCounting' 17443 = 2005 :=
  step c17416
private theorem c17457 : Nat.primeCounting' 17457 = 2007 :=
  step c17443
private theorem c17480 : Nat.primeCounting' 17480 = 2010 :=
  step c17457
private theorem c17500 : Nat.primeCounting' 17500 = 2014 :=
  step c17480
private theorem c17578 : Nat.primeCounting' 17578 = 2020 :=
  step c17500
private theorem c17655 : Nat.primeCounting' 17655 = 2027 :=
  step c17578
private theorem c17669 : Nat.primeCounting' 17669 = 2029 :=
  step c17655
private theorem c17750 : Nat.primeCounting' 17750 = 2038 :=
  step c17669
private theorem c17811 : Nat.primeCounting' 17811 = 2043 :=
  step c17750
private theorem c17921 : Nat.primeCounting' 17921 = 2053 :=
  step c17811
private theorem c17938 : Nat.primeCounting' 17938 = 2056 :=
  step c17921
private theorem c17941 : Nat.primeCounting' 17941 = 2057 :=
  step c17938
private theorem c17963 : Nat.primeCounting' 17963 = 2059 :=
  step c17941
private theorem c17965 : Nat.primeCounting' 17965 = 2059 :=
  step c17963
private theorem c17971 : Nat.primeCounting' 17971 = 2059 :=
  step c17965
private theorem c17986 : Nat.primeCounting' 17986 = 2062 :=
  step c17971
private theorem c18000 : Nat.primeCounting' 18000 = 2064 :=
  step c17986
private theorem c18055 : Nat.primeCounting' 18055 = 2069 :=
  step c18000
private theorem c18073 : Nat.primeCounting' 18073 = 2071 :=
  step c18055
private theorem c18141 : Nat.primeCounting' 18141 = 2079 :=
  step c18073
private theorem c18151 : Nat.primeCounting' 18151 = 2081 :=
  step c18141
private theorem c18250 : Nat.primeCounting' 18250 = 2090 :=
  step c18151
private theorem c18261 : Nat.primeCounting' 18261 = 2093 :=
  step c18250
private theorem c18276 : Nat.primeCounting' 18276 = 2094 :=
  step c18261
private theorem c18294 : Nat.primeCounting' 18294 = 2096 :=
  step c18276
private theorem c18341 : Nat.primeCounting' 18341 = 2101 :=
  step c18294
private theorem c18401 : Nat.primeCounting' 18401 = 2107 :=
  step c18341
private theorem c18451 : Nat.primeCounting' 18451 = 2113 :=
  step c18401
private theorem c18500 : Nat.primeCounting' 18500 = 2118 :=
  step c18451
private theorem c18541 : Nat.primeCounting' 18541 = 2123 :=
  step c18500
private theorem c18591 : Nat.primeCounting' 18591 = 2127 :=
  step c18541
private theorem c18593 : Nat.primeCounting' 18593 = 2127 :=
  step c18591
private theorem c18616 : Nat.primeCounting' 18616 = 2128 :=
  step c18593
private theorem c18625 : Nat.primeCounting' 18625 = 2129 :=
  step c18616
private theorem c18631 : Nat.primeCounting' 18631 = 2129 :=
  step c18625
private theorem c18721 : Nat.primeCounting' 18721 = 2137 :=
  step c18631
private theorem c18750 : Nat.primeCounting' 18750 = 2140 :=
  step c18721
private theorem c18803 : Nat.primeCounting' 18803 = 2145 :=
  step c18750
private theorem c18864 : Nat.primeCounting' 18864 = 2148 :=
  step c18803
private theorem c19000 : Nat.primeCounting' 19000 = 2158 :=
  step c18864
private theorem c19027 : Nat.primeCounting' 19027 = 2161 :=
  step c19000
private theorem c19031 : Nat.primeCounting' 19031 = 2161 :=
  step c19027
private theorem c19081 : Nat.primeCounting' 19081 = 2167 :=
  step c19031
private theorem c19202 : Nat.primeCounting' 19202 = 2176 :=
  step c19081
private theorem c19250 : Nat.primeCounting' 19250 = 2183 :=
  step c19202
private theorem c19306 : Nat.primeCounting' 19306 = 2188 :=
  step c19250
private theorem c19328 : Nat.primeCounting' 19328 = 2190 :=
  step c19306
private theorem c19339 : Nat.primeCounting' 19339 = 2191 :=
  step c19328
private theorem c19367 : Nat.primeCounting' 19367 = 2191 :=
  step c19339
private theorem c19394 : Nat.primeCounting' 19394 = 2196 :=
  step c19367
private theorem c19405 : Nat.primeCounting' 19405 = 2197 :=
  step c19394
private theorem c19500 : Nat.primeCounting' 19500 = 2212 :=
  step c19405
private theorem c19537 : Nat.primeCounting' 19537 = 2215 :=
  step c19500
private theorem c19551 : Nat.primeCounting' 19551 = 2217 :=
  step c19537
private theorem c19615 : Nat.primeCounting' 19615 = 2225 :=
  step c19551
private theorem c19647 : Nat.primeCounting' 19647 = 2225 :=
  step c19615
private theorem c19657 : Nat.primeCounting' 19657 = 2225 :=
  step c19647
private theorem c19750 : Nat.primeCounting' 19750 = 2234 :=
  step c19657
private theorem c19761 : Nat.primeCounting' 19761 = 2237 :=
  step c19750
private theorem c19811 : Nat.primeCounting' 19811 = 2241 :=
  step c19761
private theorem c19825 : Nat.primeCounting' 19825 = 2243 :=
  step c19811
private theorem c19837 : Nat.primeCounting' 19837 = 2243 :=
  step c19825
private theorem c19876 : Nat.primeCounting' 19876 = 2248 :=
  step c19837
private theorem c20000 : Nat.primeCounting' 20000 = 2262 :=
  step c19876
private theorem c20017 : Nat.primeCounting' 20017 = 2263 :=
  step c20000
private theorem c20021 : Nat.primeCounting' 20021 = 2263 :=
  step c20017
private theorem c20133 : Nat.primeCounting' 20133 = 2277 :=
  step c20021
private theorem c20198 : Nat.primeCounting' 20198 = 2284 :=
  step c20133
private theorem c20250 : Nat.primeCounting' 20250 = 2289 :=
  step c20198
private theorem c20281 : Nat.primeCounting' 20281 = 2291 :=
  step c20250
private theorem c20369 : Nat.primeCounting' 20369 = 2301 :=
  step c20281
private theorem c20500 : Nat.primeCounting' 20500 = 2313 :=
  step c20369
private theorem c20711 : Nat.primeCounting' 20711 = 2331 :=
  step c20500
private theorem c20721 : Nat.primeCounting' 20721 = 2333 :=
  step c20711
private theorem c20750 : Nat.primeCounting' 20750 = 2337 :=
  step c20721
private theorem c20802 : Nat.primeCounting' 20802 = 2342 :=
  step c20750
private theorem c20824 : Nat.primeCounting' 20824 = 2344 :=
  step c20802
private theorem c20853 : Nat.primeCounting' 20853 = 2345 :=
  step c20824
private theorem c20857 : Nat.primeCounting' 20857 = 2345 :=
  step c20853
private theorem c20901 : Nat.primeCounting' 20901 = 2351 :=
  step c20857
private theorem c20970 : Nat.primeCounting' 20970 = 2358 :=
  step c20901
private theorem c20976 : Nat.primeCounting' 20976 = 2358 :=
  step c20970
private theorem c21000 : Nat.primeCounting' 21000 = 2360 :=
  step c20976
private theorem c21033 : Nat.primeCounting' 21033 = 2367 :=
  step c21000
private theorem c21187 : Nat.primeCounting' 21187 = 2381 :=
  step c21033
private theorem c21198 : Nat.primeCounting' 21198 = 2384 :=
  step c21187
private theorem c21241 : Nat.primeCounting' 21241 = 2387 :=
  step c21198
private theorem c21243 : Nat.primeCounting' 21243 = 2387 :=
  step c21241
private theorem c21250 : Nat.primeCounting' 21250 = 2388 :=
  step c21243
private theorem c21297 : Nat.primeCounting' 21297 = 2391 :=
  step c21250
private theorem c21481 : Nat.primeCounting' 21481 = 2407 :=
  step c21297
private theorem c21500 : Nat.primeCounting' 21500 = 2412 :=
  step c21481
private theorem c21505 : Nat.primeCounting' 21505 = 2413 :=
  step c21500
private theorem c21517 : Nat.primeCounting' 21517 = 2413 :=
  step c21505
private theorem c21621 : Nat.primeCounting' 21621 = 2429 :=
  step c21517
private theorem c21661 : Nat.primeCounting' 21661 = 2431 :=
  step c21621
private theorem c21672 : Nat.primeCounting' 21672 = 2432 :=
  step c21661
private theorem c21733 : Nat.primeCounting' 21733 = 2437 :=
  step c21672
private theorem c21741 : Nat.primeCounting' 21741 = 2439 :=
  step c21733
private theorem c21750 : Nat.primeCounting' 21750 = 2439 :=
  step c21741
private theorem c21781 : Nat.primeCounting' 21781 = 2443 :=
  step c21750
private theorem c21865 : Nat.primeCounting' 21865 = 2453 :=
  step c21781
private theorem c22000 : Nat.primeCounting' 22000 = 2464 :=
  step c21865
private theorem c22057 : Nat.primeCounting' 22057 = 2471 :=
  step c22000
private theorem c22244 : Nat.primeCounting' 22244 = 2490 :=
  step c22057
private theorem c22250 : Nat.primeCounting' 22250 = 2491 :=
  step c22244
private theorem c22401 : Nat.primeCounting' 22401 = 2507 :=
  step c22250
private theorem c22477 : Nat.primeCounting' 22477 = 2513 :=
  step c22401
private theorem c22499 : Nat.primeCounting' 22499 = 2515 :=
  step c22477
private theorem c22500 : Nat.primeCounting' 22500 = 2515 :=
  step c22499
private theorem c22517 : Nat.primeCounting' 22517 = 2517 :=
  step c22500
private theorem c22521 : Nat.primeCounting' 22521 = 2517 :=
  step c22517
private theorem c22696 : Nat.primeCounting' 22696 = 2534 :=
  step c22521
private theorem c22723 : Nat.primeCounting' 22723 = 2539 :=
  step c22696
private theorem c22750 : Nat.primeCounting' 22750 = 2542 :=
  step c22723
private theorem c22765 : Nat.primeCounting' 22765 = 2543 :=
  step c22750
private theorem c22975 : Nat.primeCounting' 22975 = 2563 :=
  step c22765
private theorem c23000 : Nat.primeCounting' 23000 = 2564 :=
  step c22975
private theorem c23050 : Nat.primeCounting' 23050 = 2572 :=
  step c23000
private theorem c23081 : Nat.primeCounting' 23081 = 2577 :=
  step c23050
private theorem c23250 : Nat.primeCounting' 23250 = 2592 :=
  step c23081
private theorem c23257 : Nat.primeCounting' 23257 = 2593 :=
  step c23250
private theorem c23341 : Nat.primeCounting' 23341 = 2603 :=
  step c23257
private theorem c23500 : Nat.primeCounting' 23500 = 2613 :=
  step c23341
private theorem c23750 : Nat.primeCounting' 23750 = 2641 :=
  step c23500
private theorem c23977 : Nat.primeCounting' 23977 = 2665 :=
  step c23750
private theorem c24000 : Nat.primeCounting' 24000 = 2668 :=
  step c23977
private theorem c24012 : Nat.primeCounting' 24012 = 2670 :=
  step c24000
private theorem c24103 : Nat.primeCounting' 24103 = 2681 :=
  step c24012
private theorem c24250 : Nat.primeCounting' 24250 = 2698 :=
  step c24103
private theorem c24261 : Nat.primeCounting' 24261 = 2699 :=
  step c24250
private theorem c24402 : Nat.primeCounting' 24402 = 2708 :=
  step c24261
private theorem c24500 : Nat.primeCounting' 24500 = 2718 :=
  step c24402
private theorem c24750 : Nat.primeCounting' 24750 = 2738 :=
  step c24500
private theorem c24809 : Nat.primeCounting' 24809 = 2743 :=
  step c24750
private theorem c24837 : Nat.primeCounting' 24837 = 2745 :=
  step c24809
private theorem c24935 : Nat.primeCounting' 24935 = 2755 :=
  step c24837
private theorem c25000 : Nat.primeCounting' 25000 = 2762 :=
  step c24935
private theorem c25250 : Nat.primeCounting' 25250 = 2786 :=
  step c25000
private theorem c25411 : Nat.primeCounting' 25411 = 2801 :=
  step c25250
private theorem c25500 : Nat.primeCounting' 25500 = 2810 :=
  step c25411
private theorem c25741 : Nat.primeCounting' 25741 = 2833 :=
  step c25500
private theorem c25750 : Nat.primeCounting' 25750 = 2835 :=
  step c25741
private theorem c25784 : Nat.primeCounting' 25784 = 2838 :=
  step c25750
private theorem c25790 : Nat.primeCounting' 25790 = 2838 :=
  step c25784
private theorem c25817 : Nat.primeCounting' 25817 = 2841 :=
  step c25790
private theorem c25845 : Nat.primeCounting' 25845 = 2843 :=
  step c25817
private theorem c25867 : Nat.primeCounting' 25867 = 2845 :=
  step c25845
private theorem c25937 : Nat.primeCounting' 25937 = 2853 :=
  step c25867
private theorem c26000 : Nat.primeCounting' 26000 = 2860 :=
  step c25937
private theorem c26056 : Nat.primeCounting' 26056 = 2866 :=
  step c26000
private theorem c26111 : Nat.primeCounting' 26111 = 2869 :=
  step c26056
private theorem c26241 : Nat.primeCounting' 26241 = 2883 :=
  step c26111
private theorem c26250 : Nat.primeCounting' 26250 = 2884 :=
  step c26241
private theorem c26317 : Nat.primeCounting' 26317 = 2891 :=
  step c26250
private theorem c26436 : Nat.primeCounting' 26436 = 2904 :=
  step c26317
private theorem c26443 : Nat.primeCounting' 26443 = 2905 :=
  step c26436
private theorem c26500 : Nat.primeCounting' 26500 = 2910 :=
  step c26443
private theorem c26705 : Nat.primeCounting' 26705 = 2929 :=
  step c26500
private theorem c26750 : Nat.primeCounting' 26750 = 2936 :=
  step c26705
private theorem c26819 : Nat.primeCounting' 26819 = 2941 :=
  step c26750
private theorem c26821 : Nat.primeCounting' 26821 = 2941 :=
  step c26819
private theorem c27000 : Nat.primeCounting' 27000 = 2961 :=
  step c26821
private theorem c27049 : Nat.primeCounting' 27049 = 2965 :=
  step c27000
private theorem c27164 : Nat.primeCounting' 27164 = 2976 :=
  step c27049
private theorem c27203 : Nat.primeCounting' 27203 = 2979 :=
  step c27164
private theorem c27250 : Nat.primeCounting' 27250 = 2982 :=
  step c27203
private theorem c27325 : Nat.primeCounting' 27325 = 2989 :=
  step c27250
private theorem c27409 : Nat.primeCounting' 27409 = 2995 :=
  step c27325
private theorem c27500 : Nat.primeCounting' 27500 = 3004 :=
  step c27409
private theorem c27525 : Nat.primeCounting' 27525 = 3005 :=
  step c27500
private theorem c27624 : Nat.primeCounting' 27624 = 3014 :=
  step c27525
private theorem c27661 : Nat.primeCounting' 27661 = 3017 :=
  step c27624
private theorem c27750 : Nat.primeCounting' 27750 = 3027 :=
  step c27661
private theorem c27796 : Nat.primeCounting' 27796 = 3034 :=
  step c27750
private theorem c27817 : Nat.primeCounting' 27817 = 3037 :=
  step c27796
private theorem c27889 : Nat.primeCounting' 27889 = 3043 :=
  step c27817
private theorem c27931 : Nat.primeCounting' 27931 = 3047 :=
  step c27889
private theorem c28000 : Nat.primeCounting' 28000 = 3055 :=
  step c27931
private theorem c28061 : Nat.primeCounting' 28061 = 3061 :=
  step c28000
private theorem c28250 : Nat.primeCounting' 28250 = 3077 :=
  step c28061
private theorem c28261 : Nat.primeCounting' 28261 = 3077 :=
  step c28250
private theorem c28306 : Nat.primeCounting' 28306 = 3082 :=
  step c28261
private theorem c28477 : Nat.primeCounting' 28477 = 3097 :=
  step c28306
private theorem c28486 : Nat.primeCounting' 28486 = 3098 :=
  step c28477
private theorem c28500 : Nat.primeCounting' 28500 = 3100 :=
  step c28486
private theorem c28541 : Nat.primeCounting' 28541 = 3103 :=
  step c28500
private theorem c28561 : Nat.primeCounting' 28561 = 3107 :=
  step c28541
private theorem c28626 : Nat.primeCounting' 28626 = 3116 :=
  step c28561
private theorem c28676 : Nat.primeCounting' 28676 = 3124 :=
  step c28626
private theorem c28750 : Nat.primeCounting' 28750 = 3130 :=
  step c28676
private theorem c28913 : Nat.primeCounting' 28913 = 3147 :=
  step c28750
private theorem c29000 : Nat.primeCounting' 29000 = 3153 :=
  step c28913
private theorem c29019 : Nat.primeCounting' 29019 = 3155 :=
  step c29000
private theorem c29234 : Nat.primeCounting' 29234 = 3178 :=
  step c29019
private theorem c29250 : Nat.primeCounting' 29250 = 3179 :=
  step c29234
private theorem c29251 : Nat.primeCounting' 29251 = 3179 :=
  step c29250
private theorem c29500 : Nat.primeCounting' 29500 = 3203 :=
  step c29251
private theorem c29750 : Nat.primeCounting' 29750 = 3224 :=
  step c29500
private theorem c29767 : Nat.primeCounting' 29767 = 3227 :=
  step c29750
private theorem c29802 : Nat.primeCounting' 29802 = 3228 :=
  step c29767
private theorem c29873 : Nat.primeCounting' 29873 = 3235 :=
  step c29802
private theorem c29961 : Nat.primeCounting' 29961 = 3243 :=
  step c29873
private theorem c30000 : Nat.primeCounting' 30000 = 3245 :=
  step c29961
private theorem c30040 : Nat.primeCounting' 30040 = 3248 :=
  step c30000
private theorem c30053 : Nat.primeCounting' 30053 = 3249 :=
  step c30040
private theorem c30081 : Nat.primeCounting' 30081 = 3251 :=
  step c30053
private theorem c30097 : Nat.primeCounting' 30097 = 3253 :=
  step c30081
private theorem c30250 : Nat.primeCounting' 30250 = 3270 :=
  step c30097
private theorem c30295 : Nat.primeCounting' 30295 = 3275 :=
  step c30250
private theorem c30312 : Nat.primeCounting' 30312 = 3276 :=
  step c30295
private theorem c30339 : Nat.primeCounting' 30339 = 3279 :=
  step c30312
private theorem c30361 : Nat.primeCounting' 30361 = 3281 :=
  step c30339
private theorem c30367 : Nat.primeCounting' 30367 = 3281 :=
  step c30361
private theorem c30500 : Nat.primeCounting' 30500 = 3293 :=
  step c30367
private theorem c30750 : Nat.primeCounting' 30750 = 3315 :=
  step c30500
private theorem c30981 : Nat.primeCounting' 30981 = 3339 :=
  step c30750
private theorem c31000 : Nat.primeCounting' 31000 = 3340 :=
  step c30981
private theorem c31221 : Nat.primeCounting' 31221 = 3363 :=
  step c31000
private theorem c31250 : Nat.primeCounting' 31250 = 3368 :=
  step c31221
private theorem c31351 : Nat.primeCounting' 31351 = 3379 :=
  step c31250
private theorem c31500 : Nat.primeCounting' 31500 = 3389 :=
  step c31351
private theorem c31721 : Nat.primeCounting' 31721 = 3409 :=
  step c31500
private theorem c31750 : Nat.primeCounting' 31750 = 3414 :=
  step c31721
private theorem c31902 : Nat.primeCounting' 31902 = 3426 :=
  step c31750
private theorem c32000 : Nat.primeCounting' 32000 = 3432 :=
  step c31902
private theorem c32005 : Nat.primeCounting' 32005 = 3433 :=
  step c32000
private theorem c32145 : Nat.primeCounting' 32145 = 3449 :=
  step c32005
private theorem c32250 : Nat.primeCounting' 32250 = 3458 :=
  step c32145
private theorem c32500 : Nat.primeCounting' 32500 = 3487 :=
  step c32250
private theorem c32635 : Nat.primeCounting' 32635 = 3503 :=
  step c32500
private theorem c32750 : Nat.primeCounting' 32750 = 3512 :=
  step c32635
private theorem c32861 : Nat.primeCounting' 32861 = 3523 :=
  step c32750
private theorem c32930 : Nat.primeCounting' 32930 = 3528 :=
  step c32861
private theorem c33000 : Nat.primeCounting' 33000 = 3538 :=
  step c32930
private theorem c33157 : Nat.primeCounting' 33157 = 3553 :=
  step c33000
private theorem c33250 : Nat.primeCounting' 33250 = 3562 :=
  step c33157
private theorem c33500 : Nat.primeCounting' 33500 = 3586 :=
  step c33250
private theorem c33727 : Nat.primeCounting' 33727 = 3611 :=
  step c33500
private theorem c33729 : Nat.primeCounting' 33729 = 3611 :=
  step c33727
private theorem c33750 : Nat.primeCounting' 33750 = 3613 :=
  step c33729
private theorem c33751 : Nat.primeCounting' 33751 = 3613 :=
  step c33750
private theorem c34000 : Nat.primeCounting' 34000 = 3638 :=
  step c33751
private theorem c34201 : Nat.primeCounting' 34201 = 3653 :=
  step c34000
private theorem c34250 : Nat.primeCounting' 34250 = 3657 :=
  step c34201
private theorem c34441 : Nat.primeCounting' 34441 = 3679 :=
  step c34250
private theorem c34500 : Nat.primeCounting' 34500 = 3685 :=
  step c34441
private theorem c34750 : Nat.primeCounting' 34750 = 3711 :=
  step c34500
private theorem c34841 : Nat.primeCounting' 34841 = 3717 :=
  step c34750
private theorem c35000 : Nat.primeCounting' 35000 = 3732 :=
  step c34841
private theorem c35250 : Nat.primeCounting' 35250 = 3754 :=
  step c35000
private theorem c35283 : Nat.primeCounting' 35283 = 3759 :=
  step c35250
private theorem c35452 : Nat.primeCounting' 35452 = 3776 :=
  step c35283
private theorem c35465 : Nat.primeCounting' 35465 = 3777 :=
  step c35452
private theorem c35500 : Nat.primeCounting' 35500 = 3778 :=
  step c35465
private theorem c35651 : Nat.primeCounting' 35651 = 3793 :=
  step c35500
private theorem c35750 : Nat.primeCounting' 35750 = 3798 :=
  step c35651
private theorem c35827 : Nat.primeCounting' 35827 = 3805 :=
  step c35750
private theorem c36000 : Nat.primeCounting' 36000 = 3824 :=
  step c35827
private theorem c36250 : Nat.primeCounting' 36250 = 3846 :=
  step c36000
private theorem c36500 : Nat.primeCounting' 36500 = 3870 :=
  step c36250
private theorem c36750 : Nat.primeCounting' 36750 = 3896 :=
  step c36500
private theorem c36807 : Nat.primeCounting' 36807 = 3903 :=
  step c36750
private theorem c36916 : Nat.primeCounting' 36916 = 3914 :=
  step c36807
private theorem c37000 : Nat.primeCounting' 37000 = 3923 :=
  step c36916
private theorem c37046 : Nat.primeCounting' 37046 = 3928 :=
  step c37000
private theorem c37201 : Nat.primeCounting' 37201 = 3941 :=
  step c37046
private theorem c37250 : Nat.primeCounting' 37250 = 3945 :=
  step c37201
private theorem c37346 : Nat.primeCounting' 37346 = 3954 :=
  step c37250
private theorem c37393 : Nat.primeCounting' 37393 = 3959 :=
  step c37346
private theorem c37450 : Nat.primeCounting' 37450 = 3964 :=
  step c37393
private theorem c37500 : Nat.primeCounting' 37500 = 3968 :=
  step c37450
private theorem c37614 : Nat.primeCounting' 37614 = 3984 :=
  step c37500
private theorem c37750 : Nat.primeCounting' 37750 = 3995 :=
  step c37614
private theorem c37951 : Nat.primeCounting' 37951 = 4009 :=
  step c37750
private theorem c38000 : Nat.primeCounting' 38000 = 4017 :=
  step c37951
private theorem c38026 : Nat.primeCounting' 38026 = 4018 :=
  step c38000
private theorem c38181 : Nat.primeCounting' 38181 = 4029 :=
  step c38026
private theorem c38193 : Nat.primeCounting' 38193 = 4031 :=
  step c38181
private theorem c38250 : Nat.primeCounting' 38250 = 4037 :=
  step c38193
private theorem c38410 : Nat.primeCounting' 38410 = 4052 :=
  step c38250
private theorem c38435 : Nat.primeCounting' 38435 = 4053 :=
  step c38410
private theorem c38500 : Nat.primeCounting' 38500 = 4058 :=
  step c38435
private theorem c38578 : Nat.primeCounting' 38578 = 4064 :=
  step c38500
private theorem c38750 : Nat.primeCounting' 38750 = 4085 :=
  step c38578
private theorem c39000 : Nat.primeCounting' 39000 = 4107 :=
  step c38750
private theorem c39151 : Nat.primeCounting' 39151 = 4121 :=
  step c39000
private theorem c39250 : Nat.primeCounting' 39250 = 4134 :=
  step c39151
private theorem c39500 : Nat.primeCounting' 39500 = 4155 :=
  step c39250
private theorem c39750 : Nat.primeCounting' 39750 = 4178 :=
  step c39500
private theorem c39988 : Nat.primeCounting' 39988 = 4202 :=
  step c39750
private theorem c40000 : Nat.primeCounting' 40000 = 4203 :=
  step c39988
private theorem c40250 : Nat.primeCounting' 40250 = 4227 :=
  step c40000
private theorem c40274 : Nat.primeCounting' 40274 = 4228 :=
  step c40250
private theorem c40500 : Nat.primeCounting' 40500 = 4246 :=
  step c40274
private theorem c40636 : Nat.primeCounting' 40636 = 4258 :=
  step c40500
private theorem c40701 : Nat.primeCounting' 40701 = 4263 :=
  step c40636
private theorem c40743 : Nat.primeCounting' 40743 = 4265 :=
  step c40701
private theorem c40750 : Nat.primeCounting' 40750 = 4265 :=
  step c40743
private theorem c40861 : Nat.primeCounting' 40861 = 4279 :=
  step c40750
private theorem c40881 : Nat.primeCounting' 40881 = 4281 :=
  step c40861
private theorem c41000 : Nat.primeCounting' 41000 = 4291 :=
  step c40881
private theorem c41250 : Nat.primeCounting' 41250 = 4319 :=
  step c41000
private theorem c41500 : Nat.primeCounting' 41500 = 4339 :=
  step c41250
private theorem c41750 : Nat.primeCounting' 41750 = 4365 :=
  step c41500
private theorem c42000 : Nat.primeCounting' 42000 = 4392 :=
  step c41750
private theorem c42250 : Nat.primeCounting' 42250 = 4417 :=
  step c42000
private theorem c42433 : Nat.primeCounting' 42433 = 4435 :=
  step c42250
private theorem c42500 : Nat.primeCounting' 42500 = 4447 :=
  step c42433
private theorem c42750 : Nat.primeCounting' 42750 = 4470 :=
  step c42500
private theorem c43000 : Nat.primeCounting' 43000 = 4494 :=
  step c42750
private theorem c43250 : Nat.primeCounting' 43250 = 4514 :=
  step c43000
private theorem c43276 : Nat.primeCounting' 43276 = 4516 :=
  step c43250
private theorem c43500 : Nat.primeCounting' 43500 = 4534 :=
  step c43276
private theorem c43750 : Nat.primeCounting' 43750 = 4555 :=
  step c43500
private theorem c43994 : Nat.primeCounting' 43994 = 4578 :=
  step c43750
private theorem c44000 : Nat.primeCounting' 44000 = 4579 :=
  step c43994
private theorem c44184 : Nat.primeCounting' 44184 = 4598 :=
  step c44000
private theorem c44201 : Nat.primeCounting' 44201 = 4599 :=
  step c44184
private theorem c44250 : Nat.primeCounting' 44250 = 4604 :=
  step c44201
private theorem c44500 : Nat.primeCounting' 44500 = 4624 :=
  step c44250
private theorem c44750 : Nat.primeCounting' 44750 = 4650 :=
  step c44500
private theorem c44761 : Nat.primeCounting' 44761 = 4651 :=
  step c44750
private theorem c45000 : Nat.primeCounting' 45000 = 4675 :=
  step c44761
private theorem c45230 : Nat.primeCounting' 45230 = 4692 :=
  step c45000
private theorem c45250 : Nat.primeCounting' 45250 = 4694 :=
  step c45230
private theorem c45301 : Nat.primeCounting' 45301 = 4699 :=
  step c45250
private theorem c45500 : Nat.primeCounting' 45500 = 4717 :=
  step c45301
private theorem c45658 : Nat.primeCounting' 45658 = 4730 :=
  step c45500
private theorem c45750 : Nat.primeCounting' 45750 = 4738 :=
  step c45658
private theorem c46000 : Nat.primeCounting' 46000 = 4761 :=
  step c45750
private theorem c46057 : Nat.primeCounting' 46057 = 4765 :=
  step c46000
private theorem c46099 : Nat.primeCounting' 46099 = 4769 :=
  step c46057
private theorem c46250 : Nat.primeCounting' 46250 = 4783 :=
  step c46099
private theorem c46500 : Nat.primeCounting' 46500 = 4806 :=
  step c46250
private theorem c46750 : Nat.primeCounting' 46750 = 4830 :=
  step c46500
private theorem c46762 : Nat.primeCounting' 46762 = 4832 :=
  step c46750
private theorem c47000 : Nat.primeCounting' 47000 = 4851 :=
  step c46762
private theorem c47113 : Nat.primeCounting' 47113 = 4859 :=
  step c47000
private theorem c47250 : Nat.primeCounting' 47250 = 4871 :=
  step c47113
private theorem c47251 : Nat.primeCounting' 47251 = 4871 :=
  step c47250
private theorem c47500 : Nat.primeCounting' 47500 = 4895 :=
  step c47251
private theorem c47750 : Nat.primeCounting' 47750 = 4923 :=
  step c47500
private theorem c47785 : Nat.primeCounting' 47785 = 4925 :=
  step c47750
private theorem c47839 : Nat.primeCounting' 47839 = 4931 :=
  step c47785
private theorem c48000 : Nat.primeCounting' 48000 = 4946 :=
  step c47839
private theorem c48226 : Nat.primeCounting' 48226 = 4964 :=
  step c48000
private theorem c48250 : Nat.primeCounting' 48250 = 4966 :=
  step c48226
private theorem c48500 : Nat.primeCounting' 48500 = 4990 :=
  step c48250
private theorem c48595 : Nat.primeCounting' 48595 = 4999 :=
  step c48500
private theorem c48750 : Nat.primeCounting' 48750 = 5010 :=
  step c48595
private theorem c49000 : Nat.primeCounting' 49000 = 5035 :=
  step c48750
private theorem c49250 : Nat.primeCounting' 49250 = 5061 :=
  step c49000
private theorem c49417 : Nat.primeCounting' 49417 = 5077 :=
  step c49250
private theorem c49426 : Nat.primeCounting' 49426 = 5078 :=
  step c49417
private theorem c49500 : Nat.primeCounting' 49500 = 5086 :=
  step c49426
private theorem c49750 : Nat.primeCounting' 49750 = 5109 :=
  step c49500
private theorem c50000 : Nat.primeCounting' 50000 = 5133 :=
  step c49750
private theorem c50029 : Nat.primeCounting' 50029 = 5135 :=
  step c50000
private theorem c50191 : Nat.primeCounting' 50191 = 5153 :=
  step c50029
private theorem c50250 : Nat.primeCounting' 50250 = 5157 :=
  step c50191
private theorem c50500 : Nat.primeCounting' 50500 = 5179 :=
  step c50250
private theorem c50750 : Nat.primeCounting' 50750 = 5199 :=
  step c50500
private theorem c51000 : Nat.primeCounting' 51000 = 5222 :=
  step c50750
private theorem c51250 : Nat.primeCounting' 51250 = 5244 :=
  step c51000
private theorem c51500 : Nat.primeCounting' 51500 = 5270 :=
  step c51250
private theorem c51750 : Nat.primeCounting' 51750 = 5295 :=
  step c51500
private theorem c51957 : Nat.primeCounting' 51957 = 5315 :=
  step c51750
private theorem c52000 : Nat.primeCounting' 52000 = 5319 :=
  step c51957
private theorem c52250 : Nat.primeCounting' 52250 = 5341 :=
  step c52000
private theorem c52361 : Nat.primeCounting' 52361 = 5349 :=
  step c52250
private theorem c52500 : Nat.primeCounting' 52500 = 5359 :=
  step c52361
private theorem c52501 : Nat.primeCounting' 52501 = 5359 :=
  step c52500
private theorem c52750 : Nat.primeCounting' 52750 = 5385 :=
  step c52501
private theorem c53000 : Nat.primeCounting' 53000 = 5408 :=
  step c52750
private theorem c53250 : Nat.primeCounting' 53250 = 5432 :=
  step c53000
private theorem c53500 : Nat.primeCounting' 53500 = 5452 :=
  step c53250
private theorem c53750 : Nat.primeCounting' 53750 = 5476 :=
  step c53500
private theorem c53857 : Nat.primeCounting' 53857 = 5485 :=
  step c53750
private theorem c53889 : Nat.primeCounting' 53889 = 5489 :=
  step c53857
private theorem c54000 : Nat.primeCounting' 54000 = 5500 :=
  step c53889
private theorem c54250 : Nat.primeCounting' 54250 = 5518 :=
  step c54000
private theorem c54500 : Nat.primeCounting' 54500 = 5545 :=
  step c54250
private theorem c54541 : Nat.primeCounting' 54541 = 5549 :=
  step c54500
private theorem c54750 : Nat.primeCounting' 54750 = 5569 :=
  step c54541
private theorem c55000 : Nat.primeCounting' 55000 = 5590 :=
  step c54750
private theorem c55081 : Nat.primeCounting' 55081 = 5599 :=
  step c55000
private theorem c55250 : Nat.primeCounting' 55250 = 5614 :=
  step c55081
private theorem c55500 : Nat.primeCounting' 55500 = 5632 :=
  step c55250
private theorem c55750 : Nat.primeCounting' 55750 = 5657 :=
  step c55500
private theorem c56000 : Nat.primeCounting' 56000 = 5683 :=
  step c55750
private theorem c56250 : Nat.primeCounting' 56250 = 5706 :=
  step c56000
private theorem c56500 : Nat.primeCounting' 56500 = 5728 :=
  step c56250
private theorem c56750 : Nat.primeCounting' 56750 = 5754 :=
  step c56500
private theorem c57000 : Nat.primeCounting' 57000 = 5782 :=
  step c56750
private theorem c57250 : Nat.primeCounting' 57250 = 5805 :=
  step c57000
private theorem c57500 : Nat.primeCounting' 57500 = 5827 :=
  step c57250
private theorem c57691 : Nat.primeCounting' 57691 = 5843 :=
  step c57500
private theorem c57750 : Nat.primeCounting' 57750 = 5850 :=
  step c57691
private theorem c58000 : Nat.primeCounting' 58000 = 5873 :=
  step c57750
private theorem c58113 : Nat.primeCounting' 58113 = 5885 :=
  step c58000
private theorem c58250 : Nat.primeCounting' 58250 = 5901 :=
  step c58113
private theorem c58500 : Nat.primeCounting' 58500 = 5922 :=
  step c58250
private theorem c58750 : Nat.primeCounting' 58750 = 5943 :=
  step c58500
private theorem c59000 : Nat.primeCounting' 59000 = 5963 :=
  step c58750
private theorem c59250 : Nat.primeCounting' 59250 = 5992 :=
  step c59000
private theorem c59500 : Nat.primeCounting' 59500 = 6016 :=
  step c59250
private theorem c59750 : Nat.primeCounting' 59750 = 6040 :=
  step c59500
private theorem c60000 : Nat.primeCounting' 60000 = 6057 :=
  step c59750
private theorem c60250 : Nat.primeCounting' 60250 = 6079 :=
  step c60000
private theorem c60500 : Nat.primeCounting' 60500 = 6100 :=
  step c60250
private theorem c60750 : Nat.primeCounting' 60750 = 6123 :=
  step c60500
private theorem c61000 : Nat.primeCounting' 61000 = 6145 :=
  step c60750
private theorem c61237 : Nat.primeCounting' 61237 = 6163 :=
  step c61000
private theorem c61250 : Nat.primeCounting' 61250 = 6163 :=
  step c61237
private theorem c61500 : Nat.primeCounting' 61500 = 6186 :=
  step c61250
private theorem c61750 : Nat.primeCounting' 61750 = 6212 :=
  step c61500
private theorem c62000 : Nat.primeCounting' 62000 = 6232 :=
  step c61750
private theorem c62250 : Nat.primeCounting' 62250 = 6256 :=
  step c62000
private theorem c62494 : Nat.primeCounting' 62494 = 6274 :=
  step c62250
private theorem c62500 : Nat.primeCounting' 62500 = 6275 :=
  step c62494
private theorem c62750 : Nat.primeCounting' 62750 = 6297 :=
  step c62500
private theorem c63000 : Nat.primeCounting' 63000 = 6320 :=
  step c62750
private theorem c63250 : Nat.primeCounting' 63250 = 6338 :=
  step c63000
private theorem c63500 : Nat.primeCounting' 63500 = 6365 :=
  step c63250
private theorem c63750 : Nat.primeCounting' 63750 = 6393 :=
  step c63500
private theorem c63809 : Nat.primeCounting' 63809 = 6399 :=
  step c63750
private theorem c64000 : Nat.primeCounting' 64000 = 6413 :=
  step c63809
private theorem c64210 : Nat.primeCounting' 64210 = 6430 :=
  step c64000
private theorem c64250 : Nat.primeCounting' 64250 = 6434 :=
  step c64210
private theorem c64487 : Nat.primeCounting' 64487 = 6451 :=
  step c64250
private theorem c64500 : Nat.primeCounting' 64500 = 6453 :=
  step c64487
private theorem c64546 : Nat.primeCounting' 64546 = 6454 :=
  step c64500
private theorem c64750 : Nat.primeCounting' 64750 = 6473 :=
  step c64546
private theorem c65000 : Nat.primeCounting' 65000 = 6493 :=
  step c64750
private theorem c65250 : Nat.primeCounting' 65250 = 6518 :=
  step c65000
private theorem c65500 : Nat.primeCounting' 65500 = 6540 :=
  step c65250
private theorem c65693 : Nat.primeCounting' 65693 = 6561 :=
  step c65500
private theorem c65750 : Nat.primeCounting' 65750 = 6569 :=
  step c65693
private theorem c65961 : Nat.primeCounting' 65961 = 6587 :=
  step c65750
private theorem c66000 : Nat.primeCounting' 66000 = 6591 :=
  step c65961
private theorem c66250 : Nat.primeCounting' 66250 = 6610 :=
  step c66000
private theorem c66500 : Nat.primeCounting' 66500 = 6630 :=
  step c66250
private theorem c66750 : Nat.primeCounting' 66750 = 6653 :=
  step c66500
private theorem c67000 : Nat.primeCounting' 67000 = 6675 :=
  step c66750
private theorem c67250 : Nat.primeCounting' 67250 = 6701 :=
  step c67000
private theorem c67500 : Nat.primeCounting' 67500 = 6725 :=
  step c67250
private theorem c67750 : Nat.primeCounting' 67750 = 6746 :=
  step c67500
private theorem c68000 : Nat.primeCounting' 68000 = 6774 :=
  step c67750
private theorem c68250 : Nat.primeCounting' 68250 = 6793 :=
  step c68000
private theorem c68500 : Nat.primeCounting' 68500 = 6811 :=
  step c68250
private theorem c68750 : Nat.primeCounting' 68750 = 6834 :=
  step c68500
private theorem c69000 : Nat.primeCounting' 69000 = 6854 :=
  step c68750
private theorem c69250 : Nat.primeCounting' 69250 = 6877 :=
  step c69000
private theorem c69500 : Nat.primeCounting' 69500 = 6902 :=
  step c69250
private theorem c69750 : Nat.primeCounting' 69750 = 6914 :=
  step c69500
private theorem c70000 : Nat.primeCounting' 70000 = 6935 :=
  step c69750
private theorem c70250 : Nat.primeCounting' 70250 = 6964 :=
  step c70000
private theorem c70500 : Nat.primeCounting' 70500 = 6985 :=
  step c70250
private theorem c70750 : Nat.primeCounting' 70750 = 7006 :=
  step c70500
private theorem c71000 : Nat.primeCounting' 71000 = 7033 :=
  step c70750
private theorem c71250 : Nat.primeCounting' 71250 = 7053 :=
  step c71000
private theorem c71500 : Nat.primeCounting' 71500 = 7082 :=
  step c71250
private theorem c71631 : Nat.primeCounting' 71631 = 7091 :=
  step c71500
private theorem c71750 : Nat.primeCounting' 71750 = 7102 :=
  step c71631
private theorem c72000 : Nat.primeCounting' 72000 = 7128 :=
  step c71750
private theorem c72250 : Nat.primeCounting' 72250 = 7150 :=
  step c72000
private theorem c72500 : Nat.primeCounting' 72500 = 7172 :=
  step c72250
private theorem c72750 : Nat.primeCounting' 72750 = 7195 :=
  step c72500
private theorem c73000 : Nat.primeCounting' 73000 = 7218 :=
  step c72750
private theorem c73250 : Nat.primeCounting' 73250 = 7236 :=
  step c73000
private theorem c73500 : Nat.primeCounting' 73500 = 7257 :=
  step c73250
private theorem c73750 : Nat.primeCounting' 73750 = 7281 :=
  step c73500
private theorem c73833 : Nat.primeCounting' 73833 = 7287 :=
  step c73750
private theorem c74000 : Nat.primeCounting' 74000 = 7301 :=
  step c73833
private theorem c74250 : Nat.primeCounting' 74250 = 7325 :=
  step c74000
private theorem c74500 : Nat.primeCounting' 74500 = 7347 :=
  step c74250
private theorem c74750 : Nat.primeCounting' 74750 = 7371 :=
  step c74500
private theorem c75000 : Nat.primeCounting' 75000 = 7393 :=
  step c74750
private theorem c75250 : Nat.primeCounting' 75250 = 7415 :=
  step c75000
private theorem c75500 : Nat.primeCounting' 75500 = 7435 :=
  step c75250
private theorem c75750 : Nat.primeCounting' 75750 = 7463 :=
  step c75500
private theorem c76000 : Nat.primeCounting' 76000 = 7484 :=
  step c75750
private theorem c76250 : Nat.primeCounting' 76250 = 7504 :=
  step c76000
private theorem c76500 : Nat.primeCounting' 76500 = 7525 :=
  step c76250
private theorem c76750 : Nat.primeCounting' 76750 = 7545 :=
  step c76500
private theorem c77000 : Nat.primeCounting' 77000 = 7567 :=
  step c76750
private theorem c77250 : Nat.primeCounting' 77250 = 7589 :=
  step c77000
private theorem c77500 : Nat.primeCounting' 77500 = 7613 :=
  step c77250
private theorem c77750 : Nat.primeCounting' 77750 = 7643 :=
  step c77500
private theorem c78000 : Nat.primeCounting' 78000 = 7662 :=
  step c77750
private theorem c78250 : Nat.primeCounting' 78250 = 7684 :=
  step c78000
private theorem c78321 : Nat.primeCounting' 78321 = 7691 :=
  step c78250
private theorem c78500 : Nat.primeCounting' 78500 = 7702 :=
  step c78321
private theorem c78750 : Nat.primeCounting' 78750 = 7724 :=
  step c78500
private theorem c79000 : Nat.primeCounting' 79000 = 7746 :=
  step c78750
private theorem c79250 : Nat.primeCounting' 79250 = 7766 :=
  step c79000
private theorem c79500 : Nat.primeCounting' 79500 = 7789 :=
  step c79250
private theorem c79750 : Nat.primeCounting' 79750 = 7810 :=
  step c79500
private theorem c80000 : Nat.primeCounting' 80000 = 7837 :=
  step c79750
private theorem c80250 : Nat.primeCounting' 80250 = 7858 :=
  step c80000
private theorem c80500 : Nat.primeCounting' 80500 = 7879 :=
  step c80250
private theorem c80750 : Nat.primeCounting' 80750 = 7903 :=
  step c80500
private theorem c81000 : Nat.primeCounting' 81000 = 7925 :=
  step c80750
private theorem c81250 : Nat.primeCounting' 81250 = 7952 :=
  step c81000
private theorem c81427 : Nat.primeCounting' 81427 = 7967 :=
  step c81250
private theorem c81500 : Nat.primeCounting' 81500 = 7970 :=
  step c81427
private theorem c81750 : Nat.primeCounting' 81750 = 7996 :=
  step c81500
private theorem c82000 : Nat.primeCounting' 82000 = 8017 :=
  step c81750
private theorem c82171 : Nat.primeCounting' 82171 = 8033 :=
  step c82000
private theorem c82250 : Nat.primeCounting' 82250 = 8044 :=
  step c82171
private theorem c82500 : Nat.primeCounting' 82500 = 8065 :=
  step c82250
private theorem c82750 : Nat.primeCounting' 82750 = 8086 :=
  step c82500
private theorem c83000 : Nat.primeCounting' 83000 = 8106 :=
  step c82750
private theorem c83250 : Nat.primeCounting' 83250 = 8128 :=
  step c83000
private theorem c83500 : Nat.primeCounting' 83500 = 8152 :=
  step c83250
private theorem c83750 : Nat.primeCounting' 83750 = 8171 :=
  step c83500
private theorem c83751 : Nat.primeCounting' 83751 = 8171 :=
  step c83750
private theorem c84000 : Nat.primeCounting' 84000 = 8190 :=
  step c83751
private theorem c84250 : Nat.primeCounting' 84250 = 8214 :=
  step c84000
private theorem c84500 : Nat.primeCounting' 84500 = 8237 :=
  step c84250
private theorem c84750 : Nat.primeCounting' 84750 = 8258 :=
  step c84500
private theorem c85000 : Nat.primeCounting' 85000 = 8277 :=
  step c84750
private theorem c85250 : Nat.primeCounting' 85250 = 8302 :=
  step c85000
private theorem c85500 : Nat.primeCounting' 85500 = 8321 :=
  step c85250
private theorem c85750 : Nat.primeCounting' 85750 = 8344 :=
  step c85500
private theorem c86000 : Nat.primeCounting' 86000 = 8362 :=
  step c85750
private theorem c86250 : Nat.primeCounting' 86250 = 8385 :=
  step c86000
private theorem c86500 : Nat.primeCounting' 86500 = 8411 :=
  step c86250
private theorem c86750 : Nat.primeCounting' 86750 = 8430 :=
  step c86500
private theorem c87000 : Nat.primeCounting' 87000 = 8450 :=
  step c86750
private theorem c87250 : Nat.primeCounting' 87250 = 8470 :=
  step c87000
private theorem c87500 : Nat.primeCounting' 87500 = 8492 :=
  step c87250
private theorem c87750 : Nat.primeCounting' 87750 = 8522 :=
  step c87500
private theorem c88000 : Nat.primeCounting' 88000 = 8543 :=
  step c87750
private theorem c88111 : Nat.primeCounting' 88111 = 8551 :=
  step c88000
private theorem c88250 : Nat.primeCounting' 88250 = 8559 :=
  step c88111
private theorem c88500 : Nat.primeCounting' 88500 = 8577 :=
  step c88250
private theorem c88750 : Nat.primeCounting' 88750 = 8595 :=
  step c88500
private theorem c89000 : Nat.primeCounting' 89000 = 8619 :=
  step c88750
private theorem c89250 : Nat.primeCounting' 89250 = 8644 :=
  step c89000
private theorem c89500 : Nat.primeCounting' 89500 = 8665 :=
  step c89250
private theorem c89750 : Nat.primeCounting' 89750 = 8688 :=
  step c89500
private theorem c89836 : Nat.primeCounting' 89836 = 8698 :=
  step c89750
private theorem c90000 : Nat.primeCounting' 90000 = 8713 :=
  step c89836
private theorem c90250 : Nat.primeCounting' 90250 = 8741 :=
  step c90000
private theorem c90500 : Nat.primeCounting' 90500 = 8761 :=
  step c90250
private theorem c90750 : Nat.primeCounting' 90750 = 8782 :=
  step c90500
private theorem c91000 : Nat.primeCounting' 91000 = 8802 :=
  step c90750
private theorem c91250 : Nat.primeCounting' 91250 = 8825 :=
  step c91000
private theorem c91500 : Nat.primeCounting' 91500 = 8848 :=
  step c91250
private theorem c91750 : Nat.primeCounting' 91750 = 8864 :=
  step c91500
private theorem c92000 : Nat.primeCounting' 92000 = 8887 :=
  step c91750
private theorem c92250 : Nat.primeCounting' 92250 = 8910 :=
  step c92000
private theorem c92500 : Nat.primeCounting' 92500 = 8935 :=
  step c92250
private theorem c92750 : Nat.primeCounting' 92750 = 8959 :=
  step c92500
private theorem c93000 : Nat.primeCounting' 93000 = 8984 :=
  step c92750
private theorem c93250 : Nat.primeCounting' 93250 = 9005 :=
  step c93000
private theorem c93500 : Nat.primeCounting' 93500 = 9030 :=
  step c93250
private theorem c93750 : Nat.primeCounting' 93750 = 9047 :=
  step c93500
private theorem c94000 : Nat.primeCounting' 94000 = 9070 :=
  step c93750
private theorem c94250 : Nat.primeCounting' 94250 = 9089 :=
  step c94000
private theorem c94500 : Nat.primeCounting' 94500 = 9113 :=
  step c94250
private theorem c94750 : Nat.primeCounting' 94750 = 9135 :=
  step c94500
private theorem c95000 : Nat.primeCounting' 95000 = 9157 :=
  step c94750
private theorem c95250 : Nat.primeCounting' 95250 = 9182 :=
  step c95000
private theorem c95500 : Nat.primeCounting' 95500 = 9206 :=
  step c95250
private theorem c95750 : Nat.primeCounting' 95750 = 9229 :=
  step c95500
private theorem c96000 : Nat.primeCounting' 96000 = 9252 :=
  step c95750
private theorem c96250 : Nat.primeCounting' 96250 = 9271 :=
  step c96000
private theorem c96500 : Nat.primeCounting' 96500 = 9295 :=
  step c96250
private theorem c96750 : Nat.primeCounting' 96750 = 9313 :=
  step c96500
private theorem c97000 : Nat.primeCounting' 97000 = 9336 :=
  step c96750
private theorem c97250 : Nat.primeCounting' 97250 = 9356 :=
  step c97000
private theorem c97500 : Nat.primeCounting' 97500 = 9375 :=
  step c97250
private theorem c97726 : Nat.primeCounting' 97726 = 9394 :=
  step c97500
private theorem c97750 : Nat.primeCounting' 97750 = 9395 :=
  step c97726
private theorem c98000 : Nat.primeCounting' 98000 = 9418 :=
  step c97750
private theorem c98250 : Nat.primeCounting' 98250 = 9434 :=
  step c98000
private theorem c98500 : Nat.primeCounting' 98500 = 9459 :=
  step c98250
private theorem c98750 : Nat.primeCounting' 98750 = 9480 :=
  step c98500
private theorem c99000 : Nat.primeCounting' 99000 = 9505 :=
  step c98750
private theorem c99250 : Nat.primeCounting' 99250 = 9527 :=
  step c99000
private theorem c99500 : Nat.primeCounting' 99500 = 9547 :=
  step c99250
private theorem c99750 : Nat.primeCounting' 99750 = 9570 :=
  step c99500
private theorem c100000 : Nat.primeCounting' 100000 = 9592 :=
  step c99750
private theorem c100250 : Nat.primeCounting' 100250 = 9610 :=
  step c100000
private theorem c100500 : Nat.primeCounting' 100500 = 9632 :=
  step c100250
private theorem c100750 : Nat.primeCounting' 100750 = 9654 :=
  step c100500
private theorem c101000 : Nat.primeCounting' 101000 = 9673 :=
  step c100750
private theorem c101250 : Nat.primeCounting' 101250 = 9696 :=
  step c101000
private theorem c101500 : Nat.primeCounting' 101500 = 9719 :=
  step c101250
private theorem c101750 : Nat.primeCounting' 101750 = 9745 :=
  step c101500
private theorem c102000 : Nat.primeCounting' 102000 = 9766 :=
  step c101750
private theorem c102250 : Nat.primeCounting' 102250 = 9793 :=
  step c102000
private theorem c102500 : Nat.primeCounting' 102500 = 9814 :=
  step c102250
private theorem c102750 : Nat.primeCounting' 102750 = 9834 :=
  step c102500
private theorem c103000 : Nat.primeCounting' 103000 = 9853 :=
  step c102750
private theorem c103250 : Nat.primeCounting' 103250 = 9872 :=
  step c103000
private theorem c103500 : Nat.primeCounting' 103500 = 9890 :=
  step c103250
private theorem c103750 : Nat.primeCounting' 103750 = 9911 :=
  step c103500
private theorem c104000 : Nat.primeCounting' 104000 = 9933 :=
  step c103750
private theorem c104250 : Nat.primeCounting' 104250 = 9957 :=
  step c104000
private theorem c104500 : Nat.primeCounting' 104500 = 9976 :=
  step c104250
private theorem c104750 : Nat.primeCounting' 104750 = 10001 :=
  step c104500
private theorem c105000 : Nat.primeCounting' 105000 = 10024 :=
  step c104750
private theorem c105250 : Nat.primeCounting' 105250 = 10040 :=
  step c105000
private theorem c105500 : Nat.primeCounting' 105500 = 10064 :=
  step c105250
private theorem c105750 : Nat.primeCounting' 105750 = 10086 :=
  step c105500
private theorem c106000 : Nat.primeCounting' 106000 = 10106 :=
  step c105750
private theorem c106250 : Nat.primeCounting' 106250 = 10125 :=
  step c106000
private theorem c106500 : Nat.primeCounting' 106500 = 10151 :=
  step c106250
private theorem c106750 : Nat.primeCounting' 106750 = 10174 :=
  step c106500
private theorem c107000 : Nat.primeCounting' 107000 = 10198 :=
  step c106750
private theorem c107250 : Nat.primeCounting' 107250 = 10218 :=
  step c107000
private theorem c107500 : Nat.primeCounting' 107500 = 10234 :=
  step c107250
private theorem c107750 : Nat.primeCounting' 107750 = 10253 :=
  step c107500
private theorem c108000 : Nat.primeCounting' 108000 = 10274 :=
  step c107750
private theorem c108250 : Nat.primeCounting' 108250 = 10299 :=
  step c108000
private theorem c108500 : Nat.primeCounting' 108500 = 10319 :=
  step c108250
private theorem c108750 : Nat.primeCounting' 108750 = 10337 :=
  step c108500
private theorem c109000 : Nat.primeCounting' 109000 = 10365 :=
  step c108750
private theorem c109250 : Nat.primeCounting' 109250 = 10386 :=
  step c109000
private theorem c109500 : Nat.primeCounting' 109500 = 10409 :=
  step c109250
private theorem c109750 : Nat.primeCounting' 109750 = 10430 :=
  step c109500
private theorem c110000 : Nat.primeCounting' 110000 = 10453 :=
  step c109750
private theorem c110250 : Nat.primeCounting' 110250 = 10468 :=
  step c110000
private theorem c110500 : Nat.primeCounting' 110500 = 10487 :=
  step c110250
private theorem c110750 : Nat.primeCounting' 110750 = 10512 :=
  step c110500
private theorem c111000 : Nat.primeCounting' 111000 = 10536 :=
  step c110750
private theorem c111250 : Nat.primeCounting' 111250 = 10555 :=
  step c111000
private theorem c111500 : Nat.primeCounting' 111500 = 10576 :=
  step c111250
private theorem c111750 : Nat.primeCounting' 111750 = 10595 :=
  step c111500
private theorem c112000 : Nat.primeCounting' 112000 = 10620 :=
  step c111750
private theorem c112250 : Nat.primeCounting' 112250 = 10643 :=
  step c112000
private theorem c112500 : Nat.primeCounting' 112500 = 10662 :=
  step c112250
private theorem c112750 : Nat.primeCounting' 112750 = 10680 :=
  step c112500
private theorem c113000 : Nat.primeCounting' 113000 = 10701 :=
  step c112750
private theorem c113250 : Nat.primeCounting' 113250 = 10733 :=
  step c113000
private theorem c113500 : Nat.primeCounting' 113500 = 10750 :=
  step c113250
private theorem c113750 : Nat.primeCounting' 113750 = 10767 :=
  step c113500
private theorem c113827 : Nat.primeCounting' 113827 = 10775 :=
  step c113750
private theorem c114000 : Nat.primeCounting' 114000 = 10789 :=
  step c113827
private theorem c114250 : Nat.primeCounting' 114250 = 10811 :=
  step c114000
private theorem c114500 : Nat.primeCounting' 114500 = 10830 :=
  step c114250
private theorem c114750 : Nat.primeCounting' 114750 = 10851 :=
  step c114500
private theorem c115000 : Nat.primeCounting' 115000 = 10871 :=
  step c114750
private theorem c115250 : Nat.primeCounting' 115250 = 10893 :=
  step c115000
private theorem c115500 : Nat.primeCounting' 115500 = 10913 :=
  step c115250
private theorem c115750 : Nat.primeCounting' 115750 = 10933 :=
  step c115500
private theorem c116000 : Nat.primeCounting' 116000 = 10964 :=
  step c115750
private theorem c116250 : Nat.primeCounting' 116250 = 10983 :=
  step c116000
private theorem c116500 : Nat.primeCounting' 116500 = 11004 :=
  step c116250
private theorem c116750 : Nat.primeCounting' 116750 = 11023 :=
  step c116500
private theorem c117000 : Nat.primeCounting' 117000 = 11045 :=
  step c116750
private theorem c117250 : Nat.primeCounting' 117250 = 11066 :=
  step c117000
private theorem c117500 : Nat.primeCounting' 117500 = 11086 :=
  step c117250
private theorem c117750 : Nat.primeCounting' 117750 = 11108 :=
  step c117500
private theorem c118000 : Nat.primeCounting' 118000 = 11135 :=
  step c117750
private theorem c118250 : Nat.primeCounting' 118250 = 11154 :=
  step c118000
private theorem c118500 : Nat.primeCounting' 118500 = 11174 :=
  step c118250
private theorem c118750 : Nat.primeCounting' 118750 = 11194 :=
  step c118500
private theorem c119000 : Nat.primeCounting' 119000 = 11214 :=
  step c118750
private theorem c119250 : Nat.primeCounting' 119250 = 11237 :=
  step c119000
private theorem c119500 : Nat.primeCounting' 119500 = 11252 :=
  step c119250
private theorem c119750 : Nat.primeCounting' 119750 = 11277 :=
  step c119500
private theorem c120000 : Nat.primeCounting' 120000 = 11301 :=
  step c119750
private theorem c120250 : Nat.primeCounting' 120250 = 11323 :=
  step c120000
private theorem c120500 : Nat.primeCounting' 120500 = 11339 :=
  step c120250
private theorem c120750 : Nat.primeCounting' 120750 = 11364 :=
  step c120500
private theorem c121000 : Nat.primeCounting' 121000 = 11389 :=
  step c120750
private theorem c121250 : Nat.primeCounting' 121250 = 11408 :=
  step c121000
private theorem c121500 : Nat.primeCounting' 121500 = 11434 :=
  step c121250
private theorem c121750 : Nat.primeCounting' 121750 = 11457 :=
  step c121500
private theorem c122000 : Nat.primeCounting' 122000 = 11475 :=
  step c121750
private theorem c122250 : Nat.primeCounting' 122250 = 11499 :=
  step c122000
private theorem c122500 : Nat.primeCounting' 122500 = 11522 :=
  step c122250
private theorem c122750 : Nat.primeCounting' 122750 = 11542 :=
  step c122500
private theorem c123000 : Nat.primeCounting' 123000 = 11563 :=
  step c122750
private theorem c123250 : Nat.primeCounting' 123250 = 11583 :=
  step c123000
private theorem c123500 : Nat.primeCounting' 123500 = 11606 :=
  step c123250
private theorem c123750 : Nat.primeCounting' 123750 = 11630 :=
  step c123500
private theorem c124000 : Nat.primeCounting' 124000 = 11651 :=
  step c123750
private theorem c124250 : Nat.primeCounting' 124250 = 11671 :=
  step c124000
private theorem c124500 : Nat.primeCounting' 124500 = 11693 :=
  step c124250
private theorem c124750 : Nat.primeCounting' 124750 = 11712 :=
  step c124500
private theorem c125000 : Nat.primeCounting' 125000 = 11734 :=
  step c124750
private theorem c125250 : Nat.primeCounting' 125250 = 11756 :=
  step c125000
private theorem c125500 : Nat.primeCounting' 125500 = 11776 :=
  step c125250
private theorem c125750 : Nat.primeCounting' 125750 = 11800 :=
  step c125500
private theorem c126000 : Nat.primeCounting' 126000 = 11818 :=
  step c125750
private theorem c126250 : Nat.primeCounting' 126250 = 11843 :=
  step c126000
private theorem c126500 : Nat.primeCounting' 126500 = 11865 :=
  step c126250
private theorem c126750 : Nat.primeCounting' 126750 = 11884 :=
  step c126500
private theorem c127000 : Nat.primeCounting' 127000 = 11901 :=
  step c126750
private theorem c127250 : Nat.primeCounting' 127250 = 11920 :=
  step c127000
private theorem c127500 : Nat.primeCounting' 127500 = 11940 :=
  step c127250
private theorem c127750 : Nat.primeCounting' 127750 = 11968 :=
  step c127500
private theorem c128000 : Nat.primeCounting' 128000 = 11987 :=
  step c127750
private theorem c128250 : Nat.primeCounting' 128250 = 12006 :=
  step c128000
private theorem c128500 : Nat.primeCounting' 128500 = 12032 :=
  step c128250
private theorem c128750 : Nat.primeCounting' 128750 = 12053 :=
  step c128500
private theorem c129000 : Nat.primeCounting' 129000 = 12076 :=
  step c128750
private theorem c129250 : Nat.primeCounting' 129250 = 12097 :=
  step c129000
private theorem c129500 : Nat.primeCounting' 129500 = 12120 :=
  step c129250
private theorem c129750 : Nat.primeCounting' 129750 = 12142 :=
  step c129500
private theorem c130000 : Nat.primeCounting' 130000 = 12159 :=
  step c129750
private theorem c130250 : Nat.primeCounting' 130250 = 12180 :=
  step c130000
private theorem c130500 : Nat.primeCounting' 130500 = 12205 :=
  step c130250
private theorem c130750 : Nat.primeCounting' 130750 = 12227 :=
  step c130500
private theorem c131000 : Nat.primeCounting' 131000 = 12244 :=
  step c130750
private theorem c131250 : Nat.primeCounting' 131250 = 12263 :=
  step c131000
private theorem c131500 : Nat.primeCounting' 131500 = 12285 :=
  step c131250
private theorem c131750 : Nat.primeCounting' 131750 = 12306 :=
  step c131500
private theorem c132000 : Nat.primeCounting' 132000 = 12327 :=
  step c131750
private theorem c132250 : Nat.primeCounting' 132250 = 12346 :=
  step c132000
private theorem c132500 : Nat.primeCounting' 132500 = 12367 :=
  step c132250
private theorem c132750 : Nat.primeCounting' 132750 = 12393 :=
  step c132500
private theorem c133000 : Nat.primeCounting' 133000 = 12414 :=
  step c132750
private theorem c133250 : Nat.primeCounting' 133250 = 12434 :=
  step c133000
private theorem c133500 : Nat.primeCounting' 133500 = 12458 :=
  step c133250
private theorem c133750 : Nat.primeCounting' 133750 = 12478 :=
  step c133500
private theorem c134000 : Nat.primeCounting' 134000 = 12496 :=
  step c133750
private theorem c134250 : Nat.primeCounting' 134250 = 12517 :=
  step c134000
private theorem c134500 : Nat.primeCounting' 134500 = 12539 :=
  step c134250
private theorem c134750 : Nat.primeCounting' 134750 = 12557 :=
  step c134500
private theorem c135000 : Nat.primeCounting' 135000 = 12576 :=
  step c134750
private theorem c135250 : Nat.primeCounting' 135250 = 12597 :=
  step c135000
private theorem c135500 : Nat.primeCounting' 135500 = 12623 :=
  step c135250
private theorem c135750 : Nat.primeCounting' 135750 = 12648 :=
  step c135500
private theorem c136000 : Nat.primeCounting' 136000 = 12665 :=
  step c135750
private theorem c136250 : Nat.primeCounting' 136250 = 12686 :=
  step c136000
private theorem c136500 : Nat.primeCounting' 136500 = 12713 :=
  step c136250
private theorem c136750 : Nat.primeCounting' 136750 = 12737 :=
  step c136500
private theorem c137000 : Nat.primeCounting' 137000 = 12761 :=
  step c136750
private theorem c137250 : Nat.primeCounting' 137250 = 12779 :=
  step c137000
private theorem c137500 : Nat.primeCounting' 137500 = 12802 :=
  step c137250
private theorem c137750 : Nat.primeCounting' 137750 = 12821 :=
  step c137500
private theorem c138000 : Nat.primeCounting' 138000 = 12841 :=
  step c137750
private theorem c138250 : Nat.primeCounting' 138250 = 12863 :=
  step c138000
private theorem c138500 : Nat.primeCounting' 138500 = 12885 :=
  step c138250
private theorem c138750 : Nat.primeCounting' 138750 = 12907 :=
  step c138500
private theorem c139000 : Nat.primeCounting' 139000 = 12926 :=
  step c138750
private theorem c139250 : Nat.primeCounting' 139250 = 12941 :=
  step c139000
private theorem c139500 : Nat.primeCounting' 139500 = 12967 :=
  step c139250
private theorem c139750 : Nat.primeCounting' 139750 = 12988 :=
  step c139500
private theorem c140000 : Nat.primeCounting' 140000 = 13010 :=
  step c139750
private theorem c140250 : Nat.primeCounting' 140250 = 13029 :=
  step c140000
private theorem c140500 : Nat.primeCounting' 140500 = 13051 :=
  step c140250
private theorem c140750 : Nat.primeCounting' 140750 = 13075 :=
  step c140500
private theorem c141000 : Nat.primeCounting' 141000 = 13097 :=
  step c140750
private theorem c141250 : Nat.primeCounting' 141250 = 13117 :=
  step c141000
private theorem c141500 : Nat.primeCounting' 141500 = 13138 :=
  step c141250
private theorem c141750 : Nat.primeCounting' 141750 = 13162 :=
  step c141500
private theorem c142000 : Nat.primeCounting' 142000 = 13184 :=
  step c141750
private theorem c142250 : Nat.primeCounting' 142250 = 13208 :=
  step c142000
private theorem c142438 : Nat.primeCounting' 142438 = 13220 :=
  step c142250

private theorem block0 (n : ℕ) (hl : 6 ≤ n) (hu : n ≤ 30) :
    claim n := by
  interval_cases n
  · exact w 6 2 c13
  · exact w 7 1 c8
  · exact w 8 4 c33
  · exact w 9 1 c10
  · exact w 10 7 c71
  · exact w 11 5 c56
  · exact w 12 1 c13
  · exact w 13 1 c14
  · exact w 14 2 c29
  · exact w 15 3 c46
  · exact w 16 2 c33
  · exact w 17 7 c120
  · exact w 18 2 c37
  · exact w 19 3 c58
  · exact w 20 8 c161
  · exact w 21 1 c22
  · exact w 22 5 c111
  · exact w 23 11 c254
  · exact w 24 9 c217
  · exact w 25 15 c376
  · exact w 26 2 c53
  · exact w 27 3 c82
  · exact w 28 1 c29
  · exact w 29 5 c146
  · exact w 30 13 c391

private theorem block1 (n : ℕ) (hl : 31 ≤ n) (hu : n ≤ 55) :
    claim n := by
  interval_cases n
  · exact w 31 5 c156
  · exact w 32 1 c33
  · exact w 33 7 c232
  · exact w 34 12 c409
  · exact w 35 2 c71
  · exact w 36 1 c37
  · exact w 37 5 c186
  · exact w 38 2 c77
  · exact w 39 5 c196
  · exact w 40 4 c161
  · exact w 41 5 c206
  · exact w 42 2 c85
  · exact w 43 2 c87
  · exact w 44 13 c573
  · exact w 45 1 c46
  · exact w 46 12 c553
  · exact w 47 21 c988
  · exact w 48 6 c289
  · exact w 49 3 c148
  · exact w 50 12 c601
  · exact w 51 8 c409
  · exact w 52 1 c53
  · exact w 53 12 c637
  · exact w 54 3 c163
  · exact w 55 1 c56

private theorem block2 (n : ℕ) (hl : 56 ≤ n) (hu : n ≤ 80) :
    claim n := by
  interval_cases n
  · exact w 56 13 c729
  · exact w 57 1 c58
  · exact w 58 12 c697
  · exact w 59 8 c473
  · exact w 60 10 c601
  · exact w 61 1 c62
  · exact w 62 5 c311
  · exact w 63 22 c1387
  · exact w 64 13 c833
  · exact w 65 1 c66
  · exact w 66 21 c1387
  · exact w 67 13 c872
  · exact w 68 6 c409
  · exact w 69 8 c553
  · exact w 70 1 c71
  · exact w 71 32 c2273
  · exact w 72 3 c217
  · exact w 73 4 c293
  · exact w 74 3 c223
  · exact w 75 5 c376
  · exact w 76 1 c77
  · exact w 77 3 c232
  · exact w 78 5 c391
  · exact w 79 1 c80
  · exact w 80 2 c161

private theorem block3 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 105) :
    claim n := by
  interval_cases n
  · exact w 81 1 c82
  · exact w 82 18 c1477
  · exact w 83 11 c914
  · exact w 84 1 c85
  · exact w 85 6 c511
  · exact w 86 1 c87
  · exact w 87 8 c697
  · exact w 88 10 c881
  · exact w 89 1 c90
  · exact w 90 15 c1351
  · exact w 91 3 c274
  · exact w 92 6 c553
  · exact w 93 7 c652
  · exact w 94 24 c2257
  · exact w 95 35 c3326
  · exact w 96 3 c289
  · exact w 97 5 c486
  · exact w 98 32 c3137
  · exact w 99 3 c298
  · exact w 100 6 c601
  · exact w 101 1 c102
  · exact w 102 4 c409
  · exact w 103 8 c825
  · exact w 104 1 c105
  · exact w 105 13 c1366

private theorem block4 (n : ℕ) (hl : 106 ≤ n) (hu : n ≤ 130) :
    claim n := by
  interval_cases n
  · exact w 106 6 c637
  · exact w 107 7 c750
  · exact w 108 2 c217
  · exact w 109 6 c655
  · exact w 110 1 c111
  · exact w 111 2 c223
  · exact w 112 10 c1121
  · exact w 113 7 c792
  · exact w 114 2 c229
  · exact w 115 13 c1496
  · exact w 116 6 c697
  · exact w 117 3 c352
  · exact w 118 4 c473
  · exact w 119 1 c120
  · exact w 120 5 c601
  · exact w 121 1 c122
  · exact w 122 11 c1343
  · exact w 123 5 c616
  · exact w 124 15 c1861
  · exact w 125 3 c376
  · exact w 126 11 c1387
  · exact w 127 14 c1779
  · exact w 128 10 c1281
  · exact w 129 2 c259
  · exact w 130 3 c391

private theorem block5 (n : ℕ) (hl : 131 ≤ n) (hu : n ≤ 155) :
    claim n := by
  interval_cases n
  · exact w 131 1 c132
  · exact w 132 14 c1849
  · exact w 133 4 c533
  · exact w 134 7 c939
  · exact w 135 1 c136
  · exact w 136 3 c409
  · exact w 137 3 c412
  · exact w 138 4 c553
  · exact w 139 1 c140
  · exact w 140 8 c1121
  · exact w 141 7 c988
  · exact w 142 16 c2273
  · exact w 143 2 c287
  · exact w 144 2 c289
  · exact w 145 1 c146
  · exact w 146 2 c293
  · exact w 147 1 c148
  · exact w 148 9 c1333
  · exact w 149 5 c746
  · exact w 150 4 c601
  · exact w 151 40 c6041
  · exact w 152 4 c609
  · exact w 153 3 c460
  · exact w 154 9 c1387
  · exact w 155 1 c156

private theorem block6 (n : ℕ) (hl : 156 ≤ n) (hu : n ≤ 180) :
    claim n := by
  interval_cases n
  · exact w 156 8 c1249
  · exact w 157 2 c315
  · exact w 158 6 c949
  · exact w 159 4 c637
  · exact w 160 1 c161
  · exact w 161 4 c645
  · exact w 162 1 c163
  · exact w 163 9 c1468
  · exact w 164 9 c1477
  · exact w 165 25 c4126
  · exact w 166 6 c997
  · exact w 167 2 c335
  · exact w 168 11 c1849
  · exact w 169 5 c846
  · exact w 170 3 c511
  · exact w 171 18 c3079
  · exact w 172 1 c173
  · exact w 173 10 c1731
  · exact w 174 4 c697
  · exact w 175 9 c1576
  · exact w 176 5 c881
  · exact w 177 33 c5842
  · exact w 178 4 c713
  · exact w 179 5 c896
  · exact w 180 18 c3241

private theorem block7 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 205) :
    claim n := by
  interval_cases n
  · exact w 181 1 c182
  · exact w 182 4 c729
  · exact w 183 10 c1831
  · exact w 184 3 c553
  · exact w 185 1 c186
  · exact w 186 10 c1861
  · exact w 187 1 c188
  · exact w 188 12 c2257
  · exact w 189 19 c3592
  · exact w 190 46 c8741
  · exact w 191 2 c383
  · exact w 192 9 c1729
  · exact w 193 8 c1545
  · exact w 194 9 c1747
  · exact w 195 1 c196
  · exact w 196 16 c3137
  · exact w 197 5 c986
  · exact w 198 7 c1387
  · exact w 199 9 c1792
  · exact w 200 3 c601
  · exact w 201 8 c1609
  · exact w 202 4 c809
  · exact w 203 4 c813
  · exact w 204 2 c409
  · exact w 205 1 c206

private theorem block8 (n : ℕ) (hl : 206 ≤ n) (hu : n ≤ 230) :
    claim n := by
  interval_cases n
  · exact w 206 4 c825
  · exact w 207 12 c2485
  · exact w 208 4 c833
  · exact w 209 26 c5435
  · exact w 210 10 c2101
  · exact w 211 6 c1267
  · exact w 212 3 c637
  · exact w 213 17 c3622
  · exact w 214 8 c1713
  · exact w 215 4 c861
  · exact w 216 1 c217
  · exact w 217 3 c652
  · exact w 218 3 c655
  · exact w 219 23 c5038
  · exact w 220 4 c881
  · exact w 221 10 c2211
  · exact w 222 1 c223
  · exact w 223 1 c224
  · exact w 224 5 c1121
  · exact w 225 3 c676
  · exact w 226 5 c1131
  · exact w 227 2 c455
  · exact w 228 1 c229
  · exact w 229 3 c688
  · exact w 230 21 c4831

private theorem block9 (n : ℕ) (hl : 231 ≤ n) (hu : n ≤ 255) :
    claim n := by
  interval_cases n
  · exact w 231 1 c232
  · exact w 232 3 c697
  · exact w 233 6 c1399
  · exact w 234 9 c2107
  · exact w 235 29 c6816
  · exact w 236 2 c473
  · exact w 237 4 c949
  · exact w 238 16 c3809
  · exact w 239 2 c479
  · exact w 240 8 c1921
  · exact w 241 8 c1929
  · exact w 242 22 c5325
  · exact w 243 8 c1945
  · exact w 244 10 c2441
  · exact w 245 16 c3921
  · exact w 246 6 c1477
  · exact w 247 12 c2965
  · exact w 248 16 c3969
  · exact w 249 4 c997
  · exact w 250 14 c3501
  · exact w 251 5 c1256
  · exact w 252 19 c4789
  · exact w 253 1 c254
  · exact w 254 7 c1779
  · exact w 255 2 c511

private theorem block10 (n : ℕ) (hl : 256 ≤ n) (hu : n ≤ 280) :
    claim n := by
  interval_cases n
  · exact w 256 5 c1281
  · exact w 257 3 c772
  · exact w 258 1 c259
  · exact w 259 14 c3627
  · exact w 260 2 c521
  · exact w 261 17 c4438
  · exact w 262 1 c263
  · exact w 263 4 c1053
  · exact w 264 7 c1849
  · exact w 265 4 c1061
  · exact w 266 2 c533
  · exact w 267 14 c3739
  · exact w 268 6 c1609
  · exact w 269 14 c3767
  · exact w 270 5 c1351
  · exact w 271 18 c4879
  · exact w 272 14 c3809
  · exact w 273 1 c274
  · exact w 274 4 c1097
  · exact w 275 15 c4126
  · exact w 276 2 c553
  · exact w 277 29 c8034
  · exact w 278 1 c279
  · exact w 279 9 c2512
  · exact w 280 4 c1121

private theorem block11 (n : ℕ) (hl : 281 ≤ n) (hu : n ≤ 305) :
    claim n := by
  interval_cases n
  · exact w 281 5 c1406
  · exact w 282 8 c2257
  · exact w 283 4 c1133
  · exact w 284 8 c2273
  · exact w 285 37 c10546
  · exact w 286 1 c287
  · exact w 287 27 c7750
  · exact w 288 1 c289
  · exact w 289 14 c4047
  · exact w 290 10 c2901
  · exact w 291 6 c1747
  · exact w 292 1 c293
  · exact w 293 5 c1466
  · exact w 294 11 c3235
  · exact w 295 4 c1181
  · exact w 296 12 c3553
  · exact w 297 1 c298
  · exact w 298 15 c4471
  · exact w 299 3 c898
  · exact w 300 2 c601
  · exact w 301 17 c5118
  · exact w 302 20 c6041
  · exact w 303 4 c1213
  · exact w 304 2 c609
  · exact w 305 1 c306

private theorem block12 (n : ℕ) (hl : 306 ≤ n) (hu : n ≤ 330) :
    claim n := by
  interval_cases n
  · exact w 306 19 c5815
  · exact w 307 5 c1536
  · exact w 308 6 c1849
  · exact w 309 6 c1855
  · exact w 310 1 c311
  · exact w 311 3 c934
  · exact w 312 4 c1249
  · exact w 313 5 c1566
  · exact w 314 1 c315
  · exact w 315 5 c1576
  · exact w 316 3 c949
  · exact w 317 1 c318
  · exact w 318 2 c637
  · exact w 319 4 c1277
  · exact w 320 4 c1281
  · exact w 321 9 c2890
  · exact w 322 2 c645
  · exact w 323 1 c324
  · exact w 324 6 c1945
  · exact w 325 4 c1301
  · exact w 326 7 c2283
  · exact w 327 2 c655
  · exact w 328 19 c6233
  · exact w 329 3 c988
  · exact w 330 29 c9571

private theorem block13 (n : ℕ) (hl : 331 ≤ n) (hu : n ≤ 355) :
    claim n := by
  interval_cases n
  · exact w 331 26 c8607
  · exact w 332 3 c997
  · exact w 333 2 c667
  · exact w 334 1 c335
  · exact w 335 14 c4691
  · exact w 336 10 c3361
  · exact w 337 9 c3034
  · exact w 338 16 c5409
  · exact w 339 3 c1018
  · exact w 340 18 c6121
  · exact w 341 1 c342
  · exact w 342 9 c3079
  · exact w 343 3 c1030
  · exact w 344 5 c1721
  · exact w 345 9 c3106
  · exact w 346 5 c1731
  · exact w 347 4 c1389
  · exact w 348 2 c697
  · exact w 349 1 c350
  · exact w 350 6 c2101
  · exact w 351 1 c352
  · exact w 352 19 c6689
  · exact w 353 5 c1766
  · exact w 354 17 c6019
  · exact w 355 16 c5681

private theorem block14 (n : ℕ) (hl : 356 ≤ n) (hu : n ≤ 380) :
    claim n := by
  interval_cases n
  · exact w 356 2 c713
  · exact w 357 37 c13210
  · exact w 358 16 c5729
  · exact w 359 1 c360
  · exact w 360 9 c3241
  · exact w 361 1 c362
  · exact w 362 5 c1811
  · exact w 363 26 c9439
  · exact w 364 2 c729
  · exact w 365 2 c731
  · exact w 366 5 c1831
  · exact w 367 8 c2937
  · exact w 368 3 c1105
  · exact w 369 4 c1477
  · exact w 370 1 c371
  · exact w 371 6 c2227
  · exact w 372 5 c1861
  · exact w 373 8 c2985
  · exact w 374 29 c10847
  · exact w 375 1 c376
  · exact w 376 6 c2257
  · exact w 377 2 c755
  · exact w 378 21 c7939
  · exact w 379 23 c8718
  · exact w 380 23 c8741

private theorem block15 (n : ℕ) (hl : 381 ≤ n) (hu : n ≤ 405) :
    claim n := by
  interval_cases n
  · exact w 381 10 c3811
  · exact w 382 1 c383
  · exact w 383 11 c4214
  · exact w 384 5 c1921
  · exact w 385 1 c386
  · exact w 386 4 c1545
  · exact w 387 1 c388
  · exact w 388 48 c18625
  · exact w 389 4 c1557
  · exact w 390 1 c391
  · exact w 391 2 c783
  · exact w 392 8 c3137
  · exact w 393 12 c4717
  · exact w 394 5 c1971
  · exact w 395 5 c1976
  · exact w 396 35 c13861
  · exact w 397 9 c3574
  · exact w 398 12 c4777
  · exact w 399 2 c799
  · exact w 400 11 c4401
  · exact w 401 2 c803
  · exact w 402 4 c1609
  · exact w 403 6 c2419
  · exact w 404 2 c809
  · exact w 405 8 c3241

private theorem block16 (n : ℕ) (hl : 406 ≤ n) (hu : n ≤ 430) :
    claim n := by
  interval_cases n
  · exact w 406 2 c813
  · exact w 407 21 c8548
  · exact w 408 1 c409
  · exact w 409 3 c1228
  · exact w 410 22 c9021
  · exact w 411 1 c412
  · exact w 412 2 c825
  · exact w 413 40 c16521
  · exact w 414 6 c2485
  · exact w 415 6 c2491
  · exact w 416 2 c833
  · exact w 417 5 c2086
  · exact w 418 13 c5435
  · exact w 419 2 c839
  · exact w 420 5 c2101
  · exact w 421 1 c422
  · exact w 422 3 c1267
  · exact w 423 16 c6769
  · exact w 424 20 c8481
  · exact w 425 33 c14026
  · exact w 426 17 c7243
  · exact w 427 1 c428
  · exact w 428 4 c1713
  · exact w 429 22 c9439
  · exact w 430 2 c861

private theorem block17 (n : ℕ) (hl : 431 ≤ n) (hu : n ≤ 455) :
    claim n := by
  interval_cases n
  · exact w 431 4 c1725
  · exact w 432 4 c1729
  · exact w 433 26 c11259
  · exact w 434 10 c4341
  · exact w 435 8 c3481
  · exact w 436 11 c4797
  · exact w 437 1 c438
  · exact w 438 12 c5257
  · exact w 439 3 c1318
  · exact w 440 2 c881
  · exact w 441 11 c4852
  · exact w 442 5 c2211
  · exact w 443 2 c887
  · exact w 444 3 c1333
  · exact w 445 23 c10236
  · exact w 446 19 c8475
  · exact w 447 10 c4471
  · exact w 448 7 c3137
  · exact w 449 5 c2246
  · exact w 450 3 c1351
  · exact w 451 4 c1805
  · exact w 452 4 c1809
  · exact w 453 21 c9514
  · exact w 454 1 c455
  · exact w 455 3 c1366

private theorem block18 (n : ℕ) (hl : 456 ≤ n) (hu : n ≤ 480) :
    claim n := by
  interval_cases n
  · exact w 456 32 c14593
  · exact w 457 9 c4114
  · exact w 458 7 c3207
  · exact w 459 1 c460
  · exact w 460 11 c5061
  · exact w 461 5 c2306
  · exact w 462 3 c1387
  · exact w 463 5 c2316
  · exact w 464 3 c1393
  · exact w 465 4 c1861
  · exact w 466 3 c1399
  · exact w 467 4 c1869
  · exact w 468 6 c2809
  · exact w 469 2 c939
  · exact w 470 21 c9871
  · exact w 471 19 c8950
  · exact w 472 1 c473
  · exact w 473 14 c6623
  · exact w 474 2 c949
  · exact w 475 7 c3326
  · exact w 476 8 c3809
  · exact w 477 3 c1432
  · exact w 478 1 c479
  · exact w 479 1 c480
  · exact w 480 4 c1921

private theorem block19 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 505) :
    claim n := by
  interval_cases n
  · exact w 481 12 c5773
  · exact w 482 4 c1929
  · exact w 483 10 c4831
  · exact w 484 11 c5325
  · exact w 485 1 c486
  · exact w 486 4 c1945
  · exact w 487 3 c1462
  · exact w 488 5 c2441
  · exact w 489 3 c1468
  · exact w 490 8 c3921
  · exact w 491 11 c5402
  · exact w 492 3 c1477
  · exact w 493 1 c494
  · exact w 494 6 c2965
  · exact w 495 28 c13861
  · exact w 496 8 c3969
  · exact w 497 19 c9444
  · exact w 498 2 c997
  · exact w 499 4 c1997
  · exact w 500 7 c3501
  · exact w 501 8 c4009
  · exact w 502 13 c6527
  · exact w 503 1 c504
  · exact w 504 20 c10081
  · exact w 505 1 c506

private theorem block20 (n : ℕ) (hl : 506 ≤ n) (hu : n ≤ 530) :
    claim n := by
  interval_cases n
  · exact w 506 2 c1013
  · exact w 507 40 c20281
  · exact w 508 13 c6605
  · exact w 509 5 c2546
  · exact w 510 1 c511
  · exact w 511 11 c5622
  · exact w 512 4 c2049
  · exact w 513 6 c3079
  · exact w 514 12 c6169
  · exact w 515 25 c12876
  · exact w 516 1 c517
  · exact w 517 18 c9307
  · exact w 518 7 c3627
  · exact w 519 6 c3115
  · exact w 520 1 c521
  · exact w 521 1 c522
  · exact w 522 16 c8353
  · exact w 523 23 c12030
  · exact w 524 2 c1049
  · exact w 525 3 c1576
  · exact w 526 2 c1053
  · exact w 527 2 c1055
  · exact w 528 7 c3697
  · exact w 529 6 c3175
  · exact w 530 2 c1061

private theorem block21 (n : ℕ) (hl : 531 ≤ n) (hu : n ≤ 555) :
    claim n := by
  interval_cases n
  · exact w 531 11 c5842
  · exact w 532 1 c533
  · exact w 533 12 c6397
  · exact w 534 7 c3739
  · exact w 535 17 c9096
  · exact w 536 3 c1609
  · exact w 537 9 c4834
  · exact w 538 7 c3767
  · exact w 539 6 c3235
  · exact w 540 6 c3241
  · exact w 541 1 c542
  · exact w 542 9 c4879
  · exact w 543 1 c544
  · exact w 544 7 c3809
  · exact w 545 33 c17986
  · exact w 546 25 c13651
  · exact w 547 2 c1095
  · exact w 548 2 c1097
  · exact w 549 17 c9334
  · exact w 550 8 c4401
  · exact w 551 27 c14878
  · exact w 552 1 c553
  · exact w 553 2 c1107
  · exact w 554 21 c11635
  · exact w 555 7 c3886

private theorem block22 (n : ℕ) (hl : 556 ≤ n) (hu : n ≤ 580) :
    claim n := by
  interval_cases n
  · exact w 556 22 c12233
  · exact w 557 1 c558
  · exact w 558 12 c6697
  · exact w 559 1 c560
  · exact w 560 2 c1121
  · exact w 561 19 c10660
  · exact w 562 3 c1687
  · exact w 563 11 c6194
  · exact w 564 4 c2257
  · exact w 565 2 c1131
  · exact w 566 2 c1133
  · exact w 567 14 c7939
  · exact w 568 4 c2273
  · exact w 569 1 c570
  · exact w 570 38 c21661
  · exact w 571 7 c3998
  · exact w 572 1 c573
  · exact w 573 6 c3439
  · exact w 574 25 c14351
  · exact w 575 23 c13226
  · exact w 576 3 c1729
  · exact w 577 1 c578
  · exact w 578 7 c4047
  · exact w 579 5 c2896
  · exact w 580 5 c2901

private theorem block23 (n : ℕ) (hl : 581 ≤ n) (hu : n ≤ 605) :
    claim n := by
  interval_cases n
  · exact w 581 9 c5230
  · exact w 582 3 c1747
  · exact w 583 7 c4082
  · exact w 584 8 c4673
  · exact w 585 1 c586
  · exact w 586 20 c11721
  · exact w 587 2 c1175
  · exact w 588 33 c19405
  · exact w 589 8 c4713
  · exact w 590 2 c1181
  · exact w 591 39 c23050
  · exact w 592 6 c3553
  · exact w 593 1 c594
  · exact w 594 27 c16039
  · exact w 595 19 c11306
  · exact w 596 28 c16689
  · exact w 597 3 c1792
  · exact w 598 9 c5383
  · exact w 599 9 c5392
  · exact w 600 1 c601
  · exact w 601 2 c1203
  · exact w 602 9 c5419
  · exact w 603 7 c4222
  · exact w 604 10 c6041
  · exact w 605 27 c16336

private theorem block24 (n : ℕ) (hl : 606 ≤ n) (hu : n ≤ 630) :
    claim n := by
  interval_cases n
  · exact w 606 2 c1213
  · exact w 607 5 c3036
  · exact w 608 1 c609
  · exact w 609 15 c9136
  · exact w 610 3 c1831
  · exact w 611 6 c3667
  · exact w 612 10 c6121
  · exact w 613 12 c7357
  · exact w 614 4 c2457
  · exact w 615 1 c616
  · exact w 616 3 c1849
  · exact w 617 4 c2469
  · exact w 618 3 c1855
  · exact w 619 1 c620
  · exact w 620 3 c1861
  · exact w 621 4 c2485
  · exact w 622 2 c1245
  · exact w 623 6 c3739
  · exact w 624 2 c1249
  · exact w 625 1 c626
  · exact w 626 9 c5635
  · exact w 627 14 c8779
  · exact w 628 14 c8793
  · exact w 629 1 c630
  · exact w 630 16 c10081

private theorem block25 (n : ℕ) (hl : 631 ≤ n) (hu : n ≤ 655) :
    claim n := by
  interval_cases n
  · exact w 631 28 c17669
  · exact w 632 4 c2529
  · exact w 633 2 c1267
  · exact w 634 8 c5073
  · exact w 635 6 c3811
  · exact w 636 1 c637
  · exact w 637 3 c1912
  · exact w 638 2 c1277
  · exact w 639 11 c7030
  · exact w 640 2 c1281
  · exact w 641 1 c642
  · exact w 642 8 c5137
  · exact w 643 16 c10289
  · exact w 644 1 c645
  · exact w 645 2 c1291
  · exact w 646 9 c5815
  · exact w 647 10 c6471
  · exact w 648 3 c1945
  · exact w 649 9 c5842
  · exact w 650 2 c1301
  · exact w 651 1 c652
  · exact w 652 14 c9129
  · exact w 653 15 c9796
  · exact w 654 1 c655
  · exact w 655 24 c15721

private theorem block26 (n : ℕ) (hl : 656 ≤ n) (hu : n ≤ 680) :
    claim n := by
  interval_cases n
  · exact w 656 16 c10497
  · exact w 657 8 c5257
  · exact w 658 12 c7897
  · exact w 659 14 c9227
  · exact w 660 17 c11221
  · exact w 661 5 c3306
  · exact w 662 13 c8607
  · exact w 663 8 c5305
  · exact w 664 17 c11289
  · exact w 665 5 c3326
  · exact w 666 1 c667
  · exact w 667 10 c6671
  · exact w 668 2 c1337
  · exact w 669 3 c2008
  · exact w 670 7 c4691
  · exact w 671 2 c1343
  · exact w 672 5 c3361
  · exact w 673 4 c2693
  · exact w 674 15 c10111
  · exact w 675 1 c676
  · exact w 676 8 c5409
  · exact w 677 2 c1355
  · exact w 678 39 c26443
  · exact w 679 7 c4754
  · exact w 680 9 c6121

private theorem block27 (n : ℕ) (hl : 681 ≤ n) (hu : n ≤ 705) :
    claim n := by
  interval_cases n
  · exact w 681 4 c2725
  · exact w 682 5 c3411
  · exact w 683 17 c11612
  · exact w 684 7 c4789
  · exact w 685 1 c686
  · exact w 686 7 c4803
  · exact w 687 1 c688
  · exact w 688 17 c11697
  · exact w 689 6 c4135
  · exact w 690 7 c4831
  · exact w 691 13 c8984
  · exact w 692 5 c3461
  · exact w 693 2 c1387
  · exact w 694 2 c1389
  · exact w 695 3 c2086
  · exact w 696 1 c697
  · exact w 697 24 c16729
  · exact w 698 1 c699
  · exact w 699 2 c1399
  · exact w 700 3 c2101
  · exact w 701 1 c702
  · exact w 702 3 c2107
  · exact w 703 1 c704
  · exact w 704 14 c9857
  · exact w 705 13 c9166

private theorem block28 (n : ℕ) (hl : 706 ≤ n) (hu : n ≤ 730) :
    claim n := by
  interval_cases n
  · exact w 706 3 c2119
  · exact w 707 2 c1415
  · exact w 708 16 c11329
  · exact w 709 9 c6382
  · exact w 710 8 c5681
  · exact w 711 4 c2845
  · exact w 712 1 c713
  · exact w 713 41 c29234
  · exact w 714 22 c15709
  · exact w 715 8 c5721
  · exact w 716 8 c5729
  · exact w 717 19 c13624
  · exact w 718 2 c1437
  · exact w 719 23 c16538
  · exact w 720 14 c10081
  · exact w 721 4 c2885
  · exact w 722 18 c12997
  · exact w 723 9 c6508
  · exact w 724 6 c4345
  · exact w 725 1 c726
  · exact w 726 13 c9439
  · exact w 727 6 c4363
  · exact w 728 1 c729
  · exact w 729 10 c7291
  · exact w 730 1 c731

private theorem block29 (n : ℕ) (hl : 731 ≤ n) (hu : n ≤ 755) :
    claim n := by
  interval_cases n
  · exact w 731 7 c5118
  · exact w 732 21 c15373
  · exact w 733 1 c734
  · exact w 734 4 c2937
  · exact w 735 22 c16171
  · exact w 736 10 c7361
  · exact w 737 6 c4423
  · exact w 738 2 c1477
  · exact w 739 8 c5913
  · exact w 740 28 c20721
  · exact w 741 4 c2965
  · exact w 742 3 c2227
  · exact w 743 2 c1487
  · exact w 744 9 c6697
  · exact w 745 1 c746
  · exact w 746 4 c2985
  · exact w 747 7 c5230
  · exact w 748 15 c11221
  · exact w 749 1 c750
  · exact w 750 39 c29251
  · exact w 751 2 c1503
  · exact w 752 3 c2257
  · exact w 753 17 c12802
  · exact w 754 1 c755
  · exact w 755 8 c6041

private theorem block30 (n : ℕ) (hl : 756 ≤ n) (hu : n ≤ 780) :
    claim n := by
  interval_cases n
  · exact w 756 23 c17389
  · exact w 757 11 c8328
  · exact w 758 13 c9855
  · exact w 759 6 c4555
  · exact w 760 26 c19761
  · exact w 761 11 c8372
  · exact w 762 5 c3811
  · exact w 763 6 c4579
  · exact w 764 5 c3821
  · exact w 765 8 c6121
  · exact w 766 11 c8427
  · exact w 767 15 c11506
  · exact w 768 4 c3073
  · exact w 769 6 c4615
  · exact w 770 10 c7701
  · exact w 771 1 c772
  · exact w 772 2 c1545
  · exact w 773 2 c1547
  · exact w 774 1 c775
  · exact w 775 11 c8526
  · exact w 776 24 c18625
  · exact w 777 5 c3886
  · exact w 778 2 c1557
  · exact w 779 4 c3117
  · exact w 780 23 c17941

private theorem block31 (n : ℕ) (hl : 781 ≤ n) (hu : n ≤ 805) :
    claim n := by
  interval_cases n
  · exact w 781 9 c7030
  · exact w 782 1 c783
  · exact w 783 17 c13312
  · exact w 784 4 c3137
  · exact w 785 19 c14916
  · exact w 786 6 c4717
  · exact w 787 3 c2362
  · exact w 788 17 c13397
  · exact w 789 10 c7891
  · exact w 790 16 c12641
  · exact w 791 1 c792
  · exact w 792 38 c30097
  · exact w 793 3 c2380
  · exact w 794 5 c3971
  · exact w 795 7 c5566
  · exact w 796 6 c4777
  · exact w 797 8 c6377
  · exact w 798 1 c799
  · exact w 799 3 c2398
  · exact w 800 10 c8001
  · exact w 801 57 c45658
  · exact w 802 1 c803
  · exact w 803 7 c5622
  · exact w 804 2 c1609
  · exact w 805 6 c4831

private theorem block32 (n : ℕ) (hl : 806 ≤ n) (hu : n ≤ 830) :
    claim n := by
  interval_cases n
  · exact w 806 3 c2419
  · exact w 807 9 c7264
  · exact w 808 1 c809
  · exact w 809 2 c1619
  · exact w 810 4 c3241
  · exact w 811 2 c1623
  · exact w 812 1 c813
  · exact w 813 6 c4879
  · exact w 814 11 c8955
  · exact w 815 10 c8151
  · exact w 816 35 c28561
  · exact w 817 11 c8988
  · exact w 818 6 c4909
  · exact w 819 17 c13924
  · exact w 820 11 c9021
  · exact w 821 2 c1643
  · exact w 822 18 c14797
  · exact w 823 14 c11523
  · exact w 824 1 c825
  · exact w 825 5 c4126
  · exact w 826 20 c16521
  · exact w 827 1 c828
  · exact w 828 3 c2485
  · exact w 829 8 c6633
  · exact w 830 3 c2491

private theorem block33 (n : ℕ) (hl : 831 ≤ n) (hu : n ≤ 855) :
    claim n := by
  interval_cases n
  · exact w 831 14 c11635
  · exact w 832 1 c833
  · exact w 833 8 c6665
  · exact w 834 16 c13345
  · exact w 835 2 c1671
  · exact w 836 8 c6689
  · exact w 837 3 c2512
  · exact w 838 1 c839
  · exact w 839 25 c20976
  · exact w 840 4 c3361
  · exact w 841 10 c8411
  · exact w 842 23 c19367
  · exact w 843 2 c1687
  · exact w 844 2 c1689
  · exact w 845 1 c846
  · exact w 846 8 c6769
  · exact w 847 13 c11012
  · exact w 848 10 c8481
  · exact w 849 14 c11887
  · exact w 850 23 c19551
  · exact w 851 1 c852
  · exact w 852 11 c9373
  · exact w 853 13 c11090
  · exact w 854 16 c13665
  · exact w 855 40 c34201

private theorem block34 (n : ℕ) (hl : 856 ≤ n) (hu : n ≤ 880) :
    claim n := by
  interval_cases n
  · exact w 856 2 c1713
  · exact w 857 6 c5143
  · exact w 858 11 c9439
  · exact w 859 4 c3437
  · exact w 860 1 c861
  · exact w 861 9 c7750
  · exact w 862 2 c1725
  · exact w 863 1 c864
  · exact w 864 2 c1729
  · exact w 865 2 c1731
  · exact w 866 13 c11259
  · exact w 867 10 c8671
  · exact w 868 5 c4341
  · exact w 869 1 c870
  · exact w 870 4 c3481
  · exact w 871 1 c872
  · exact w 872 6 c5233
  · exact w 873 2 c1747
  · exact w 874 10 c8741
  · exact w 875 4 c3501
  · exact w 876 6 c5257
  · exact w 877 2 c1755
  · exact w 878 2 c1757
  · exact w 879 3 c2638
  · exact w 880 1 c881

private theorem block35 (n : ℕ) (hl : 881 ≤ n) (hu : n ≤ 905) :
    claim n := by
  interval_cases n
  · exact w 881 1 c882
  · exact w 882 9 c7939
  · exact w 883 10 c8831
  · exact w 884 6 c5305
  · exact w 885 9 c7966
  · exact w 886 1 c887
  · exact w 887 19 c16854
  · exact w 888 4 c3553
  · exact w 889 2 c1779
  · exact w 890 88 c78321
  · exact w 891 9 c8020
  · exact w 892 18 c16057
  · exact w 893 3 c2680
  · exact w 894 5 c4471
  · exact w 895 1 c896
  · exact w 896 5 c4481
  · exact w 897 1 c898
  · exact w 898 5 c4491
  · exact w 899 3 c2698
  · exact w 900 38 c34201
  · exact w 901 2 c1803
  · exact w 902 2 c1805
  · exact w 903 6 c5419
  · exact w 904 2 c1809
  · exact w 905 2 c1811

private theorem block36 (n : ℕ) (hl : 906 ≤ n) (hu : n ≤ 930) :
    claim n := by
  interval_cases n
  · exact w 906 21 c19027
  · exact w 907 9 c8164
  · exact w 908 1 c909
  · exact w 909 39 c35452
  · exact w 910 5 c4551
  · exact w 911 9 c8200
  · exact w 912 16 c14593
  · exact w 913 1 c914
  · exact w 914 5 c4571
  · exact w 915 2 c1831
  · exact w 916 6 c5497
  · exact w 917 7 c6420
  · exact w 918 19 c17443
  · exact w 919 24 c22057
  · exact w 920 8 c7361
  · exact w 921 7 c6448
  · exact w 922 5 c4611
  · exact w 923 9 c8308
  · exact w 924 2 c1849
  · exact w 925 31 c28676
  · exact w 926 11 c10187
  · exact w 927 2 c1855
  · exact w 928 9 c8353
  · exact w 929 1 c930
  · exact w 930 2 c1861

private theorem block37 (n : ℕ) (hl : 931 ≤ n) (hu : n ≤ 955) :
    claim n := by
  interval_cases n
  · exact w 931 4 c3725
  · exact w 932 12 c11185
  · exact w 933 1 c934
  · exact w 934 2 c1869
  · exact w 935 1 c936
  · exact w 936 3 c2809
  · exact w 937 2 c1875
  · exact w 938 1 c939
  · exact w 939 6 c5635
  · exact w 940 23 c21621
  · exact w 941 11 c10352
  · exact w 942 11 c10363
  · exact w 943 1 c944
  · exact w 944 12 c11329
  · exact w 945 43 c40636
  · exact w 946 7 c6623
  · exact w 947 3 c2842
  · exact w 948 1 c949
  · exact w 949 7 c6644
  · exact w 950 14 c13301
  · exact w 951 10 c9511
  · exact w 952 4 c3809
  · exact w 953 10 c9531
  · exact w 954 11 c10495
  · exact w 955 1 c956

private theorem block38 (n : ℕ) (hl : 956 ≤ n) (hu : n ≤ 980) :
    claim n := by
  interval_cases n
  · exact w 956 22 c21033
  · exact w 957 2 c1915
  · exact w 958 4 c3833
  · exact w 959 15 c14386
  · exact w 960 2 c1921
  · exact w 961 1 c962
  · exact w 962 6 c5773
  · exact w 963 3 c2890
  · exact w 964 2 c1929
  · exact w 965 3 c2896
  · exact w 966 5 c4831
  · exact w 967 6 c5803
  · exact w 968 13 c12585
  · exact w 969 6 c5815
  · exact w 970 3 c2911
  · exact w 971 2 c1943
  · exact w 972 2 c1945
  · exact w 973 7 c6812
  · exact w 974 2 c1949
  · exact w 975 3 c2926
  · exact w 976 14 c13665
  · exact w 977 2 c1955
  · exact w 978 7 c6847
  · exact w 979 4 c3917
  · exact w 980 4 c3921

private theorem block39 (n : ℕ) (hl : 981 ≤ n) (hu : n ≤ 1005) :
    claim n := by
  interval_cases n
  · exact w 981 6 c5887
  · exact w 982 7 c6875
  · exact w 983 3 c2950
  · exact w 984 17 c16729
  · exact w 985 1 c986
  · exact w 986 2 c1973
  · exact w 987 1 c988
  · exact w 988 3 c2965
  · exact w 989 9 c8902
  · exact w 990 14 c13861
  · exact w 991 2 c1983
  · exact w 992 4 c3969
  · exact w 993 65 c64546
  · exact w 994 13 c12923
  · exact w 995 5 c4976
  · exact w 996 1 c997
  · exact w 997 5 c4986
  · exact w 998 2 c1997
  · exact w 999 11 c10990
  · exact w 1000 5 c5001
  · exact w 1001 11 c11012
  · exact w 1002 4 c4009
  · exact w 1003 1 c1004
  · exact w 1004 10 c10041
  · exact w 1005 9 c9046

private theorem block40 (n : ℕ) (hl : 1006 ≤ n) (hu : n ≤ 1030) :
    claim n := by
  interval_cases n
  · exact w 1006 8 c8049
  · exact w 1007 6 c6043
  · exact w 1008 10 c10081
  · exact w 1009 3 c3028
  · exact w 1010 4 c4041
  · exact w 1011 3 c3034
  · exact w 1012 1 c1013
  · exact w 1013 9 c9118
  · exact w 1014 20 c20281
  · exact w 1015 9 c9136
  · exact w 1016 12 c12193
  · exact w 1017 1 c1018
  · exact w 1018 3 c3055
  · exact w 1019 4 c4077
  · exact w 1020 6 c6121
  · exact w 1021 1 c1022
  · exact w 1022 7 c7155
  · exact w 1023 11 c11254
  · exact w 1024 2 c2049
  · exact w 1025 14 c14351
  · exact w 1026 3 c3079
  · exact w 1027 4 c4109
  · exact w 1028 6 c6169
  · exact w 1029 1 c1030
  · exact w 1030 18 c18541

private theorem block41 (n : ℕ) (hl : 1031 ≤ n) (hu : n ≤ 1055) :
    claim n := by
  interval_cases n
  · exact w 1031 8 c8249
  · exact w 1032 7 c7225
  · exact w 1033 2 c2067
  · exact w 1034 9 c9307
  · exact w 1035 3 c3106
  · exact w 1036 7 c7253
  · exact w 1037 8 c8297
  · exact w 1038 3 c3115
  · exact w 1039 13 c13508
  · exact w 1040 4 c4161
  · exact w 1041 5 c5206
  · exact w 1042 1 c1043
  · exact w 1043 7 c7302
  · exact w 1044 8 c8353
  · exact w 1045 20 c20901
  · exact w 1046 12 c12553
  · exact w 1047 9 c9424
  · exact w 1048 1 c1049
  · exact w 1049 3 c3148
  · exact w 1050 2 c2101
  · exact w 1051 11 c11562
  · exact w 1052 1 c1053
  · exact w 1053 2 c2107
  · exact w 1054 1 c1055
  · exact w 1055 11 c11606

private theorem block42 (n : ℕ) (hl : 1056 ≤ n) (hu : n ≤ 1080) :
    claim n := by
  interval_cases n
  · exact w 1056 51 c53857
  · exact w 1057 9 c9514
  · exact w 1058 3 c3175
  · exact w 1059 2 c2119
  · exact w 1060 1 c1061
  · exact w 1061 2 c2123
  · exact w 1062 17 c18055
  · exact w 1063 19 c20198
  · exact w 1064 2 c2129
  · exact w 1065 12 c12781
  · exact w 1066 6 c6397
  · exact w 1067 35 c37346
  · exact w 1068 14 c14953
  · exact w 1069 1 c1070
  · exact w 1070 28 c29961
  · exact w 1071 13 c13924
  · exact w 1072 19 c20369
  · exact w 1073 5 c5366
  · exact w 1074 8 c8593
  · exact w 1075 17 c18276
  · exact w 1076 8 c8609
  · exact w 1077 9 c9694
  · exact w 1078 3 c3235
  · exact w 1079 1 c1080
  · exact w 1080 3 c3241

private theorem block43 (n : ℕ) (hl : 1081 ≤ n) (hu : n ≤ 1105) :
    claim n := by
  interval_cases n
  · exact w 1081 7 c7568
  · exact w 1082 4 c4329
  · exact w 1083 7 c7582
  · exact w 1084 10 c10841
  · exact w 1085 4 c4341
  · exact w 1086 4 c4345
  · exact w 1087 20 c21741
  · exact w 1088 31 c33729
  · exact w 1089 13 c14158
  · exact w 1090 19 c20711
  · exact w 1091 16 c17457
  · exact w 1092 18 c19657
  · exact w 1093 11 c12024
  · exact w 1094 1 c1095
  · exact w 1095 5 c5476
  · exact w 1096 1 c1097
  · exact w 1097 2 c2195
  · exact w 1098 14 c15373
  · exact w 1099 1 c1100
  · exact w 1100 4 c4401
  · exact w 1101 3 c3304
  · exact w 1102 18 c19837
  · exact w 1103 8 c8825
  · exact w 1104 1 c1105
  · exact w 1105 2 c2211

private theorem block44 (n : ℕ) (hl : 1106 ≤ n) (hu : n ≤ 1130) :
    claim n := by
  interval_cases n
  · exact w 1106 1 c1107
  · exact w 1107 7 c7750
  · exact w 1108 13 c14405
  · exact w 1109 5 c5546
  · exact w 1110 11 c12211
  · exact w 1111 1 c1112
  · exact w 1112 11 c12233
  · exact w 1113 2 c2227
  · exact w 1114 9 c10027
  · exact w 1115 1 c1116
  · exact w 1116 6 c6697
  · exact w 1117 3 c3352
  · exact w 1118 6 c6709
  · exact w 1119 40 c44761
  · exact w 1120 1 c1121
  · exact w 1121 5 c5606
  · exact w 1122 10 c11221
  · exact w 1123 4 c4493
  · exact w 1124 3 c3373
  · exact w 1125 3 c3376
  · exact w 1126 20 c22521
  · exact w 1127 4 c4509
  · exact w 1128 2 c2257
  · exact w 1129 2 c2259
  · exact w 1130 1 c1131

private theorem block45 (n : ℕ) (hl : 1131 ≤ n) (hu : n ≤ 1155) :
    claim n := by
  interval_cases n
  · exact w 1131 14 c15835
  · exact w 1132 1 c1133
  · exact w 1133 3 c3400
  · exact w 1134 7 c7939
  · exact w 1135 36 c40861
  · exact w 1136 2 c2273
  · exact w 1137 10 c11371
  · exact w 1138 1 c1139
  · exact w 1139 42 c47839
  · exact w 1140 19 c21661
  · exact w 1141 2 c2283
  · exact w 1142 7 c7995
  · exact w 1143 28 c32005
  · exact w 1144 5 c5721
  · exact w 1145 25 c28626
  · exact w 1146 3 c3439
  · exact w 1147 8 c9177
  · exact w 1148 28 c32145
  · exact w 1149 8 c9193
  · exact w 1150 16 c18401
  · exact w 1151 4 c4605
  · exact w 1152 4 c4609
  · exact w 1153 11 c12684
  · exact w 1154 20 c23081
  · exact w 1155 10 c11551

private theorem block46 (n : ℕ) (hl : 1156 ≤ n) (hu : n ≤ 1180) :
    claim n := by
  interval_cases n
  · exact w 1156 7 c8093
  · exact w 1157 42 c48595
  · exact w 1158 10 c11581
  · exact w 1159 7 c8114
  · exact w 1160 3 c3481
  · exact w 1161 14 c16255
  · exact w 1162 16 c18593
  · exact w 1163 4 c4653
  · exact w 1164 16 c18625
  · exact w 1165 10 c11651
  · exact w 1166 9 c10495
  · exact w 1167 20 c23341
  · exact w 1168 4 c4673
  · exact w 1169 1 c1170
  · exact w 1170 16 c18721
  · exact w 1171 2 c2343
  · exact w 1172 10 c11721
  · exact w 1173 2 c2347
  · exact w 1174 1 c1175
  · exact w 1175 10 c11751
  · exact w 1176 23 c27049
  · exact w 1177 12 c14125
  · exact w 1178 4 c4713
  · exact w 1179 4 c4717
  · exact w 1180 1 c1181

private theorem block47 (n : ℕ) (hl : 1181 ≤ n) (hu : n ≤ 1205) :
    claim n := by
  interval_cases n
  · exact w 1181 23 c27164
  · exact w 1182 39 c46099
  · exact w 1183 7 c8282
  · exact w 1184 3 c3553
  · exact w 1185 5 c5926
  · exact w 1186 5 c5931
  · exact w 1187 4 c4749
  · exact w 1188 23 c27325
  · exact w 1189 37 c43994
  · exact w 1190 14 c16661
  · exact w 1191 3 c3574
  · exact w 1192 14 c16689
  · exact w 1193 3 c3580
  · exact w 1194 4 c4777
  · exact w 1195 31 c37046
  · exact w 1196 5 c5981
  · exact w 1197 3 c3592
  · exact w 1198 15 c17971
  · exact w 1199 4 c4797
  · exact w 1200 31 c37201
  · exact w 1201 23 c27624
  · exact w 1202 1 c1203
  · exact w 1203 7 c8422
  · exact w 1204 6 c7225
  · exact w 1205 2 c2411

private theorem block48 (n : ℕ) (hl : 1206 ≤ n) (hu : n ≤ 1230) :
    claim n := by
  interval_cases n
  · exact w 1206 7 c8443
  · exact w 1207 3 c3622
  · exact w 1208 5 c6041
  · exact w 1209 2 c2419
  · exact w 1210 15 c18151
  · exact w 1211 8 c9689
  · exact w 1212 1 c1213
  · exact w 1213 20 c24261
  · exact w 1214 8 c9713
  · exact w 1215 6 c7291
  · exact w 1216 12 c14593
  · exact w 1217 4 c4869
  · exact w 1218 13 c15835
  · exact w 1219 22 c26819
  · exact w 1220 2 c2441
  · exact w 1221 7 c8548
  · exact w 1222 3 c3667
  · exact w 1223 1 c1224
  · exact w 1224 5 c6121
  · exact w 1225 7 c8576
  · exact w 1226 6 c7357
  · exact w 1227 1 c1228
  · exact w 1228 2 c2457
  · exact w 1229 3 c3688
  · exact w 1230 13 c15991

private theorem block49 (n : ℕ) (hl : 1231 ≤ n) (hu : n ≤ 1255) :
    claim n := by
  interval_cases n
  · exact w 1231 1 c1232
  · exact w 1232 3 c3697
  · exact w 1233 12 c14797
  · exact w 1234 2 c2469
  · exact w 1235 7 c8646
  · exact w 1236 2 c2473
  · exact w 1237 3 c3712
  · exact w 1238 6 c7429
  · exact w 1239 16 c19825
  · exact w 1240 4 c4961
  · exact w 1241 15 c18616
  · exact w 1242 2 c2485
  · exact w 1243 10 c12431
  · exact w 1244 1 c1245
  · exact w 1245 2 c2491
  · exact w 1246 3 c3739
  · exact w 1247 2 c2495
  · exact w 1248 1 c1249
  · exact w 1249 1 c1250
  · exact w 1250 4 c5001
  · exact w 1251 16 c20017
  · exact w 1252 7 c8765
  · exact w 1253 5 c6266
  · exact w 1254 7 c8779
  · exact w 1255 1 c1256

private theorem block50 (n : ℕ) (hl : 1256 ≤ n) (hu : n ≤ 1280) :
    claim n := by
  interval_cases n
  · exact w 1256 7 c8793
  · exact w 1257 10 c12571
  · exact w 1258 11 c13839
  · exact w 1259 51 c64210
  · exact w 1260 8 c10081
  · exact w 1261 14 c17655
  · exact w 1262 14 c17669
  · exact w 1263 9 c11368
  · exact w 1264 2 c2529
  · exact w 1265 4 c5061
  · exact w 1266 1 c1267
  · exact w 1267 5 c6336
  · exact w 1268 4 c5073
  · exact w 1269 6 c7615
  · exact w 1270 3 c3811
  · exact w 1271 23 c29234
  · exact w 1272 9 c11449
  · exact w 1273 10 c12731
  · exact w 1274 8 c10193
  · exact w 1275 11 c14026
  · exact w 1276 1 c1277
  · exact w 1277 1 c1278
  · exact w 1278 9 c11503
  · exact w 1279 6 c7675
  · exact w 1280 1 c1281

private theorem block51 (n : ℕ) (hl : 1281 ≤ n) (hu : n ≤ 1305) :
    claim n := by
  interval_cases n
  · exact w 1281 9 c11530
  · exact w 1282 1 c1283
  · exact w 1283 14 c17963
  · exact w 1284 4 c5137
  · exact w 1285 1 c1286
  · exact w 1286 8 c10289
  · exact w 1287 11 c14158
  · exact w 1288 13 c16745
  · exact w 1289 2 c2579
  · exact w 1290 1 c1291
  · exact w 1291 3 c3874
  · exact w 1292 18 c23257
  · exact w 1293 4 c5173
  · exact w 1294 5 c6471
  · exact w 1295 3 c3886
  · exact w 1296 2 c2593
  · exact w 1297 29 c37614
  · exact w 1298 5 c6491
  · exact w 1299 10 c12991
  · exact w 1300 1 c1301
  · exact w 1301 10 c13011
  · exact w 1302 11 c14323
  · exact w 1303 75 c97726
  · exact w 1304 7 c9129
  · exact w 1305 7 c9136

private theorem block52 (n : ℕ) (hl : 1306 ≤ n) (hu : n ≤ 1330) :
    claim n := by
  interval_cases n
  · exact w 1306 9 c11755
  · exact w 1307 11 c14378
  · exact w 1308 4 c5233
  · exact w 1309 1 c1310
  · exact w 1310 12 c15721
  · exact w 1311 11 c14422
  · exact w 1312 8 c10497
  · exact w 1313 8 c10505
  · exact w 1314 4 c5257
  · exact w 1315 2 c2631
  · exact w 1316 6 c7897
  · exact w 1317 1 c1318
  · exact w 1318 7 c9227
  · exact w 1319 22 c29019
  · exact w 1320 23 c30361
  · exact w 1321 9 c11890
  · exact w 1322 6 c7933
  · exact w 1323 6 c7939
  · exact w 1324 10 c13241
  · exact w 1325 15 c19876
  · exact w 1326 4 c5305
  · exact w 1327 2 c2655
  · exact w 1328 14 c18593
  · exact w 1329 10 c13291
  · exact w 1330 10 c13301

private theorem block53 (n : ℕ) (hl : 1331 ≤ n) (hu : n ≤ 1355) :
    claim n := by
  interval_cases n
  · exact w 1331 4 c5325
  · exact w 1332 1 c1333
  · exact w 1333 3 c4000
  · exact w 1334 5 c6671
  · exact w 1335 17 c22696
  · exact w 1336 1 c1337
  · exact w 1337 2 c2675
  · exact w 1338 12 c16057
  · exact w 1339 18 c24103
  · exact w 1340 26 c34841
  · exact w 1341 9 c12070
  · exact w 1342 1 c1343
  · exact w 1343 14 c18803
  · exact w 1344 16 c21505
  · exact w 1345 8 c10761
  · exact w 1346 2 c2693
  · exact w 1347 5 c6736
  · exact w 1348 8 c10785
  · exact w 1349 7 c9444
  · exact w 1350 1 c1351
  · exact w 1351 7 c9458
  · exact w 1352 4 c5409
  · exact w 1353 22 c29767
  · exact w 1354 1 c1355
  · exact w 1355 8 c10841

private theorem block54 (n : ℕ) (hl : 1356 ≤ n) (hu : n ≤ 1380) :
    claim n := by
  interval_cases n
  · exact w 1356 21 c28477
  · exact w 1357 19 c25784
  · exact w 1358 13 c17655
  · exact w 1359 7 c9514
  · exact w 1360 21 c28561
  · exact w 1361 1 c1362
  · exact w 1362 2 c2725
  · exact w 1363 3 c4090
  · exact w 1364 8 c10913
  · exact w 1365 1 c1366
  · exact w 1366 22 c30053
  · exact w 1367 8 c10937
  · exact w 1368 17 c23257
  · exact w 1369 2 c2739
  · exact w 1370 11 c15071
  · exact w 1371 3 c4114
  · exact w 1372 7 c9605
  · exact w 1373 4 c5493
  · exact w 1374 4 c5497
  · exact w 1375 3 c4126
  · exact w 1376 11 c15137
  · exact w 1377 1 c1378
  · exact w 1378 3 c4135
  · exact w 1379 22 c30339
  · exact w 1380 8 c11041

private theorem block55 (n : ℕ) (hl : 1381 ≤ n) (hu : n ≤ 1405) :
    claim n := by
  interval_cases n
  · exact w 1381 10 c13811
  · exact w 1382 7 c9675
  · exact w 1383 20 c27661
  · exact w 1384 7 c9689
  · exact w 1385 7 c9696
  · exact w 1386 1 c1387
  · exact w 1387 23 c31902
  · exact w 1388 1 c1389
  · exact w 1389 8 c11113
  · exact w 1390 10 c13901
  · exact w 1391 6 c8347
  · exact w 1392 1 c1393
  · exact w 1393 9 c12538
  · exact w 1394 12 c16729
  · exact w 1395 3 c4186
  · exact w 1396 5 c6981
  · exact w 1397 5 c6986
  · exact w 1398 1 c1399
  · exact w 1399 1 c1400
  · exact w 1400 16 c22401
  · exact w 1401 14 c19615
  · exact w 1402 6 c8413
  · exact w 1403 20 c28061
  · exact w 1404 2 c2809
  · exact w 1405 1 c1406

private theorem block56 (n : ℕ) (hl : 1406 ≤ n) (hu : n ≤ 1430) :
    claim n := by
  interval_cases n
  · exact w 1406 2 c2813
  · exact w 1407 3 c4222
  · exact w 1408 7 c9857
  · exact w 1409 5 c7046
  · exact w 1410 7 c9871
  · exact w 1411 3 c4234
  · exact w 1412 12 c16945
  · exact w 1413 12 c16957
  · exact w 1414 1 c1415
  · exact w 1415 14 c19811
  · exact w 1416 8 c11329
  · exact w 1417 33 c46762
  · exact w 1418 7 c9927
  · exact w 1419 10 c14191
  · exact w 1420 4 c5681
  · exact w 1421 7 c9948
  · exact w 1422 2 c2845
  · exact w 1423 2 c2847
  · exact w 1424 11 c15665
  · exact w 1425 22 c31351
  · exact w 1426 25 c35651
  · exact w 1427 20 c28541
  · exact w 1428 11 c15709
  · exact w 1429 5 c7146
  · exact w 1430 4 c5721

private theorem block57 (n : ℕ) (hl : 1431 ≤ n) (hu : n ≤ 1455) :
    claim n := by
  interval_cases n
  · exact w 1431 1 c1432
  · exact w 1432 4 c5729
  · exact w 1433 3 c4300
  · exact w 1434 35 c50191
  · exact w 1435 10 c14351
  · exact w 1436 1 c1437
  · exact w 1437 18 c25867
  · exact w 1438 14 c20133
  · exact w 1439 1 c1440
  · exact w 1440 7 c10081
  · exact w 1441 1 c1442
  · exact w 1442 2 c2885
  · exact w 1443 4 c5773
  · exact w 1444 9 c12997
  · exact w 1445 6 c8671
  · exact w 1446 21 c30367
  · exact w 1447 4 c5789
  · exact w 1448 3 c4345
  · exact w 1449 5 c7246
  · exact w 1450 2 c2901
  · exact w 1451 13 c18864
  · exact w 1452 15 c21781
  · exact w 1453 9 c13078
  · exact w 1454 3 c4363
  · exact w 1455 2 c2911

private theorem block58 (n : ℕ) (hl : 1456 ≤ n) (hu : n ≤ 1480) :
    claim n := by
  interval_cases n
  · exact w 1456 7 c10193
  · exact w 1457 3 c4372
  · exact w 1458 5 c7291
  · exact w 1459 31 c45230
  · exact w 1460 28 c40881
  · exact w 1461 1 c1462
  · exact w 1462 8 c11697
  · exact w 1463 6 c8779
  · exact w 1464 19 c27817
  · exact w 1465 1 c1466
  · exact w 1466 5 c7331
  · exact w 1467 1 c1468
  · exact w 1468 2 c2937
  · exact w 1469 2 c2939
  · exact w 1470 11 c16171
  · exact w 1471 4 c5885
  · exact w 1472 5 c7361
  · exact w 1473 10 c14731
  · exact w 1474 3 c4423
  · exact w 1475 10 c14751
  · exact w 1476 1 c1477
  · exact w 1477 13 c19202
  · exact w 1478 4 c5913
  · exact w 1479 3 c4438
  · exact w 1480 14 c20721

private theorem block59 (n : ℕ) (hl : 1481 ≤ n) (hu : n ≤ 1505) :
    claim n := by
  interval_cases n
  · exact w 1481 27 c39988
  · exact w 1482 2 c2965
  · exact w 1483 10 c14831
  · exact w 1484 11 c16325
  · exact w 1485 11 c16336
  · exact w 1486 1 c1487
  · exact w 1487 1 c1488
  · exact w 1488 6 c8929
  · exact w 1489 2 c2979
  · exact w 1490 3 c4471
  · exact w 1491 11 c16402
  · exact w 1492 2 c2985
  · exact w 1493 44 c65693
  · exact w 1494 55 c82171
  · exact w 1495 1 c1496
  · exact w 1496 35 c52361
  · exact w 1497 12 c17965
  · exact w 1498 8 c11985
  · exact w 1499 3 c4498
  · exact w 1500 35 c52501
  · exact w 1501 2 c3003
  · exact w 1502 1 c1503
  · exact w 1503 6 c9019
  · exact w 1504 20 c30081
  · exact w 1505 27 c40636

private theorem block60 (n : ℕ) (hl : 1506 ≤ n) (hu : n ≤ 1530) :
    claim n := by
  interval_cases n
  · exact w 1506 12 c18073
  · exact w 1507 10 c15071
  · exact w 1508 1 c1509
  · exact w 1509 5 c7546
  · exact w 1510 4 c6041
  · exact w 1511 5 c7556
  · exact w 1512 13 c19657
  · exact w 1513 1 c1514
  · exact w 1514 6 c9085
  · exact w 1515 11 c16666
  · exact w 1516 33 c50029
  · exact w 1517 17 c25790
  · exact w 1518 3 c4555
  · exact w 1519 1 c1520
  · exact w 1520 13 c19761
  · exact w 1521 25 c38026
  · exact w 1522 7 c10655
  · exact w 1523 6 c9139
  · exact w 1524 8 c12193
  · exact w 1525 9 c13726
  · exact w 1526 3 c4579
  · exact w 1527 2 c3055
  · exact w 1528 5 c7641
  · exact w 1529 7 c10704
  · exact w 1530 4 c6121

private theorem block61 (n : ℕ) (hl : 1531 ≤ n) (hu : n ≤ 1555) :
    claim n := by
  interval_cases n
  · exact w 1531 8 c12249
  · exact w 1532 6 c9193
  · exact w 1533 6 c9199
  · exact w 1534 23 c35283
  · exact w 1535 1 c1536
  · exact w 1536 2 c3073
  · exact w 1537 4 c6149
  · exact w 1538 3 c4615
  · exact w 1539 2 c3079
  · exact w 1540 5 c7701
  · exact w 1541 1 c1542
  · exact w 1542 4 c6169
  · exact w 1543 2 c3087
  · exact w 1544 1 c1545
  · exact w 1545 12 c18541
  · exact w 1546 1 c1547
  · exact w 1547 9 c13924
  · exact w 1548 17 c26317
  · exact w 1549 20 c30981
  · exact w 1550 8 c12401
  · exact w 1551 6 c9307
  · exact w 1552 12 c18625
  · exact w 1553 8 c12425
  · exact w 1554 21 c32635
  · exact w 1555 17 c26436

private theorem block62 (n : ℕ) (hl : 1556 ≤ n) (hu : n ≤ 1580) :
    claim n := by
  interval_cases n
  · exact w 1556 1 c1557
  · exact w 1557 2 c3115
  · exact w 1558 2 c3117
  · exact w 1559 3 c4678
  · exact w 1560 12 c18721
  · exact w 1561 20 c31221
  · exact w 1562 6 c9373
  · exact w 1563 2 c3127
  · exact w 1564 7 c10949
  · exact w 1565 1 c1566
  · exact w 1566 25 c39151
  · exact w 1567 26 c40743
  · exact w 1568 2 c3137
  · exact w 1569 8 c12553
  · exact w 1570 18 c28261
  · exact w 1571 11 c17282
  · exact w 1572 3 c4717
  · exact w 1573 6 c9439
  · exact w 1574 5 c7871
  · exact w 1575 1 c1576
  · exact w 1576 10 c15761
  · exact w 1577 10 c15771
  · exact w 1578 5 c7891
  · exact w 1579 7 c11054
  · exact w 1580 8 c12641

private theorem block63 (n : ℕ) (hl : 1581 ≤ n) (hu : n ≤ 1605) :
    claim n := by
  interval_cases n
  · exact w 1581 8 c12649
  · exact w 1582 1 c1583
  · exact w 1583 2 c3167
  · exact w 1584 19 c30097
  · exact w 1585 6 c9511
  · exact w 1586 20 c31721
  · exact w 1587 2 c3175
  · exact w 1588 8 c12705
  · exact w 1589 11 c17480
  · exact w 1590 12 c19081
  · exact w 1591 4 c6365
  · exact w 1592 3 c4777
  · exact w 1593 5 c7966
  · exact w 1594 4 c6377
  · exact w 1595 6 c9571
  · exact w 1596 3 c4789
  · exact w 1597 9 c14374
  · exact w 1598 7 c11187
  · exact w 1599 4 c6397
  · exact w 1600 5 c8001
  · exact w 1601 9 c14410
  · exact w 1602 55 c88111
  · exact w 1603 2 c3207
  · exact w 1604 13 c20853
  · exact w 1605 23 c36916

private theorem block64 (n : ℕ) (hl : 1606 ≤ n) (hu : n ≤ 1630) :
    claim n := by
  interval_cases n
  · exact w 1606 21 c33727
  · exact w 1607 14 c22499
  · exact w 1608 1 c1609
  · exact w 1609 2 c3219
  · exact w 1610 3 c4831
  · exact w 1611 3 c4834
  · exact w 1612 22 c35465
  · exact w 1613 13 c20970
  · exact w 1614 8 c12913
  · exact w 1615 7 c11306
  · exact w 1616 1 c1617
  · exact w 1617 2 c3235
  · exact w 1618 1 c1619
  · exact w 1619 3 c4858
  · exact w 1620 2 c3241
  · exact w 1621 16 c25937
  · exact w 1622 1 c1623
  · exact w 1623 14 c22723
  · exact w 1624 10 c16241
  · exact w 1625 3 c4876
  · exact w 1626 3 c4879
  · exact w 1627 5 c8136
  · exact w 1628 12 c19537
  · exact w 1629 6 c9775
  · exact w 1630 5 c8151

private theorem block65 (n : ℕ) (hl : 1631 ≤ n) (hu : n ≤ 1655) :
    claim n := by
  interval_cases n
  · exact w 1631 1 c1632
  · exact w 1632 26 c42433
  · exact w 1633 2 c3267
  · exact w 1634 13 c21243
  · exact w 1635 11 c17986
  · exact w 1636 3 c4909
  · exact w 1637 4 c6549
  · exact w 1638 12 c19657
  · exact w 1639 3 c4918
  · exact w 1640 16 c26241
  · exact w 1641 14 c22975
  · exact w 1642 1 c1643
  · exact w 1643 20 c32861
  · exact w 1644 9 c14797
  · exact w 1645 6 c9871
  · exact w 1646 7 c11523
  · exact w 1647 7 c11530
  · exact w 1648 1 c1649
  · exact w 1649 10 c16491
  · exact w 1650 7 c11551
  · exact w 1651 4 c6605
  · exact w 1652 10 c16521
  · exact w 1653 9 c14878
  · exact w 1654 1 c1655
  · exact w 1655 8 c13241

private theorem block66 (n : ℕ) (hl : 1656 ≤ n) (hu : n ≤ 1680) :
    claim n := by
  interval_cases n
  · exact w 1656 6 c9937
  · exact w 1657 5 c8286
  · exact w 1658 4 c6633
  · exact w 1659 7 c11614
  · exact w 1660 11 c18261
  · exact w 1661 9 c14950
  · exact w 1662 7 c11635
  · exact w 1663 11 c18294
  · exact w 1664 3 c4993
  · exact w 1665 17 c28306
  · exact w 1666 4 c6665
  · exact w 1667 13 c21672
  · exact w 1668 8 c13345
  · exact w 1669 16 c26705
  · exact w 1670 1 c1671
  · exact w 1671 6 c10027
  · exact w 1672 4 c6689
  · exact w 1673 22 c36807
  · exact w 1674 4 c6697
  · exact w 1675 50 c83751
  · exact w 1676 31 c51957
  · exact w 1677 4 c6709
  · exact w 1678 44 c73833
  · exact w 1679 3 c5038
  · exact w 1680 2 c3361

private theorem block67 (n : ℕ) (hl : 1681 ≤ n) (hu : n ≤ 1705) :
    claim n := by
  interval_cases n
  · exact w 1681 4 c6725
  · exact w 1682 5 c8411
  · exact w 1683 18 c30295
  · exact w 1684 32 c53889
  · exact w 1685 6 c10111
  · exact w 1686 1 c1687
  · exact w 1687 18 c30367
  · exact w 1688 1 c1689
  · exact w 1689 37 c62494
  · exact w 1690 8 c13521
  · exact w 1691 27 c45658
  · exact w 1692 4 c6769
  · exact w 1693 4 c6773
  · exact w 1694 15 c25411
  · exact w 1695 53 c89836
  · exact w 1696 5 c8481
  · exact w 1697 38 c64487
  · exact w 1698 7 c11887
  · exact w 1699 8 c13593
  · exact w 1700 26 c44201
  · exact w 1701 36 c61237
  · exact w 1702 9 c15319
  · exact w 1703 6 c10219
  · exact w 1704 29 c49417
  · exact w 1705 2 c3411

private theorem block68 (n : ℕ) (hl : 1706 ≤ n) (hu : n ≤ 1730) :
    claim n := by
  interval_cases n
  · exact w 1706 21 c35827
  · exact w 1707 1 c1708
  · exact w 1708 8 c13665
  · exact w 1709 7 c11964
  · exact w 1710 20 c34201
  · exact w 1711 13 c22244
  · exact w 1712 1 c1713
  · exact w 1713 16 c27409
  · exact w 1714 3 c5143
  · exact w 1715 5 c8576
  · exact w 1716 15 c25741
  · exact w 1717 8 c13737
  · exact w 1718 2 c3437
  · exact w 1719 2 c3439
  · exact w 1720 1 c1721
  · exact w 1721 2 c3443
  · exact w 1722 20 c34441
  · exact w 1723 3 c5170
  · exact w 1724 1 c1725
  · exact w 1725 22 c37951
  · exact w 1726 3 c5179
  · exact w 1727 6 c10363
  · exact w 1728 1 c1729
  · exact w 1729 5 c8646
  · exact w 1730 1 c1731

private theorem block69 (n : ℕ) (hl : 1731 ≤ n) (hu : n ≤ 1755) :
    claim n := by
  interval_cases n
  · exact w 1731 25 c43276
  · exact w 1732 13 c22517
  · exact w 1733 1 c1734
  · exact w 1734 5 c8671
  · exact w 1735 3 c5206
  · exact w 1736 22 c38193
  · exact w 1737 15 c26056
  · exact w 1738 12 c20857
  · exact w 1739 9 c15652
  · exact w 1740 2 c3481
  · exact w 1741 9 c15670
  · exact w 1742 20 c34841
  · exact w 1743 3 c5230
  · exact w 1744 3 c5233
  · exact w 1745 4 c6981
  · exact w 1746 1 c1747
  · exact w 1747 22 c38435
  · exact w 1748 5 c8741
  · exact w 1749 6 c10495
  · exact w 1750 2 c3501
  · exact w 1751 23 c40274
  · exact w 1752 3 c5257
  · exact w 1753 17 c29802
  · exact w 1754 1 c1755
  · exact w 1755 11 c19306

private theorem block70 (n : ℕ) (hl : 1756 ≤ n) (hu : n ≤ 1780) :
    claim n := by
  interval_cases n
  · exact w 1756 1 c1757
  · exact w 1757 11 c19328
  · exact w 1758 11 c19339
  · exact w 1759 8 c14073
  · exact w 1760 8 c14081
  · exact w 1761 2 c3523
  · exact w 1762 3 c5287
  · exact w 1763 11 c19394
  · exact w 1764 11 c19405
  · exact w 1765 1 c1766
  · exact w 1766 5 c8831
  · exact w 1767 17 c30040
  · exact w 1768 3 c5305
  · exact w 1769 6 c10615
  · exact w 1770 12 c21241
  · exact w 1771 4 c7085
  · exact w 1772 14 c24809
  · exact w 1773 13 c23050
  · exact w 1774 14 c24837
  · exact w 1775 4 c7101
  · exact w 1776 2 c3553
  · exact w 1777 2 c3555
  · exact w 1778 1 c1779
  · exact w 1779 3 c5338
  · exact w 1780 44 c78321

private theorem block71 (n : ℕ) (hl : 1781 ≤ n) (hu : n ≤ 1805) :
    claim n := by
  interval_cases n
  · exact w 1781 10 c17811
  · exact w 1782 9 c16039
  · exact w 1783 17 c30312
  · exact w 1784 9 c16057
  · exact w 1785 16 c28561
  · exact w 1786 11 c19647
  · exact w 1787 8 c14297
  · exact w 1788 15 c26821
  · exact w 1789 6 c10735
  · exact w 1790 12 c21481
  · exact w 1791 1 c1792
  · exact w 1792 10 c17921
  · exact w 1793 5 c8966
  · exact w 1794 3 c5383
  · exact w 1795 5 c8976
  · exact w 1796 4 c7185
  · exact w 1797 3 c5392
  · exact w 1798 2 c3597
  · exact w 1799 5 c8996
  · exact w 1800 19 c34201
  · exact w 1801 4 c7205
  · exact w 1802 1 c1803
  · exact w 1803 79 c142438
  · exact w 1804 1 c1805
  · exact w 1805 7 c12636

private theorem block72 (n : ℕ) (hl : 1806 ≤ n) (hu : n ≤ 1830) :
    claim n := by
  interval_cases n
  · exact w 1806 3 c5419
  · exact w 1807 16 c28913
  · exact w 1808 1 c1809
  · exact w 1809 3 c5428
  · exact w 1810 1 c1811
  · exact w 1811 12 c21733
  · exact w 1812 25 c45301
  · exact w 1813 2 c3627
  · exact w 1814 10 c18141
  · exact w 1815 9 c16336
  · exact w 1816 32 c58113
  · exact w 1817 6 c10903
  · exact w 1818 30 c54541
  · exact w 1819 1 c1820
  · exact w 1820 11 c20021
  · exact w 1821 6 c10927
  · exact w 1822 12 c21865
  · exact w 1823 4 c7293
  · exact w 1824 8 c14593
  · exact w 1825 3 c5476
  · exact w 1826 10 c18261
  · exact w 1827 5 c9136
  · exact w 1828 5 c9141
  · exact w 1829 21 c38410
  · exact w 1830 1 c1831

private theorem block73 (n : ℕ) (hl : 1831 ≤ n) (hu : n ≤ 1855) :
    claim n := by
  interval_cases n
  · exact w 1831 1 c1832
  · exact w 1832 3 c5497
  · exact w 1833 2 c3667
  · exact w 1834 10 c18341
  · exact w 1835 9 c16516
  · exact w 1836 30 c55081
  · exact w 1837 21 c38578
  · exact w 1838 12 c22057
  · exact w 1839 4 c7357
  · exact w 1840 4 c7361
  · exact w 1841 7 c12888
  · exact w 1842 18 c33157
  · exact w 1843 5 c9216
  · exact w 1844 14 c25817
  · exact w 1845 10 c18451
  · exact w 1846 7 c12923
  · exact w 1847 13 c24012
  · exact w 1848 1 c1849
  · exact w 1849 5 c9246
  · exact w 1850 22 c40701
  · exact w 1851 2 c3703
  · exact w 1852 6 c11113
  · exact w 1853 15 c27796
  · exact w 1854 1 c1855
  · exact w 1855 3 c5566

private theorem block74 (n : ℕ) (hl : 1856 ≤ n) (hu : n ≤ 1880) :
    claim n := by
  interval_cases n
  · exact w 1856 9 c16705
  · exact w 1857 4 c7429
  · exact w 1858 1 c1859
  · exact w 1859 10 c18591
  · exact w 1860 1 c1861
  · exact w 1861 2 c3723
  · exact w 1862 2 c3725
  · exact w 1863 10 c18631
  · exact w 1864 6 c11185
  · exact w 1865 14 c26111
  · exact w 1866 61 c113827
  · exact w 1867 16 c29873
  · exact w 1868 1 c1869
  · exact w 1869 2 c3739
  · exact w 1870 6 c11221
  · exact w 1871 4 c7485
  · exact w 1872 6 c11233
  · exact w 1873 12 c22477
  · exact w 1874 1 c1875
  · exact w 1875 18 c33751
  · exact w 1876 3 c5629
  · exact w 1877 13 c24402
  · exact w 1878 3 c5635
  · exact w 1879 4 c7517
  · exact w 1880 16 c30081

private theorem block75 (n : ℕ) (hl : 1881 ≤ n) (hu : n ≤ 1905) :
    claim n := by
  interval_cases n
  · exact w 1881 16 c30097
  · exact w 1882 7 c13175
  · exact w 1883 2 c3767
  · exact w 1884 8 c15073
  · exact w 1885 38 c71631
  · exact w 1886 2 c3773
  · exact w 1887 7 c13210
  · exact w 1888 6 c11329
  · exact w 1889 1 c1890
  · exact w 1890 25 c47251
  · exact w 1891 11 c20802
  · exact w 1892 8 c15137
  · exact w 1893 11 c20824
  · exact w 1894 4 c7577
  · exact w 1895 6 c11371
  · exact w 1896 11 c20857
  · exact w 1897 12 c22765
  · exact w 1898 9 c17083
  · exact w 1899 15 c28486
  · exact w 1900 7 c13301
  · exact w 1901 9 c17110
  · exact w 1902 5 c9511
  · exact w 1903 10 c19031
  · exact w 1904 2 c3809
  · exact w 1905 2 c3811

private theorem block76 (n : ℕ) (hl : 1906 ≤ n) (hu : n ≤ 1930) :
    claim n := by
  interval_cases n
  · exact w 1906 5 c9531
  · exact w 1907 6 c11443
  · exact w 1908 6 c11449
  · exact w 1909 20 c38181
  · exact w 1910 2 c3821
  · exact w 1911 1 c1912
  · exact w 1912 11 c21033
  · exact w 1913 2 c3827
  · exact w 1914 1 c1915
  · exact w 1915 9 c17236
  · exact w 1916 2 c3833
  · exact w 1917 6 c11503
  · exact w 1918 13 c24935
  · exact w 1919 24 c46057
  · exact w 1920 1 c1921
  · exact w 1921 23 c44184
  · exact w 1922 4 c7689
  · exact w 1923 30 c57691
  · exact w 1924 3 c5773
  · exact w 1925 4 c7701
  · exact w 1926 11 c21187
  · exact w 1927 11 c21198
  · exact w 1928 1 c1929
  · exact w 1929 25 c48226
  · exact w 1930 4 c7721

private theorem block77 (n : ℕ) (hl : 1931 ≤ n) (hu : n ≤ 1955) :
    claim n := by
  interval_cases n
  · exact w 1931 2 c3863
  · exact w 1932 9 c17389
  · exact w 1933 4 c7733
  · exact w 1934 3 c5803
  · exact w 1935 9 c17416
  · exact w 1936 11 c21297
  · exact w 1937 17 c32930
  · exact w 1938 3 c5815
  · exact w 1939 5 c9696
  · exact w 1940 34 c65961
  · exact w 1941 7 c13588
  · exact w 1942 1 c1943
  · exact w 1943 14 c27203
  · exact w 1944 1 c1945
  · exact w 1945 12 c23341
  · exact w 1946 8 c15569
  · exact w 1947 3 c5842
  · exact w 1948 1 c1949
  · exact w 1949 4 c7797
  · exact w 1950 7 c13651
  · exact w 1951 2 c3903
  · exact w 1952 7 c13665
  · exact w 1953 9 c17578
  · exact w 1954 1 c1955
  · exact w 1955 10 c19551

private theorem block78 (n : ℕ) (hl : 1956 ≤ n) (hu : n ≤ 1980) :
    claim n := by
  interval_cases n
  · exact w 1956 11 c21517
  · exact w 1957 7 c13700
  · exact w 1958 2 c3917
  · exact w 1959 5 c9796
  · exact w 1960 2 c3921
  · exact w 1961 8 c15689
  · exact w 1962 3 c5887
  · exact w 1963 24 c47113
  · exact w 1964 7 c13749
  · exact w 1965 8 c15721
  · exact w 1966 14 c27525
  · exact w 1967 4 c7869
  · exact w 1968 19 c37393
  · exact w 1969 5 c9846
  · exact w 1970 1 c1971
  · exact w 1971 19 c37450
  · exact w 1972 1 c1973
  · exact w 1973 2 c3947
  · exact w 1974 4 c7897
  · exact w 1975 1 c1976
  · exact w 1976 7 c13833
  · exact w 1977 25 c49426
  · exact w 1978 6 c11869
  · exact w 1979 6 c11875
  · exact w 1980 7 c13861

private theorem block79 (n : ℕ) (hl : 1981 ≤ n) (hu : n ≤ 2000) :
    claim n := by
  interval_cases n
  · exact w 1981 6 c11887
  · exact w 1982 1 c1983
  · exact w 1983 4 c7933
  · exact w 1984 2 c3969
  · exact w 1985 2 c3971
  · exact w 1986 41 c81427
  · exact w 1987 1 c1988
  · exact w 1988 13 c25845
  · exact w 1989 5 c9946
  · exact w 1990 5 c9951
  · exact w 1991 24 c47785
  · exact w 1992 14 c27889
  · exact w 1993 9 c17938
  · exact w 1994 32 c63809
  · exact w 1995 14 c27931
  · exact w 1996 1 c1997
  · exact w 1997 7 c13980
  · exact w 1998 12 c23977
  · exact w 1999 7 c13994
  · exact w 2000 4 c8001
end
end

private theorem g0 (n b : ℕ) (hb : 0 ≤ b) (hu : b ≤ 9)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)

private theorem g1 (n b : ℕ) (hb : 10 ≤ b) (hu : b ≤ 19)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block10 n (by omega) (by omega)
  · exact block11 n (by omega) (by omega)
  · exact block12 n (by omega) (by omega)
  · exact block13 n (by omega) (by omega)
  · exact block14 n (by omega) (by omega)
  · exact block15 n (by omega) (by omega)
  · exact block16 n (by omega) (by omega)
  · exact block17 n (by omega) (by omega)
  · exact block18 n (by omega) (by omega)
  · exact block19 n (by omega) (by omega)

private theorem g2 (n b : ℕ) (hb : 20 ≤ b) (hu : b ≤ 29)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block20 n (by omega) (by omega)
  · exact block21 n (by omega) (by omega)
  · exact block22 n (by omega) (by omega)
  · exact block23 n (by omega) (by omega)
  · exact block24 n (by omega) (by omega)
  · exact block25 n (by omega) (by omega)
  · exact block26 n (by omega) (by omega)
  · exact block27 n (by omega) (by omega)
  · exact block28 n (by omega) (by omega)
  · exact block29 n (by omega) (by omega)

private theorem g3 (n b : ℕ) (hb : 30 ≤ b) (hu : b ≤ 39)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block30 n (by omega) (by omega)
  · exact block31 n (by omega) (by omega)
  · exact block32 n (by omega) (by omega)
  · exact block33 n (by omega) (by omega)
  · exact block34 n (by omega) (by omega)
  · exact block35 n (by omega) (by omega)
  · exact block36 n (by omega) (by omega)
  · exact block37 n (by omega) (by omega)
  · exact block38 n (by omega) (by omega)
  · exact block39 n (by omega) (by omega)

private theorem g4 (n b : ℕ) (hb : 40 ≤ b) (hu : b ≤ 49)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block40 n (by omega) (by omega)
  · exact block41 n (by omega) (by omega)
  · exact block42 n (by omega) (by omega)
  · exact block43 n (by omega) (by omega)
  · exact block44 n (by omega) (by omega)
  · exact block45 n (by omega) (by omega)
  · exact block46 n (by omega) (by omega)
  · exact block47 n (by omega) (by omega)
  · exact block48 n (by omega) (by omega)
  · exact block49 n (by omega) (by omega)

private theorem g5 (n b : ℕ) (hb : 50 ≤ b) (hu : b ≤ 59)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block50 n (by omega) (by omega)
  · exact block51 n (by omega) (by omega)
  · exact block52 n (by omega) (by omega)
  · exact block53 n (by omega) (by omega)
  · exact block54 n (by omega) (by omega)
  · exact block55 n (by omega) (by omega)
  · exact block56 n (by omega) (by omega)
  · exact block57 n (by omega) (by omega)
  · exact block58 n (by omega) (by omega)
  · exact block59 n (by omega) (by omega)

private theorem g6 (n b : ℕ) (hb : 60 ≤ b) (hu : b ≤ 69)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block60 n (by omega) (by omega)
  · exact block61 n (by omega) (by omega)
  · exact block62 n (by omega) (by omega)
  · exact block63 n (by omega) (by omega)
  · exact block64 n (by omega) (by omega)
  · exact block65 n (by omega) (by omega)
  · exact block66 n (by omega) (by omega)
  · exact block67 n (by omega) (by omega)
  · exact block68 n (by omega) (by omega)
  · exact block69 n (by omega) (by omega)

private theorem g7 (n b : ℕ) (hb : 70 ≤ b) (hu : b ≤ 79)
    (hl : 25 * b + 6 ≤ n)
    (hh : n ≤ 25 * b + 30)
    (hmax : n ≤ 2000) : claim n := by
  interval_cases b
  · exact block70 n (by omega) (by omega)
  · exact block71 n (by omega) (by omega)
  · exact block72 n (by omega) (by omega)
  · exact block73 n (by omega) (by omega)
  · exact block74 n (by omega) (by omega)
  · exact block75 n (by omega) (by omega)
  · exact block76 n (by omega) (by omega)
  · exact block77 n (by omega) (by omega)
  · exact block78 n (by omega) (by omega)
  · exact block79 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a237712_R1.H1 := by
  intro n hn hmax
  change claim n
  let b := (n - 6) / 25
  let g := b / 10
  have hlo : 25 * b + 6 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 30 := by dsimp [b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hb₃ : b < 80 := by dsimp [b]; omega
  have hg : g < 8 := by dsimp [g]; omega
  clear_value g b
  interval_cases g
  · exact g0 n b (by omega) (by omega) hlo hhi hmax
  · exact g1 n b (by omega) (by omega) hlo hhi hmax
  · exact g2 n b (by omega) (by omega) hlo hhi hmax
  · exact g3 n b (by omega) (by omega) hlo hhi hmax
  · exact g4 n b (by omega) (by omega) hlo hhi hmax
  · exact g5 n b (by omega) (by omega) hlo hhi hmax
  · exact g6 n b (by omega) (by omega) hlo hhi hmax
  · exact g7 n b (by omega) (by omega) hlo hhi hmax
