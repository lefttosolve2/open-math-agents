import OMAReductions.R_oeis_a247867_R1

-- Step oeis-a247867.R1.H1: hypothesis H1 of reduction oeis-a247867.R1
-- Credit: @richardhazinski-create

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  unfold OMA.R_oeis_a247867_R1.H1
  intro k hk1000 hk hk2 h5
  -- A lesser twin prime k ≥ 5 satisfies k ≡ 5 (mod 6).
  have h2 : k % 2 = 1 := by
    by_contra h
    rcases hk.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
  have h3 : k % 3 ≠ 0 := by
    intro h
    rcases hk.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3' : (k + 2) % 3 ≠ 0 := by
    intro h
    rcases hk2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h6 : k % 6 = 5 := by
    have hlt : k % 6 < 6 := Nat.mod_lt k (by norm_num)
    interval_cases hr : k % 6 <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 6 * m + 5 := ⟨k / 6, by omega⟩
  have hm : m ≤ 165 := by omega
  clear h2 h3 h3' h5
  -- 166 cases m = 0, …, 165 (k = 6m + 5 = 5, 11, …, 995), in increasing order.
  interval_cases m
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩  -- k = 5
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩  -- k = 11
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩  -- k = 17
  · norm_num at hk2  -- k + 2 = 25
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩  -- k = 29
  · norm_num at hk  -- k = 35
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩  -- k = 41
  · norm_num at hk2  -- k + 2 = 49
  · norm_num at hk2  -- k + 2 = 55
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩  -- k = 59
  · norm_num at hk  -- k = 65
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩  -- k = 71
  · norm_num at hk  -- k = 77
  · norm_num at hk2  -- k + 2 = 85
  · norm_num at hk2  -- k + 2 = 91
  · norm_num at hk  -- k = 95
  · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩  -- k = 101
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩  -- k = 107
  · norm_num at hk2  -- k + 2 = 115
  · norm_num at hk  -- k = 119
  · norm_num at hk  -- k = 125
  · norm_num at hk2  -- k + 2 = 133
  · exact ⟨1607, by norm_num, by norm_num, by norm_num⟩  -- k = 137
  · norm_num at hk  -- k = 143
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩  -- k = 149
  · norm_num at hk  -- k = 155
  · norm_num at hk  -- k = 161
  · norm_num at hk2  -- k + 2 = 169
  · norm_num at hk2  -- k + 2 = 175
  · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩  -- k = 179
  · norm_num at hk  -- k = 185
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩  -- k = 191
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩  -- k = 197
  · norm_num at hk  -- k = 203
  · norm_num at hk  -- k = 209
  · norm_num at hk  -- k = 215
  · norm_num at hk  -- k = 221
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩  -- k = 227
  · norm_num at hk2  -- k + 2 = 235
  · exact ⟨3697, by norm_num, by norm_num, by norm_num⟩  -- k = 239
  · norm_num at hk  -- k = 245
  · norm_num at hk2  -- k + 2 = 253
  · norm_num at hk2  -- k + 2 = 259
  · norm_num at hk2  -- k + 2 = 265
  · exact ⟨4421, by norm_num, by norm_num, by norm_num⟩  -- k = 269
  · norm_num at hk  -- k = 275
  · exact ⟨4721, by norm_num, by norm_num, by norm_num⟩  -- k = 281
  · norm_num at hk  -- k = 287
  · norm_num at hk2  -- k + 2 = 295
  · norm_num at hk  -- k = 299
  · norm_num at hk  -- k = 305
  · exact ⟨5501, by norm_num, by norm_num, by norm_num⟩  -- k = 311
  · norm_num at hk2  -- k + 2 = 319
  · norm_num at hk  -- k = 323
  · norm_num at hk  -- k = 329
  · norm_num at hk  -- k = 335
  · norm_num at hk  -- k = 341
  · exact ⟨6469, by norm_num, by norm_num, by norm_num⟩  -- k = 347
  · norm_num at hk2  -- k + 2 = 355
  · norm_num at hk2  -- k + 2 = 361
  · norm_num at hk  -- k = 365
  · norm_num at hk  -- k = 371
  · norm_num at hk  -- k = 377
  · norm_num at hk2  -- k + 2 = 385
  · norm_num at hk2  -- k + 2 = 391
  · norm_num at hk  -- k = 395
  · norm_num at hk2  -- k + 2 = 403
  · norm_num at hk  -- k = 407
  · norm_num at hk  -- k = 413
  · exact ⟨8581, by norm_num, by norm_num, by norm_num⟩  -- k = 419
  · norm_num at hk  -- k = 425
  · exact ⟨8951, by norm_num, by norm_num, by norm_num⟩  -- k = 431
  · norm_num at hk  -- k = 437
  · norm_num at hk2  -- k + 2 = 445
  · norm_num at hk2  -- k + 2 = 451
  · norm_num at hk  -- k = 455
  · exact ⟨9901, by norm_num, by norm_num, by norm_num⟩  -- k = 461
  · norm_num at hk2  -- k + 2 = 469
  · norm_num at hk  -- k = 473
  · norm_num at hk2  -- k + 2 = 481
  · norm_num at hk  -- k = 485
  · norm_num at hk2  -- k + 2 = 493
  · norm_num at hk  -- k = 497
  · norm_num at hk2  -- k + 2 = 505
  · norm_num at hk2  -- k + 2 = 511
  · norm_num at hk  -- k = 515
  · exact ⟨11897, by norm_num, by norm_num, by norm_num⟩  -- k = 521
  · norm_num at hk  -- k = 527
  · norm_num at hk  -- k = 533
  · norm_num at hk  -- k = 539
  · norm_num at hk  -- k = 545
  · norm_num at hk  -- k = 551
  · norm_num at hk2  -- k + 2 = 559
  · norm_num at hk2  -- k + 2 = 565
  · exact ⟨13577, by norm_num, by norm_num, by norm_num⟩  -- k = 569
  · norm_num at hk  -- k = 575
  · norm_num at hk  -- k = 581
  · norm_num at hk2  -- k + 2 = 589
  · norm_num at hk2  -- k + 2 = 595
  · exact ⟨14669, by norm_num, by norm_num, by norm_num⟩  -- k = 599
  · norm_num at hk  -- k = 605
  · norm_num at hk  -- k = 611
  · exact ⟨15329, by norm_num, by norm_num, by norm_num⟩  -- k = 617
  · norm_num at hk  -- k = 623
  · norm_num at hk  -- k = 629
  · norm_num at hk  -- k = 635
  · exact ⟨16229, by norm_num, by norm_num, by norm_num⟩  -- k = 641
  · norm_num at hk2  -- k + 2 = 649
  · norm_num at hk2  -- k + 2 = 655
  · exact ⟨16921, by norm_num, by norm_num, by norm_num⟩  -- k = 659
  · norm_num at hk  -- k = 665
  · norm_num at hk  -- k = 671
  · norm_num at hk2  -- k + 2 = 679
  · norm_num at hk2  -- k + 2 = 685
  · norm_num at hk  -- k = 689
  · norm_num at hk  -- k = 695
  · norm_num at hk2  -- k + 2 = 703
  · norm_num at hk  -- k = 707
  · norm_num at hk  -- k = 713
  · norm_num at hk2  -- k + 2 = 721
  · norm_num at hk  -- k = 725
  · norm_num at hk  -- k = 731
  · norm_num at hk  -- k = 737
  · norm_num at hk2  -- k + 2 = 745
  · norm_num at hk  -- k = 749
  · norm_num at hk  -- k = 755
  · norm_num at hk2  -- k + 2 = 763
  · norm_num at hk  -- k = 767
  · norm_num at hk2  -- k + 2 = 775
  · norm_num at hk  -- k = 779
  · norm_num at hk  -- k = 785
  · norm_num at hk  -- k = 791
  · norm_num at hk2  -- k + 2 = 799
  · norm_num at hk  -- k = 803
  · exact ⟨23011, by norm_num, by norm_num, by norm_num⟩  -- k = 809
  · norm_num at hk  -- k = 815
  · exact ⟨23531, by norm_num, by norm_num, by norm_num⟩  -- k = 821
  · exact ⟨23789, by norm_num, by norm_num, by norm_num⟩  -- k = 827
  · norm_num at hk  -- k = 833
  · norm_num at hk2  -- k + 2 = 841
  · norm_num at hk  -- k = 845
  · norm_num at hk  -- k = 851
  · exact ⟨25097, by norm_num, by norm_num, by norm_num⟩  -- k = 857
  · norm_num at hk2  -- k + 2 = 865
  · norm_num at hk  -- k = 869
  · norm_num at hk  -- k = 875
  · exact ⟨26153, by norm_num, by norm_num, by norm_num⟩  -- k = 881
  · norm_num at hk2  -- k + 2 = 889
  · norm_num at hk  -- k = 893
  · norm_num at hk  -- k = 899
  · norm_num at hk  -- k = 905
  · norm_num at hk2  -- k + 2 = 913
  · norm_num at hk  -- k = 917
  · norm_num at hk  -- k = 923
  · norm_num at hk2  -- k + 2 = 931
  · norm_num at hk  -- k = 935
  · norm_num at hk2  -- k + 2 = 943
  · norm_num at hk2  -- k + 2 = 949
  · norm_num at hk2  -- k + 2 = 955
  · norm_num at hk  -- k = 959
  · norm_num at hk  -- k = 965
  · norm_num at hk2  -- k + 2 = 973
  · norm_num at hk2  -- k + 2 = 979
  · norm_num at hk2  -- k + 2 = 985
  · norm_num at hk  -- k = 989
  · norm_num at hk  -- k = 995
