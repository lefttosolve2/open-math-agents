import OMAReductions.R_oeis_a330073_R1_H1_R1

/-!
Step oeis-a330073.R1.H1.R1.H1. For each listed residue `r` modulo `3125`, write `y = 3125 q + r`.
While the coefficient of `q` is divisible by `5`, the branch of `f` is decided by the constant
term alone, so every iterate is an explicit affine function `A q + B`; the certificate stops at
the first iterate with `A ≤ 3125` and `B < r`, which is then smaller than `y` for every `q`.
Each single step is checked by unfolding `f` and `omega`; one lemma per residue class.
-/

open OMA.S_oeis_a330073

private theorem a330073_cert_71 (y : ℕ) (h : y % 3125 = 71) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 71 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 71) = 18750 * q + 430 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 430) = 3750 * q + 86 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 86) = 22500 * q + 520 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 520) = 4500 * q + 104 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 104) = 27000 * q + 625 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 625) = 5400 * q + 125 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 125) = 1080 * q + 25 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 71))))))) < 3125 * q + 71
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_106 (y : ℕ) (h : y % 3125 = 106) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 106 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 106) = 18750 * q + 640 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 640) = 3750 * q + 128 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 128) = 22500 * q + 770 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 770) = 4500 * q + 154 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 154) = 27000 * q + 925 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 925) = 5400 * q + 185 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 185) = 1080 * q + 37 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 106))))))) < 3125 * q + 106
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_121 (y : ℕ) (h : y % 3125 = 121) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 121 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 121) = 18750 * q + 730 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 730) = 3750 * q + 146 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 146) = 22500 * q + 880 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 880) = 4500 * q + 176 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 176) = 27000 * q + 1060 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1060) = 5400 * q + 212 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 212) = 32400 * q + 1275 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 1275) = 6480 * q + 255 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 255) = 1296 * q + 51 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 121))))))))) < 3125 * q + 121
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_126 (y : ℕ) (h : y % 3125 = 126) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 126 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 126) = 18750 * q + 760 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 760) = 3750 * q + 152 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 152) = 22500 * q + 915 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 915) = 4500 * q + 183 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 183) = 27000 * q + 1100 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1100) = 5400 * q + 220 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 220) = 1080 * q + 44 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 126))))))) < 3125 * q + 126
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_136 (y : ℕ) (h : y % 3125 = 136) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 136 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 136) = 18750 * q + 820 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 820) = 3750 * q + 164 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 164) = 22500 * q + 985 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 985) = 4500 * q + 197 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 197) = 27000 * q + 1185 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1185) = 5400 * q + 237 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 237) = 32400 * q + 1425 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 1425) = 6480 * q + 285 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 285) = 1296 * q + 57 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 136))))))))) < 3125 * q + 136
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_146 (y : ℕ) (h : y % 3125 = 146) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 146 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 146) = 18750 * q + 880 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 880) = 3750 * q + 176 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 176) = 22500 * q + 1060 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1060) = 4500 * q + 212 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 212) = 27000 * q + 1275 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1275) = 5400 * q + 255 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 255) = 1080 * q + 51 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 146))))))) < 3125 * q + 146
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_161 (y : ℕ) (h : y % 3125 = 161) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 161 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 161) = 18750 * q + 970 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 970) = 3750 * q + 194 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 194) = 22500 * q + 1165 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1165) = 4500 * q + 233 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 233) = 27000 * q + 1400 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1400) = 5400 * q + 280 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 280) = 1080 * q + 56 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 161))))))) < 3125 * q + 161
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_181 (y : ℕ) (h : y % 3125 = 181) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 181 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 181) = 18750 * q + 1090 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1090) = 3750 * q + 218 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 218) = 22500 * q + 1310 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1310) = 4500 * q + 262 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 262) = 27000 * q + 1575 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1575) = 5400 * q + 315 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 315) = 1080 * q + 63 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 181))))))) < 3125 * q + 181
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_196 (y : ℕ) (h : y % 3125 = 196) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 196 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 196) = 18750 * q + 1180 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1180) = 3750 * q + 236 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 236) = 22500 * q + 1420 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1420) = 4500 * q + 284 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 284) = 27000 * q + 1705 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1705) = 5400 * q + 341 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 341) = 32400 * q + 2050 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 2050) = 6480 * q + 410 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 410) = 1296 * q + 82 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 196))))))))) < 3125 * q + 196
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_201 (y : ℕ) (h : y % 3125 = 201) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 201 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 201) = 18750 * q + 1210 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1210) = 3750 * q + 242 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 242) = 22500 * q + 1455 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1455) = 4500 * q + 291 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 291) = 27000 * q + 1750 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1750) = 5400 * q + 350 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 350) = 1080 * q + 70 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 201))))))) < 3125 * q + 201
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_206 (y : ℕ) (h : y % 3125 = 206) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 206 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 206) = 18750 * q + 1240 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1240) = 3750 * q + 248 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 248) = 22500 * q + 1490 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1490) = 4500 * q + 298 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 298) = 27000 * q + 1790 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 1790) = 5400 * q + 358 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 358) = 32400 * q + 2150 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 2150) = 6480 * q + 430 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 430) = 1296 * q + 86 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 206))))))))) < 3125 * q + 206
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_236 (y : ℕ) (h : y % 3125 = 236) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 236 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 236) = 18750 * q + 1420 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1420) = 3750 * q + 284 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 284) = 22500 * q + 1705 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1705) = 4500 * q + 341 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 341) = 27000 * q + 2050 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 2050) = 5400 * q + 410 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 410) = 1080 * q + 82 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 236))))))) < 3125 * q + 236
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_276 (y : ℕ) (h : y % 3125 = 276) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 276 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 276) = 18750 * q + 1660 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1660) = 3750 * q + 332 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 332) = 22500 * q + 1995 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 1995) = 4500 * q + 399 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 399) = 27000 * q + 2395 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 2395) = 5400 * q + 479 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 479) = 32400 * q + 2875 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 2875) = 6480 * q + 575 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 575) = 1296 * q + 115 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 276))))))))) < 3125 * q + 276
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_326 (y : ℕ) (h : y % 3125 = 326) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 326 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 326) = 18750 * q + 1960 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 1960) = 3750 * q + 392 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 392) = 22500 * q + 2355 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 2355) = 4500 * q + 471 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 471) = 27000 * q + 2830 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 2830) = 5400 * q + 566 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 566) = 32400 * q + 3400 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 3400) = 6480 * q + 680 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 680) = 1296 * q + 136 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 326))))))))) < 3125 * q + 326
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_396 (y : ℕ) (h : y % 3125 = 396) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 396 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 396) = 18750 * q + 2380 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2380) = 3750 * q + 476 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 476) = 22500 * q + 2860 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 2860) = 4500 * q + 572 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 572) = 27000 * q + 3435 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3435) = 5400 * q + 687 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 687) = 32400 * q + 4125 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 4125) = 6480 * q + 825 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 825) = 1296 * q + 165 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 396))))))))) < 3125 * q + 396
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_401 (y : ℕ) (h : y % 3125 = 401) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 401 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 401) = 18750 * q + 2410 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2410) = 3750 * q + 482 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 482) = 22500 * q + 2895 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 2895) = 4500 * q + 579 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 579) = 27000 * q + 3475 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3475) = 5400 * q + 695 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 695) = 1080 * q + 139 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 401))))))) < 3125 * q + 401
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_406 (y : ℕ) (h : y % 3125 = 406) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 406 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 406) = 18750 * q + 2440 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2440) = 3750 * q + 488 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 488) = 22500 * q + 2930 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 2930) = 4500 * q + 586 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 586) = 27000 * q + 3520 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3520) = 5400 * q + 704 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 704) = 32400 * q + 4225 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 4225) = 6480 * q + 845 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 845) = 1296 * q + 169 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 406))))))))) < 3125 * q + 406
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_411 (y : ℕ) (h : y % 3125 = 411) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 411 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 411) = 18750 * q + 2470 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2470) = 3750 * q + 494 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 494) = 22500 * q + 2965 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 2965) = 4500 * q + 593 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 593) = 27000 * q + 3560 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3560) = 5400 * q + 712 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 712) = 32400 * q + 4275 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 4275) = 6480 * q + 855 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 855) = 1296 * q + 171 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 411))))))))) < 3125 * q + 411
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_421 (y : ℕ) (h : y % 3125 = 421) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 421 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 421) = 18750 * q + 2530 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2530) = 3750 * q + 506 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 506) = 22500 * q + 3040 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3040) = 4500 * q + 608 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 608) = 27000 * q + 3650 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3650) = 5400 * q + 730 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 730) = 1080 * q + 146 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 421))))))) < 3125 * q + 421
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_436 (y : ℕ) (h : y % 3125 = 436) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 436 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 436) = 18750 * q + 2620 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2620) = 3750 * q + 524 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 524) = 22500 * q + 3145 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3145) = 4500 * q + 629 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 629) = 27000 * q + 3775 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3775) = 5400 * q + 755 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 755) = 1080 * q + 151 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 436))))))) < 3125 * q + 436
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_456 (y : ℕ) (h : y % 3125 = 456) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 456 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 456) = 18750 * q + 2740 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2740) = 3750 * q + 548 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 548) = 22500 * q + 3290 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3290) = 4500 * q + 658 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 658) = 27000 * q + 3950 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 3950) = 5400 * q + 790 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 790) = 1080 * q + 158 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 456))))))) < 3125 * q + 456
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_476 (y : ℕ) (h : y % 3125 = 476) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 476 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 476) = 18750 * q + 2860 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2860) = 3750 * q + 572 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 572) = 22500 * q + 3435 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3435) = 4500 * q + 687 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 687) = 27000 * q + 4125 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 4125) = 5400 * q + 825 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 825) = 1080 * q + 165 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 476))))))) < 3125 * q + 476
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_481 (y : ℕ) (h : y % 3125 = 481) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 481 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 481) = 18750 * q + 2890 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2890) = 3750 * q + 578 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 578) = 22500 * q + 3470 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3470) = 4500 * q + 694 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 694) = 27000 * q + 4165 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 4165) = 5400 * q + 833 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 833) = 32400 * q + 5000 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 5000) = 6480 * q + 1000 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1000) = 1296 * q + 200 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 481))))))))) < 3125 * q + 481
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_496 (y : ℕ) (h : y % 3125 = 496) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 496 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 496) = 18750 * q + 2980 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 2980) = 3750 * q + 596 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 596) = 22500 * q + 3580 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3580) = 4500 * q + 716 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 716) = 27000 * q + 4300 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 4300) = 5400 * q + 860 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 860) = 1080 * q + 172 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 496))))))) < 3125 * q + 496
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_511 (y : ℕ) (h : y % 3125 = 511) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 511 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 511) = 18750 * q + 3070 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 3070) = 3750 * q + 614 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 614) = 22500 * q + 3685 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3685) = 4500 * q + 737 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 737) = 27000 * q + 4425 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 4425) = 5400 * q + 885 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 885) = 1080 * q + 177 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 511))))))) < 3125 * q + 511
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_531 (y : ℕ) (h : y % 3125 = 531) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 531 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 531) = 18750 * q + 3190 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 3190) = 3750 * q + 638 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 638) = 22500 * q + 3830 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 3830) = 4500 * q + 766 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 766) = 27000 * q + 4600 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 4600) = 5400 * q + 920 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 920) = 1080 * q + 184 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 531))))))) < 3125 * q + 531
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_601 (y : ℕ) (h : y % 3125 = 601) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 601 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 601) = 18750 * q + 3610 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 3610) = 3750 * q + 722 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 722) = 22500 * q + 4335 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 4335) = 4500 * q + 867 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 867) = 27000 * q + 5205 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 5205) = 5400 * q + 1041 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1041) = 32400 * q + 6250 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 6250) = 6480 * q + 1250 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1250) = 1296 * q + 250 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 601))))))))) < 3125 * q + 601
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_611 (y : ℕ) (h : y % 3125 = 611) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 611 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 611) = 18750 * q + 3670 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 3670) = 3750 * q + 734 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 734) = 22500 * q + 4405 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 4405) = 4500 * q + 881 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 881) = 27000 * q + 5290 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 5290) = 5400 * q + 1058 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1058) = 32400 * q + 6350 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 6350) = 6480 * q + 1270 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1270) = 1296 * q + 254 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 611))))))))) < 3125 * q + 611
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_671 (y : ℕ) (h : y % 3125 = 671) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 671 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 671) = 18750 * q + 4030 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4030) = 3750 * q + 806 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 806) = 22500 * q + 4840 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 4840) = 4500 * q + 968 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 968) = 27000 * q + 5810 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 5810) = 5400 * q + 1162 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1162) = 32400 * q + 6975 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 6975) = 6480 * q + 1395 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1395) = 1296 * q + 279 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 671))))))))) < 3125 * q + 671
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_681 (y : ℕ) (h : y % 3125 = 681) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 681 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 681) = 18750 * q + 4090 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4090) = 3750 * q + 818 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 818) = 22500 * q + 4910 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 4910) = 4500 * q + 982 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 982) = 27000 * q + 5895 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 5895) = 5400 * q + 1179 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1179) = 32400 * q + 7075 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 7075) = 6480 * q + 1415 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1415) = 1296 * q + 283 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 681))))))))) < 3125 * q + 681
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_686 (y : ℕ) (h : y % 3125 = 686) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 686 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 686) = 18750 * q + 4120 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4120) = 3750 * q + 824 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 824) = 22500 * q + 4945 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 4945) = 4500 * q + 989 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 989) = 27000 * q + 5935 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 5935) = 5400 * q + 1187 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1187) = 32400 * q + 7125 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 7125) = 6480 * q + 1425 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1425) = 1296 * q + 285 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 686))))))))) < 3125 * q + 686
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_696 (y : ℕ) (h : y % 3125 = 696) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 696 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 696) = 18750 * q + 4180 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4180) = 3750 * q + 836 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 836) = 22500 * q + 5020 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5020) = 4500 * q + 1004 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1004) = 27000 * q + 6025 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6025) = 5400 * q + 1205 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1205) = 1080 * q + 241 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 696))))))) < 3125 * q + 696
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_731 (y : ℕ) (h : y % 3125 = 731) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 731 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 731) = 18750 * q + 4390 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4390) = 3750 * q + 878 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 878) = 22500 * q + 5270 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5270) = 4500 * q + 1054 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1054) = 27000 * q + 6325 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6325) = 5400 * q + 1265 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1265) = 1080 * q + 253 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 731))))))) < 3125 * q + 731
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_751 (y : ℕ) (h : y % 3125 = 751) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 751 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 751) = 18750 * q + 4510 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4510) = 3750 * q + 902 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 902) = 22500 * q + 5415 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5415) = 4500 * q + 1083 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1083) = 27000 * q + 6500 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6500) = 5400 * q + 1300 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1300) = 1080 * q + 260 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 751))))))) < 3125 * q + 751
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_771 (y : ℕ) (h : y % 3125 = 771) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 771 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 771) = 18750 * q + 4630 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4630) = 3750 * q + 926 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 926) = 22500 * q + 5560 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5560) = 4500 * q + 1112 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1112) = 27000 * q + 6675 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6675) = 5400 * q + 1335 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1335) = 1080 * q + 267 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 771))))))) < 3125 * q + 771
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_786 (y : ℕ) (h : y % 3125 = 786) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 786 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 786) = 18750 * q + 4720 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4720) = 3750 * q + 944 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 944) = 22500 * q + 5665 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5665) = 4500 * q + 1133 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1133) = 27000 * q + 6800 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6800) = 5400 * q + 1360 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1360) = 1080 * q + 272 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 786))))))) < 3125 * q + 786
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_806 (y : ℕ) (h : y % 3125 = 806) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 806 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 806) = 18750 * q + 4840 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4840) = 3750 * q + 968 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 968) = 22500 * q + 5810 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5810) = 4500 * q + 1162 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1162) = 27000 * q + 6975 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 6975) = 5400 * q + 1395 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1395) = 1080 * q + 279 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 806))))))) < 3125 * q + 806
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_826 (y : ℕ) (h : y % 3125 = 826) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 826 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 826) = 18750 * q + 4960 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 4960) = 3750 * q + 992 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 992) = 22500 * q + 5955 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 5955) = 4500 * q + 1191 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1191) = 27000 * q + 7150 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 7150) = 5400 * q + 1430 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1430) = 1080 * q + 286 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 826))))))) < 3125 * q + 826
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_861 (y : ℕ) (h : y % 3125 = 861) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 861 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 861) = 18750 * q + 5170 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5170) = 3750 * q + 1034 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1034) = 22500 * q + 6205 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6205) = 4500 * q + 1241 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1241) = 27000 * q + 7450 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 7450) = 5400 * q + 1490 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1490) = 1080 * q + 298 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 861))))))) < 3125 * q + 861
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_871 (y : ℕ) (h : y % 3125 = 871) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 871 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 871) = 18750 * q + 5230 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5230) = 3750 * q + 1046 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1046) = 22500 * q + 6280 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6280) = 4500 * q + 1256 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1256) = 27000 * q + 7540 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 7540) = 5400 * q + 1508 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1508) = 32400 * q + 9050 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 9050) = 6480 * q + 1810 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1810) = 1296 * q + 362 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 871))))))))) < 3125 * q + 871
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_876 (y : ℕ) (h : y % 3125 = 876) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 876 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 876) = 18750 * q + 5260 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5260) = 3750 * q + 1052 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1052) = 22500 * q + 6315 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6315) = 4500 * q + 1263 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1263) = 27000 * q + 7580 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 7580) = 5400 * q + 1516 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1516) = 32400 * q + 9100 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 9100) = 6480 * q + 1820 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1820) = 1296 * q + 364 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 876))))))))) < 3125 * q + 876
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_886 (y : ℕ) (h : y % 3125 = 886) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 886 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 886) = 18750 * q + 5320 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5320) = 3750 * q + 1064 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1064) = 22500 * q + 6385 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6385) = 4500 * q + 1277 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1277) = 27000 * q + 7665 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 7665) = 5400 * q + 1533 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1533) = 32400 * q + 9200 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 9200) = 6480 * q + 1840 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1840) = 1296 * q + 368 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 886))))))))) < 3125 * q + 886
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_946 (y : ℕ) (h : y % 3125 = 946) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 946 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 946) = 18750 * q + 5680 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5680) = 3750 * q + 1136 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1136) = 22500 * q + 6820 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6820) = 4500 * q + 1364 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1364) = 27000 * q + 8185 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 8185) = 5400 * q + 1637 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1637) = 32400 * q + 9825 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 9825) = 6480 * q + 1965 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1965) = 1296 * q + 393 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 946))))))))) < 3125 * q + 946
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_956 (y : ℕ) (h : y % 3125 = 956) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 956 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 956) = 18750 * q + 5740 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 5740) = 3750 * q + 1148 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1148) = 22500 * q + 6890 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 6890) = 4500 * q + 1378 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1378) = 27000 * q + 8270 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 8270) = 5400 * q + 1654 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1654) = 32400 * q + 9925 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 9925) = 6480 * q + 1985 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 1985) = 1296 * q + 397 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 956))))))))) < 3125 * q + 956
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1026 (y : ℕ) (h : y % 3125 = 1026) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1026 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1026) = 18750 * q + 6160 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6160) = 3750 * q + 1232 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1232) = 22500 * q + 7395 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7395) = 4500 * q + 1479 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1479) = 27000 * q + 8875 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 8875) = 5400 * q + 1775 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1775) = 1080 * q + 355 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1026))))))) < 3125 * q + 1026
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1046 (y : ℕ) (h : y % 3125 = 1046) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1046 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1046) = 18750 * q + 6280 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6280) = 3750 * q + 1256 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1256) = 22500 * q + 7540 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7540) = 4500 * q + 1508 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1508) = 27000 * q + 9050 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9050) = 5400 * q + 1810 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1810) = 1080 * q + 362 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1046))))))) < 3125 * q + 1046
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1061 (y : ℕ) (h : y % 3125 = 1061) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1061 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1061) = 18750 * q + 6370 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6370) = 3750 * q + 1274 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1274) = 22500 * q + 7645 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7645) = 4500 * q + 1529 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1529) = 27000 * q + 9175 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9175) = 5400 * q + 1835 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1835) = 1080 * q + 367 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1061))))))) < 3125 * q + 1061
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1076 (y : ℕ) (h : y % 3125 = 1076) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1076 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1076) = 18750 * q + 6460 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6460) = 3750 * q + 1292 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1292) = 22500 * q + 7755 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7755) = 4500 * q + 1551 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1551) = 27000 * q + 9310 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9310) = 5400 * q + 1862 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1862) = 32400 * q + 11175 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 11175) = 6480 * q + 2235 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2235) = 1296 * q + 447 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1076))))))))) < 3125 * q + 1076
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1081 (y : ℕ) (h : y % 3125 = 1081) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1081 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1081) = 18750 * q + 6490 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6490) = 3750 * q + 1298 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1298) = 22500 * q + 7790 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7790) = 4500 * q + 1558 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1558) = 27000 * q + 9350 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9350) = 5400 * q + 1870 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1870) = 1080 * q + 374 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1081))))))) < 3125 * q + 1081
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1101 (y : ℕ) (h : y % 3125 = 1101) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1101 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1101) = 18750 * q + 6610 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6610) = 3750 * q + 1322 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1322) = 22500 * q + 7935 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 7935) = 4500 * q + 1587 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1587) = 27000 * q + 9525 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9525) = 5400 * q + 1905 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1905) = 1080 * q + 381 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1101))))))) < 3125 * q + 1101
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1121 (y : ℕ) (h : y % 3125 = 1121) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1121 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1121) = 18750 * q + 6730 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6730) = 3750 * q + 1346 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1346) = 22500 * q + 8080 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8080) = 4500 * q + 1616 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1616) = 27000 * q + 9700 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9700) = 5400 * q + 1940 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1940) = 1080 * q + 388 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1121))))))) < 3125 * q + 1121
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1136 (y : ℕ) (h : y % 3125 = 1136) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1136 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1136) = 18750 * q + 6820 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6820) = 3750 * q + 1364 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1364) = 22500 * q + 8185 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8185) = 4500 * q + 1637 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1637) = 27000 * q + 9825 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9825) = 5400 * q + 1965 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1965) = 1080 * q + 393 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1136))))))) < 3125 * q + 1136
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1146 (y : ℕ) (h : y % 3125 = 1146) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1146 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1146) = 18750 * q + 6880 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6880) = 3750 * q + 1376 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1376) = 22500 * q + 8260 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8260) = 4500 * q + 1652 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1652) = 27000 * q + 9915 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9915) = 5400 * q + 1983 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1983) = 32400 * q + 11900 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 11900) = 6480 * q + 2380 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2380) = 1296 * q + 476 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1146))))))))) < 3125 * q + 1146
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1151 (y : ℕ) (h : y % 3125 = 1151) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1151 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1151) = 18750 * q + 6910 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6910) = 3750 * q + 1382 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1382) = 22500 * q + 8295 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8295) = 4500 * q + 1659 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1659) = 27000 * q + 9955 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 9955) = 5400 * q + 1991 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 1991) = 32400 * q + 11950 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 11950) = 6480 * q + 2390 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2390) = 1296 * q + 478 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1151))))))))) < 3125 * q + 1151
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1156 (y : ℕ) (h : y % 3125 = 1156) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1156 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1156) = 18750 * q + 6940 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6940) = 3750 * q + 1388 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1388) = 22500 * q + 8330 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8330) = 4500 * q + 1666 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1666) = 27000 * q + 10000 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 10000) = 5400 * q + 2000 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2000) = 1080 * q + 400 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1156))))))) < 3125 * q + 1156
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1161 (y : ℕ) (h : y % 3125 = 1161) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1161 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1161) = 18750 * q + 6970 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 6970) = 3750 * q + 1394 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1394) = 22500 * q + 8365 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8365) = 4500 * q + 1673 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1673) = 27000 * q + 10040 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 10040) = 5400 * q + 2008 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2008) = 32400 * q + 12050 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 12050) = 6480 * q + 2410 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2410) = 1296 * q + 482 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1161))))))))) < 3125 * q + 1161
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1231 (y : ℕ) (h : y % 3125 = 1231) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1231 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1231) = 18750 * q + 7390 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 7390) = 3750 * q + 1478 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1478) = 22500 * q + 8870 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 8870) = 4500 * q + 1774 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1774) = 27000 * q + 10645 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 10645) = 5400 * q + 2129 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2129) = 32400 * q + 12775 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 12775) = 6480 * q + 2555 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2555) = 1296 * q + 511 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1231))))))))) < 3125 * q + 1231
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1281 (y : ℕ) (h : y % 3125 = 1281) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1281 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1281) = 18750 * q + 7690 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 7690) = 3750 * q + 1538 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1538) = 22500 * q + 9230 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9230) = 4500 * q + 1846 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1846) = 27000 * q + 11080 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11080) = 5400 * q + 2216 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2216) = 32400 * q + 13300 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 13300) = 6480 * q + 2660 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2660) = 1296 * q + 532 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1281))))))))) < 3125 * q + 1281
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1321 (y : ℕ) (h : y % 3125 = 1321) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1321 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1321) = 18750 * q + 7930 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 7930) = 3750 * q + 1586 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1586) = 22500 * q + 9520 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9520) = 4500 * q + 1904 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1904) = 27000 * q + 11425 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11425) = 5400 * q + 2285 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2285) = 1080 * q + 457 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1321))))))) < 3125 * q + 1321
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1351 (y : ℕ) (h : y % 3125 = 1351) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1351 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1351) = 18750 * q + 8110 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8110) = 3750 * q + 1622 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1622) = 22500 * q + 9735 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9735) = 4500 * q + 1947 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1947) = 27000 * q + 11685 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11685) = 5400 * q + 2337 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2337) = 32400 * q + 14025 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 14025) = 6480 * q + 2805 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2805) = 1296 * q + 561 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1351))))))))) < 3125 * q + 1351
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1356 (y : ℕ) (h : y % 3125 = 1356) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1356 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1356) = 18750 * q + 8140 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8140) = 3750 * q + 1628 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1628) = 22500 * q + 9770 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9770) = 4500 * q + 1954 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1954) = 27000 * q + 11725 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11725) = 5400 * q + 2345 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2345) = 1080 * q + 469 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1356))))))) < 3125 * q + 1356
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1361 (y : ℕ) (h : y % 3125 = 1361) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1361 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1361) = 18750 * q + 8170 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8170) = 3750 * q + 1634 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1634) = 22500 * q + 9805 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9805) = 4500 * q + 1961 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1961) = 27000 * q + 11770 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11770) = 5400 * q + 2354 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2354) = 32400 * q + 14125 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 14125) = 6480 * q + 2825 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2825) = 1296 * q + 565 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1361))))))))) < 3125 * q + 1361
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1376 (y : ℕ) (h : y % 3125 = 1376) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1376 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1376) = 18750 * q + 8260 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8260) = 3750 * q + 1652 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1652) = 22500 * q + 9915 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 9915) = 4500 * q + 1983 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 1983) = 27000 * q + 11900 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 11900) = 5400 * q + 2380 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2380) = 1080 * q + 476 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1376))))))) < 3125 * q + 1376
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1396 (y : ℕ) (h : y % 3125 = 1396) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1396 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1396) = 18750 * q + 8380 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8380) = 3750 * q + 1676 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1676) = 22500 * q + 10060 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10060) = 4500 * q + 2012 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2012) = 27000 * q + 12075 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12075) = 5400 * q + 2415 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2415) = 1080 * q + 483 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1396))))))) < 3125 * q + 1396
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1411 (y : ℕ) (h : y % 3125 = 1411) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1411 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1411) = 18750 * q + 8470 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8470) = 3750 * q + 1694 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1694) = 22500 * q + 10165 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10165) = 4500 * q + 2033 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2033) = 27000 * q + 12200 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12200) = 5400 * q + 2440 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2440) = 1080 * q + 488 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1411))))))) < 3125 * q + 1411
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1421 (y : ℕ) (h : y % 3125 = 1421) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1421 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1421) = 18750 * q + 8530 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8530) = 3750 * q + 1706 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1706) = 22500 * q + 10240 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10240) = 4500 * q + 2048 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2048) = 27000 * q + 12290 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12290) = 5400 * q + 2458 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2458) = 32400 * q + 14750 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 14750) = 6480 * q + 2950 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2950) = 1296 * q + 590 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1421))))))))) < 3125 * q + 1421
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1431 (y : ℕ) (h : y % 3125 = 1431) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1431 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1431) = 18750 * q + 8590 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8590) = 3750 * q + 1718 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1718) = 22500 * q + 10310 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10310) = 4500 * q + 2062 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2062) = 27000 * q + 12375 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12375) = 5400 * q + 2475 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2475) = 1080 * q + 495 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1431))))))) < 3125 * q + 1431
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1436 (y : ℕ) (h : y % 3125 = 1436) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1436 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1436) = 18750 * q + 8620 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8620) = 3750 * q + 1724 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1724) = 22500 * q + 10345 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10345) = 4500 * q + 2069 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2069) = 27000 * q + 12415 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12415) = 5400 * q + 2483 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2483) = 32400 * q + 14900 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 14900) = 6480 * q + 2980 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 2980) = 1296 * q + 596 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1436))))))))) < 3125 * q + 1436
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1451 (y : ℕ) (h : y % 3125 = 1451) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1451 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1451) = 18750 * q + 8710 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8710) = 3750 * q + 1742 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1742) = 22500 * q + 10455 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10455) = 4500 * q + 2091 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2091) = 27000 * q + 12550 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12550) = 5400 * q + 2510 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2510) = 1080 * q + 502 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1451))))))) < 3125 * q + 1451
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1486 (y : ℕ) (h : y % 3125 = 1486) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1486 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1486) = 18750 * q + 8920 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 8920) = 3750 * q + 1784 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1784) = 22500 * q + 10705 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 10705) = 4500 * q + 2141 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2141) = 27000 * q + 12850 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 12850) = 5400 * q + 2570 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2570) = 1080 * q + 514 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1486))))))) < 3125 * q + 1486
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1556 (y : ℕ) (h : y % 3125 = 1556) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1556 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1556) = 18750 * q + 9340 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 9340) = 3750 * q + 1868 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1868) = 22500 * q + 11210 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 11210) = 4500 * q + 2242 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2242) = 27000 * q + 13455 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 13455) = 5400 * q + 2691 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2691) = 32400 * q + 16150 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 16150) = 6480 * q + 3230 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3230) = 1296 * q + 646 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1556))))))))) < 3125 * q + 1556
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1621 (y : ℕ) (h : y % 3125 = 1621) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1621 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1621) = 18750 * q + 9730 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 9730) = 3750 * q + 1946 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1946) = 22500 * q + 11680 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 11680) = 4500 * q + 2336 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2336) = 27000 * q + 14020 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14020) = 5400 * q + 2804 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2804) = 32400 * q + 16825 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 16825) = 6480 * q + 3365 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3365) = 1296 * q + 673 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1621))))))))) < 3125 * q + 1621
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1626 (y : ℕ) (h : y % 3125 = 1626) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1626 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1626) = 18750 * q + 9760 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 9760) = 3750 * q + 1952 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1952) = 22500 * q + 11715 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 11715) = 4500 * q + 2343 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2343) = 27000 * q + 14060 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14060) = 5400 * q + 2812 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2812) = 32400 * q + 16875 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 16875) = 6480 * q + 3375 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3375) = 1296 * q + 675 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1626))))))))) < 3125 * q + 1626
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1636 (y : ℕ) (h : y % 3125 = 1636) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1636 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1636) = 18750 * q + 9820 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 9820) = 3750 * q + 1964 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1964) = 22500 * q + 11785 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 11785) = 4500 * q + 2357 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2357) = 27000 * q + 14145 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14145) = 5400 * q + 2829 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2829) = 32400 * q + 16975 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 16975) = 6480 * q + 3395 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3395) = 1296 * q + 679 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1636))))))))) < 3125 * q + 1636
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1651 (y : ℕ) (h : y % 3125 = 1651) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1651 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1651) = 18750 * q + 9910 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 9910) = 3750 * q + 1982 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 1982) = 22500 * q + 11895 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 11895) = 4500 * q + 2379 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2379) = 27000 * q + 14275 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14275) = 5400 * q + 2855 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2855) = 1080 * q + 571 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1651))))))) < 3125 * q + 1651
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1671 (y : ℕ) (h : y % 3125 = 1671) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1671 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1671) = 18750 * q + 10030 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10030) = 3750 * q + 2006 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2006) = 22500 * q + 12040 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12040) = 4500 * q + 2408 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2408) = 27000 * q + 14450 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14450) = 5400 * q + 2890 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2890) = 1080 * q + 578 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1671))))))) < 3125 * q + 1671
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1686 (y : ℕ) (h : y % 3125 = 1686) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1686 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1686) = 18750 * q + 10120 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10120) = 3750 * q + 2024 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2024) = 22500 * q + 12145 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12145) = 4500 * q + 2429 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2429) = 27000 * q + 14575 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14575) = 5400 * q + 2915 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2915) = 1080 * q + 583 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1686))))))) < 3125 * q + 1686
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1696 (y : ℕ) (h : y % 3125 = 1696) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1696 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1696) = 18750 * q + 10180 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10180) = 3750 * q + 2036 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2036) = 22500 * q + 12220 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12220) = 4500 * q + 2444 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2444) = 27000 * q + 14665 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14665) = 5400 * q + 2933 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2933) = 32400 * q + 17600 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 17600) = 6480 * q + 3520 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3520) = 1296 * q + 704 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1696))))))))) < 3125 * q + 1696
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1706 (y : ℕ) (h : y % 3125 = 1706) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1706 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1706) = 18750 * q + 10240 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10240) = 3750 * q + 2048 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2048) = 22500 * q + 12290 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12290) = 4500 * q + 2458 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2458) = 27000 * q + 14750 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14750) = 5400 * q + 2950 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2950) = 1080 * q + 590 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1706))))))) < 3125 * q + 1706
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1726 (y : ℕ) (h : y % 3125 = 1726) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1726 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1726) = 18750 * q + 10360 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10360) = 3750 * q + 2072 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2072) = 22500 * q + 12435 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12435) = 4500 * q + 2487 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2487) = 27000 * q + 14925 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 14925) = 5400 * q + 2985 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 2985) = 1080 * q + 597 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1726))))))) < 3125 * q + 1726
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1746 (y : ℕ) (h : y % 3125 = 1746) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1746 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1746) = 18750 * q + 10480 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10480) = 3750 * q + 2096 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2096) = 22500 * q + 12580 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12580) = 4500 * q + 2516 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2516) = 27000 * q + 15100 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 15100) = 5400 * q + 3020 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3020) = 1080 * q + 604 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1746))))))) < 3125 * q + 1746
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1761 (y : ℕ) (h : y % 3125 = 1761) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1761 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1761) = 18750 * q + 10570 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10570) = 3750 * q + 2114 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2114) = 22500 * q + 12685 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12685) = 4500 * q + 2537 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2537) = 27000 * q + 15225 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 15225) = 5400 * q + 3045 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3045) = 1080 * q + 609 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1761))))))) < 3125 * q + 1761
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1781 (y : ℕ) (h : y % 3125 = 1781) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1781 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1781) = 18750 * q + 10690 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10690) = 3750 * q + 2138 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2138) = 22500 * q + 12830 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 12830) = 4500 * q + 2566 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2566) = 27000 * q + 15400 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 15400) = 5400 * q + 3080 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3080) = 1080 * q + 616 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1781))))))) < 3125 * q + 1781
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1826 (y : ℕ) (h : y % 3125 = 1826) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1826 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1826) = 18750 * q + 10960 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10960) = 3750 * q + 2192 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2192) = 22500 * q + 13155 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 13155) = 4500 * q + 2631 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2631) = 27000 * q + 15790 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 15790) = 5400 * q + 3158 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3158) = 32400 * q + 18950 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 18950) = 6480 * q + 3790 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3790) = 1296 * q + 758 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1826))))))))) < 3125 * q + 1826
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1831 (y : ℕ) (h : y % 3125 = 1831) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1831 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1831) = 18750 * q + 10990 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 10990) = 3750 * q + 2198 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2198) = 22500 * q + 13190 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 13190) = 4500 * q + 2638 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2638) = 27000 * q + 15830 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 15830) = 5400 * q + 3166 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3166) = 32400 * q + 19000 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 19000) = 6480 * q + 3800 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3800) = 1296 * q + 760 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1831))))))))) < 3125 * q + 1831
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1896 (y : ℕ) (h : y % 3125 = 1896) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1896 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1896) = 18750 * q + 11380 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 11380) = 3750 * q + 2276 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2276) = 22500 * q + 13660 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 13660) = 4500 * q + 2732 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2732) = 27000 * q + 16395 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 16395) = 5400 * q + 3279 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3279) = 32400 * q + 19675 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 19675) = 6480 * q + 3935 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3935) = 1296 * q + 787 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1896))))))))) < 3125 * q + 1896
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1901 (y : ℕ) (h : y % 3125 = 1901) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1901 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1901) = 18750 * q + 11410 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 11410) = 3750 * q + 2282 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2282) = 22500 * q + 13695 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 13695) = 4500 * q + 2739 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2739) = 27000 * q + 16435 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 16435) = 5400 * q + 3287 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3287) = 32400 * q + 19725 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 19725) = 6480 * q + 3945 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3945) = 1296 * q + 789 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1901))))))))) < 3125 * q + 1901
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1911 (y : ℕ) (h : y % 3125 = 1911) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1911 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 1911) = 18750 * q + 11470 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 11470) = 3750 * q + 2294 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2294) = 22500 * q + 13765 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 13765) = 4500 * q + 2753 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2753) = 27000 * q + 16520 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 16520) = 5400 * q + 3304 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3304) = 32400 * q + 19825 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 19825) = 6480 * q + 3965 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 3965) = 1296 * q + 793 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 1911))))))))) < 3125 * q + 1911
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_1946 (y : ℕ) (h : y % 3125 = 1946) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1946 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1946) = 18750 * q + 11680 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 11680) = 3750 * q + 2336 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2336) = 22500 * q + 14020 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14020) = 4500 * q + 2804 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2804) = 27000 * q + 16825 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 16825) = 5400 * q + 3365 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3365) = 1080 * q + 673 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1946))))))) < 3125 * q + 1946
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_1981 (y : ℕ) (h : y % 3125 = 1981) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 1981 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 1981) = 18750 * q + 11890 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 11890) = 3750 * q + 2378 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2378) = 22500 * q + 14270 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14270) = 4500 * q + 2854 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2854) = 27000 * q + 17125 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17125) = 5400 * q + 3425 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3425) = 1080 * q + 685 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 1981))))))) < 3125 * q + 1981
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2001 (y : ℕ) (h : y % 3125 = 2001) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2001 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2001) = 18750 * q + 12010 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12010) = 3750 * q + 2402 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2402) = 22500 * q + 14415 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14415) = 4500 * q + 2883 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2883) = 27000 * q + 17300 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17300) = 5400 * q + 3460 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3460) = 1080 * q + 692 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2001))))))) < 3125 * q + 2001
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2021 (y : ℕ) (h : y % 3125 = 2021) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2021 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2021) = 18750 * q + 12130 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12130) = 3750 * q + 2426 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2426) = 22500 * q + 14560 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14560) = 4500 * q + 2912 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2912) = 27000 * q + 17475 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17475) = 5400 * q + 3495 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3495) = 1080 * q + 699 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2021))))))) < 3125 * q + 2021
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2031 (y : ℕ) (h : y % 3125 = 2031) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2031 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2031) = 18750 * q + 12190 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12190) = 3750 * q + 2438 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2438) = 22500 * q + 14630 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14630) = 4500 * q + 2926 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2926) = 27000 * q + 17560 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17560) = 5400 * q + 3512 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3512) = 32400 * q + 21075 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 21075) = 6480 * q + 4215 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4215) = 1296 * q + 843 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2031))))))))) < 3125 * q + 2031
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2036 (y : ℕ) (h : y % 3125 = 2036) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2036 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2036) = 18750 * q + 12220 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12220) = 3750 * q + 2444 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2444) = 22500 * q + 14665 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14665) = 4500 * q + 2933 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2933) = 27000 * q + 17600 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17600) = 5400 * q + 3520 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3520) = 1080 * q + 704 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2036))))))) < 3125 * q + 2036
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2056 (y : ℕ) (h : y % 3125 = 2056) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2056 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2056) = 18750 * q + 12340 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12340) = 3750 * q + 2468 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2468) = 22500 * q + 14810 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14810) = 4500 * q + 2962 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2962) = 27000 * q + 17775 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17775) = 5400 * q + 3555 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3555) = 1080 * q + 711 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2056))))))) < 3125 * q + 2056
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2076 (y : ℕ) (h : y % 3125 = 2076) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2076 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2076) = 18750 * q + 12460 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12460) = 3750 * q + 2492 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2492) = 22500 * q + 14955 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 14955) = 4500 * q + 2991 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 2991) = 27000 * q + 17950 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 17950) = 5400 * q + 3590 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3590) = 1080 * q + 718 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2076))))))) < 3125 * q + 2076
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2101 (y : ℕ) (h : y % 3125 = 2101) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2101 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2101) = 18750 * q + 12610 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12610) = 3750 * q + 2522 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2522) = 22500 * q + 15135 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 15135) = 4500 * q + 3027 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3027) = 27000 * q + 18165 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 18165) = 5400 * q + 3633 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3633) = 32400 * q + 21800 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 21800) = 6480 * q + 4360 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4360) = 1296 * q + 872 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2101))))))))) < 3125 * q + 2101
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2106 (y : ℕ) (h : y % 3125 = 2106) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2106 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2106) = 18750 * q + 12640 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12640) = 3750 * q + 2528 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2528) = 22500 * q + 15170 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 15170) = 4500 * q + 3034 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3034) = 27000 * q + 18205 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 18205) = 5400 * q + 3641 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3641) = 32400 * q + 21850 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 21850) = 6480 * q + 4370 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4370) = 1296 * q + 874 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2106))))))))) < 3125 * q + 2106
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2111 (y : ℕ) (h : y % 3125 = 2111) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2111 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2111) = 18750 * q + 12670 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 12670) = 3750 * q + 2534 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2534) = 22500 * q + 15205 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 15205) = 4500 * q + 3041 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3041) = 27000 * q + 18250 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 18250) = 5400 * q + 3650 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3650) = 1080 * q + 730 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2111))))))) < 3125 * q + 2111
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2171 (y : ℕ) (h : y % 3125 = 2171) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2171 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2171) = 18750 * q + 13030 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13030) = 3750 * q + 2606 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2606) = 22500 * q + 15640 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 15640) = 4500 * q + 3128 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3128) = 27000 * q + 18770 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 18770) = 5400 * q + 3754 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3754) = 32400 * q + 22525 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 22525) = 6480 * q + 4505 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4505) = 1296 * q + 901 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2171))))))))) < 3125 * q + 2171
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2186 (y : ℕ) (h : y % 3125 = 2186) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2186 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2186) = 18750 * q + 13120 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13120) = 3750 * q + 2624 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2624) = 22500 * q + 15745 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 15745) = 4500 * q + 3149 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3149) = 27000 * q + 18895 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 18895) = 5400 * q + 3779 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3779) = 32400 * q + 22675 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 22675) = 6480 * q + 4535 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4535) = 1296 * q + 907 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2186))))))))) < 3125 * q + 2186
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2236 (y : ℕ) (h : y % 3125 = 2236) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2236 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2236) = 18750 * q + 13420 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13420) = 3750 * q + 2684 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2684) = 22500 * q + 16105 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16105) = 4500 * q + 3221 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3221) = 27000 * q + 19330 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 19330) = 5400 * q + 3866 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3866) = 32400 * q + 23200 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 23200) = 6480 * q + 4640 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4640) = 1296 * q + 928 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2236))))))))) < 3125 * q + 2236
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2276 (y : ℕ) (h : y % 3125 = 2276) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2276 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2276) = 18750 * q + 13660 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13660) = 3750 * q + 2732 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2732) = 22500 * q + 16395 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16395) = 4500 * q + 3279 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3279) = 27000 * q + 19675 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 19675) = 5400 * q + 3935 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3935) = 1080 * q + 787 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2276))))))) < 3125 * q + 2276
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2296 (y : ℕ) (h : y % 3125 = 2296) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2296 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2296) = 18750 * q + 13780 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13780) = 3750 * q + 2756 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2756) = 22500 * q + 16540 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16540) = 4500 * q + 3308 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3308) = 27000 * q + 19850 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 19850) = 5400 * q + 3970 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3970) = 1080 * q + 794 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2296))))))) < 3125 * q + 2296
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2306 (y : ℕ) (h : y % 3125 = 2306) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2306 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2306) = 18750 * q + 13840 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13840) = 3750 * q + 2768 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2768) = 22500 * q + 16610 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16610) = 4500 * q + 3322 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3322) = 27000 * q + 19935 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 19935) = 5400 * q + 3987 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3987) = 32400 * q + 23925 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 23925) = 6480 * q + 4785 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4785) = 1296 * q + 957 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2306))))))))) < 3125 * q + 2306
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2311 (y : ℕ) (h : y % 3125 = 2311) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2311 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2311) = 18750 * q + 13870 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13870) = 3750 * q + 2774 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2774) = 22500 * q + 16645 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16645) = 4500 * q + 3329 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3329) = 27000 * q + 19975 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 19975) = 5400 * q + 3995 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 3995) = 1080 * q + 799 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2311))))))) < 3125 * q + 2311
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2331 (y : ℕ) (h : y % 3125 = 2331) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2331 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2331) = 18750 * q + 13990 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 13990) = 3750 * q + 2798 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2798) = 22500 * q + 16790 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16790) = 4500 * q + 3358 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3358) = 27000 * q + 20150 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20150) = 5400 * q + 4030 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4030) = 1080 * q + 806 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2331))))))) < 3125 * q + 2331
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2351 (y : ℕ) (h : y % 3125 = 2351) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2351 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2351) = 18750 * q + 14110 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14110) = 3750 * q + 2822 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2822) = 22500 * q + 16935 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 16935) = 4500 * q + 3387 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3387) = 27000 * q + 20325 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20325) = 5400 * q + 4065 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4065) = 1080 * q + 813 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2351))))))) < 3125 * q + 2351
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2371 (y : ℕ) (h : y % 3125 = 2371) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2371 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2371) = 18750 * q + 14230 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14230) = 3750 * q + 2846 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2846) = 22500 * q + 17080 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17080) = 4500 * q + 3416 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3416) = 27000 * q + 20500 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20500) = 5400 * q + 4100 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4100) = 1080 * q + 820 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2371))))))) < 3125 * q + 2371
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2376 (y : ℕ) (h : y % 3125 = 2376) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2376 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2376) = 18750 * q + 14260 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14260) = 3750 * q + 2852 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2852) = 22500 * q + 17115 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17115) = 4500 * q + 3423 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3423) = 27000 * q + 20540 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20540) = 5400 * q + 4108 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4108) = 32400 * q + 24650 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 24650) = 6480 * q + 4930 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 4930) = 1296 * q + 986 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2376))))))))) < 3125 * q + 2376
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2386 (y : ℕ) (h : y % 3125 = 2386) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2386 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2386) = 18750 * q + 14320 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14320) = 3750 * q + 2864 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2864) = 22500 * q + 17185 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17185) = 4500 * q + 3437 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3437) = 27000 * q + 20625 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20625) = 5400 * q + 4125 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4125) = 1080 * q + 825 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2386))))))) < 3125 * q + 2386
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2406 (y : ℕ) (h : y % 3125 = 2406) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2406 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2406) = 18750 * q + 14440 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14440) = 3750 * q + 2888 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2888) = 22500 * q + 17330 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17330) = 4500 * q + 3466 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3466) = 27000 * q + 20800 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 20800) = 5400 * q + 4160 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4160) = 1080 * q + 832 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2406))))))) < 3125 * q + 2406
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2446 (y : ℕ) (h : y % 3125 = 2446) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2446 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2446) = 18750 * q + 14680 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14680) = 3750 * q + 2936 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2936) = 22500 * q + 17620 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17620) = 4500 * q + 3524 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3524) = 27000 * q + 21145 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 21145) = 5400 * q + 4229 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4229) = 32400 * q + 25375 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 25375) = 6480 * q + 5075 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5075) = 1296 * q + 1015 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2446))))))))) < 3125 * q + 2446
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2496 (y : ℕ) (h : y % 3125 = 2496) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2496 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2496) = 18750 * q + 14980 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 14980) = 3750 * q + 2996 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 2996) = 22500 * q + 17980 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 17980) = 4500 * q + 3596 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3596) = 27000 * q + 21580 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 21580) = 5400 * q + 4316 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4316) = 32400 * q + 25900 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 25900) = 6480 * q + 5180 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5180) = 1296 * q + 1036 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2496))))))))) < 3125 * q + 2496
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2511 (y : ℕ) (h : y % 3125 = 2511) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2511 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2511) = 18750 * q + 15070 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15070) = 3750 * q + 3014 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3014) = 22500 * q + 18085 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18085) = 4500 * q + 3617 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3617) = 27000 * q + 21705 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 21705) = 5400 * q + 4341 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4341) = 32400 * q + 26050 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 26050) = 6480 * q + 5210 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5210) = 1296 * q + 1042 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2511))))))))) < 3125 * q + 2511
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2571 (y : ℕ) (h : y % 3125 = 2571) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2571 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2571) = 18750 * q + 15430 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15430) = 3750 * q + 3086 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3086) = 22500 * q + 18520 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18520) = 4500 * q + 3704 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3704) = 27000 * q + 22225 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22225) = 5400 * q + 4445 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4445) = 1080 * q + 889 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2571))))))) < 3125 * q + 2571
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2576 (y : ℕ) (h : y % 3125 = 2576) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2576 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2576) = 18750 * q + 15460 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15460) = 3750 * q + 3092 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3092) = 22500 * q + 18555 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18555) = 4500 * q + 3711 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3711) = 27000 * q + 22270 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22270) = 5400 * q + 4454 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4454) = 32400 * q + 26725 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 26725) = 6480 * q + 5345 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5345) = 1296 * q + 1069 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2576))))))))) < 3125 * q + 2576
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2581 (y : ℕ) (h : y % 3125 = 2581) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2581 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2581) = 18750 * q + 15490 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15490) = 3750 * q + 3098 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3098) = 22500 * q + 18590 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18590) = 4500 * q + 3718 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3718) = 27000 * q + 22310 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22310) = 5400 * q + 4462 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4462) = 32400 * q + 26775 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 26775) = 6480 * q + 5355 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5355) = 1296 * q + 1071 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2581))))))))) < 3125 * q + 2581
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2606 (y : ℕ) (h : y % 3125 = 2606) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2606 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2606) = 18750 * q + 15640 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15640) = 3750 * q + 3128 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3128) = 22500 * q + 18770 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18770) = 4500 * q + 3754 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3754) = 27000 * q + 22525 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22525) = 5400 * q + 4505 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4505) = 1080 * q + 901 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2606))))))) < 3125 * q + 2606
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2626 (y : ℕ) (h : y % 3125 = 2626) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2626 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2626) = 18750 * q + 15760 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15760) = 3750 * q + 3152 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3152) = 22500 * q + 18915 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 18915) = 4500 * q + 3783 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3783) = 27000 * q + 22700 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22700) = 5400 * q + 4540 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4540) = 1080 * q + 908 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2626))))))) < 3125 * q + 2626
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2646 (y : ℕ) (h : y % 3125 = 2646) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2646 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2646) = 18750 * q + 15880 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15880) = 3750 * q + 3176 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3176) = 22500 * q + 19060 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19060) = 4500 * q + 3812 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3812) = 27000 * q + 22875 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22875) = 5400 * q + 4575 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4575) = 1080 * q + 915 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2646))))))) < 3125 * q + 2646
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2651 (y : ℕ) (h : y % 3125 = 2651) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2651 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2651) = 18750 * q + 15910 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15910) = 3750 * q + 3182 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3182) = 22500 * q + 19095 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19095) = 4500 * q + 3819 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3819) = 27000 * q + 22915 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 22915) = 5400 * q + 4583 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4583) = 32400 * q + 27500 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 27500) = 6480 * q + 5500 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5500) = 1296 * q + 1100 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2651))))))))) < 3125 * q + 2651
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2661 (y : ℕ) (h : y % 3125 = 2661) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2661 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2661) = 18750 * q + 15970 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 15970) = 3750 * q + 3194 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3194) = 22500 * q + 19165 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19165) = 4500 * q + 3833 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3833) = 27000 * q + 23000 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 23000) = 5400 * q + 4600 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4600) = 1080 * q + 920 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2661))))))) < 3125 * q + 2661
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2681 (y : ℕ) (h : y % 3125 = 2681) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2681 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2681) = 18750 * q + 16090 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16090) = 3750 * q + 3218 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3218) = 22500 * q + 19310 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19310) = 4500 * q + 3862 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3862) = 27000 * q + 23175 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 23175) = 5400 * q + 4635 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4635) = 1080 * q + 927 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2681))))))) < 3125 * q + 2681
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2701 (y : ℕ) (h : y % 3125 = 2701) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2701 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2701) = 18750 * q + 16210 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16210) = 3750 * q + 3242 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3242) = 22500 * q + 19455 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19455) = 4500 * q + 3891 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3891) = 27000 * q + 23350 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 23350) = 5400 * q + 4670 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4670) = 1080 * q + 934 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2701))))))) < 3125 * q + 2701
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2736 (y : ℕ) (h : y % 3125 = 2736) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2736 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2736) = 18750 * q + 16420 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16420) = 3750 * q + 3284 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3284) = 22500 * q + 19705 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19705) = 4500 * q + 3941 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3941) = 27000 * q + 23650 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 23650) = 5400 * q + 4730 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4730) = 1080 * q + 946 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2736))))))) < 3125 * q + 2736
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2771 (y : ℕ) (h : y % 3125 = 2771) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2771 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2771) = 18750 * q + 16630 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16630) = 3750 * q + 3326 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3326) = 22500 * q + 19960 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 19960) = 4500 * q + 3992 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 3992) = 27000 * q + 23955 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 23955) = 5400 * q + 4791 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4791) = 32400 * q + 28750 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 28750) = 6480 * q + 5750 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5750) = 1296 * q + 1150 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2771))))))))) < 3125 * q + 2771
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2781 (y : ℕ) (h : y % 3125 = 2781) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2781 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2781) = 18750 * q + 16690 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16690) = 3750 * q + 3338 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3338) = 22500 * q + 20030 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 20030) = 4500 * q + 4006 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4006) = 27000 * q + 24040 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 24040) = 5400 * q + 4808 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4808) = 32400 * q + 28850 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 28850) = 6480 * q + 5770 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5770) = 1296 * q + 1154 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2781))))))))) < 3125 * q + 2781
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2786 (y : ℕ) (h : y % 3125 = 2786) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2786 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2786) = 18750 * q + 16720 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 16720) = 3750 * q + 3344 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3344) = 22500 * q + 20065 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 20065) = 4500 * q + 4013 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4013) = 27000 * q + 24080 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 24080) = 5400 * q + 4816 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4816) = 32400 * q + 28900 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 28900) = 6480 * q + 5780 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5780) = 1296 * q + 1156 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2786))))))))) < 3125 * q + 2786
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2851 (y : ℕ) (h : y % 3125 = 2851) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2851 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2851) = 18750 * q + 17110 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17110) = 3750 * q + 3422 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3422) = 22500 * q + 20535 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 20535) = 4500 * q + 4107 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4107) = 27000 * q + 24645 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 24645) = 5400 * q + 4929 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4929) = 32400 * q + 29575 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 29575) = 6480 * q + 5915 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5915) = 1296 * q + 1183 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2851))))))))) < 3125 * q + 2851
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2856 (y : ℕ) (h : y % 3125 = 2856) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2856 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2856) = 18750 * q + 17140 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17140) = 3750 * q + 3428 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3428) = 22500 * q + 20570 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 20570) = 4500 * q + 4114 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4114) = 27000 * q + 24685 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 24685) = 5400 * q + 4937 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 4937) = 32400 * q + 29625 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 29625) = 6480 * q + 5925 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 5925) = 1296 * q + 1185 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2856))))))))) < 3125 * q + 2856
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2901 (y : ℕ) (h : y % 3125 = 2901) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2901 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2901) = 18750 * q + 17410 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17410) = 3750 * q + 3482 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3482) = 22500 * q + 20895 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 20895) = 4500 * q + 4179 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4179) = 27000 * q + 25075 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25075) = 5400 * q + 5015 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5015) = 1080 * q + 1003 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2901))))))) < 3125 * q + 2901
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2921 (y : ℕ) (h : y % 3125 = 2921) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2921 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2921) = 18750 * q + 17530 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17530) = 3750 * q + 3506 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3506) = 22500 * q + 21040 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21040) = 4500 * q + 4208 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4208) = 27000 * q + 25250 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25250) = 5400 * q + 5050 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5050) = 1080 * q + 1010 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2921))))))) < 3125 * q + 2921
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2936 (y : ℕ) (h : y % 3125 = 2936) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2936 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2936) = 18750 * q + 17620 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17620) = 3750 * q + 3524 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3524) = 22500 * q + 21145 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21145) = 4500 * q + 4229 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4229) = 27000 * q + 25375 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25375) = 5400 * q + 5075 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5075) = 1080 * q + 1015 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2936))))))) < 3125 * q + 2936
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2956 (y : ℕ) (h : y % 3125 = 2956) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2956 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2956) = 18750 * q + 17740 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17740) = 3750 * q + 3548 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3548) = 22500 * q + 21290 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21290) = 4500 * q + 4258 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4258) = 27000 * q + 25550 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25550) = 5400 * q + 5110 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5110) = 1080 * q + 1022 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2956))))))) < 3125 * q + 2956
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2976 (y : ℕ) (h : y % 3125 = 2976) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2976 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2976) = 18750 * q + 17860 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17860) = 3750 * q + 3572 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3572) = 22500 * q + 21435 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21435) = 4500 * q + 4287 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4287) = 27000 * q + 25725 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25725) = 5400 * q + 5145 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5145) = 1080 * q + 1029 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2976))))))) < 3125 * q + 2976
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_2986 (y : ℕ) (h : y % 3125 = 2986) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2986 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 2986) = 18750 * q + 17920 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17920) = 3750 * q + 3584 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3584) = 22500 * q + 21505 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21505) = 4500 * q + 4301 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4301) = 27000 * q + 25810 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25810) = 5400 * q + 5162 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5162) = 32400 * q + 30975 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 30975) = 6480 * q + 6195 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 6195) = 1296 * q + 1239 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 2986))))))))) < 3125 * q + 2986
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_2996 (y : ℕ) (h : y % 3125 = 2996) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 2996 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 2996) = 18750 * q + 17980 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 17980) = 3750 * q + 3596 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3596) = 22500 * q + 21580 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21580) = 4500 * q + 4316 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4316) = 27000 * q + 25900 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 25900) = 5400 * q + 5180 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5180) = 1080 * q + 1036 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 2996))))))) < 3125 * q + 2996
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_3011 (y : ℕ) (h : y % 3125 = 3011) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 3011 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 3011) = 18750 * q + 18070 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 18070) = 3750 * q + 3614 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3614) = 22500 * q + 21685 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21685) = 4500 * q + 4337 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4337) = 27000 * q + 26025 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 26025) = 5400 * q + 5205 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5205) = 1080 * q + 1041 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 3011))))))) < 3125 * q + 3011
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_3031 (y : ℕ) (h : y % 3125 = 3031) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 3031 := ⟨y / 3125, by omega⟩
  refine ⟨7, ?_⟩
  have e1 : f (3125 * q + 3031) = 18750 * q + 18190 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 18190) = 3750 * q + 3638 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3638) = 22500 * q + 21830 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21830) = 4500 * q + 4366 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4366) = 27000 * q + 26200 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 26200) = 5400 * q + 5240 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5240) = 1080 * q + 1048 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (3125 * q + 3031))))))) < 3125 * q + 3031
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem a330073_cert_3046 (y : ℕ) (h : y % 3125 = 3046) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 3046 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 3046) = 18750 * q + 18280 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 18280) = 3750 * q + 3656 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3656) = 22500 * q + 21940 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 21940) = 4500 * q + 4388 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4388) = 27000 * q + 26330 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 26330) = 5400 * q + 5266 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5266) = 32400 * q + 31600 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 31600) = 6480 * q + 6320 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 6320) = 1296 * q + 1264 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 3046))))))))) < 3125 * q + 3046
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_3056 (y : ℕ) (h : y % 3125 = 3056) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 3056 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 3056) = 18750 * q + 18340 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 18340) = 3750 * q + 3668 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3668) = 22500 * q + 22010 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 22010) = 4500 * q + 4402 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4402) = 27000 * q + 26415 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 26415) = 5400 * q + 5283 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5283) = 32400 * q + 31700 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 31700) = 6480 * q + 6340 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 6340) = 1296 * q + 1268 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 3056))))))))) < 3125 * q + 3056
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

private theorem a330073_cert_3061 (y : ℕ) (h : y % 3125 = 3061) : ∃ k : ℕ, f^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 3125 * q + 3061 := ⟨y / 3125, by omega⟩
  refine ⟨9, ?_⟩
  have e1 : f (3125 * q + 3061) = 18750 * q + 18370 := by unfold f; split_ifs <;> omega
  have e2 : f (18750 * q + 18370) = 3750 * q + 3674 := by unfold f; split_ifs <;> omega
  have e3 : f (3750 * q + 3674) = 22500 * q + 22045 := by unfold f; split_ifs <;> omega
  have e4 : f (22500 * q + 22045) = 4500 * q + 4409 := by unfold f; split_ifs <;> omega
  have e5 : f (4500 * q + 4409) = 27000 * q + 26455 := by unfold f; split_ifs <;> omega
  have e6 : f (27000 * q + 26455) = 5400 * q + 5291 := by unfold f; split_ifs <;> omega
  have e7 : f (5400 * q + 5291) = 32400 * q + 31750 := by unfold f; split_ifs <;> omega
  have e8 : f (32400 * q + 31750) = 6480 * q + 6350 := by unfold f; split_ifs <;> omega
  have e9 : f (6480 * q + 6350) = 1296 * q + 1270 := by unfold f; split_ifs <;> omega
  show f (f (f (f (f (f (f (f (f (3125 * q + 3061))))))))) < 3125 * q + 3061
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  omega

theorem OMA.solution : OMA.R_oeis_a330073_R1_H1_R1.H1 := by
  intro y _hy _h125 hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [a330073_cert_71 y h, a330073_cert_106 y h, a330073_cert_121 y h, a330073_cert_126 y h, a330073_cert_136 y h, a330073_cert_146 y h, a330073_cert_161 y h, a330073_cert_181 y h, a330073_cert_196 y h, a330073_cert_201 y h, a330073_cert_206 y h, a330073_cert_236 y h, a330073_cert_276 y h, a330073_cert_326 y h, a330073_cert_396 y h, a330073_cert_401 y h, a330073_cert_406 y h, a330073_cert_411 y h, a330073_cert_421 y h, a330073_cert_436 y h, a330073_cert_456 y h, a330073_cert_476 y h, a330073_cert_481 y h, a330073_cert_496 y h, a330073_cert_511 y h, a330073_cert_531 y h, a330073_cert_601 y h, a330073_cert_611 y h, a330073_cert_671 y h, a330073_cert_681 y h, a330073_cert_686 y h, a330073_cert_696 y h, a330073_cert_731 y h, a330073_cert_751 y h, a330073_cert_771 y h, a330073_cert_786 y h, a330073_cert_806 y h, a330073_cert_826 y h, a330073_cert_861 y h, a330073_cert_871 y h, a330073_cert_876 y h, a330073_cert_886 y h, a330073_cert_946 y h, a330073_cert_956 y h, a330073_cert_1026 y h, a330073_cert_1046 y h, a330073_cert_1061 y h, a330073_cert_1076 y h, a330073_cert_1081 y h, a330073_cert_1101 y h, a330073_cert_1121 y h, a330073_cert_1136 y h, a330073_cert_1146 y h, a330073_cert_1151 y h, a330073_cert_1156 y h, a330073_cert_1161 y h, a330073_cert_1231 y h, a330073_cert_1281 y h, a330073_cert_1321 y h, a330073_cert_1351 y h, a330073_cert_1356 y h, a330073_cert_1361 y h, a330073_cert_1376 y h, a330073_cert_1396 y h, a330073_cert_1411 y h, a330073_cert_1421 y h, a330073_cert_1431 y h, a330073_cert_1436 y h, a330073_cert_1451 y h, a330073_cert_1486 y h, a330073_cert_1556 y h, a330073_cert_1621 y h, a330073_cert_1626 y h, a330073_cert_1636 y h, a330073_cert_1651 y h, a330073_cert_1671 y h, a330073_cert_1686 y h, a330073_cert_1696 y h, a330073_cert_1706 y h, a330073_cert_1726 y h, a330073_cert_1746 y h, a330073_cert_1761 y h, a330073_cert_1781 y h, a330073_cert_1826 y h, a330073_cert_1831 y h, a330073_cert_1896 y h, a330073_cert_1901 y h, a330073_cert_1911 y h, a330073_cert_1946 y h, a330073_cert_1981 y h, a330073_cert_2001 y h, a330073_cert_2021 y h, a330073_cert_2031 y h, a330073_cert_2036 y h, a330073_cert_2056 y h, a330073_cert_2076 y h, a330073_cert_2101 y h, a330073_cert_2106 y h, a330073_cert_2111 y h, a330073_cert_2171 y h, a330073_cert_2186 y h, a330073_cert_2236 y h, a330073_cert_2276 y h, a330073_cert_2296 y h, a330073_cert_2306 y h, a330073_cert_2311 y h, a330073_cert_2331 y h, a330073_cert_2351 y h, a330073_cert_2371 y h, a330073_cert_2376 y h, a330073_cert_2386 y h, a330073_cert_2406 y h, a330073_cert_2446 y h, a330073_cert_2496 y h, a330073_cert_2511 y h, a330073_cert_2571 y h, a330073_cert_2576 y h, a330073_cert_2581 y h, a330073_cert_2606 y h, a330073_cert_2626 y h, a330073_cert_2646 y h, a330073_cert_2651 y h, a330073_cert_2661 y h, a330073_cert_2681 y h, a330073_cert_2701 y h, a330073_cert_2736 y h, a330073_cert_2771 y h, a330073_cert_2781 y h, a330073_cert_2786 y h, a330073_cert_2851 y h, a330073_cert_2856 y h, a330073_cert_2901 y h, a330073_cert_2921 y h, a330073_cert_2936 y h, a330073_cert_2956 y h, a330073_cert_2976 y h, a330073_cert_2986 y h, a330073_cert_2996 y h, a330073_cert_3011 y h, a330073_cert_3031 y h, a330073_cert_3046 y h, a330073_cert_3056 y h, a330073_cert_3061 y h]
