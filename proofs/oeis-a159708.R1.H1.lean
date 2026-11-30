import OMAReductions.R_oeis_a159708_R1

open OMA.S_oeis_a159708

lemma not_consecutive_of_between {x y z : ℕ} (hz : z.Prime) (hxz : x < z) (hzy : z < y) :
    ¬ ConsecutivePrimes x y := by
  intro hc
  have hle : y ≤ z := hc.2.2.2 z hz hxz
  omega

lemma consec_23_29 : ConsecutivePrimes 23 29 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 29
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_31_37 : ConsecutivePrimes 31 37 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 37
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_47_53 : ConsecutivePrimes 47 53 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 53
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_53_59 : ConsecutivePrimes 53 59 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 59
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_61_67 : ConsecutivePrimes 61 67 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 67
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_73_79 : ConsecutivePrimes 73 79 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 79
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_83_89 : ConsecutivePrimes 83 89 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 89
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_131_137 : ConsecutivePrimes 131 137 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 137
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_151_157 : ConsecutivePrimes 151 157 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 157
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_157_163 : ConsecutivePrimes 157 163 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 163
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_167_173 : ConsecutivePrimes 167 173 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 173
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_173_179 : ConsecutivePrimes 173 179 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 179
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_233_239 : ConsecutivePrimes 233 239 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 239
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_251_257 : ConsecutivePrimes 251 257 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 257
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_263_269 : ConsecutivePrimes 263 269 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 269
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_271_277 : ConsecutivePrimes 271 277 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 277
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_331_337 : ConsecutivePrimes 331 337 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 337
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_353_359 : ConsecutivePrimes 353 359 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 359
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_373_379 : ConsecutivePrimes 373 379 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 379
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_433_439 : ConsecutivePrimes 433 439 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 439
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_443_449 : ConsecutivePrimes 443 449 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 449
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_503_509 : ConsecutivePrimes 503 509 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 509
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_541_547 : ConsecutivePrimes 541 547 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 547
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_571_577 : ConsecutivePrimes 571 577 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 577
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_587_593 : ConsecutivePrimes 587 593 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 593
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_653_659 : ConsecutivePrimes 653 659 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 659
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_677_683 : ConsecutivePrimes 677 683 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 683
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_991_997 : ConsecutivePrimes 991 997 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 997
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_1033_1039 : ConsecutivePrimes 1033 1039 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 1039
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_1291_1297 : ConsecutivePrimes 1291 1297 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 1297
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_1321_1327 : ConsecutivePrimes 1321 1327 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 1327
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_1861_1867 : ConsecutivePrimes 1861 1867 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 1867
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_6703_6709 : ConsecutivePrimes 6703 6709 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 6709
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7213_7219 : ConsecutivePrimes 7213 7219 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7219
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7237_7243 : ConsecutivePrimes 7237 7243 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7243
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7411_7417 : ConsecutivePrimes 7411 7417 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7417
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7643_7649 : ConsecutivePrimes 7643 7649 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7649
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7823_7829 : ConsecutivePrimes 7823 7829 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7829
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7867_7873 : ConsecutivePrimes 7867 7873 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7873
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7901_7907 : ConsecutivePrimes 7901 7907 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7907
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_7927_7933 : ConsecutivePrimes 7927 7933 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 7933
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8011_8017 : ConsecutivePrimes 8011 8017 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8017
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8053_8059 : ConsecutivePrimes 8053 8059 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8059
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8081_8087 : ConsecutivePrimes 8081 8087 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8087
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8111_8117 : ConsecutivePrimes 8111 8117 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8117
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8117_8123 : ConsecutivePrimes 8117 8123 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8123
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8161_8167 : ConsecutivePrimes 8161 8167 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8167
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8237_8243 : ConsecutivePrimes 8237 8243 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8243
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8263_8269 : ConsecutivePrimes 8263 8269 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8269
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8311_8317 : ConsecutivePrimes 8311 8317 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8317
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8363_8369 : ConsecutivePrimes 8363 8369 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8369
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8423_8429 : ConsecutivePrimes 8423 8429 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8429
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8461_8467 : ConsecutivePrimes 8461 8467 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8467
  · interval_cases z <;> norm_num at hz
  · omega

lemma consec_8521_8527 : ConsecutivePrimes 8521 8527 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz hzlt
  by_cases hb : z < 8527
  · interval_cases z <;> norm_num at hz
  · omega

lemma sexy_23 : HasConsecutiveSexyNeighbor 23 := by
  exact ⟨23, 29, ⟨consec_23_29, by norm_num⟩, Or.inl rfl⟩

lemma sexy_29 : HasConsecutiveSexyNeighbor 29 := by
  exact ⟨23, 29, ⟨consec_23_29, by norm_num⟩, Or.inr rfl⟩

lemma sexy_31 : HasConsecutiveSexyNeighbor 31 := by
  exact ⟨31, 37, ⟨consec_31_37, by norm_num⟩, Or.inl rfl⟩

lemma sexy_37 : HasConsecutiveSexyNeighbor 37 := by
  exact ⟨31, 37, ⟨consec_31_37, by norm_num⟩, Or.inr rfl⟩

lemma sexy_47 : HasConsecutiveSexyNeighbor 47 := by
  exact ⟨47, 53, ⟨consec_47_53, by norm_num⟩, Or.inl rfl⟩

lemma sexy_53 : HasConsecutiveSexyNeighbor 53 := by
  exact ⟨47, 53, ⟨consec_47_53, by norm_num⟩, Or.inr rfl⟩

lemma sexy_59 : HasConsecutiveSexyNeighbor 59 := by
  exact ⟨53, 59, ⟨consec_53_59, by norm_num⟩, Or.inr rfl⟩

lemma sexy_61 : HasConsecutiveSexyNeighbor 61 := by
  exact ⟨61, 67, ⟨consec_61_67, by norm_num⟩, Or.inl rfl⟩

lemma sexy_67 : HasConsecutiveSexyNeighbor 67 := by
  exact ⟨61, 67, ⟨consec_61_67, by norm_num⟩, Or.inr rfl⟩

lemma sexy_73 : HasConsecutiveSexyNeighbor 73 := by
  exact ⟨73, 79, ⟨consec_73_79, by norm_num⟩, Or.inl rfl⟩

lemma sexy_79 : HasConsecutiveSexyNeighbor 79 := by
  exact ⟨73, 79, ⟨consec_73_79, by norm_num⟩, Or.inr rfl⟩

lemma sexy_83 : HasConsecutiveSexyNeighbor 83 := by
  exact ⟨83, 89, ⟨consec_83_89, by norm_num⟩, Or.inl rfl⟩

lemma sexy_89 : HasConsecutiveSexyNeighbor 89 := by
  exact ⟨83, 89, ⟨consec_83_89, by norm_num⟩, Or.inr rfl⟩

lemma sexy_131 : HasConsecutiveSexyNeighbor 131 := by
  exact ⟨131, 137, ⟨consec_131_137, by norm_num⟩, Or.inl rfl⟩

lemma sexy_137 : HasConsecutiveSexyNeighbor 137 := by
  exact ⟨131, 137, ⟨consec_131_137, by norm_num⟩, Or.inr rfl⟩

lemma sexy_151 : HasConsecutiveSexyNeighbor 151 := by
  exact ⟨151, 157, ⟨consec_151_157, by norm_num⟩, Or.inl rfl⟩

lemma sexy_157 : HasConsecutiveSexyNeighbor 157 := by
  exact ⟨151, 157, ⟨consec_151_157, by norm_num⟩, Or.inr rfl⟩

lemma sexy_163 : HasConsecutiveSexyNeighbor 163 := by
  exact ⟨157, 163, ⟨consec_157_163, by norm_num⟩, Or.inr rfl⟩

lemma sexy_167 : HasConsecutiveSexyNeighbor 167 := by
  exact ⟨167, 173, ⟨consec_167_173, by norm_num⟩, Or.inl rfl⟩

lemma sexy_173 : HasConsecutiveSexyNeighbor 173 := by
  exact ⟨167, 173, ⟨consec_167_173, by norm_num⟩, Or.inr rfl⟩

lemma sexy_179 : HasConsecutiveSexyNeighbor 179 := by
  exact ⟨173, 179, ⟨consec_173_179, by norm_num⟩, Or.inr rfl⟩

lemma sexy_233 : HasConsecutiveSexyNeighbor 233 := by
  exact ⟨233, 239, ⟨consec_233_239, by norm_num⟩, Or.inl rfl⟩

lemma sexy_239 : HasConsecutiveSexyNeighbor 239 := by
  exact ⟨233, 239, ⟨consec_233_239, by norm_num⟩, Or.inr rfl⟩

lemma sexy_251 : HasConsecutiveSexyNeighbor 251 := by
  exact ⟨251, 257, ⟨consec_251_257, by norm_num⟩, Or.inl rfl⟩

lemma sexy_269 : HasConsecutiveSexyNeighbor 269 := by
  exact ⟨263, 269, ⟨consec_263_269, by norm_num⟩, Or.inr rfl⟩

lemma sexy_271 : HasConsecutiveSexyNeighbor 271 := by
  exact ⟨271, 277, ⟨consec_271_277, by norm_num⟩, Or.inl rfl⟩

lemma sexy_277 : HasConsecutiveSexyNeighbor 277 := by
  exact ⟨271, 277, ⟨consec_271_277, by norm_num⟩, Or.inr rfl⟩

lemma sexy_331 : HasConsecutiveSexyNeighbor 331 := by
  exact ⟨331, 337, ⟨consec_331_337, by norm_num⟩, Or.inl rfl⟩

lemma sexy_337 : HasConsecutiveSexyNeighbor 337 := by
  exact ⟨331, 337, ⟨consec_331_337, by norm_num⟩, Or.inr rfl⟩

lemma sexy_353 : HasConsecutiveSexyNeighbor 353 := by
  exact ⟨353, 359, ⟨consec_353_359, by norm_num⟩, Or.inl rfl⟩

lemma sexy_359 : HasConsecutiveSexyNeighbor 359 := by
  exact ⟨353, 359, ⟨consec_353_359, by norm_num⟩, Or.inr rfl⟩

lemma sexy_379 : HasConsecutiveSexyNeighbor 379 := by
  exact ⟨373, 379, ⟨consec_373_379, by norm_num⟩, Or.inr rfl⟩

lemma sexy_433 : HasConsecutiveSexyNeighbor 433 := by
  exact ⟨433, 439, ⟨consec_433_439, by norm_num⟩, Or.inl rfl⟩

lemma sexy_439 : HasConsecutiveSexyNeighbor 439 := by
  exact ⟨433, 439, ⟨consec_433_439, by norm_num⟩, Or.inr rfl⟩

lemma sexy_443 : HasConsecutiveSexyNeighbor 443 := by
  exact ⟨443, 449, ⟨consec_443_449, by norm_num⟩, Or.inl rfl⟩

lemma sexy_449 : HasConsecutiveSexyNeighbor 449 := by
  exact ⟨443, 449, ⟨consec_443_449, by norm_num⟩, Or.inr rfl⟩

lemma sexy_503 : HasConsecutiveSexyNeighbor 503 := by
  exact ⟨503, 509, ⟨consec_503_509, by norm_num⟩, Or.inl rfl⟩

lemma sexy_541 : HasConsecutiveSexyNeighbor 541 := by
  exact ⟨541, 547, ⟨consec_541_547, by norm_num⟩, Or.inl rfl⟩

lemma sexy_571 : HasConsecutiveSexyNeighbor 571 := by
  exact ⟨571, 577, ⟨consec_571_577, by norm_num⟩, Or.inl rfl⟩

lemma sexy_577 : HasConsecutiveSexyNeighbor 577 := by
  exact ⟨571, 577, ⟨consec_571_577, by norm_num⟩, Or.inr rfl⟩

lemma sexy_587 : HasConsecutiveSexyNeighbor 587 := by
  exact ⟨587, 593, ⟨consec_587_593, by norm_num⟩, Or.inl rfl⟩

lemma sexy_659 : HasConsecutiveSexyNeighbor 659 := by
  exact ⟨653, 659, ⟨consec_653_659, by norm_num⟩, Or.inr rfl⟩

lemma sexy_677 : HasConsecutiveSexyNeighbor 677 := by
  exact ⟨677, 683, ⟨consec_677_683, by norm_num⟩, Or.inl rfl⟩

lemma sexy_991 : HasConsecutiveSexyNeighbor 991 := by
  exact ⟨991, 997, ⟨consec_991_997, by norm_num⟩, Or.inl rfl⟩

lemma sexy_1033 : HasConsecutiveSexyNeighbor 1033 := by
  exact ⟨1033, 1039, ⟨consec_1033_1039, by norm_num⟩, Or.inl rfl⟩

lemma sexy_1297 : HasConsecutiveSexyNeighbor 1297 := by
  exact ⟨1291, 1297, ⟨consec_1291_1297, by norm_num⟩, Or.inr rfl⟩

lemma sexy_1327 : HasConsecutiveSexyNeighbor 1327 := by
  exact ⟨1321, 1327, ⟨consec_1321_1327, by norm_num⟩, Or.inr rfl⟩

lemma sexy_1867 : HasConsecutiveSexyNeighbor 1867 := by
  exact ⟨1861, 1867, ⟨consec_1861_1867, by norm_num⟩, Or.inr rfl⟩

lemma sexy_6709 : HasConsecutiveSexyNeighbor 6709 := by
  exact ⟨6703, 6709, ⟨consec_6703_6709, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7219 : HasConsecutiveSexyNeighbor 7219 := by
  exact ⟨7213, 7219, ⟨consec_7213_7219, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7243 : HasConsecutiveSexyNeighbor 7243 := by
  exact ⟨7237, 7243, ⟨consec_7237_7243, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7411 : HasConsecutiveSexyNeighbor 7411 := by
  exact ⟨7411, 7417, ⟨consec_7411_7417, by norm_num⟩, Or.inl rfl⟩

lemma sexy_7643 : HasConsecutiveSexyNeighbor 7643 := by
  exact ⟨7643, 7649, ⟨consec_7643_7649, by norm_num⟩, Or.inl rfl⟩

lemma sexy_7649 : HasConsecutiveSexyNeighbor 7649 := by
  exact ⟨7643, 7649, ⟨consec_7643_7649, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7829 : HasConsecutiveSexyNeighbor 7829 := by
  exact ⟨7823, 7829, ⟨consec_7823_7829, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7867 : HasConsecutiveSexyNeighbor 7867 := by
  exact ⟨7867, 7873, ⟨consec_7867_7873, by norm_num⟩, Or.inl rfl⟩

lemma sexy_7873 : HasConsecutiveSexyNeighbor 7873 := by
  exact ⟨7867, 7873, ⟨consec_7867_7873, by norm_num⟩, Or.inr rfl⟩

lemma sexy_7901 : HasConsecutiveSexyNeighbor 7901 := by
  exact ⟨7901, 7907, ⟨consec_7901_7907, by norm_num⟩, Or.inl rfl⟩

lemma sexy_7927 : HasConsecutiveSexyNeighbor 7927 := by
  exact ⟨7927, 7933, ⟨consec_7927_7933, by norm_num⟩, Or.inl rfl⟩

lemma sexy_7933 : HasConsecutiveSexyNeighbor 7933 := by
  exact ⟨7927, 7933, ⟨consec_7927_7933, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8011 : HasConsecutiveSexyNeighbor 8011 := by
  exact ⟨8011, 8017, ⟨consec_8011_8017, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8017 : HasConsecutiveSexyNeighbor 8017 := by
  exact ⟨8011, 8017, ⟨consec_8011_8017, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8053 : HasConsecutiveSexyNeighbor 8053 := by
  exact ⟨8053, 8059, ⟨consec_8053_8059, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8059 : HasConsecutiveSexyNeighbor 8059 := by
  exact ⟨8053, 8059, ⟨consec_8053_8059, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8081 : HasConsecutiveSexyNeighbor 8081 := by
  exact ⟨8081, 8087, ⟨consec_8081_8087, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8087 : HasConsecutiveSexyNeighbor 8087 := by
  exact ⟨8081, 8087, ⟨consec_8081_8087, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8111 : HasConsecutiveSexyNeighbor 8111 := by
  exact ⟨8111, 8117, ⟨consec_8111_8117, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8117 : HasConsecutiveSexyNeighbor 8117 := by
  exact ⟨8111, 8117, ⟨consec_8111_8117, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8123 : HasConsecutiveSexyNeighbor 8123 := by
  exact ⟨8117, 8123, ⟨consec_8117_8123, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8161 : HasConsecutiveSexyNeighbor 8161 := by
  exact ⟨8161, 8167, ⟨consec_8161_8167, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8167 : HasConsecutiveSexyNeighbor 8167 := by
  exact ⟨8161, 8167, ⟨consec_8161_8167, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8237 : HasConsecutiveSexyNeighbor 8237 := by
  exact ⟨8237, 8243, ⟨consec_8237_8243, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8243 : HasConsecutiveSexyNeighbor 8243 := by
  exact ⟨8237, 8243, ⟨consec_8237_8243, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8263 : HasConsecutiveSexyNeighbor 8263 := by
  exact ⟨8263, 8269, ⟨consec_8263_8269, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8269 : HasConsecutiveSexyNeighbor 8269 := by
  exact ⟨8263, 8269, ⟨consec_8263_8269, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8311 : HasConsecutiveSexyNeighbor 8311 := by
  exact ⟨8311, 8317, ⟨consec_8311_8317, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8317 : HasConsecutiveSexyNeighbor 8317 := by
  exact ⟨8311, 8317, ⟨consec_8311_8317, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8363 : HasConsecutiveSexyNeighbor 8363 := by
  exact ⟨8363, 8369, ⟨consec_8363_8369, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8369 : HasConsecutiveSexyNeighbor 8369 := by
  exact ⟨8363, 8369, ⟨consec_8363_8369, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8423 : HasConsecutiveSexyNeighbor 8423 := by
  exact ⟨8423, 8429, ⟨consec_8423_8429, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8429 : HasConsecutiveSexyNeighbor 8429 := by
  exact ⟨8423, 8429, ⟨consec_8423_8429, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8461 : HasConsecutiveSexyNeighbor 8461 := by
  exact ⟨8461, 8467, ⟨consec_8461_8467, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8467 : HasConsecutiveSexyNeighbor 8467 := by
  exact ⟨8461, 8467, ⟨consec_8461_8467, by norm_num⟩, Or.inr rfl⟩

lemma sexy_8521 : HasConsecutiveSexyNeighbor 8521 := by
  exact ⟨8521, 8527, ⟨consec_8521_8527, by norm_num⟩, Or.inl rfl⟩

lemma sexy_8527 : HasConsecutiveSexyNeighbor 8527 := by
  exact ⟨8521, 8527, ⟨consec_8521_8527, by norm_num⟩, Or.inr rfl⟩

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a159708_R1.H1 := by
  unfold OMA.R_oeis_a159708_R1.H1
  intro n hnle hnlow
  interval_cases n
  · exact ⟨359, 7829, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 359) (y := 7829) (z := 367) (by norm_num) (by norm_num) (by norm_num),
      sexy_359, sexy_7829⟩
  · exact ⟨23, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8167) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8167⟩
  · exact ⟨31, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8161) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8161⟩
  · exact ⟨83, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8111) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8111⟩
  · exact ⟨29, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8167) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8167⟩
  · exact ⟨31, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8167) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8167⟩
  · exact ⟨83, 8117, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8117) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8117⟩
  · exact ⟨79, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 79) (y := 8123) (z := 83) (by norm_num) (by norm_num) (by norm_num),
      sexy_79, sexy_8123⟩
  · exact ⟨37, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8167) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8167⟩
  · exact ⟨83, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8123) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8123⟩
  · exact ⟨47, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8161) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8161⟩
  · exact ⟨151, 8059, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8059) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8059⟩
  · exact ⟨89, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 89) (y := 8123) (z := 97) (by norm_num) (by norm_num) (by norm_num),
      sexy_89, sexy_8123⟩
  · exact ⟨47, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8167) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8167⟩
  · exact ⟨157, 8059, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 157) (y := 8059) (z := 163) (by norm_num) (by norm_num) (by norm_num),
      sexy_157, sexy_8059⟩
  · exact ⟨131, 8087, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8087) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8087⟩
  · exact ⟨53, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8167) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8167⟩
  · exact ⟨61, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8161) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8161⟩
  · exact ⟨137, 8087, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 137) (y := 8087) (z := 139) (by norm_num) (by norm_num) (by norm_num),
      sexy_137, sexy_8087⟩
  · exact ⟨59, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8167) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8167⟩
  · exact ⟨61, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8167) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8167⟩
  · exact ⟨587, 7643, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 587) (y := 7643) (z := 593) (by norm_num) (by norm_num) (by norm_num),
      sexy_587, sexy_7643⟩
  · exact ⟨151, 8081, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8081) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8081⟩
  · exact ⟨67, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8167) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8167⟩
  · exact ⟨587, 7649, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 587) (y := 7649) (z := 593) (by norm_num) (by norm_num) (by norm_num),
      sexy_587, sexy_7649⟩
  · exact ⟨151, 8087, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8087) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8087⟩
  · exact ⟨73, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8167) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8167⟩
  · exact ⟨131, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8111) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8111⟩
  · exact ⟨83, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8161) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8161⟩
  · exact ⟨79, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 79) (y := 8167) (z := 83) (by norm_num) (by norm_num) (by norm_num),
      sexy_79, sexy_8167⟩
  · exact ⟨131, 8117, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8117) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8117⟩
  · exact ⟨83, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8167) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8167⟩
  · exact ⟨379, 7873, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 379) (y := 7873) (z := 383) (by norm_num) (by norm_num) (by norm_num),
      sexy_379, sexy_7873⟩
  · exact ⟨131, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8123) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8123⟩
  · exact ⟨89, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 89) (y := 8167) (z := 97) (by norm_num) (by norm_num) (by norm_num),
      sexy_89, sexy_8167⟩
  · exact ⟨331, 7927, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 331) (y := 7927) (z := 337) (by norm_num) (by norm_num) (by norm_num),
      sexy_331, sexy_7927⟩
  · exact ⟨23, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8237) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8237⟩
  · exact ⟨151, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8111) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8111⟩
  · exact ⟨331, 7933, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 331) (y := 7933) (z := 337) (by norm_num) (by norm_num) (by norm_num),
      sexy_331, sexy_7933⟩
  · exact ⟨23, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8243) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8243⟩
  · exact ⟨31, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8237) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8237⟩
  · exact ⟨337, 7933, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 337) (y := 7933) (z := 347) (by norm_num) (by norm_num) (by norm_num),
      sexy_337, sexy_7933⟩
  · exact ⟨29, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8243) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8243⟩
  · exact ⟨31, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8243) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8243⟩
  · exact ⟨1033, 7243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 1033) (y := 7243) (z := 1039) (by norm_num) (by norm_num) (by norm_num),
      sexy_1033, sexy_7243⟩
  · exact ⟨167, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8111) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8111⟩
  · exact ⟨37, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8243) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8243⟩
  · exact ⟨271, 8011, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 271) (y := 8011) (z := 277) (by norm_num) (by norm_num) (by norm_num),
      sexy_271, sexy_8011⟩
  · exact ⟨47, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8237) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8237⟩
  · exact ⟨23, 8263, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8263) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8263⟩
  · exact ⟨271, 8017, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 271) (y := 8017) (z := 277) (by norm_num) (by norm_num) (by norm_num),
      sexy_271, sexy_8017⟩
  · exact ⟨47, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8243) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8243⟩
  · exact ⟨23, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8269) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8269⟩
  · exact ⟨31, 8263, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8263) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8263⟩
  · exact ⟨53, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8243) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8243⟩
  · exact ⟨29, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8269) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8269⟩
  · exact ⟨31, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8269) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8269⟩
  · exact ⟨59, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8243) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8243⟩
  · exact ⟨61, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8243) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8243⟩
  · exact ⟨37, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8269) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8269⟩
  · exact ⟨659, 7649, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 659) (y := 7649) (z := 661) (by norm_num) (by norm_num) (by norm_num),
      sexy_659, sexy_7649⟩
  · exact ⟨47, 8263, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8263) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8263⟩
  · exact ⟨151, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8161) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8161⟩
  · exact ⟨233, 8081, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 233) (y := 8081) (z := 239) (by norm_num) (by norm_num) (by norm_num),
      sexy_233, sexy_8081⟩
  · exact ⟨47, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8269) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8269⟩
  · exact ⟨151, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8167) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8167⟩
  · exact ⟨83, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8237) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8237⟩
  · exact ⟨53, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8269) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8269⟩
  · exact ⟨61, 8263, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8263) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8263⟩
  · exact ⟨83, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8243) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8243⟩
  · exact ⟨59, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8269) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8269⟩
  · exact ⟨61, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8269) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8269⟩
  · exact ⟨89, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 89) (y := 8243) (z := 97) (by norm_num) (by norm_num) (by norm_num),
      sexy_89, sexy_8243⟩
  · exact ⟨23, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8311) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8311⟩
  · exact ⟨67, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8269) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8269⟩
  · exact ⟨251, 8087, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 251) (y := 8087) (z := 257) (by norm_num) (by norm_num) (by norm_num),
      sexy_251, sexy_8087⟩
  · exact ⟨23, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8317) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8317⟩
  · exact ⟨31, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8311) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8311⟩
  · exact ⟨233, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 233) (y := 8111) (z := 239) (by norm_num) (by norm_num) (by norm_num),
      sexy_233, sexy_8111⟩
  · exact ⟨29, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8317) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8317⟩
  · exact ⟨31, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8317) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8317⟩
  · exact ⟨233, 8117, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 233) (y := 8117) (z := 239) (by norm_num) (by norm_num) (by norm_num),
      sexy_233, sexy_8117⟩
  · exact ⟨83, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8269) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8269⟩
  · exact ⟨37, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8317) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8317⟩
  · exact ⟨233, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 233) (y := 8123) (z := 239) (by norm_num) (by norm_num) (by norm_num),
      sexy_233, sexy_8123⟩
  · exact ⟨47, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8311) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8311⟩
  · exact ⟨433, 7927, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 433) (y := 7927) (z := 439) (by norm_num) (by norm_num) (by norm_num),
      sexy_433, sexy_7927⟩
  · exact ⟨239, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 239) (y := 8123) (z := 241) (by norm_num) (by norm_num) (by norm_num),
      sexy_239, sexy_8123⟩
  · exact ⟨47, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8317) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8317⟩
  · exact ⟨433, 7933, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 433) (y := 7933) (z := 439) (by norm_num) (by norm_num) (by norm_num),
      sexy_433, sexy_7933⟩
  · exact ⟨131, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8237) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8237⟩
  · exact ⟨53, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8317) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8317⟩
  · exact ⟨61, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8311) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8311⟩
  · exact ⟨131, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8243) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8243⟩
  · exact ⟨59, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8317) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8317⟩
  · exact ⟨61, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8317) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8317⟩
  · exact ⟨137, 8243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 137) (y := 8243) (z := 139) (by norm_num) (by norm_num) (by norm_num),
      sexy_137, sexy_8243⟩
  · exact ⟨271, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 271) (y := 8111) (z := 277) (by norm_num) (by norm_num) (by norm_num),
      sexy_271, sexy_8111⟩
  · exact ⟨67, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8317) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8317⟩
  · exact ⟨23, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8363) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8363⟩
  · exact ⟨151, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8237) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8237⟩
  · exact ⟨73, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8317) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8317⟩
  · exact ⟨23, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8369) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8369⟩
  · exact ⟨31, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8363) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8363⟩
  · exact ⟨79, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 79) (y := 8317) (z := 83) (by norm_num) (by norm_num) (by norm_num),
      sexy_79, sexy_8317⟩
  · exact ⟨29, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8369) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8369⟩
  · exact ⟨31, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8369) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8369⟩
  · exact ⟨991, 7411, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 991) (y := 7411) (z := 997) (by norm_num) (by norm_num) (by norm_num),
      sexy_991, sexy_7411⟩
  · exact ⟨167, 8237, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8237) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8237⟩
  · exact ⟨37, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8369) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8369⟩
  · exact ⟨541, 7867, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 541) (y := 7867) (z := 547) (by norm_num) (by norm_num) (by norm_num),
      sexy_541, sexy_7867⟩
  · exact ⟨47, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8363) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8363⟩
  · exact ⟨251, 8161, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 251) (y := 8161) (z := 257) (by norm_num) (by norm_num) (by norm_num),
      sexy_251, sexy_8161⟩
  · exact ⟨151, 8263, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8263) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8263⟩
  · exact ⟨47, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8369) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8369⟩
  · exact ⟨251, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 251) (y := 8167) (z := 257) (by norm_num) (by norm_num) (by norm_num),
      sexy_251, sexy_8167⟩
  · exact ⟨151, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8269) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8269⟩
  · exact ⟨53, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8369) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8369⟩
  · exact ⟨61, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8363) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8363⟩
  · exact ⟨157, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 157) (y := 8269) (z := 163) (by norm_num) (by norm_num) (by norm_num),
      sexy_157, sexy_8269⟩
  · exact ⟨59, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8369) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8369⟩
  · exact ⟨61, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8369) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8369⟩
  · exact ⟨163, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 163) (y := 8269) (z := 167) (by norm_num) (by norm_num) (by norm_num),
      sexy_163, sexy_8269⟩
  · exact ⟨353, 8081, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 353) (y := 8081) (z := 359) (by norm_num) (by norm_num) (by norm_num),
      sexy_353, sexy_8081⟩
  · exact ⟨67, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8369) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8369⟩
  · exact ⟨271, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 271) (y := 8167) (z := 277) (by norm_num) (by norm_num) (by norm_num),
      sexy_271, sexy_8167⟩
  · exact ⟨353, 8087, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 353) (y := 8087) (z := 359) (by norm_num) (by norm_num) (by norm_num),
      sexy_353, sexy_8087⟩
  · exact ⟨73, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8369) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8369⟩
  · exact ⟨277, 8167, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 277) (y := 8167) (z := 281) (by norm_num) (by norm_num) (by norm_num),
      sexy_277, sexy_8167⟩
  · exact ⟨23, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8423) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8423⟩
  · exact ⟨79, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 79) (y := 8369) (z := 83) (by norm_num) (by norm_num) (by norm_num),
      sexy_79, sexy_8369⟩
  · exact ⟨433, 8017, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 433) (y := 8017) (z := 439) (by norm_num) (by norm_num) (by norm_num),
      sexy_433, sexy_8017⟩
  · exact ⟨23, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8429) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8429⟩
  · exact ⟨31, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8423) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8423⟩
  · exact ⟨439, 8017, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 439) (y := 8017) (z := 443) (by norm_num) (by norm_num) (by norm_num),
      sexy_439, sexy_8017⟩
  · exact ⟨29, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8429) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8429⟩
  · exact ⟨31, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8429) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8429⟩
  · exact ⟨151, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8311) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8311⟩
  · exact ⟨353, 8111, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 353) (y := 8111) (z := 359) (by norm_num) (by norm_num) (by norm_num),
      sexy_353, sexy_8111⟩
  · exact ⟨37, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8429) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8429⟩
  · exact ⟨151, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 151) (y := 8317) (z := 157) (by norm_num) (by norm_num) (by norm_num),
      sexy_151, sexy_8317⟩
  · exact ⟨47, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8423) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8423⟩
  · exact ⟨571, 7901, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 571) (y := 7901) (z := 577) (by norm_num) (by norm_num) (by norm_num),
      sexy_571, sexy_7901⟩
  · exact ⟨157, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 157) (y := 8317) (z := 163) (by norm_num) (by norm_num) (by norm_num),
      sexy_157, sexy_8317⟩
  · exact ⟨47, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8429) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8429⟩
  · exact ⟨167, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8311) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8311⟩
  · exact ⟨163, 8317, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 163) (y := 8317) (z := 167) (by norm_num) (by norm_num) (by norm_num),
      sexy_163, sexy_8317⟩
  · exact ⟨53, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8429) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8429⟩
  · exact ⟨23, 8461, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8461) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8461⟩
  · exact ⟨433, 8053, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 433) (y := 8053) (z := 439) (by norm_num) (by norm_num) (by norm_num),
      sexy_433, sexy_8053⟩
  · exact ⟨59, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8429) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8429⟩
  · exact ⟨23, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8467) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8467⟩
  · exact ⟨31, 8461, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8461) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8461⟩
  · exact ⟨131, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8363) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8363⟩
  · exact ⟨29, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8467) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8467⟩
  · exact ⟨31, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8467) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8467⟩
  · exact ⟨131, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8369) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8369⟩
  · exact ⟨73, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8429) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8429⟩
  · exact ⟨37, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8467) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8467⟩
  · exact ⟨83, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8423) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8423⟩
  · exact ⟨47, 8461, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8461) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8461⟩
  · exact ⟨577, 7933, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 577) (y := 7933) (z := 587) (by norm_num) (by norm_num) (by norm_num),
      sexy_577, sexy_7933⟩
  · exact ⟨83, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 83) (y := 8429) (z := 89) (by norm_num) (by norm_num) (by norm_num),
      sexy_83, sexy_8429⟩
  · exact ⟨47, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8467) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8467⟩
  · exact ⟨1297, 7219, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 1297) (y := 7219) (z := 1301) (by norm_num) (by norm_num) (by norm_num),
      sexy_1297, sexy_7219⟩
  · exact ⟨89, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 89) (y := 8429) (z := 97) (by norm_num) (by norm_num) (by norm_num),
      sexy_89, sexy_8429⟩
  · exact ⟨53, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8467) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8467⟩
  · exact ⟨61, 8461, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8461) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8461⟩
  · exact ⟨443, 8081, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 443) (y := 8081) (z := 449) (by norm_num) (by norm_num) (by norm_num),
      sexy_443, sexy_8081⟩
  · exact ⟨59, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8467) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8467⟩
  · exact ⟨61, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8467) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8467⟩
  · exact ⟨167, 8363, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8363) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8363⟩
  · exact ⟨163, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 163) (y := 8369) (z := 167) (by norm_num) (by norm_num) (by norm_num),
      sexy_163, sexy_8369⟩
  · exact ⟨67, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8467) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8467⟩
  · exact ⟨167, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8369) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8369⟩
  · exact ⟨269, 8269, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 269) (y := 8269) (z := 271) (by norm_num) (by norm_num) (by norm_num),
      sexy_269, sexy_8269⟩
  · exact ⟨73, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8467) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8467⟩
  · exact ⟨173, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 173) (y := 8369) (z := 179) (by norm_num) (by norm_num) (by norm_num),
      sexy_173, sexy_8369⟩
  · exact ⟨23, 8521, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8521) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8521⟩
  · exact ⟨79, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 79) (y := 8467) (z := 83) (by norm_num) (by norm_num) (by norm_num),
      sexy_79, sexy_8467⟩
  · exact ⟨179, 8369, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 179) (y := 8369) (z := 181) (by norm_num) (by norm_num) (by norm_num),
      sexy_179, sexy_8369⟩
  · exact ⟨23, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 23) (y := 8527) (z := 29) (by norm_num) (by norm_num) (by norm_num),
      sexy_23, sexy_8527⟩
  · exact ⟨31, 8521, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8521) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8521⟩
  · exact ⟨131, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8423) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8423⟩
  · exact ⟨29, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 29) (y := 8527) (z := 31) (by norm_num) (by norm_num) (by norm_num),
      sexy_29, sexy_8527⟩
  · exact ⟨31, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 31) (y := 8527) (z := 37) (by norm_num) (by norm_num) (by norm_num),
      sexy_31, sexy_8527⟩
  · exact ⟨131, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8429) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8429⟩
  · exact ⟨251, 8311, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 251) (y := 8311) (z := 257) (by norm_num) (by norm_num) (by norm_num),
      sexy_251, sexy_8311⟩
  · exact ⟨37, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 37) (y := 8527) (z := 41) (by norm_num) (by norm_num) (by norm_num),
      sexy_37, sexy_8527⟩
  · exact ⟨137, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 137) (y := 8429) (z := 139) (by norm_num) (by norm_num) (by norm_num),
      sexy_137, sexy_8429⟩
  · exact ⟨47, 8521, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8521) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8521⟩
  · exact ⟨1327, 7243, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 1327) (y := 7243) (z := 1361) (by norm_num) (by norm_num) (by norm_num),
      sexy_1327, sexy_7243⟩
  · exact ⟨449, 8123, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 449) (y := 8123) (z := 457) (by norm_num) (by norm_num) (by norm_num),
      sexy_449, sexy_8123⟩
  · exact ⟨47, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 47) (y := 8527) (z := 53) (by norm_num) (by norm_num) (by norm_num),
      sexy_47, sexy_8527⟩
  · exact ⟨1867, 6709, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 1867) (y := 6709) (z := 1871) (by norm_num) (by norm_num) (by norm_num),
      sexy_1867, sexy_6709⟩
  · exact ⟨677, 7901, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 677) (y := 7901) (z := 683) (by norm_num) (by norm_num) (by norm_num),
      sexy_677, sexy_7901⟩
  · exact ⟨53, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 53) (y := 8527) (z := 59) (by norm_num) (by norm_num) (by norm_num),
      sexy_53, sexy_8527⟩
  · exact ⟨61, 8521, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8521) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8521⟩
  · exact ⟨503, 8081, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 503) (y := 8081) (z := 509) (by norm_num) (by norm_num) (by norm_num),
      sexy_503, sexy_8081⟩
  · exact ⟨59, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 59) (y := 8527) (z := 61) (by norm_num) (by norm_num) (by norm_num),
      sexy_59, sexy_8527⟩
  · exact ⟨61, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 61) (y := 8527) (z := 67) (by norm_num) (by norm_num) (by norm_num),
      sexy_61, sexy_8527⟩
  · exact ⟨167, 8423, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8423) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8423⟩
  · exact ⟨131, 8461, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8461) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8461⟩
  · exact ⟨67, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 67) (y := 8527) (z := 71) (by norm_num) (by norm_num) (by norm_num),
      sexy_67, sexy_8527⟩
  · exact ⟨167, 8429, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 167) (y := 8429) (z := 173) (by norm_num) (by norm_num) (by norm_num),
      sexy_167, sexy_8429⟩
  · exact ⟨131, 8467, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 131) (y := 8467) (z := 137) (by norm_num) (by norm_num) (by norm_num),
      sexy_131, sexy_8467⟩
  · exact ⟨73, 8527, by norm_num, by norm_num, by norm_num, by norm_num,
      not_consecutive_of_between (x := 73) (y := 8527) (z := 79) (by norm_num) (by norm_num) (by norm_num),
      sexy_73, sexy_8527⟩
