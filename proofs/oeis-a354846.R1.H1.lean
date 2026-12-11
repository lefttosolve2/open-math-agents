import OMAReductions.R_oeis_a354846_R1
set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 8192 in
section

open Finset OMA.S_oeis_a354846

private def HasPrimeRemainder (k : ℕ) : Prop :=
  ∃ t ∈ (Ico 1 k).filter (fun t => Nat.Coprime t k), (totativeSum k - t).Prime

private theorem verifiedWitness (k t total : ℕ)
    (ht : t ∈ (Ico 1 k).filter (fun t => Nat.Coprime t k) := by decide +kernel)
    (hsum : totativeSum k = total := by decide +kernel) (hprime : (total - t).Prime := by norm_num1) : HasPrimeRemainder k := by
  exact ⟨t, ht, by rwa [hsum]⟩

private def CoversComposites (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k ≤ hi → ¬ k.Prime → HasPrimeRemainder k

private theorem joinBlocks {lo mid hi : ℕ}
    (left : CoversComposites lo mid) (right : CoversComposites (mid + 1) hi) :
    CoversComposites lo hi := by
  intro k hlo hhi hprime
  by_cases h : k ≤ mid
  · exact left k hlo h hprime
  · exact right k (by omega) hhi hprime

/- Each composite row records the removed totative and the totative sum.
Lean computes the sum and checks the resulting prime for that input. -/

private theorem block0 : CoversComposites 2 21 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact (hprime (by norm_num1)).elim
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 4 1 4
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 6 1 6
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 8 3 16
  · exact verifiedWitness 9 4 27
  · exact verifiedWitness 10 1 20
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 12 1 24
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 14 1 42
  · exact verifiedWitness 15 1 60
  · exact verifiedWitness 16 3 64
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 18 1 54
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 20 1 80
  · exact verifiedWitness 21 13 126

private theorem block20 : CoversComposites 22 41 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 22 1 110
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 24 7 96
  · exact verifiedWitness 25 9 250
  · exact verifiedWitness 26 5 156
  · exact verifiedWitness 27 2 243
  · exact verifiedWitness 28 1 168
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 30 7 120
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 32 5 256
  · exact verifiedWitness 33 13 330
  · exact verifiedWitness 34 1 272
  · exact verifiedWitness 35 1 420
  · exact verifiedWitness 36 5 216
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 38 5 342
  · exact verifiedWitness 39 1 468
  · exact verifiedWitness 40 3 320
  · exact (hprime (by norm_num1)).elim

private theorem block40 : CoversComposites 42 61 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 42 1 252
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 44 1 440
  · exact verifiedWitness 45 17 540
  · exact verifiedWitness 46 3 506
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 48 1 384
  · exact verifiedWitness 49 8 1029
  · exact verifiedWitness 50 1 500
  · exact verifiedWitness 51 5 816
  · exact verifiedWitness 52 5 624
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 54 7 486
  · exact verifiedWitness 55 3 1100
  · exact verifiedWitness 56 11 672
  · exact verifiedWitness 57 5 1026
  · exact verifiedWitness 58 1 812
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 60 1 480
  · exact (hprime (by norm_num1)).elim

private theorem block60 : CoversComposites 62 81 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 62 1 930
  · exact verifiedWitness 63 5 1134
  · exact verifiedWitness 64 3 1024
  · exact verifiedWitness 65 1 1560
  · exact verifiedWitness 66 1 660
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 68 1 1088
  · exact verifiedWitness 69 7 1518
  · exact verifiedWitness 70 1 840
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 72 1 864
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 74 5 1332
  · exact verifiedWitness 75 1 1500
  · exact verifiedWitness 76 1 1368
  · exact verifiedWitness 77 1 2310
  · exact verifiedWitness 78 7 936
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 80 1 1280
  · exact verifiedWitness 81 8 2187

private theorem block80 : CoversComposites 82 101 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 82 3 1640
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 84 11 1008
  · exact verifiedWitness 85 1 2720
  · exact verifiedWitness 86 5 1806
  · exact verifiedWitness 87 13 2436
  · exact verifiedWitness 88 1 1760
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 90 11 1080
  · exact verifiedWitness 91 5 3276
  · exact verifiedWitness 92 7 2024
  · exact verifiedWitness 93 1 2790
  · exact verifiedWitness 94 1 2162
  · exact verifiedWitness 95 7 3420
  · exact verifiedWitness 96 5 1536
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 98 5 2058
  · exact verifiedWitness 99 1 2970
  · exact verifiedWitness 100 1 2000
  · exact (hprime (by norm_num1)).elim

private theorem block100 : CoversComposites 102 121 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 102 5 1632
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 104 19 2496
  · exact verifiedWitness 105 17 2520
  · exact verifiedWitness 106 3 2756
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 108 11 1944
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 110 21 2200
  · exact verifiedWitness 111 7 3996
  · exact verifiedWitness 112 1 2688
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 114 13 2052
  · exact verifiedWitness 115 1 5060
  · exact verifiedWitness 116 19 3248
  · exact verifiedWitness 117 1 4212
  · exact verifiedWitness 118 9 3422
  · exact verifiedWitness 119 1 5712
  · exact verifiedWitness 120 7 1920
  · exact verifiedWitness 121 2 6655

private theorem block120 : CoversComposites 122 141 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 122 1 3660
  · exact verifiedWitness 123 1 4920
  · exact verifiedWitness 124 1 3720
  · exact verifiedWitness 125 3 6250
  · exact verifiedWitness 126 1 2268
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 128 3 4096
  · exact verifiedWitness 129 1 5418
  · exact verifiedWitness 130 1 3120
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 132 7 2640
  · exact verifiedWitness 133 5 7182
  · exact verifiedWitness 134 1 4422
  · exact verifiedWitness 135 29 4860
  · exact verifiedWitness 136 3 4352
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 138 13 3036
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 140 1 3360
  · exact verifiedWitness 141 5 6486

private theorem block140 : CoversComposites 142 161 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 142 1 4970
  · exact verifiedWitness 143 7 8580
  · exact verifiedWitness 144 7 3456
  · exact verifiedWitness 145 3 8120
  · exact verifiedWitness 146 19 5256
  · exact verifiedWitness 147 1 6174
  · exact verifiedWitness 148 5 5328
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 150 1 3000
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 152 1 5472
  · exact verifiedWitness 153 11 7344
  · exact verifiedWitness 154 17 4620
  · exact verifiedWitness 155 7 9300
  · exact verifiedWitness 156 5 3744
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 158 11 6162
  · exact verifiedWitness 159 5 8268
  · exact verifiedWitness 160 1 5120
  · exact verifiedWitness 161 13 10626

private theorem block160 : CoversComposites 162 181 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 162 1 4374
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 164 7 6560
  · exact verifiedWitness 165 1 6600
  · exact verifiedWitness 166 3 6806
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 168 5 4032
  · exact verifiedWitness 169 5 13182
  · exact verifiedWitness 170 3 5440
  · exact verifiedWitness 171 7 9234
  · exact verifiedWitness 172 5 7224
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 174 1 4872
  · exact verifiedWitness 175 1 10500
  · exact verifiedWitness 176 1 7040
  · exact verifiedWitness 177 7 10266
  · exact verifiedWitness 178 3 7832
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 180 23 4320
  · exact (hprime (by norm_num1)).elim

private theorem block180 : CoversComposites 182 201 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 182 1 6552
  · exact verifiedWitness 183 1 10980
  · exact verifiedWitness 184 3 8096
  · exact verifiedWitness 185 7 13320
  · exact verifiedWitness 186 7 5580
  · exact verifiedWitness 187 3 14960
  · exact verifiedWitness 188 1 8648
  · exact verifiedWitness 189 13 10206
  · exact verifiedWitness 190 7 6840
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 192 1 6144
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 194 1 9312
  · exact verifiedWitness 195 11 9360
  · exact verifiedWitness 196 1 8232
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 198 1 5940
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 200 7 8000
  · exact verifiedWitness 201 7 13266

private theorem block200 : CoversComposites 202 221 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 202 1 10100
  · exact verifiedWitness 203 5 17052
  · exact verifiedWitness 204 7 6528
  · exact verifiedWitness 205 19 16400
  · exact verifiedWitness 206 5 10506
  · exact verifiedWitness 207 13 13662
  · exact verifiedWitness 208 11 9984
  · exact verifiedWitness 209 7 18810
  · exact verifiedWitness 210 1 5040
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 212 21 11024
  · exact verifiedWitness 213 13 14910
  · exact verifiedWitness 214 13 11342
  · exact verifiedWitness 215 1 18060
  · exact verifiedWitness 216 17 7776
  · exact verifiedWitness 217 23 19530
  · exact verifiedWitness 218 29 11772
  · exact verifiedWitness 219 1 15768
  · exact verifiedWitness 220 17 8800
  · exact verifiedWitness 221 5 21216

private theorem block220 : CoversComposites 222 241 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 222 29 7992
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 224 13 10752
  · exact verifiedWitness 225 1 13500
  · exact verifiedWitness 226 3 12656
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 228 17 8208
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 230 9 10120
  · exact verifiedWitness 231 1 13860
  · exact verifiedWitness 232 9 12992
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 234 1 8424
  · exact verifiedWitness 235 3 21620
  · exact verifiedWitness 236 1 13688
  · exact verifiedWitness 237 5 18486
  · exact verifiedWitness 238 1 11424
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 240 7 7680
  · exact (hprime (by norm_num1)).elim

private theorem block240 : CoversComposites 242 261 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 242 1 13310
  · exact verifiedWitness 243 2 19683
  · exact verifiedWitness 244 1 14640
  · exact verifiedWitness 245 17 20580
  · exact verifiedWitness 246 1 9840
  · exact verifiedWitness 247 7 26676
  · exact verifiedWitness 248 1 14880
  · exact verifiedWitness 249 7 20418
  · exact verifiedWitness 250 3 12500
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 252 5 9072
  · exact verifiedWitness 253 3 27830
  · exact verifiedWitness 254 1 16002
  · exact verifiedWitness 255 1 16320
  · exact verifiedWitness 256 3 16384
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 258 5 10836
  · exact verifiedWitness 259 5 27972
  · exact verifiedWitness 260 1 12480
  · exact verifiedWitness 261 13 21924

private theorem block260 : CoversComposites 262 281 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 262 1 17030
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 264 1 10560
  · exact verifiedWitness 265 9 27560
  · exact verifiedWitness 266 17 14364
  · exact verifiedWitness 267 23 23496
  · exact verifiedWitness 268 5 17688
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 270 1 9720
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 272 7 17408
  · exact verifiedWitness 273 47 19656
  · exact verifiedWitness 274 15 18632
  · exact verifiedWitness 275 13 27500
  · exact verifiedWitness 276 1 12144
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 278 1 19182
  · exact verifiedWitness 279 13 25110
  · exact verifiedWitness 280 19 13440
  · exact (hprime (by norm_num1)).elim

private theorem block280 : CoversComposites 282 301 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 282 5 12972
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 284 13 19880
  · exact verifiedWitness 285 11 20520
  · exact verifiedWitness 286 1 17160
  · exact verifiedWitness 287 1 34440
  · exact verifiedWitness 288 17 13824
  · exact verifiedWitness 289 3 39304
  · exact verifiedWitness 290 9 16240
  · exact verifiedWitness 291 17 27936
  · exact verifiedWitness 292 1 21024
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 294 1 12348
  · exact verifiedWitness 295 3 34220
  · exact verifiedWitness 296 29 21312
  · exact verifiedWitness 297 1 26730
  · exact verifiedWitness 298 1 22052
  · exact verifiedWitness 299 7 39468
  · exact verifiedWitness 300 13 12000
  · exact verifiedWitness 301 19 37926

private theorem block300 : CoversComposites 302 321 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 302 7 22650
  · exact verifiedWitness 303 7 30300
  · exact verifiedWitness 304 7 21888
  · exact verifiedWitness 305 1 36600
  · exact verifiedWitness 306 5 14688
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 308 19 18480
  · exact verifiedWitness 309 1 31518
  · exact verifiedWitness 310 7 18600
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 312 7 14976
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 314 11 24492
  · exact verifiedWitness 315 1 22680
  · exact verifiedWitness 316 17 24648
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 318 7 16536
  · exact verifiedWitness 319 3 44660
  · exact verifiedWitness 320 1 20480
  · exact verifiedWitness 321 7 34026

private theorem block320 : CoversComposites 322 341 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 322 5 21252
  · exact verifiedWitness 323 1 46512
  · exact verifiedWitness 324 5 17496
  · exact verifiedWitness 325 7 39000
  · exact verifiedWitness 326 7 26406
  · exact verifiedWitness 327 5 35316
  · exact verifiedWitness 328 3 26240
  · exact verifiedWitness 329 13 45402
  · exact verifiedWitness 330 13 13200
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 332 13 27224
  · exact verifiedWitness 333 1 35964
  · exact verifiedWitness 334 21 27722
  · exact verifiedWitness 335 13 44220
  · exact verifiedWitness 336 1 16128
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 338 7 26364
  · exact verifiedWitness 339 1 37968
  · exact verifiedWitness 340 3 21760
  · exact verifiedWitness 341 13 51150

private theorem block340 : CoversComposites 342 361 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 342 7 18468
  · exact verifiedWitness 343 4 50421
  · exact verifiedWitness 344 17 28896
  · exact verifiedWitness 345 13 30360
  · exact verifiedWitness 346 3 29756
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 348 5 19488
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 350 17 21000
  · exact verifiedWitness 351 1 37908
  · exact verifiedWitness 352 9 28160
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 354 11 20532
  · exact verifiedWitness 355 3 49700
  · exact verifiedWitness 356 1 31328
  · exact verifiedWitness 357 5 34272
  · exact verifiedWitness 358 3 31862
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 360 23 17280
  · exact verifiedWitness 361 2 61731

private theorem block360 : CoversComposites 362 381 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 362 1 32580
  · exact verifiedWitness 363 1 39930
  · exact verifiedWitness 364 5 26208
  · exact verifiedWitness 365 7 52560
  · exact verifiedWitness 366 17 21960
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 368 3 32384
  · exact verifiedWitness 369 1 44280
  · exact verifiedWitness 370 7 26640
  · exact verifiedWitness 371 17 57876
  · exact verifiedWitness 372 13 22320
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 374 3 29920
  · exact verifiedWitness 375 7 37500
  · exact verifiedWitness 376 1 34592
  · exact verifiedWitness 377 5 63336
  · exact verifiedWitness 378 1 20412
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 380 23 27360
  · exact verifiedWitness 381 25 48006

private theorem block380 : CoversComposites 382 401 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 382 13 36290
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 384 5 24576
  · exact verifiedWitness 385 1 46200
  · exact verifiedWitness 386 7 37056
  · exact verifiedWitness 387 1 48762
  · exact verifiedWitness 388 5 37248
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 390 1 18720
  · exact verifiedWitness 391 3 68816
  · exact verifiedWitness 392 11 32928
  · exact verifiedWitness 393 19 51090
  · exact verifiedWitness 394 1 38612
  · exact verifiedWitness 395 7 61620
  · exact verifiedWitness 396 7 23760
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 398 5 39402
  · exact verifiedWitness 399 25 43092
  · exact verifiedWitness 400 9 32000
  · exact (hprime (by norm_num1)).elim

private theorem block400 : CoversComposites 402 421 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 402 19 26532
  · exact verifiedWitness 403 7 72540
  · exact verifiedWitness 404 13 40400
  · exact verifiedWitness 405 19 43740
  · exact verifiedWitness 406 43 34104
  · exact verifiedWitness 407 1 73260
  · exact verifiedWitness 408 1 26112
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 410 3 32800
  · exact verifiedWitness 411 7 55896
  · exact verifiedWitness 412 1 42024
  · exact verifiedWitness 413 1 71862
  · exact verifiedWitness 414 25 27324
  · exact verifiedWitness 415 1 68060
  · exact verifiedWitness 416 7 39936
  · exact verifiedWitness 417 17 57546
  · exact verifiedWitness 418 1 37620
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 420 11 20160
  · exact (hprime (by norm_num1)).elim

private theorem block420 : CoversComposites 422 441 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 422 17 44310
  · exact verifiedWitness 423 5 58374
  · exact verifiedWitness 424 7 44096
  · exact verifiedWitness 425 7 68000
  · exact verifiedWitness 426 1 29820
  · exact verifiedWitness 427 13 76860
  · exact verifiedWitness 428 7 45368
  · exact verifiedWitness 429 1 51480
  · exact verifiedWitness 430 11 36120
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 432 13 31104
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 434 13 39060
  · exact verifiedWitness 435 41 48720
  · exact verifiedWitness 436 1 47088
  · exact verifiedWitness 437 17 86526
  · exact verifiedWitness 438 5 31536
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 440 29 35200
  · exact verifiedWitness 441 19 55566

private theorem block440 : CoversComposites 442 461 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 442 23 42432
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 444 5 31968
  · exact verifiedWitness 445 3 78320
  · exact verifiedWitness 446 7 49506
  · exact verifiedWitness 447 19 66156
  · exact verifiedWitness 448 5 43008
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 450 7 27000
  · exact verifiedWitness 451 1 90200
  · exact verifiedWitness 452 25 50624
  · exact verifiedWitness 453 7 67950
  · exact verifiedWitness 454 15 51302
  · exact verifiedWitness 455 1 65520
  · exact verifiedWitness 456 1 32832
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 458 11 52212
  · exact verifiedWitness 459 7 66096
  · exact verifiedWitness 460 9 40480
  · exact (hprime (by norm_num1)).elim

private theorem block460 : CoversComposites 462 481 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 462 19 27720
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 464 19 51968
  · exact verifiedWitness 465 1 55800
  · exact verifiedWitness 466 7 54056
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 468 17 33696
  · exact verifiedWitness 469 1 92862
  · exact verifiedWitness 470 3 43240
  · exact verifiedWitness 471 5 73476
  · exact verifiedWitness 472 1 54752
  · exact verifiedWitness 473 13 99330
  · exact verifiedWitness 474 25 36972
  · exact verifiedWitness 475 13 85500
  · exact verifiedWitness 476 5 45696
  · exact verifiedWitness 477 1 74412
  · exact verifiedWitness 478 9 56882
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 480 7 30720
  · exact verifiedWitness 481 7 103896

private theorem block480 : CoversComposites 482 500 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 482 1 57840
  · exact verifiedWitness 483 13 63756
  · exact verifiedWitness 484 1 53240
  · exact verifiedWitness 485 7 93120
  · exact verifiedWitness 486 7 39366
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 488 11 58560
  · exact verifiedWitness 489 17 79218
  · exact verifiedWitness 490 11 41160
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 492 1 39360
  · exact verifiedWitness 493 1 110432
  · exact verifiedWitness 494 25 53352
  · exact verifiedWitness 495 1 59400
  · exact verifiedWitness 496 7 59520
  · exact verifiedWitness 497 1 104370
  · exact verifiedWitness 498 7 40836
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 500 1 50000

private theorem checked : CoversComposites 2 500 :=
  joinBlocks (mid := 241)
    (joinBlocks (mid := 121)
      (joinBlocks (mid := 61)
        (joinBlocks (mid := 21)
          (block0)
          (joinBlocks (mid := 41)
            (block20)
            (block40)))
        (joinBlocks (mid := 81)
          (block60)
          (joinBlocks (mid := 101)
            (block80)
            (block100))))
      (joinBlocks (mid := 181)
        (joinBlocks (mid := 141)
          (block120)
          (joinBlocks (mid := 161)
            (block140)
            (block160)))
        (joinBlocks (mid := 201)
          (block180)
          (joinBlocks (mid := 221)
            (block200)
            (block220)))))
    (joinBlocks (mid := 361)
      (joinBlocks (mid := 301)
        (joinBlocks (mid := 261)
          (block240)
          (joinBlocks (mid := 281)
            (block260)
            (block280)))
        (joinBlocks (mid := 321)
          (block300)
          (joinBlocks (mid := 341)
            (block320)
            (block340))))
      (joinBlocks (mid := 421)
        (joinBlocks (mid := 381)
          (block360)
          (joinBlocks (mid := 401)
            (block380)
            (block400)))
        (joinBlocks (mid := 461)
          (joinBlocks (mid := 441)
            (block420)
            (block440))
          (joinBlocks (mid := 481)
            (block460)
            (block480)))))

theorem OMA.solution : OMA.R_oeis_a354846_R1.H1 := by
  intro k hk hle hprime
  exact checked k hk hle hprime
