import OMAReductions.R_oeis_a341861_R1

-- Step oeis-a341861.R1.H1: hypothesis H1 of reduction oeis-a341861.R1
-- Credit: @richardhazinski-create

theorem OMA.solution : OMA.R_oeis_a341861_R1.H1 := by
  unfold OMA.R_oeis_a341861_R1.H1
  intro p hle hp h3
  interval_cases p
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 3, q = 7
  · norm_num at hp  -- p = 4
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 5, q = 11
  · norm_num at hp  -- p = 6
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 7, q = 29
  · norm_num at hp  -- p = 8
  · norm_num at hp  -- p = 9
  · norm_num at hp  -- p = 10
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 11, q = 23
  · norm_num at hp  -- p = 12
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 13, q = 53
  · norm_num at hp  -- p = 14
  · norm_num at hp  -- p = 15
  · norm_num at hp  -- p = 16
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 17, q = 103
  · norm_num at hp  -- p = 18
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩  -- p = 19, q = 191
  · norm_num at hp  -- p = 20
  · norm_num at hp  -- p = 21
  · norm_num at hp  -- p = 22
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 23, q = 47
  · norm_num at hp  -- p = 24
  · norm_num at hp  -- p = 25
  · norm_num at hp  -- p = 26
  · norm_num at hp  -- p = 27
  · norm_num at hp  -- p = 28
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 29, q = 59
  · norm_num at hp  -- p = 30
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩  -- p = 31, q = 311
  · norm_num at hp  -- p = 32
  · norm_num at hp  -- p = 33
  · norm_num at hp  -- p = 34
  · norm_num at hp  -- p = 35
  · norm_num at hp  -- p = 36
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 37, q = 149
  · norm_num at hp  -- p = 38
  · norm_num at hp  -- p = 39
  · norm_num at hp  -- p = 40
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 41, q = 83
  · norm_num at hp  -- p = 42
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 43, q = 173
  · norm_num at hp  -- p = 44
  · norm_num at hp  -- p = 45
  · norm_num at hp  -- p = 46
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 47, q = 283
  · norm_num at hp  -- p = 48
  · norm_num at hp  -- p = 49
  · norm_num at hp  -- p = 50
  · norm_num at hp  -- p = 51
  · norm_num at hp  -- p = 52
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 53, q = 107
  · norm_num at hp  -- p = 54
  · norm_num at hp  -- p = 55
  · norm_num at hp  -- p = 56
  · norm_num at hp  -- p = 57
  · norm_num at hp  -- p = 58
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩  -- p = 59, q = 709
  · norm_num at hp  -- p = 60
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 61, q = 367
  · norm_num at hp  -- p = 62
  · norm_num at hp  -- p = 63
  · norm_num at hp  -- p = 64
  · norm_num at hp  -- p = 65
  · norm_num at hp  -- p = 66
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 67, q = 269
  · norm_num at hp  -- p = 68
  · norm_num at hp  -- p = 69
  · norm_num at hp  -- p = 70
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩  -- p = 71, q = 569
  · norm_num at hp  -- p = 72
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 73, q = 293
  · norm_num at hp  -- p = 74
  · norm_num at hp  -- p = 75
  · norm_num at hp  -- p = 76
  · norm_num at hp  -- p = 77
  · norm_num at hp  -- p = 78
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 79, q = 317
  · norm_num at hp  -- p = 80
  · norm_num at hp  -- p = 81
  · norm_num at hp  -- p = 82
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 83, q = 167
  · norm_num at hp  -- p = 84
  · norm_num at hp  -- p = 85
  · norm_num at hp  -- p = 86
  · norm_num at hp  -- p = 87
  · norm_num at hp  -- p = 88
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 89, q = 179
  · norm_num at hp  -- p = 90
  · norm_num at hp  -- p = 91
  · norm_num at hp  -- p = 92
  · norm_num at hp  -- p = 93
  · norm_num at hp  -- p = 94
  · norm_num at hp  -- p = 95
  · norm_num at hp  -- p = 96
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 97, q = 389
  · norm_num at hp  -- p = 98
  · norm_num at hp  -- p = 99
  · norm_num at hp  -- p = 100
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 101, q = 607
  · norm_num at hp  -- p = 102
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 103, q = 619
  · norm_num at hp  -- p = 104
  · norm_num at hp  -- p = 105
  · norm_num at hp  -- p = 106
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 107, q = 643
  · norm_num at hp  -- p = 108
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩  -- p = 109, q = 1091
  · norm_num at hp  -- p = 110
  · norm_num at hp  -- p = 111
  · norm_num at hp  -- p = 112
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 113, q = 227
  · norm_num at hp  -- p = 114
  · norm_num at hp  -- p = 115
  · norm_num at hp  -- p = 116
  · norm_num at hp  -- p = 117
  · norm_num at hp  -- p = 118
  · norm_num at hp  -- p = 119
  · norm_num at hp  -- p = 120
  · norm_num at hp  -- p = 121
  · norm_num at hp  -- p = 122
  · norm_num at hp  -- p = 123
  · norm_num at hp  -- p = 124
  · norm_num at hp  -- p = 125
  · norm_num at hp  -- p = 126
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 127, q = 509
  · norm_num at hp  -- p = 128
  · norm_num at hp  -- p = 129
  · norm_num at hp  -- p = 130
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 131, q = 263
  · norm_num at hp  -- p = 132
  · norm_num at hp  -- p = 133
  · norm_num at hp  -- p = 134
  · norm_num at hp  -- p = 135
  · norm_num at hp  -- p = 136
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 137, q = 823
  · norm_num at hp  -- p = 138
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 139, q = 557
  · norm_num at hp  -- p = 140
  · norm_num at hp  -- p = 141
  · norm_num at hp  -- p = 142
  · norm_num at hp  -- p = 143
  · norm_num at hp  -- p = 144
  · norm_num at hp  -- p = 145
  · norm_num at hp  -- p = 146
  · norm_num at hp  -- p = 147
  · norm_num at hp  -- p = 148
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩  -- p = 149, q = 1193
  · norm_num at hp  -- p = 150
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 151, q = 907
  · norm_num at hp  -- p = 152
  · norm_num at hp  -- p = 153
  · norm_num at hp  -- p = 154
  · norm_num at hp  -- p = 155
  · norm_num at hp  -- p = 156
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩  -- p = 157, q = 1571
  · norm_num at hp  -- p = 158
  · norm_num at hp  -- p = 159
  · norm_num at hp  -- p = 160
  · norm_num at hp  -- p = 161
  · norm_num at hp  -- p = 162
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 163, q = 653
  · norm_num at hp  -- p = 164
  · norm_num at hp  -- p = 165
  · norm_num at hp  -- p = 166
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩  -- p = 167, q = 2339
  · norm_num at hp  -- p = 168
  · norm_num at hp  -- p = 169
  · norm_num at hp  -- p = 170
  · norm_num at hp  -- p = 171
  · norm_num at hp  -- p = 172
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 173, q = 347
  · norm_num at hp  -- p = 174
  · norm_num at hp  -- p = 175
  · norm_num at hp  -- p = 176
  · norm_num at hp  -- p = 177
  · norm_num at hp  -- p = 178
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 179, q = 359
  · norm_num at hp  -- p = 180
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 181, q = 1087
  · norm_num at hp  -- p = 182
  · norm_num at hp  -- p = 183
  · norm_num at hp  -- p = 184
  · norm_num at hp  -- p = 185
  · norm_num at hp  -- p = 186
  · norm_num at hp  -- p = 187
  · norm_num at hp  -- p = 188
  · norm_num at hp  -- p = 189
  · norm_num at hp  -- p = 190
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 191, q = 383
  · norm_num at hp  -- p = 192
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 193, q = 773
  · norm_num at hp  -- p = 194
  · norm_num at hp  -- p = 195
  · norm_num at hp  -- p = 196
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩  -- p = 197, q = 3547
  · norm_num at hp  -- p = 198
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 199, q = 797
  · norm_num at hp  -- p = 200
  · norm_num at hp  -- p = 201
  · norm_num at hp  -- p = 202
  · norm_num at hp  -- p = 203
  · norm_num at hp  -- p = 204
  · norm_num at hp  -- p = 205
  · norm_num at hp  -- p = 206
  · norm_num at hp  -- p = 207
  · norm_num at hp  -- p = 208
  · norm_num at hp  -- p = 209
  · norm_num at hp  -- p = 210
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩  -- p = 211, q = 2111
  · norm_num at hp  -- p = 212
  · norm_num at hp  -- p = 213
  · norm_num at hp  -- p = 214
  · norm_num at hp  -- p = 215
  · norm_num at hp  -- p = 216
  · norm_num at hp  -- p = 217
  · norm_num at hp  -- p = 218
  · norm_num at hp  -- p = 219
  · norm_num at hp  -- p = 220
  · norm_num at hp  -- p = 221
  · norm_num at hp  -- p = 222
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩  -- p = 223, q = 2677
  · norm_num at hp  -- p = 224
  · norm_num at hp  -- p = 225
  · norm_num at hp  -- p = 226
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩  -- p = 227, q = 5449
  · norm_num at hp  -- p = 228
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩  -- p = 229, q = 2749
  · norm_num at hp  -- p = 230
  · norm_num at hp  -- p = 231
  · norm_num at hp  -- p = 232
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 233, q = 467
  · norm_num at hp  -- p = 234
  · norm_num at hp  -- p = 235
  · norm_num at hp  -- p = 236
  · norm_num at hp  -- p = 237
  · norm_num at hp  -- p = 238
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 239, q = 479
  · norm_num at hp  -- p = 240
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 241, q = 1447
  · norm_num at hp  -- p = 242
  · norm_num at hp  -- p = 243
  · norm_num at hp  -- p = 244
  · norm_num at hp  -- p = 245
  · norm_num at hp  -- p = 246
  · norm_num at hp  -- p = 247
  · norm_num at hp  -- p = 248
  · norm_num at hp  -- p = 249
  · norm_num at hp  -- p = 250
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 251, q = 503
  · norm_num at hp  -- p = 252
  · norm_num at hp  -- p = 253
  · norm_num at hp  -- p = 254
  · norm_num at hp  -- p = 255
  · norm_num at hp  -- p = 256
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 257, q = 1543
  · norm_num at hp  -- p = 258
  · norm_num at hp  -- p = 259
  · norm_num at hp  -- p = 260
  · norm_num at hp  -- p = 261
  · norm_num at hp  -- p = 262
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 263, q = 1579
  · norm_num at hp  -- p = 264
  · norm_num at hp  -- p = 265
  · norm_num at hp  -- p = 266
  · norm_num at hp  -- p = 267
  · norm_num at hp  -- p = 268
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩  -- p = 269, q = 2153
  · norm_num at hp  -- p = 270
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 271, q = 1627
  · norm_num at hp  -- p = 272
  · norm_num at hp  -- p = 273
  · norm_num at hp  -- p = 274
  · norm_num at hp  -- p = 275
  · norm_num at hp  -- p = 276
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩  -- p = 277, q = 1109
  · norm_num at hp  -- p = 278
  · norm_num at hp  -- p = 279
  · norm_num at hp  -- p = 280
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 281, q = 563
  · norm_num at hp  -- p = 282
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩  -- p = 283, q = 1699
  · norm_num at hp  -- p = 284
  · norm_num at hp  -- p = 285
  · norm_num at hp  -- p = 286
  · norm_num at hp  -- p = 287
  · norm_num at hp  -- p = 288
  · norm_num at hp  -- p = 289
  · norm_num at hp  -- p = 290
  · norm_num at hp  -- p = 291
  · norm_num at hp  -- p = 292
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩  -- p = 293, q = 587
  · norm_num at hp  -- p = 294
  · norm_num at hp  -- p = 295
  · norm_num at hp  -- p = 296
  · norm_num at hp  -- p = 297
  · norm_num at hp  -- p = 298
  · norm_num at hp  -- p = 299
  · norm_num at hp  -- p = 300
